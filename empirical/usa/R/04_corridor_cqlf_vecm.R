# ==============================================================================
# 04_corridor_cqlf_vecm.R — FASE 2 (MODULO 04 — SISTEMA ACOPLADO CONJUNTO):
#   1. Estimacao Conjunta em Um Passo (QMLE Gaussiana / SUR-NLS Perfilada +
#      Jacobiano Analitico Exato + Sanduiche HAC Conjunto de Andrews 1991):
#      - Tratamento algebrico exato de outliers aditivos Phi(L)*omega_t
#        (Juselius, 2006): impulsos da janela pre-registrada (covid_sfa_dummy)
#        + exatamente k_dyn trimestres de transicao (impede vazamento nos lags)
#      - Painel A (Sys A — Bohn Acoplado): theta_bar = 1, Delta_theta = 0
#      - Painel B (Sys B — Auditoria V3 Irrestrita): colapso sob Lei de Hauser
#   2. Corredor de Schur-Cohn & Certificado CQLF 2x2 (matriz exata M(lambda)
#      do Teor. 1.6(3)) nos cenarios bem identificados do Sistema A com
#      bootstrap da covariancia HAC conjunta completa (B = 500)
#   3. Auditoria Multivariada de Endogeneidade de R_t (VAR em db, tau, g, R +
#      premio de risco direto em b_{t-1}, via inversa QR segura)
#
# Entrada exclusiva : data/processed/usa_fiscal_quarterly_snapshot.csv
# Saidas            : output/logs/04_corridor_cqlf_vecm_report.txt
#                     output/tables/tab_usa_joint_system.tex
#                     output/tables/tab_usa_corridor_cqlf.tex
#                     output/tables/tab_usa_R_endogeneity.tex
#                     data/processed/04_corridor_cqlf_results.rds
# ==============================================================================

if (!requireNamespace("here", quietly = TRUE)) install.packages("here")
source(here::here("R", "00_setup.R"))
pacman::p_load(vars, sandwich, lmtest)

set.seed(20261221)
B_CQLF <- 500L

write_utf8_lf <- function(path, text) {
  txt <- paste0(sub("\n+$", "", gsub("\r\n", "\n", text, fixed = TRUE)), "\n")
  con <- file(path, open = "wb")
  on.exit(close(con), add = TRUE)
  writeBin(charToRaw(enc2utf8(txt)), con)
}

# ------------------------------------------------------------------------------
# 0. LEITURA DO SNAPSHOT CONGELADO + CONSTRUCAO EXATA DAS VARIAVEIS v3
# ------------------------------------------------------------------------------
snap_path <- file.path(dir_data_proc, "usa_fiscal_quarterly_snapshot.csv")
if (!file.exists(snap_path)) stop("Snapshot nao encontrado: ", snap_path)

df_snap <- readr::read_csv(snap_path, show_col_types = FALSE) %>%
  dplyr::arrange(date)

# Alinhamento temporal exato (print.pdf Def. 1.1--1.3):
#   b_lag = b_t (inicio de t); b_pub_pct = b_{t+1} (fim de t = inicio de t+1)
#   d_eff = (tau_t - g_t) - 4*(R_q - 1)*b_t
df_snap <- df_snap %>%
  dplyr::mutate(
    b_lag   = dplyr::lag(b_pub_pct),
    db_pub  = c(NA_real_, diff(b_pub_pct)),
    db_pred = dplyr::lag(db_pub),
    d_eff   = prim_bal_pct - 4 * (R_pub_q - 1) * b_lag,
    dd_eff  = c(NA_real_, diff(d_eff))
  )

df_base70 <- df_snap %>% dplyr::filter(in_baseline_70 == 1)
df_precov <- df_base70 %>% dplyr::filter(date <= as.Date("2019-10-01"))
df_reg1   <- df_base70 %>% dplyr::filter(date <= as.Date("2009-07-01"))  # 1970-Q2--2009-Q3 (R > 1)
df_reg2   <- df_base70 %>% dplyr::filter(date >= as.Date("2009-10-01"))  # 2009-Q4--2026-Q3 (R < 1)

# Gera matriz de impulsos de outlier aditivo exatos Phi(L)*omega_t (Juselius 2006):
# janela pre-registrada (covid_sfa_dummy == 1) + exatamente k_lag trimestres de transicao
build_ao_impulses <- function(df_in, idx, k_lag, use_imp = TRUE) {
  if (!use_imp) return(NULL)
  cov_pos <- which(df_in$covid_sfa_dummy == 1)
  if (length(cov_pos) == 0L) return(NULL)
  ao_pos <- sort(unique(as.integer(outer(cov_pos, 0:k_lag, `+`))))
  ao_pos <- intersect(ao_pos, idx)
  if (length(ao_pos) == 0L) return(NULL)
  M <- sapply(ao_pos, function(p_row) as.numeric(idx == p_row))
  if (is.null(dim(M))) M <- matrix(M, ncol = 1L)
  colnames(M) <- paste0("ao_", gsub("-", "", df_in$quarter[ao_pos], fixed = TRUE))
  M
}

# ------------------------------------------------------------------------------
# UTILITARIOS: ANDREWS (1991) BARTLETT BW EXATO, WALD RIGOROSO & CQLF 2x2
# ------------------------------------------------------------------------------
andrews_bartlett_bw <- function(S_mat, active_cols = NULL) {
  n <- nrow(S_mat)
  p <- ncol(S_mat)
  if (is.null(active_cols)) active_cols <- seq_len(p)
  active_cols <- active_cols[vapply(active_cols, function(j) {
    v <- S_mat[, j]
    isTRUE(stats::sd(v) > 1e-10) && sum(abs(v) > 1e-12) > 10L
  }, logical(1))]
  if (length(active_cols) == 0L) return(1L)
  
  num <- 0; den <- 0
  for (j in active_cols) {
    x <- S_mat[, j]
    x_l1 <- x[-n]; x_t <- x[-1L]
    denom_r <- sum(x_l1^2)
    if (denom_r <= 1e-16) next
    rho <- max(-0.97, min(0.97, sum(x_t * x_l1) / denom_r))
    s2  <- mean((x_t - rho * x_l1)^2)
    if (!is.finite(s2) || s2 <= 1e-16) next
    num <- num + (4 * (rho^2) * (s2^2)) / (((1 - rho)^6) * ((1 + rho)^2))
    den <- den + (s2^2) / ((1 - rho)^4)
  }
  if (!is.finite(den) || den <= 1e-16) return(1L)
  bw <- ceiling(1.1447 * (((num / den) * n)^(1 / 3)))
  max(1L, min(as.integer(floor(n / 4)), as.integer(bw)))
}

hac_meat_bartlett <- function(S_mat, bw, df_adj = 1.0) {
  n <- nrow(S_mat)
  M <- crossprod(S_mat)
  if (bw >= 1L) {
    for (ell in seq_len(bw)) {
      w_ell <- 1 - ell / (bw + 1)
      Gl    <- crossprod(S_mat[(ell + 1L):n, , drop = FALSE], S_mat[1:(n - ell), , drop = FALSE])
      M     <- M + w_ell * (Gl + t(Gl))
    }
  }
  M * df_adj
}

wald_from_V <- function(beta, V, R, q = rep(0, nrow(R)), df_res) {
  if (any(!is.finite(beta)) || any(!is.finite(V))) {
    return(list(F_stat = NA_real_, p_val = NA_real_, ok = FALSE))
  }
  diff_v <- as.numeric(R %*% beta - q)
  RVR    <- R %*% V %*% t(R)
  if (!all(is.finite(RVR)) || rcond(RVR) < 1e-12) {
    return(list(F_stat = NA_real_, p_val = NA_real_, ok = FALSE))
  }
  f_stat <- as.numeric(t(diff_v) %*% solve(RVR, diff_v)) / nrow(R)
  p_val  <- stats::pf(f_stat, df1 = nrow(R), df2 = df_res, lower.tail = FALSE)
  list(F_stat = f_stat, p_val = p_val, ok = TRUE)
}

# Matriz 2x2 EXATA do Teorema 1.6(3) do print.pdf (lam em (-1, 0), r* = R_q - 1)
M_pdf <- function(lam, R_q, psi_q) {
  rstar <- R_q - 1
  matrix(
    c((1 + lam) * (1 + psi_q), -1,
      (1 + lam) * psi_q * (psi_q - rstar), R_q - psi_q),
    nrow = 2L, ncol = 2L
  )
}

# Desigualdades gerais de Schur-Cohn (Lema 1.7, validas para R_q > 1 e R_q < 1)
schur_cohn_branch_ok <- function(lam, R_q, psi_q) {
  rstar <- R_q - 1
  det_M <- (1 + lam) * R_q
  P_1   <- -lam * (psi_q - rstar)
  P_m1  <- 4 + 2 * rstar + lam * (2 + psi_q + rstar)
  is.finite(det_M) && abs(det_M) < 1 && P_1 > 0 && P_m1 > 0
}

max_sv2_2x2 <- function(A) {
  b11 <- A[1L, 1L]^2 + A[2L, 1L]^2
  b22 <- A[1L, 2L]^2 + A[2L, 2L]^2
  b12 <- A[1L, 1L] * A[1L, 2L] + A[2L, 1L] * A[2L, 2L]
  0.5 * (b11 + b22 + sqrt((b11 - b22)^2 + 4 * b12^2))
}

cqlf_branches_rho <- function(M_list) {
  sr_lb <- max(vapply(M_list, function(M) max(Mod(eigen(M, only.values = TRUE)$values)^2), numeric(1)))
  obj <- function(par) {
    lc <- par[1L]; ar <- par[2L]
    if (abs(lc) > 12 || abs(ar) > 6) return(1e6)
    c_val <- exp(lc)
    r_val <- tanh(ar)
    a_val <- r_val * sqrt(c_val)
    d_val <- sqrt(c_val * (1 - r_val^2))
    LT    <- matrix(c(1, 0, a_val, d_val), nrow = 2L, ncol = 2L)
    LinvT <- matrix(c(1, 0, -a_val / d_val, 1 / d_val), nrow = 2L, ncol = 2L)
    max(vapply(M_list, function(M) max_sv2_2x2(LT %*% M %*% LinvT), numeric(1)))
  }
  best_v <- Inf; best_p <- c(0, 0)
  for (lc in seq(-6, 6, by = 1.5)) {
    for (ar in seq(-2.4, 2.4, by = 0.6)) {
      v <- obj(c(lc, ar))
      if (v < best_v) { best_v <- v; best_p <- c(lc, ar) }
    }
  }
  opt <- stats::optim(best_p, obj, method = "Nelder-Mead",
                      control = list(reltol = 1e-9, maxit = 600))
  list(rho_star = opt$value, sr_lb = sr_lb, certified = opt$value < 1.0)
}

# ------------------------------------------------------------------------------
# BLOCO 1: ESTIMADOR CONJUNTO DE SISTEMA (SUR-NLS / QMLE PERFILADO + HAC EXATO)
# ------------------------------------------------------------------------------
prepare_system_data <- function(df_in, rule = c("TAR", "MTAR"), use_imp = TRUE) {
  rule <- match.arg(rule)
  T_n  <- nrow(df_in)
  tau  <- as.numeric(df_in$tau_pct)
  g    <- as.numeric(df_in$g_prim_pct)
  b_nx <- as.numeric(df_in$b_pub_pct)
  d_ef <- as.numeric(df_in$d_eff)
  dd_e <- as.numeric(df_in$dd_eff)
  db_p <- as.numeric(df_in$db_pred)
  gap  <- as.numeric(df_in$output_gap_pct)
  
  dg   <- c(0, diff(g))
  g_td <- g - g[1L]
  V_t  <- cumsum(abs(dg))
  
  dtau_all <- c(NA_real_, diff(tau))
  dg_all   <- c(NA_real_, diff(g))
  trig_all <- if (rule == "TAR") d_ef else dd_e
  
  # Grade parcimoniosa: no maximo 1 ano de dinamica trimestral (4 lags; 2 se T<100)
  max_k   <- if (T_n < 100L) 2L else 4L
  start_c <- max_k + 2L
  while (start_c < T_n && (is.na(trig_all[start_c - 1L]) || is.na(db_p[start_c]))) {
    start_c <- start_c + 1L
  }
  
  build_W <- function(k_lag, idx) {
    cols <- list(const = rep(1, length(idx)))
    for (i in seq_len(k_lag)) {
      cols[[paste0("dtau_l", i)]] <- dtau_all[idx - i]
      cols[[paste0("dg_l",   i)]] <- dg_all[idx - i]
    }
    cols$db_pred <- db_p[idx]
    cols$outgap  <- gap[idx]
    W_base <- do.call(cbind, cols)
    AO_mat <- build_ao_impulses(df_in, idx, k_lag = k_lag, use_imp = use_imp)
    if (!is.null(AO_mat)) cbind(W_base, AO_mat) else W_base
  }
  
  z_pre <- (tau - g) - mean(tau - g, na.rm = TRUE)
  idx_c <- start_c:T_n
  n_c   <- length(idx_c)
  I_c   <- as.numeric(trig_all[idx_c - 1L] >= 0)
  
  cand <- purrr::map_dfr(seq_len(max_k), function(k_lag) {
    W <- build_W(k_lag, idx_c)
    X <- cbind(zt_pos = I_c * z_pre[idx_c - 1L], zt_neg = (1 - I_c) * z_pre[idx_c - 1L], W)
    df_t <- as.data.frame(X[, -which(colnames(X) == "const"), drop = FALSE]); df_t$y <- dtau_all[idx_c]
    df_g <- as.data.frame(X[, -which(colnames(X) == "const"), drop = FALSE]); df_g$y <- dg_all[idx_c]
    f1 <- stats::lm(y ~ ., data = df_t)
    f2 <- stats::lm(y ~ ., data = df_g)
    E  <- cbind(stats::residuals(f1), stats::residuals(f2))
    S  <- crossprod(E) / n_c
    ld <- as.numeric(determinant(S, logarithm = TRUE)$modulus)
    lm1 <- tryCatch(as.numeric(lmtest::bgtest(f1, order = 4L)$p.value), error = function(e) NA_real_)
    lm2 <- tryCatch(as.numeric(lmtest::bgtest(f2, order = 4L)$p.value), error = function(e) NA_real_)
    tibble::tibble(k = k_lag, m_aic = ld + (2 * (2 * ncol(X))) / n_c,
                   lm_tau = lm1, lm_g = lm2, lm_min = min(lm1, lm2))
  })
  pass <- cand %>% dplyr::filter(!is.na(lm_min), lm_min >= 0.05)
  k_opt <- if (nrow(pass) > 0L) {
    pass %>% dplyr::slice_min(m_aic, n = 1L, with_ties = FALSE) %>% dplyr::pull(k)
  } else {
    cand %>% dplyr::slice_max(lm_min, n = 1L, with_ties = FALSE) %>% dplyr::pull(k)
  }
  
  st_opt <- k_opt + 2L
  while (st_opt < T_n && (is.na(trig_all[st_opt - 1L]) || is.na(db_p[st_opt]))) st_opt <- st_opt + 1L
  idx <- st_opt:T_n
  
  list(
    idx     = idx,
    n       = length(idx),
    k_dyn   = k_opt,
    Y1      = dtau_all[idx],
    Y2      = dg_all[idx],
    tau_l1  = tau[idx - 1L],
    b_l1    = b_nx[idx - 1L],
    g_l1    = g_td[idx - 1L],
    V_l1    = V_t[idx - 1L],
    trig_l1 = trig_all[idx - 1L],
    W       = build_W(k_opt, idx)
  )
}

eval_concentrated_sur <- function(dat, I_up, psi, th_bar, d_th) {
  z_raw <- dat$tau_l1 - psi * dat$b_l1 - th_bar * dat$g_l1 + d_th * dat$V_l1
  z     <- z_raw - mean(z_raw)
  X     <- cbind(zt_pos = I_up * z, zt_neg = (1 - I_up) * z, dat$W)
  f1    <- stats::lm.fit(X, dat$Y1)
  f2    <- stats::lm.fit(X, dat$Y2)
  if (f1$rank < ncol(X) || f2$rank < ncol(X)) return(list(logdet = 1e6, ok = FALSE))
  E     <- cbind(f1$residuals, f2$residuals)
  Omega <- crossprod(E) / dat$n
  ld    <- as.numeric(determinant(Omega, logarithm = TRUE)$modulus)
  if (!is.finite(ld)) return(list(logdet = 1e6, ok = FALSE))
  list(logdet = ld, ok = TRUE, X = X, z = z, E = E, Omega = Omega,
       b1 = f1$coefficients, b2 = f2$coefficients)
}

fit_joint_system_pair <- function(df_in, sample_lbl, rule = c("TAR", "MTAR"),
                                  thr_type = c("zero", "chan"), use_imp = TRUE) {
  rule     <- match.arg(rule)
  thr_type <- match.arg(thr_type)
  dat      <- prepare_system_data(df_in, rule = rule, use_imp = use_imp)
  
  if (thr_type == "zero") {
    tau_star <- 0
  } else {
    cand_g <- sort(unique(dat$trig_l1))
    n_g    <- length(cand_g)
    cand_g <- cand_g[max(1L, floor(0.15 * n_g)):min(n_g, ceiling(0.85 * n_g))]
    best_ld <- Inf; tau_star <- 0
    for (tl in cand_g) {
      I_try <- as.numeric(dat$trig_l1 >= tl)
      if (sum(I_try == 1) < 15L || sum(I_try == 0) < 15L) next
      opt_tl <- stats::optimize(
        function(ps) eval_concentrated_sur(dat, I_try, ps, 1.0, 0.0)$logdet,
        interval = c(-0.25, 0.25), tol = 1e-4
      )
      if (opt_tl$objective < best_ld) {
        best_ld <- opt_tl$objective; tau_star <- tl
      }
    }
  }
  I_up <- as.numeric(dat$trig_l1 >= tau_star)
  
  build_joint_inference <- function(psi_h, th_bar_h, d_th_h, free_theta = FALSE, sys_tag = "") {
    ev    <- eval_concentrated_sur(dat, I_up, psi_h, th_bar_h, d_th_h)
    n     <- dat$n
    m     <- ncol(ev$X)
    b1    <- unname(ev$b1); b2 <- unname(ev$b2)
    X_nm  <- colnames(ev$X)
    
    at_p <- b1[1L]; at_n <- b1[2L]
    ag_p <- b2[1L]; ag_n <- b2[2L]
    a_tau_t <- at_p * I_up + at_n * (1 - I_up)
    a_g_t   <- ag_p * I_up + ag_n * (1 - I_up)
    
    dz_dpsi <- -(dat$b_l1 - mean(dat$b_l1))
    dz_dthb <- -(dat$g_l1 - mean(dat$g_l1))
    dz_ddth <-  (dat$V_l1 - mean(dat$V_l1))
    
    if (free_theta) {
      n_nl <- 3L; nl_nm <- c("psi_ann", "theta_bar", "Delta_theta")
      phi_nl <- c(psi_h, th_bar_h, d_th_h); DZ <- cbind(dz_dpsi, dz_dthb, dz_ddth)
    } else {
      n_nl <- 1L; nl_nm <- c("psi_ann")
      phi_nl <- c(psi_h); DZ <- matrix(dz_dpsi, ncol = 1L)
    }
    
    phi_all <- c(phi_nl, b1, b2)
    phi_nm  <- c(nl_nm, paste0("tau:", X_nm), paste0("g:", X_nm))
    names(phi_all) <- phi_nm
    P_tot <- length(phi_all)
    
    J1 <- matrix(0, nrow = n, ncol = P_tot)
    J2 <- matrix(0, nrow = n, ncol = P_tot)
    J1[, 1:n_nl]                 <- -a_tau_t * DZ
    J2[, 1:n_nl]                 <- -a_g_t   * DZ
    J1[, (n_nl + 1L):(n_nl + m)] <- -ev$X
    J2[, (n_nl + m + 1L):P_tot]  <- -ev$X
    
    Om_inv <- solve(ev$Omega)
    o11 <- Om_inv[1L, 1L]; o12 <- Om_inv[1L, 2L]; o22 <- Om_inv[2L, 2L]
    
    H <- o11 * crossprod(J1) + o12 * (crossprod(J1, J2) + crossprod(J2, J1)) + o22 * crossprod(J2)
    e1 <- ev$E[, 1L]; e2 <- ev$E[, 2L]
    S_mat <- J1 * (o11 * e1 + o12 * e2) + J2 * (o12 * e1 + o22 * e2)
    
    is_imp_or_const <- grepl("(:const$|:ao_)", phi_nm)
    bw     <- andrews_bartlett_bw(S_mat, active_cols = which(!is_imp_or_const))
    df_res <- max(5L, n - m - n_nl / 2)
    M_hac  <- hac_meat_bartlett(S_mat, bw = bw, df_adj = n / df_res)
    
    rc_H  <- rcond(H)
    id_ok <- is.finite(rc_H) && rc_H >= 1e-11
    H_inv <- if (id_ok) solve(H) else solve(H + diag(1e-8 * pmax(diag(H), 1e-8), P_tot))
    
    V_hac <- H_inv %*% M_hac %*% H_inv
    V_hac <- 0.5 * (V_hac + t(V_hac))
    dimnames(V_hac) <- list(phi_nm, phi_nm)
    
    df_t <- as.data.frame(ev$X[, -which(X_nm == "const"), drop = FALSE]); df_t$y <- dat$Y1
    df_g <- as.data.frame(ev$X[, -which(X_nm == "const"), drop = FALSE]); df_g$y <- dat$Y2
    lm4_tau <- tryCatch(as.numeric(lmtest::bgtest(stats::lm(y ~ ., data = df_t), order = 4L)$p.value), error = function(e) NA_real_)
    lm4_g   <- tryCatch(as.numeric(lmtest::bgtest(stats::lm(y ~ ., data = df_g), order = 4L)$p.value), error = function(e) NA_real_)
    
    idx_nm <- function(nm) which(phi_nm == nm)
    R_we <- matrix(0, 2L, P_tot); R_we[1L, idx_nm("g:zt_pos")] <- 1; R_we[2L, idx_nm("g:zt_neg")] <- 1
    R_c2 <- matrix(0, 2L, P_tot)
    R_c2[1L, idx_nm("tau:zt_pos")] <- 1; R_c2[1L, idx_nm("tau:zt_neg")] <- -1
    R_c2[2L, idx_nm("g:zt_pos")]   <- 1; R_c2[2L, idx_nm("g:zt_neg")]   <- -1
    
    w_we <- wald_from_V(phi_all, V_hac, R_we, df_res = df_res)
    w_c2 <- wald_from_V(phi_all, V_hac, R_c2, df_res = df_res)
    
    if (free_theta) {
      R_c1 <- matrix(0, 1L, P_tot); R_c1[1L, idx_nm("Delta_theta")] <- 1
      w_c1 <- wald_from_V(phi_all, V_hac, R_c1, df_res = df_res)
      p_c1 <- w_c1$p_val
      at_bound <- (abs(th_bar_h) >= 4.99 || abs(d_th_h) >= 4.99 || abs(psi_h) >= 0.99)
    } else {
      p_c1 <- NA_real_; at_bound <- FALSE
    }
    
    se_psi <- sqrt(max(0, V_hac["psi_ann", "psi_ann"]))
    p_psi  <- 2 * stats::pt(abs(psi_h / se_psi), df = df_res, lower.tail = FALSE)
    th_p   <- th_bar_h - d_th_h
    th_n   <- th_bar_h + d_th_h
    
    lams <- c(pp = at_p - th_p * ag_p, pm = at_p - th_n * ag_p,
              mp = at_n - th_p * ag_n, mm = at_n - th_n * ag_n)
    
    eta_nm <- if (free_theta) {
      c("psi_ann", "theta_bar", "Delta_theta", "tau:zt_pos", "tau:zt_neg", "g:zt_pos", "g:zt_neg")
    } else {
      c("psi_ann", "tau:zt_pos", "tau:zt_neg", "g:zt_pos", "g:zt_neg")
    }
    
    list(
      row = tibble::tibble(
        sample   = sample_lbl,
        system   = sys_tag,
        rule     = paste0(rule, "-", thr_type),
        n        = n,
        k_dyn    = dat$k_dyn,
        bw       = bw,
        tau_lim  = round(tau_star, 3),
        psi_ann  = round(psi_h, 4),
        se_psi   = round(se_psi, 4),
        p_psi    = round(p_psi, 4),
        th_bar   = round(th_bar_h, 3),
        d_theta  = round(d_th_h, 3),
        a_tau_p  = round(at_p, 3),
        a_tau_n  = round(at_n, 3),
        a_g_p    = round(ag_p, 3),
        a_g_n    = round(ag_n, 3),
        W_C1_p   = round(p_c1, 4),
        W_C2_p   = round(w_c2$p_val, 4),
        WE_g_p   = round(w_we$p_val, 4),
        lm4_tg   = sprintf("%.2f/%.2f", lm4_tau, lm4_g),
        rcond_H  = signif(rc_H, 2),
        at_bound = at_bound,
        logdet   = ev$logdet
      ),
      free_theta = free_theta,
      eta_hat    = phi_all[eta_nm],
      V_eta      = V_hac[eta_nm, eta_nm, drop = FALSE],
      lams       = lams,
      logdet     = ev$logdet,
      psi_ann    = psi_h,
      se_psi     = se_psi
    )
  }
  
  # Sistema A (Bohn Acoplado: th_bar = 1, d_th = 0) — otimo global 1D exato
  psi_grid <- seq(-0.25, 0.25, by = 0.01)
  ld_grid  <- vapply(psi_grid, function(ps) eval_concentrated_sur(dat, I_up, ps, 1.0, 0.0)$logdet, numeric(1))
  p0_A     <- psi_grid[which.min(ld_grid)]
  opt_A    <- stats::optimize(
    function(ps) eval_concentrated_sur(dat, I_up, ps, 1.0, 0.0)$logdet,
    interval = c(max(-0.5, p0_A - 0.05), min(0.5, p0_A + 0.05)), tol = 1e-9
  )
  sys_A <- build_joint_inference(opt_A$minimum, 1.0, 0.0, free_theta = FALSE, sys_tag = "Sys A (Coupled Bohn)")
  
  # Sistema B (V3 Irrestrito) — auditoria de identificacao sob Lei de Hauser
  obj_B <- function(par) {
    if (!all(is.finite(par)) || abs(par[1L]) > 1.0 || abs(par[2L]) > 5.0 || abs(par[3L]) > 5.0) return(1e6)
    eval_concentrated_sur(dat, I_up, par[1L], par[2L], par[3L])$logdet
  }
  starts_B <- list(c(opt_A$minimum, 1.0, 0.0), c(0.02, 0.20, 0.05), c(-0.02, 0.00, 0.00), c(0.04, 0.60, 0.10))
  best_B   <- list(value = Inf, par = c(opt_A$minimum, 1.0, 0.0))
  for (st in starts_B) {
    o1 <- tryCatch(stats::optim(st, obj_B, method = "Nelder-Mead",
                                control = list(maxit = 1200, reltol = 1e-9)), error = function(e) NULL)
    if (!is.null(o1) && o1$value < best_B$value) best_B <- o1
    if (!is.null(o1)) {
      o2 <- tryCatch(stats::optim(o1$par, obj_B, method = "BFGS",
                                  control = list(maxit = 500, reltol = 1e-10)), error = function(e) NULL)
      if (!is.null(o2) && o2$value < best_B$value) best_B <- o2
    }
  }
  sys_B <- build_joint_inference(best_B$par[1L], best_B$par[2L], best_B$par[3L],
                                 free_theta = TRUE, sys_tag = "Sys B (V3 Audit)")
  
  lr_stat <- max(0, dat$n * (sys_A$logdet - sys_B$logdet))
  lr_pval <- stats::pchisq(lr_stat, df = 2L, lower.tail = FALSE)
  sys_A$row$LR_AvsB_p <- round(lr_pval, 4)
  sys_B$row$LR_AvsB_p <- round(lr_pval, 4)
  
  list(sys_A = sys_A, sys_B = sys_B, lr_stat = lr_stat, lr_pval = lr_pval)
}

message("[Modulo 04] Estimando sistemas acoplados conjuntos (SUR-NLS/QMLE + AO Phi(L)*omega_t)...")

pairs_list <- list(
  full_tar0  = fit_joint_system_pair(df_base70, "Full (70-26)",     "TAR",  "zero", TRUE),
  full_tarc  = fit_joint_system_pair(df_base70, "Full (70-26)",     "TAR",  "chan", TRUE),
  full_mtarc = fit_joint_system_pair(df_base70, "Full (70-26)",     "MTAR", "chan", TRUE),
  reg1_tar0  = fit_joint_system_pair(df_reg1,   "Regime R>1 70-09", "TAR",  "zero", FALSE),
  reg1_tarc  = fit_joint_system_pair(df_reg1,   "Regime R>1 70-09", "TAR",  "chan", FALSE),
  reg1_mtarc = fit_joint_system_pair(df_reg1,   "Regime R>1 70-09", "MTAR", "chan", FALSE),
  reg2_tar0  = fit_joint_system_pair(df_reg2,   "Regime R<1 09-26", "TAR",  "zero", TRUE),
  pc_tar0    = fit_joint_system_pair(df_precov, "Pre-COVID 70-19",  "TAR",  "zero", FALSE),
  pc_tarc    = fit_joint_system_pair(df_precov, "Pre-COVID 70-19",  "TAR",  "chan", FALSE)
)

df_sys_A <- purrr::map_dfr(pairs_list, ~ .x$sys_A$row)
df_sys_B <- purrr::map_dfr(pairs_list, ~ .x$sys_B$row)

# ------------------------------------------------------------------------------
# BLOCO 2: CORREDOR DE SCHUR-COHN & CQLF 2x2 (SISTEMA A BEM IDENTIFICADO)
# ------------------------------------------------------------------------------
eval_joint_cqlf <- function(label, R_q, sys_obj, B = B_CQLF) {
  eta       <- sys_obj$eta_hat
  V         <- sys_obj$V_eta
  psi_q_hat <- 0.25 * unname(eta["psi_ann"])
  
  extract_active_lams <- function(ev) {
    at_p <- unname(ev["tau:zt_pos"]); at_n <- unname(ev["tau:zt_neg"])
    ag_p <- unname(ev["g:zt_pos"]);   ag_n <- unname(ev["g:zt_neg"])
    c(at_p - ag_p, at_n - ag_n)
  }
  
  lams_hat <- extract_active_lams(eta)
  M_hat    <- lapply(lams_hat, function(l) M_pdf(l, R_q, psi_q_hat))
  corr_ok  <- all(vapply(lams_hat, function(l) schur_cohn_branch_ok(l, R_q, psi_q_hat), logical(1)))
  cq_hat   <- cqlf_branches_rho(M_hat)
  
  V_sym  <- 0.5 * (V + t(V))
  eig_v  <- eigen(V_sym, symmetric = TRUE)
  V_sqrt <- eig_v$vectors %*% diag(sqrt(pmax(eig_v$values, 0)), nrow(V_sym)) %*% t(eig_v$vectors)
  eta_nm <- names(eta)
  
  rho_b  <- numeric(B)
  corr_b <- logical(B)
  for (b in seq_len(B)) {
    draw_e <- as.numeric(eta + V_sqrt %*% stats::rnorm(length(eta)))
    names(draw_e) <- eta_nm
    psi_qb <- 0.25 * unname(draw_e["psi_ann"])
    lams_b <- extract_active_lams(draw_e)
    corr_b[b] <- all(vapply(lams_b, function(l) schur_cohn_branch_ok(l, R_q, psi_qb), logical(1)))
    M_b <- lapply(lams_b, function(l) M_pdf(l, R_q, psi_qb))
    sr2 <- max(vapply(M_b, function(M) max(Mod(eigen(M, only.values = TRUE)$values)^2), numeric(1)))
    rho_b[b] <- if (!is.finite(sr2) || sr2 >= 1.0) min(sr2, 10) else cqlf_branches_rho(M_b)$rho_star
  }
  
  tibble::tibble(
    scenario  = label,
    R_ann     = round(R_q^4, 4),
    psi_q     = round(psi_q_hat, 4),
    margin_q  = round(psi_q_hat - (R_q - 1), 4),
    lam_range = sprintf("[%.3f, %.3f]", min(lams_hat), max(lams_hat)),
    corridor  = ifelse(corr_ok, "INSIDE", "OUTSIDE"),
    max_eig   = round(sqrt(cq_hat$sr_lb), 4),
    cqlf_rho  = round(cq_hat$rho_star, 4),
    cqlf_ci95 = sprintf("[%.4f, %.4f]", stats::quantile(rho_b, 0.025), stats::quantile(rho_b, 0.975)),
    prob_corr = round(100 * mean(corr_b), 1),
    prob_cqlf = round(100 * mean(rho_b < 1.0), 1)
  )
}

q_R_full <- stats::quantile(df_base70$R_pub_q, probs = c(0.25, 0.50, 0.75), na.rm = TRUE)
q_R_reg1 <- stats::quantile(df_reg1$R_pub_q,   probs = c(0.25, 0.50, 0.75), na.rm = TRUE)
q_R_reg2 <- stats::quantile(df_reg2$R_pub_q,   probs = c(0.25, 0.50, 0.75), na.rm = TRUE)
q_R_pc   <- stats::quantile(df_precov$R_pub_q, probs = c(0.25, 0.50, 0.75), na.rm = TRUE)
R_stress <- 1.03^(1 / 4)

message("[Modulo 04] Rodando certificacao Schur-Cohn & CQLF conjunto (Sys A, B = ", B_CQLF, ")...")

df_cqlf <- dplyr::bind_rows(
  eval_joint_cqlf("C1. Full (TAR-0) | R Med",       q_R_full[2], pairs_list$full_tar0$sys_A),
  eval_joint_cqlf("C2. Full (TAR-Chan) | R Med",    q_R_full[2], pairs_list$full_tarc$sys_A),
  eval_joint_cqlf("C3. Full (MTAR-Chan) | R Med",   q_R_full[2], pairs_list$full_mtarc$sys_A),
  eval_joint_cqlf("C4. Reg R>1 (TAR-0) | R Q25",    q_R_reg1[1], pairs_list$reg1_tar0$sys_A),
  eval_joint_cqlf("C5. Reg R>1 (TAR-0) | R Med",    q_R_reg1[2], pairs_list$reg1_tar0$sys_A),
  eval_joint_cqlf("C6. Reg R>1 (TAR-0) | R Q75",    q_R_reg1[3], pairs_list$reg1_tar0$sys_A),
  eval_joint_cqlf("C7. Reg R>1 (TAR-Chan) | R Med", q_R_reg1[2], pairs_list$reg1_tarc$sys_A),
  eval_joint_cqlf("C8. Reg R>1 (MTAR-Ch) | R Med",  q_R_reg1[2], pairs_list$reg1_mtarc$sys_A),
  eval_joint_cqlf("C9. Pre-COVID (TAR-0) | R Med",  q_R_pc[2],   pairs_list$pc_tar0$sys_A),
  eval_joint_cqlf("C10. Reg R<1 (TAR-0) | R Med",   q_R_reg2[2], pairs_list$reg2_tar0$sys_A),
  eval_joint_cqlf("C11. Reg R<1 | Stress R=1.03",   R_stress,    pairs_list$reg2_tar0$sys_A)
)

# ------------------------------------------------------------------------------
# BLOCO 3: AUDITORIA MULTIVARIADA DE ENDOGENEIDADE DE R_t (QR SEGURO + AO LAGS)
# ------------------------------------------------------------------------------
test_R_endogeneity <- function(df_in, label, use_imp = TRUE) {
  d_sub <- df_in %>% dplyr::filter(!is.na(db_pub), !is.na(b_lag))
  Y_var <- as.matrix(d_sub[, c("db_pub", "tau_pct", "g_prim_pct", "R_pub_ann")])
  n_s   <- nrow(d_sub)
  max_L <- if (n_s < 100L) 3L else 5L
  
  build_D <- function(k_lag) {
    ao_m <- build_ao_impulses(d_sub, seq_len(n_s), k_lag = k_lag, use_imp = use_imp)
    D <- matrix(d_sub$output_gap_pct, ncol = 1L, dimnames = list(NULL, "outgap"))
    if (!is.null(ao_m)) cbind(D, ao_m) else D
  }
  
  vs    <- vars::VARselect(Y_var, lag.max = max_L, type = "const", exogen = build_D(max_L))
  K_opt <- max(1L, as.integer(vs$selection["SC(n)"]))
  vf    <- vars::VAR(Y_var, p = K_opt, type = "const", exogen = build_D(K_opt))
  pt_p  <- tryCatch(as.numeric(vars::serial.test(vf, lags.pt = 8L, type = "PT.asymptotic")$serial$p.value),
                    error = function(e) NA_real_)
  if (!is.na(pt_p) && pt_p < 0.05) {
    K_aic <- max(1L, as.integer(vs$selection["AIC(n)"]))
    if (K_aic > K_opt) {
      K_opt <- K_aic
      vf    <- vars::VAR(Y_var, p = K_opt, type = "const", exogen = build_D(K_opt))
      pt_p  <- tryCatch(as.numeric(vars::serial.test(vf, lags.pt = 8L, type = "PT.asymptotic")$serial$p.value),
                        error = function(e) NA_real_)
    }
  }
  
  eq_R   <- vf$varresult$R_pub_ann
  cf_all <- stats::coef(eq_R)
  cov_uR <- summary(eq_R)$cov.unscaled
  ok_R   <- intersect(names(cf_all)[!is.na(cf_all)], colnames(cov_uR))
  X_R    <- stats::model.matrix(eq_R)[, ok_R, drop = FALSE]
  S_R    <- X_R * stats::residuals(eq_R)
  bw_R   <- andrews_bartlett_bw(S_R, active_cols = which(!grepl("(const|ao_)", colnames(X_R))))
  Q_R    <- cov_uR[ok_R, ok_R, drop = FALSE]
  V_R    <- Q_R %*% hac_meat_bartlett(S_R, bw_R, nrow(X_R) / stats::df.residual(eq_R)) %*% Q_R
  dimnames(V_R) <- list(ok_R, ok_R)
  cf_R   <- cf_all[ok_R]
  
  fisc_idx <- grep("^(db_pub|tau_pct|g_prim_pct)\\.l", names(cf_R))
  R_gr     <- matrix(0, nrow = length(fisc_idx), ncol = length(cf_R))
  for (i in seq_along(fisc_idx)) R_gr[i, fisc_idx[i]] <- 1
  w_gr     <- wald_from_V(cf_R, V_R, R_gr, df_res = stats::df.residual(eq_R))
  
  idx   <- (K_opt + 1L):n_s
  df_rp <- tibble::tibble(R_t = d_sub$R_pub_ann[idx], b_l1 = d_sub$b_lag[idx], outgap = d_sub$output_gap_pct[idx])
  for (j in seq_len(K_opt)) df_rp[[paste0("R_l", j)]] <- d_sub$R_pub_ann[idx - j]
  ao_rp <- build_ao_impulses(d_sub, idx, k_lag = K_opt, use_imp = use_imp)
  if (!is.null(ao_rp)) df_rp <- dplyr::bind_cols(df_rp, as.data.frame(ao_rp))
  
  fit_rp <- stats::lm(R_t ~ ., data = df_rp)
  cf_rp  <- stats::coef(fit_rp)
  cov_up <- summary(fit_rp)$cov.unscaled
  ok_rp  <- intersect(names(cf_rp)[!is.na(cf_rp)], colnames(cov_up))
  X_rp   <- stats::model.matrix(fit_rp)[, ok_rp, drop = FALSE]
  S_rp   <- X_rp * stats::residuals(fit_rp)
  bw_rp  <- andrews_bartlett_bw(S_rp, active_cols = which(!grepl("(\\(Intercept\\)|ao_)", colnames(X_rp))))
  Q_rp   <- cov_up[ok_rp, ok_rp, drop = FALSE]
  V_rp   <- Q_rp %*% hac_meat_bartlett(S_rp, bw_rp, nrow(X_rp) / stats::df.residual(fit_rp)) %*% Q_rp
  dimnames(V_rp) <- list(ok_rp, ok_rp)
  
  gam_b <- unname(cf_rp["b_l1"])
  se_gb <- sqrt(max(0, V_rp["b_l1", "b_l1"]))
  p_gb  <- 2 * stats::pt(abs(gam_b / se_gb), df = stats::df.residual(fit_rp), lower.tail = FALSE)
  
  status_lbl <- if (p_gb < 0.05 && gam_b > 0) {
    "Debt Risk Premium!"
  } else if (p_gb < 0.05 && gam_b < 0) {
    "No Risk Prem. (Regime Comp.)"
  } else if (w_gr$p_val < 0.05) {
    "No Risk Prem. | Macro Granger"
  } else {
    "Weakly Exog. R_t"
  }
  
  tibble::tibble(
    sample        = label,
    n             = n_s,
    K_var         = K_opt,
    PT8_p         = round(pt_p, 3),
    Granger_F     = round(w_gr$F_stat, 2),
    Granger_p     = round(w_gr$p_val, 4),
    gamma_b_lvl   = round(gam_b, 5),
    se_gamma_b    = round(se_gb, 5),
    p_gamma_b     = round(p_gb, 4),
    R_exog_status = status_lbl
  )
}

df_R_endog <- dplyr::bind_rows(
  test_R_endogeneity(df_base70, "Full (1970-2026)",       TRUE),
  test_R_endogeneity(df_reg1,   "Regime R>1 (1970-2009)", FALSE),
  test_R_endogeneity(df_reg2,   "Regime R<1 (2009-2026)", TRUE),
  test_R_endogeneity(df_precov, "Pre-COVID (1970-2019)",  FALSE)
)

# ------------------------------------------------------------------------------
# EXPORTACAO DE RDS E TABELAS LATEX (ELSARTICLE + THREEPARTTABLE)
# ------------------------------------------------------------------------------
saveRDS(
  list(
    sys_A_table   = df_sys_A,
    sys_B_audit   = df_sys_B,
    pairs_raw     = pairs_list,
    corridor_cqlf = df_cqlf,
    R_endogeneity = df_R_endog
  ),
  file.path(dir_data_proc, "04_corridor_cqlf_results.rds")
)

tex_esc <- function(x) gsub("_", "\\_", gsub("%", "\\%", x, fixed = TRUE), fixed = TRUE)

rows_A <- df_sys_A %>%
  dplyr::transmute(line = sprintf(
    "%s & %s & %d & %.2f & %.4f (%.4f) & %.3f & %.3f/%.3f & %.3f/%.3f & %.3f & %.3f & %s \\\\",
    tex_esc(sample), rule, k_dyn, tau_lim, psi_ann, se_psi, p_psi,
    a_tau_p, a_tau_n, a_g_p, a_g_n, W_C2_p, WE_g_p, lm4_tg
  )) %>% dplyr::pull(line)

rows_B <- df_sys_B %>%
  dplyr::transmute(line = sprintf(
    "%s & %s & %d & %.2f & %.4f (%.4f) & %.2f & %.2f & %.1e & %s & %.3f & %.3f & %s \\\\",
    tex_esc(sample), rule, k_dyn, tau_lim, psi_ann, se_psi, th_bar, d_theta,
    rcond_H, ifelse(at_bound, "Yes", "No"), W_C1_p, LR_AvsB_p, lm4_tg
  )) %>% dplyr::pull(line)

tex_sys <- paste0(
  "\\begin{table}[htbp]\n\\centering\n\\begin{threeparttable}\n",
  "\\caption{One-Step Joint System Estimation (Profiled Gaussian SUR-NLS / QMLE with Joint Andrews HAC Covariance)}\n",
  "\\label{tab:usa_joint_system}\n\\tiny\n\\setlength{\\tabcolsep}{2.2pt}\n",
  "\\begin{tabular}{llcccccccccc}\n\\toprule\n",
  "\\multicolumn{12}{l}{\\textbf{Panel A: Coupled Bohn System ($\\bar{\\theta}=1,\\ \\Delta_\\theta=0$; Well-Identified Baseline)}} \\\\\n",
  "\\midrule\n",
  "Sample & Rule & $k$ & $\\tau_{\\lim}$ & $\\hat{\\psi}_{\\text{ann}}$ (SE) & $p_\\psi$ & $\\hat{\\alpha}_\\tau^+/\\hat{\\alpha}_\\tau^-$ & $\\hat{\\alpha}_g^+/\\hat{\\alpha}_g^-$ & $W_{\\text{C2}}$ & $\\text{WE}_g$ & LM(4) \\\\\n",
  "\\midrule\n", paste(rows_A, collapse = "\n"), "\n",
  "\\midrule\n",
  "\\multicolumn{12}{l}{\\textbf{Panel B: Unrestricted Architecture B v3 Identification Audit ($\\psi, \\bar{\\theta}, \\Delta_\\theta$ Free)}} \\\\\n",
  "\\midrule\n",
  "Sample & Rule & $k$ & $\\tau_{\\lim}$ & $\\hat{\\psi}_{\\text{ann}}$ (SE) & $\\hat{\\bar{\\theta}}$ & $\\hat{\\Delta}_\\theta$ & $\\text{rcond}(H)$ & Bound? & $W_{\\text{C1}}$ & $\\text{LR}_{A\\text{vs}B}$ & LM(4) \\\\\n",
  "\\midrule\n", paste(rows_B, collapse = "\n"), "\n\\bottomrule\n\\end{tabular}\n",
  "\\begin{tablenotes}[flushleft]\n\\scriptsize\n",
  "\\item \\textit{Source:} Author's calculations from frozen FRED/NIPA snapshot.\n",
  "\\item \\textit{Notes:} Joint two-equation estimation of $(\\Delta\\tau_{t+1}, \\Delta g_{t+1})$ minimizing $\\log\\det(\\hat{\\Omega})$ under exact cross-equation restrictions of Architecture B v3 (Def.~1.3). Additive-outlier pandemic impulses follow \\citet{Juselius2006}: the pre-registered 2020-Q2--2021-Q3 window plus $k$ dynamic transition lags ($\\Phi(L)\\omega_t$). Standard errors and Wald $p$-values use the analytical Jacobian and Andrews (1991) automatic Bartlett HAC sandwich.\n",
  "\\end{tablenotes}\n\\end{threeparttable}\n\\end{table}\n"
)
write_utf8_lf(file.path(dir_tables, "tab_usa_joint_system.tex"), tex_sys)

cqlf_rows <- df_cqlf %>%
  dplyr::transmute(line = sprintf(
    "%s & %.4f & %.4f & %+.4f & %s & %s & %.4f & %.4f %s & %.1f\\%% \\\\",
    tex_esc(scenario), R_ann, psi_q, margin_q, lam_range, corridor, max_eig, cqlf_rho, cqlf_ci95, prob_cqlf
  )) %>% dplyr::pull(line)

tex_cqlf <- paste0(
  "\\begin{table}[htbp]\n\\centering\n\\begin{threeparttable}\n",
  "\\caption{Schur--Cohn Corridor (Thm.~1.8) and $2\\times 2$ CQLF Certification from Well-Identified Joint System A ($B=", B_CQLF, "$)}\n",
  "\\label{tab:usa_corridor_cqlf}\n\\scriptsize\n\\setlength{\\tabcolsep}{2.4pt}\n",
  "\\begin{tabular}{lcccccccc}\n\\toprule\n",
  "Scenario (Sys A) & $R_{\\text{ann}}$ & $\\hat{\\psi}_q$ & $\\hat{\\psi}_q-(R_q-1)$ & $\\lambda^\\pm$ Range & Corridor & $\\max|\\mu|$ & CQLF $\\rho^*$ [95\\% CI] & $\\mathbb{P}(\\rho^*<1)$ \\\\\n",
  "\\midrule\n", paste(cqlf_rows, collapse = "\n"), "\n\\bottomrule\n\\end{tabular}\n",
  "\\begin{tablenotes}[flushleft]\n\\scriptsize\n",
  "\\item \\textit{Source:} Author's calculations from Module 04 Panel A joint system estimates.\n",
  "\\item \\textit{Notes:} Evaluates exact Architecture B v3 matrix $M(\\lambda)$ (Thm.~1.6) across active switching branches $\\lambda^r = \\alpha_\\tau^r - \\alpha_g^r$. Bootstrap draws $(\\psi, \\alpha_\\tau^+, \\alpha_\\tau^-, \\alpha_g^+, \\alpha_g^-)$ jointly from the full stacked Andrews HAC covariance matrix.\n",
  "\\end{tablenotes}\n\\end{threeparttable}\n\\end{table}\n"
)
write_utf8_lf(file.path(dir_tables, "tab_usa_corridor_cqlf.tex"), tex_cqlf)

rend_rows <- df_R_endog %>%
  dplyr::transmute(line = sprintf(
    "%s & %d & %d & %.3f & %.2f (%.4f) & %.5f (%.5f) & %.4f & %s \\\\",
    tex_esc(sample), n, K_var, PT8_p, Granger_F, Granger_p, gamma_b_lvl, se_gamma_b, p_gamma_b, tex_esc(R_exog_status)
  )) %>% dplyr::pull(line)

tex_rend <- paste0(
  "\\begin{table}[htbp]\n\\centering\n\\begin{threeparttable}\n",
  "\\caption{Multivariate Endogeneity Audit of the Effective Interest-Growth Factor $R_t$}\n",
  "\\label{tab:usa_R_endogeneity}\n\\scriptsize\n\\setlength{\\tabcolsep}{3.0pt}\n",
  "\\begin{tabular}{lccccccc}\n\\toprule\n",
  "Sample & $T$ & $K$ & PT(8) $p$ & Fiscal $\\to R_t$ $F$ ($p$) & $\\hat{\\gamma}_{b_{t-1}}$ (HAC SE) & $p$-val & Diagnosis \\\\\n",
  "\\midrule\n", paste(rend_rows, collapse = "\n"), "\n\\bottomrule\n\\end{tabular}\n",
  "\\begin{tablenotes}[flushleft]\n\\scriptsize\n",
  "\\item \\textit{Source:} Author's calculations from frozen FRED/NIPA snapshot.\n",
  "\\item \\textit{Notes:} Four-variable VAR in $(\\Delta b_t, \\tau_t, g_t, R_{\\text{ann},t})$ with CBO output gap and additive-outlier COVID impulses ($\\Phi(L)\\omega_t$). Fiscal $\\to R_t$ reports the joint Andrews HAC Granger-causality test; $\\hat{\\gamma}_{b_{t-1}}$ tests direct sovereign debt risk-premium feedback.\n",
  "\\end{tablenotes}\n\\end{threeparttable}\n\\end{table}\n"
)
write_utf8_lf(file.path(dir_tables, "tab_usa_R_endogeneity.tex"), tex_rend)

# ------------------------------------------------------------------------------
# RELATORIO COMPLETO NO CONSOLE E EM ARQUIVO
# ------------------------------------------------------------------------------
report_path <- file.path(dir_logs, "04_corridor_cqlf_vecm_report.txt")
write_report <- function(path) {
  con <- file(path, open = "wt", encoding = "UTF-8")
  sink(con, split = TRUE)
  on.exit({
    if (sink.number() > 0) sink()
    if (isOpen(con)) close(con)
  }, add = TRUE)
  
  cat("================================================================================\n")
  cat(" FASE 2 — MODULO 04 (DEFINITIVO): SISTEMA CONJUNTO, CQLF & ENDOGENEIDADE DE R_t\n")
  cat("================================================================================\n\n")
  
  cat("1A. PAINEL A — SISTEMA A (BOHN ACOPLADO CONJUNTO, theta_bar=1, Delta_theta=0):\n")
  print(as.data.frame(df_sys_A %>%
                        dplyr::select(sample, rule, k_dyn, bw, tau_lim, psi_ann, se_psi, p_psi,
                                      a_tau_p, a_tau_n, a_g_p, a_g_n, W_C2_p, WE_g_p, lm4_tg, rcond_H)),
        row.names = FALSE)
  
  cat("\n1B. PAINEL B — AUDITORIA DE IDENTIFICACAO DO SISTEMA B (V3 IRRESTRITO):\n")
  print(as.data.frame(df_sys_B %>%
                        dplyr::select(sample, rule, k_dyn, psi_ann, se_psi, th_bar, d_theta,
                                      rcond_H, at_bound, W_C1_p, LR_AvsB_p, lm4_tg)),
        row.names = FALSE)
  
  cat("\n2. CORREDOR DE SCHUR-COHN & CQLF 2x2 — SISTEMA A (COVARIANCIA CONJUNTA, B=", B_CQLF, "):\n", sep = "")
  print(as.data.frame(df_cqlf), row.names = FALSE)
  
  cat("\n3. AUDITORIA MULTIVARIADA DE ENDOGENEIDADE DE R_t (PREMIO DE RISCO vs GRANGER):\n")
  print(as.data.frame(df_R_endog), row.names = FALSE)
}

write_report(report_path)
message("\n[Modulo 04 Definitivo Concluido]")
message("  Relatorio : ", report_path)
message("  Tabelas   : tab_usa_joint_system.tex | tab_usa_corridor_cqlf.tex | tab_usa_R_endogeneity.tex")
