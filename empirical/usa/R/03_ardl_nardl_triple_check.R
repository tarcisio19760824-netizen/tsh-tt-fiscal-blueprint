# ==============================================================================
# 03_ardl_nardl_triple_check.R — FASE 2 (MODULO 03 — ARQUITETURA B v3):
#   0. Auditoria de colinearidade (VIF e numero de condicao) de (b_t, g+, g-)
#   1. Checagem Tripla (F-ov, t-dep, F-ind) + Bootstrap VAR bivariado (B=1000)
#      sobre a norma completa tau*_t = tau_0 + psi*b_t + theta+*g+_t + theta-*g-_t
#   2. Sistema Acoplado Canal 2 (SUR de 2 equacoes: dtau_{t+1} e dg_{t+1}) com
#      gatilho exato d_t = (tau_t - g_t) - 4*(R_q - 1)*b_t, erro pre-ajuste
#      z_tilde_t (com b_{t+1}), Chan (1993) por min log|Omega|, matriz HAC
#      conjunta (Andrews 1991) e os 4 ramos compostos lambda(r, sigma)
#   3. Referencia Bohn (1998) saneada (gvar_orth + imp6 + Andrews HAC) e
#      decomposicao exata psi_s = psi_tau - psi_g
#
# Entrada exclusiva : data/processed/usa_fiscal_quarterly_snapshot.csv
# Saidas            : output/logs/03_ardl_nardl_bohn_report.txt
#                     output/tables/tab_usa_triple_check.tex
#                     output/tables/tab_usa_coupled_canal2.tex
#                     output/tables/tab_usa_bohn_reaction.tex
#                     data/processed/03_estimation_results.rds
# ==============================================================================

if (!requireNamespace("here", quietly = TRUE)) install.packages("here")
source(here::here("R", "00_setup.R"))
pacman::p_load(urca, sandwich, lmtest, strucchange)

set.seed(20261221)
B_BOOT <- 1000L

write_utf8_lf <- function(path, text) {
  txt <- paste0(sub("\n+$", "", gsub("\r\n", "\n", text, fixed = TRUE)), "\n")
  con <- file(path, open = "wb")
  on.exit(close(con), add = TRUE)
  writeBin(charToRaw(enc2utf8(txt)), con)
}

# ------------------------------------------------------------------------------
# 0. LEITURA DO SNAPSHOT CONGELADO + CONSTRUCAO DE d_t, GVAR E IMPULSOS imp6
# ------------------------------------------------------------------------------
snap_path <- file.path(dir_data_proc, "usa_fiscal_quarterly_snapshot.csv")
if (!file.exists(snap_path)) stop("Snapshot nao encontrado: ", snap_path)

df_snap <- readr::read_csv(snap_path, show_col_types = FALSE) %>%
  dplyr::arrange(date)

hamilton_cycle <- function(x, h = 8L, p = 4L) {
  n <- length(x)
  out <- rep(NA_real_, n)
  idx <- (h + p):n
  X <- sapply(0:(p - 1L), function(j) x[idx - h - j])
  out[idx] <- stats::lm.fit(cbind(1, X), x[idx])$residuals
  out
}

imp6_cols <- c("d_2020Q2", "d_2020Q3", "d_2020Q4", "d_2021Q1", "d_2021Q2", "d_2021Q3")

# Alinhamento temporal exato com Arquitetura B v3 (print.pdf Def. 1.1--1.3):
#   - Na linha t: b_lag = b_t (divida herdada no inicio de t)
#                 b_pub_pct = b_{t+1} (divida ao final de t = herdada em t+1)
#   - d_eff = (tau_t - g_t) - 4*(R_q - 1)*b_t (em % PIB anualizado; 0.25*d_eff = -db_{t+1} s/ SFA)
df_snap <- df_snap %>%
  dplyr::mutate(
    b_lag          = dplyr::lag(b_pub_pct),
    d_eff          = prim_bal_pct - 4 * (R_pub_q - 1) * b_lag,
    dd_eff         = c(NA_real_, diff(d_eff)),
    gvar_ham       = hamilton_cycle(g_prim_pct, h = 8L, p = 4L),
    reg_post2009q3 = as.integer(date >= as.Date("2009-10-01")),
    d_2020Q2       = as.integer(quarter == "2020-Q2"),
    d_2020Q3       = as.integer(quarter == "2020-Q3"),
    d_2020Q4       = as.integer(quarter == "2020-Q4"),
    d_2021Q1       = as.integer(quarter == "2021-Q1"),
    d_2021Q2       = as.integer(quarter == "2021-Q2"),
    d_2021Q3       = as.integer(quarter == "2021-Q3")
  )

df_base70 <- df_snap %>% dplyr::filter(in_baseline_70 == 1)
df_precov <- df_base70 %>% dplyr::filter(date <= as.Date("2019-10-01"))
df_reg1   <- df_base70 %>% dplyr::filter(date <= as.Date("2009-07-01"))  # 1970-Q2--2009-Q3 (R > 1)
df_reg2   <- df_base70 %>% dplyr::filter(date >= as.Date("2009-10-01"))  # 2009-Q4--2026-Q3 (R < 1)

add_gvar_orth_imp <- function(df_in, imp_cols = imp6_cols) {
  act_imp <- imp_cols[vapply(imp_cols, function(v) sum(df_in[[v]] != 0) > 0, logical(1))]
  rhs <- c("output_gap_pct", act_imp)
  form <- stats::as.formula(paste("gvar_ham ~", paste(rhs, collapse = " + ")))
  df_in$gvar_orth <- as.numeric(stats::residuals(stats::lm(form, data = df_in)))
  df_in
}

df_base70 <- add_gvar_orth_imp(df_base70, imp6_cols)
df_precov <- add_gvar_orth_imp(df_precov, character(0))
df_reg1   <- add_gvar_orth_imp(df_reg1,   character(0))
df_reg2   <- add_gvar_orth_imp(df_reg2,   imp6_cols)

# ------------------------------------------------------------------------------
# UTILITARIOS ECONOMETRICOS (ANDREWS HAC, SUR HAC CONJUNTO, FWL CUSUM, UECM)
# ------------------------------------------------------------------------------
make_partial_sums <- function(x) {
  dx <- c(0, diff(x))
  cbind(pos = cumsum(pmax(dx, 0)), neg = cumsum(pmin(dx, 0)))
}

# Andrews (1991) HAC seguro com dummies de impulso unico (peso 0 em escores nulos)
vcov_andrews_safe <- function(fit) {
  n  <- stats::nobs(fit)
  ef <- sandwich::estfun(fit)
  sds <- apply(ef, 2, stats::sd)
  wts <- as.numeric(sds > 1e-12)
  if (colnames(ef)[1L] == "(Intercept)") wts[1L] <- 0
  if (sum(wts) == 0) wts <- rep(1, ncol(ef))
  bw_raw <- tryCatch(
    sandwich::bwAndrews(fit, kernel = "Bartlett", weights = wts, prewhite = FALSE),
    error = function(e) 4
  )
  bw <- max(1L, min(as.integer(floor(n / 4)), as.integer(ceiling(bw_raw))))
  list(
    V  = sandwich::NeweyWest(fit, lag = bw, prewhite = FALSE, adjust = TRUE),
    bw = bw
  )
}

# Matriz HAC conjunta (2m x 2m) para sistema SUR de 2 equacoes com regressores comuns X
vcov_sur_hac_joint <- function(fit1, fit2) {
  X   <- stats::model.matrix(fit1)
  n   <- nrow(X)
  m   <- ncol(X)
  e1  <- as.numeric(stats::residuals(fit1))
  e2  <- as.numeric(stats::residuals(fit2))
  va1 <- vcov_andrews_safe(fit1)
  va2 <- vcov_andrews_safe(fit2)
  L   <- max(va1$bw, va2$bw)
  
  G <- cbind(X * e1, X * e2) # n x (2m)
  M <- crossprod(G)
  if (L >= 1L) {
    for (ell in seq_len(L)) {
      w_ell <- 1 - ell / (L + 1)
      Gl <- crossprod(G[(ell + 1L):n, , drop = FALSE], G[1:(n - ell), , drop = FALSE])
      M  <- M + w_ell * (Gl + t(Gl))
    }
  }
  M <- M * (n / (n - m))
  
  Q <- solve(crossprod(X))
  B <- matrix(0, nrow = 2L * m, ncol = 2L * m)
  B[1:m, 1:m]               <- Q
  B[(m + 1L):(2L * m), (m + 1L):(2L * m)] <- Q
  V <- B %*% M %*% B
  
  nm <- c(paste0("tau:", colnames(X)), paste0("g:", colnames(X)))
  dimnames(V) <- list(nm, nm)
  list(V = V, bw = L)
}

# Teste de Wald rigoroso a partir de (beta, V) — nunca mascara singularidade
wald_from_V <- function(beta, V, R, q = rep(0, nrow(R)), df_res) {
  if (any(!is.finite(beta))) return(list(F_stat = NA_real_, p_val = NA_real_, ok = FALSE))
  diff_v <- as.numeric(R %*% beta - q)
  RVR    <- R %*% V %*% t(R)
  if (!all(is.finite(RVR)) || rcond(RVR) < 1e-12) {
    return(list(F_stat = NA_real_, p_val = NA_real_, ok = FALSE))
  }
  f_stat <- as.numeric(t(diff_v) %*% solve(RVR, diff_v)) / nrow(R)
  p_val  <- stats::pf(f_stat, df1 = nrow(R), df2 = df_res, lower.tail = FALSE)
  list(F_stat = f_stat, p_val = p_val, ok = TRUE)
}

# CUSUM / CUSUMq exato via Frisch-Waugh-Lovell (remove impulsos de obs unica)
cusum_diagnostics_safe <- function(df_lm, y_col = "Y_dep", imp_cols = imp6_cols) {
  act_imp <- intersect(imp_cols, names(df_lm))
  df_c <- df_lm
  if (length(act_imp) > 0L) {
    keep_rows <- rowSums(as.matrix(df_c[, act_imp, drop = FALSE]) != 0) == 0
    df_c <- df_c[keep_rows, setdiff(names(df_c), act_imp), drop = FALSE]
  }
  form <- stats::as.formula(paste(y_col, "~ ."))
  fit_c <- tryCatch(stats::lm(form, data = df_c), error = function(e) NULL)
  if (is.null(fit_c)) return(list(cusum_st = "NA", cusumq_st = "NA"))
  
  c_pval <- tryCatch(
    as.numeric(strucchange::sctest(strucchange::efp(form, data = df_c, type = "Rec-CUSUM"))$p.value),
    error = function(e) NA_real_
  )
  cusum_st <- if (is.na(c_pval)) "NA" else ifelse(c_pval >= 0.05, "Stable", "Unstable")
  
  rec_r <- tryCatch(as.numeric(strucchange::recresid(fit_c)), error = function(e) numeric(0))
  cusumq_st <- if (length(rec_r) > 10L && sum(rec_r^2) > 0) {
    nr <- length(rec_r)
    s_q <- cumsum(rec_r^2) / sum(rec_r^2)
    t_q <- seq_len(nr) / nr
    ifelse(max(abs(s_q - t_q)) <= 1.358 / sqrt(nr), "Stable", "Unstable")
  } else "NA"
  
  list(cusum_st = cusum_st, cusumq_st = cusumq_st)
}

# ------------------------------------------------------------------------------
# BLOCO 0: AUDITORIA DE COLINEARIDADE DE (b_t, g+_t, g-_t) (ARQUITETURA B v3)
# ------------------------------------------------------------------------------
audit_collinearity_v3 <- function(df_in, sample_lbl) {
  ps <- make_partial_sums(df_in$g_prim_pct)
  X  <- data.frame(b_lag = df_in$b_lag, g_pos = ps[, 1L], g_neg = ps[, 2L])
  vifs <- vapply(names(X), function(nm) {
    r2 <- summary(stats::lm(stats::as.formula(paste(nm, "~ .")), data = X))$r.squared
    1 / max(1e-12, 1 - r2)
  }, numeric(1))
  cor_bg <- stats::cor(X$b_lag, X$g_pos)
  cor_pn <- stats::cor(X$g_pos, X$g_neg)
  k_cond <- kappa(scale(as.matrix(X)))
  tibble::tibble(
    sample     = sample_lbl,
    n          = nrow(X),
    VIF_b      = round(vifs["b_lag"], 1),
    VIF_g_pos  = round(vifs["g_pos"], 1),
    VIF_g_neg  = round(vifs["g_neg"], 1),
    cor_b_gpos = round(cor_bg, 3),
    cor_gp_gn  = round(cor_pn, 3),
    cond_num   = round(k_cond, 1)
  )
}

df_collin <- dplyr::bind_rows(
  audit_collinearity_v3(df_base70, "Full (1970-2026)"),
  audit_collinearity_v3(df_reg1,   "Regime R>1 (1970-2009)"),
  audit_collinearity_v3(df_precov, "Pre-COVID (1970-2019)")
)

# ------------------------------------------------------------------------------
# BLOCO 1: CHECAGEM TRIPLA + BOOTSTRAP VAR BIVARIADO (NORMA COMPLETA tau*_t)
# ------------------------------------------------------------------------------
build_uecm_design <- function(y, x_mat, w_mat = NULL, p = 2L, q = 2L, start_idx = NULL) {
  T_n <- length(y)
  k   <- ncol(x_mat)
  if (is.null(start_idx)) start_idx <- max(p, q) + 1L
  idx <- start_idx:T_n
  n   <- length(idx)
  
  dy_all <- c(NA_real_, diff(y))
  dx_all <- rbind(rep(NA_real_, k), diff(x_mat))
  
  cols <- list(const = rep(1, n), y_l1 = y[idx - 1L])
  x_l1 <- x_mat[idx - 1L, , drop = FALSE]
  colnames(x_l1) <- paste0("x", seq_len(k), "_l1")
  cols$x_l1 <- x_l1
  
  if (p > 1L) {
    dy_lags <- sapply(1:(p - 1L), function(i) dy_all[idx - i])
    if (is.null(dim(dy_lags))) dy_lags <- matrix(dy_lags, ncol = 1L)
    colnames(dy_lags) <- paste0("dy_l", 1:(p - 1L))
    cols$dy_lags <- dy_lags
  }
  
  dx_list <- lapply(0:(q - 1L), function(j) {
    m <- dx_all[idx - j, , drop = FALSE]
    colnames(m) <- paste0("dx", seq_len(k), "_l", j)
    m
  })
  cols$dx_lags <- do.call(cbind, dx_list)
  
  if (!is.null(w_mat) && ncol(w_mat) > 0L) {
    cols$w <- w_mat[idx, , drop = FALSE]
  }
  
  Z <- do.call(cbind, cols)
  list(Y = dy_all[idx], Z = Z, idx = idx, idx_rho = 2L,
       idx_beta = seq.int(3L, 2L + k), k = k, p = p, q = q)
}

compute_triple_stats <- function(Z, y_dep, idx_rho, idx_beta) {
  fit_u <- stats::lm.fit(Z, y_dep)
  if (fit_u$rank < ncol(Z)) return(c(F_ov = NA_real_, t_dep = NA_real_, F_ind = NA_real_))
  n     <- length(y_dep)
  sse_u <- sum(fit_u$residuals^2)
  s2    <- sse_u / (n - ncol(Z))
  
  F_ov  <- ((sum(stats::lm.fit(Z[, -c(idx_rho, idx_beta), drop = FALSE], y_dep)$residuals^2) - sse_u) / (1 + length(idx_beta))) / s2
  F_dep <- ((sum(stats::lm.fit(Z[, -idx_rho, drop = FALSE], y_dep)$residuals^2) - sse_u)) / s2
  t_dep <- sign(unname(fit_u$coefficients[idx_rho])) * sqrt(max(0, F_dep))
  F_ind <- ((sum(stats::lm.fit(Z[, -idx_beta, drop = FALSE], y_dep)$residuals^2) - sse_u) / length(idx_beta)) / s2
  c(F_ov = F_ov, t_dep = t_dep, F_ind = F_ind)
}

select_uecm_lags <- function(y, x_mat, w_mat = NULL, max_p = 4L, max_q = 4L) {
  common_start <- max(max_p, max_q) + 1L
  grid <- expand.grid(p = 1:max_p, q = 1:max_q)
  cand <- purrr::pmap_dfr(grid, function(p, q) {
    des <- build_uecm_design(y, x_mat, w_mat, p = p, q = q, start_idx = common_start)
    dm  <- as.data.frame(des$Z[, -1, drop = FALSE]); dm$Y_dep <- des$Y
    fit <- stats::lm(Y_dep ~ ., data = dm)
    lm4_p <- tryCatch(as.numeric(lmtest::bgtest(fit, order = 4L)$p.value), error = function(e) NA_real_)
    tibble::tibble(p = p, q = q, aic = stats::AIC(fit), lm4_p = lm4_p)
  })
  pass <- cand %>% dplyr::filter(!is.na(lm4_p), lm4_p >= 0.05)
  best <- if (nrow(pass) > 0L) pass %>% dplyr::slice_min(aic, n = 1L, with_ties = FALSE) else
    cand %>% dplyr::slice_min(aic, n = 1L, with_ties = FALSE)
  list(p = best$p, q = best$q)
}

run_triple_check_v3 <- function(df_in, type = c("ARDL", "NARDL"), include_b = TRUE,
                                ctrl_vars = NULL, label = "", B = B_BOOT,
                                max_p = 4L, max_q = 4L) {
  type  <- match.arg(type)
  y_raw <- as.numeric(df_in$tau_pct)
  g_raw <- as.numeric(df_in$g_prim_pct)
  b_raw <- as.numeric(df_in$b_lag)
  T_n   <- length(y_raw)
  
  g_part <- make_partial_sums(g_raw)
  x_mat <- if (include_b) {
    if (type == "ARDL") cbind(b = b_raw, g = g_raw) else cbind(b = b_raw, g_pos = g_part[, 1L], g_neg = g_part[, 2L])
  } else {
    if (type == "ARDL") matrix(g_raw, ncol = 1L) else g_part
  }
  k <- ncol(x_mat)
  
  keep_w <- character(0)
  if (!is.null(ctrl_vars) && length(ctrl_vars) > 0L) {
    keep_w <- ctrl_vars[vapply(ctrl_vars, function(v) isTRUE(stats::sd(df_in[[v]], na.rm = TRUE) > 0), logical(1))]
  }
  w_mat <- if (length(keep_w) > 0L) as.matrix(df_in[, keep_w, drop = FALSE]) else NULL
  
  sel <- select_uecm_lags(y_raw, x_mat, w_mat, max_p = max_p, max_q = max_q)
  p <- sel$p; q <- sel$q
  q_g <- max(q, 2L)
  start_boot <- max(p + 1L, q + 1L, q_g + 2L)
  
  des   <- build_uecm_design(y_raw, x_mat, w_mat, p = p, q = q, start_idx = start_boot)
  idx   <- des$idx
  n_eff <- length(idx)
  
  obs   <- compute_triple_stats(des$Z, des$Y, des$idx_rho, des$idx_beta)
  df_lm <- as.data.frame(des$Z[, -1, drop = FALSE]); df_lm$Y_dep <- des$Y
  fit_lm <- stats::lm(Y_dep ~ ., data = df_lm)
  lm1_p  <- tryCatch(as.numeric(lmtest::bgtest(fit_lm, order = 1L)$p.value), error = function(e) NA_real_)
  lm4_p  <- tryCatch(as.numeric(lmtest::bgtest(fit_lm, order = 4L)$p.value), error = function(e) NA_real_)
  cdiag  <- cusum_diagnostics_safe(df_lm, "Y_dep", imp6_cols)
  
  # Simulador auxiliar conjunto dos regressores em diferencas:
  #   include_b = TRUE -> VAR bivariado(q_g) para (dg_t, db_t)
  #   include_b = FALSE -> AR(q_g) para dg_t
  dg_all <- c(NA_real_, diff(g_raw))
  db_all <- c(NA_real_, diff(b_raw))
  
  if (include_b) {
    Z_rhs <- cbind(
      1,
      sapply(1:q_g, function(j) dg_all[idx - j]),
      sapply(1:q_g, function(j) db_all[idx - j])
    )
    if (!is.null(w_mat)) Z_rhs <- cbind(Z_rhs, w_mat[idx, , drop = FALSE])
    fit_dg <- stats::lm.fit(Z_rhs, dg_all[idx])
    fit_db <- stats::lm.fit(Z_rhs, db_all[idx])
    cg_cf <- fit_dg$coefficients; cg_cf[is.na(cg_cf)] <- 0
    cb_cf <- fit_db$coefficients; cb_cf[is.na(cb_cf)] <- 0
    cg_0 <- unname(cg_cf[1L]); ag_g <- unname(cg_cf[2:(1L + q_g)]); ag_b <- unname(cg_cf[(2L + q_g):(1L + 2L * q_g)])
    cb_0 <- unname(cb_cf[1L]); ab_g <- unname(cb_cf[2:(1L + q_g)]); ab_b <- unname(cb_cf[(2L + q_g):(1L + 2L * q_g)])
    wg_tm <- if (!is.null(w_mat)) as.numeric(w_mat[idx, , drop = FALSE] %*% cg_cf[(2L + 2L * q_g):ncol(Z_rhs)]) else rep(0, n_eff)
    wb_tm <- if (!is.null(w_mat)) as.numeric(w_mat[idx, , drop = FALSE] %*% cb_cf[(2L + 2L * q_g):ncol(Z_rhs)]) else rep(0, n_eff)
    ug_c  <- fit_dg$residuals - mean(fit_dg$residuals)
    ub_c  <- fit_db$residuals - mean(fit_db$residuals)
  } else {
    Z_rhs <- cbind(1, sapply(1:q_g, function(j) dg_all[idx - j]))
    if (!is.null(w_mat)) Z_rhs <- cbind(Z_rhs, w_mat[idx, , drop = FALSE])
    fit_dg <- stats::lm.fit(Z_rhs, dg_all[idx])
    cg_cf  <- fit_dg$coefficients; cg_cf[is.na(cg_cf)] <- 0
    cg_0   <- unname(cg_cf[1L]); ag_g <- unname(cg_cf[2:(1L + q_g)])
    wg_tm  <- if (!is.null(w_mat)) as.numeric(w_mat[idx, , drop = FALSE] %*% cg_cf[(2L + q_g):ncol(Z_rhs)]) else rep(0, n_eff)
    ug_c   <- fit_dg$residuals - mean(fit_dg$residuals)
  }
  
  # Nula 1 (Conjunta: rho = 0, beta = 0) -> F_ov* e t_dep*
  fit_n0 <- stats::lm.fit(des$Z[, -c(des$idx_rho, des$idx_beta), drop = FALSE], des$Y)
  b0 <- unname(fit_n0$coefficients); b0[is.na(b0)] <- 0
  e0_c <- fit_n0$residuals - mean(fit_n0$residuals)
  c0 <- b0[1L]; pos0 <- 2L
  phi0 <- if (p > 1L) { v <- b0[pos0:(pos0 + p - 2L)]; pos0 <- pos0 + p - 1L; v } else numeric(0)
  gam0 <- b0[pos0:(pos0 + q * k - 1L)]; pos0 <- pos0 + q * k
  w0_t <- if (!is.null(w_mat)) as.numeric(w_mat[idx, , drop = FALSE] %*% b0[pos0:length(b0)]) else rep(0, n_eff)
  
  # Nula 2 (Caso Degenerado I: beta = 0, rho livre) -> F_ind*
  fit_n1 <- stats::lm.fit(des$Z[, -des$idx_beta, drop = FALSE], des$Y)
  b1 <- unname(fit_n1$coefficients); b1[is.na(b1)] <- 0
  e1_c <- fit_n1$residuals - mean(fit_n1$residuals)
  c1 <- b1[1L]; rho1 <- b1[2L]
  if (!is.finite(rho1) || rho1 >= 0 || rho1 <= -1.8) rho1 <- 0
  pos1 <- 3L
  phi1 <- if (p > 1L) { v <- b1[pos1:(pos1 + p - 2L)]; pos1 <- pos1 + p - 1L; v } else numeric(0)
  gam1 <- b1[pos1:(pos1 + q * k - 1L)]; pos1 <- pos1 + q * k
  w1_t <- if (!is.null(w_mat)) as.numeric(w_mat[idx, , drop = FALSE] %*% b1[pos1:length(b1)]) else rep(0, n_eff)
  
  dy_all <- c(NA_real_, diff(y_raw))
  F_ov_b <- t_dep_b <- F_ind_b <- rep(NA_real_, B)
  
  for (b in seq_len(B)) {
    draw <- sample.int(n_eff, n_eff, replace = TRUE)
    g_s <- g_raw; dg_s <- dg_all
    b_s <- b_raw; db_s <- db_all
    
    if (include_b) {
      for (m in seq_len(n_eff)) {
        t <- start_boot + m - 1L
        dg_s[t] <- cg_0 + sum(ag_g * dg_s[(t - 1L):(t - q_g)]) + sum(ag_b * db_s[(t - 1L):(t - q_g)]) + wg_tm[m] + ug_c[draw[m]]
        db_s[t] <- cb_0 + sum(ab_g * dg_s[(t - 1L):(t - q_g)]) + sum(ab_b * db_s[(t - 1L):(t - q_g)]) + wb_tm[m] + ub_c[draw[m]]
        g_s[t]  <- g_s[t - 1L] + dg_s[t]
        b_s[t]  <- b_s[t - 1L] + db_s[t]
      }
      if (type == "ARDL") {
        x_s  <- cbind(b_s, g_s)
        dx_s <- cbind(db_s, dg_s)
      } else {
        dgp <- ifelse(is.na(dg_s), 0, pmax(dg_s, 0))
        dgn <- ifelse(is.na(dg_s), 0, pmin(dg_s, 0))
        x_s  <- cbind(b_s, cumsum(dgp), cumsum(dgn))
        dx_s <- cbind(db_s, c(NA_real_, dgp[-1L]), c(NA_real_, dgn[-1L]))
      }
    } else {
      for (m in seq_len(n_eff)) {
        t <- start_boot + m - 1L
        dg_s[t] <- cg_0 + sum(ag_g * dg_s[(t - 1L):(t - q_g)]) + wg_tm[m] + ug_c[draw[m]]
        g_s[t]  <- g_s[t - 1L] + dg_s[t]
      }
      if (type == "ARDL") {
        x_s  <- matrix(g_s, ncol = 1L); dx_s <- matrix(dg_s, ncol = 1L)
      } else {
        dgp <- ifelse(is.na(dg_s), 0, pmax(dg_s, 0))
        dgn <- ifelse(is.na(dg_s), 0, pmin(dg_s, 0))
        x_s  <- cbind(cumsum(dgp), cumsum(dgn))
        dx_s <- cbind(c(NA_real_, dgp[-1L]), c(NA_real_, dgn[-1L]))
      }
    }
    
    if (!all(is.finite(x_s)) || max(abs(x_s)) > 1e4) next
    dx_blk <- do.call(cbind, lapply(0:(q - 1L), function(j) dx_s[idx - j, , drop = FALSE]))
    
    # Nula 1 -> F_ov*, t_dep*
    y0_s <- y_raw; dy0_s <- dy_all
    rhs0 <- c0 + as.numeric(dx_blk %*% gam0) + w0_t + e0_c[draw]
    for (m in seq_len(n_eff)) {
      t <- start_boot + m - 1L
      dy0_s[t] <- rhs0[m] + if (p > 1L) sum(phi0 * dy0_s[(t - 1L):(t - p + 1L)]) else 0
      y0_s[t]  <- y0_s[t - 1L] + dy0_s[t]
    }
    if (all(is.finite(y0_s)) && max(abs(y0_s)) < 1e4) {
      Z0 <- build_uecm_design(y0_s, x_s, w_mat, p = p, q = q, start_idx = start_boot)
      st0 <- compute_triple_stats(Z0$Z, Z0$Y, Z0$idx_rho, Z0$idx_beta)
      F_ov_b[b] <- st0["F_ov"]; t_dep_b[b] <- st0["t_dep"]
    }
    
    # Nula 2 -> F_ind*
    y1_s <- y_raw; dy1_s <- dy_all
    rhs1 <- c1 + as.numeric(dx_blk %*% gam1) + w1_t + e1_c[draw]
    for (m in seq_len(n_eff)) {
      t <- start_boot + m - 1L
      dy1_s[t] <- rhs1[m] + rho1 * y1_s[t - 1L] + if (p > 1L) sum(phi1 * dy1_s[(t - 1L):(t - p + 1L)]) else 0
      y1_s[t]  <- y1_s[t - 1L] + dy1_s[t]
    }
    if (all(is.finite(y1_s)) && max(abs(y1_s)) < 1e4) {
      Z1 <- build_uecm_design(y1_s, x_s, w_mat, p = p, q = q, start_idx = start_boot)
      F_ind_b[b] <- compute_triple_stats(Z1$Z, Z1$Y, Z1$idx_rho, Z1$idx_beta)["F_ind"]
    }
  }
  
  F_ov_b  <- F_ov_b[is.finite(F_ov_b)]
  t_dep_b <- t_dep_b[is.finite(t_dep_b)]
  F_ind_b <- F_ind_b[is.finite(F_ind_b)]
  
  p_fov  <- mean(F_ov_b  >= obs["F_ov"])
  p_tdep <- mean(t_dep_b <= obs["t_dep"])
  p_find <- mean(F_ind_b >= obs["F_ind"])
  
  pass_ov <- p_fov < 0.05; pass_dep <- p_tdep < 0.05; pass_ind <- p_find < 0.05
  decision <- if (pass_ov && pass_dep && pass_ind) {
    "COINTEGRATED (3/3)"
  } else if (pass_ov && pass_dep && !pass_ind) {
    "DEGENERATE CASE I (F_ind fails)"
  } else if (pass_ov && !pass_dep && pass_ind) {
    "DEGENERATE CASE II (t_dep fails)"
  } else if (pass_ov) {
    "PARTIAL / DEGENERATE"
  } else {
    "NO COINTEGRATION"
  }
  
  # Pesaran et al. (2001) Case III asymptotic 5% I(1) bounds (k = 1, 2, 3)
  pss_fov_i1  <- c(5.73, 4.85, 4.35)[k]
  pss_tdep_i1 <- c(-3.22, -3.53, -3.78)[k]
  
  # Multiplicadores de longo prazo (Delta Method via Andrews HAC)
  va    <- vcov_andrews_safe(fit_lm)
  cf    <- stats::coef(fit_lm)
  rho_h <- unname(cf["y_l1"])
  
  lr_calc <- function(b_name) {
    bh <- unname(cf[b_name])
    th <- -bh / rho_h
    sub_v <- va$V[c("y_l1", b_name), c("y_l1", b_name), drop = FALSE]
    grad  <- c(bh / (rho_h^2), -1 / rho_h)
    se    <- sqrt(max(0, as.numeric(t(grad) %*% sub_v %*% grad)))
    pval  <- 2 * stats::pt(abs(th / se), df = stats::df.residual(fit_lm), lower.tail = FALSE)
    c(est = th, se = se, p = pval)
  }
  
  lr_psi <- if (include_b) lr_calc("x1_l1") else c(est = NA_real_, se = NA_real_, p = NA_real_)
  if (type == "ARDL") {
    g_col <- if (include_b) "x2_l1" else "x1_l1"
    lr_th <- lr_calc(g_col)
    lr_summary <- list(psi = lr_psi, theta = lr_th, theta_pos = lr_th, theta_neg = lr_th, W_lr_p = NA_real_)
  } else {
    gp_col <- if (include_b) "x2_l1" else "x1_l1"
    gn_col <- if (include_b) "x3_l1" else "x2_l1"
    lr_pos <- lr_calc(gp_col)
    lr_neg <- lr_calc(gn_col)
    R_lr <- matrix(0, nrow = 1L, ncol = length(cf))
    R_lr[1L, which(names(cf) == gp_col)] <-  1
    R_lr[1L, which(names(cf) == gn_col)] <- -1
    w_lr <- wald_from_V(cf, va$V, R_lr, df_res = stats::df.residual(fit_lm))
    lr_summary <- list(psi = lr_psi, theta_pos = lr_pos, theta_neg = lr_neg, W_lr_F = w_lr$F_stat, W_lr_p = w_lr$p_val)
  }
  
  summary_row <- tibble::tibble(
    spec      = label,
    k_lr      = k,
    lags      = sprintf("(%d,%d)", p, q),
    rho_hat   = round(rho_h, 3),
    F_ov      = round(obs["F_ov"], 2),
    F_ov_p    = round(p_fov, 3),
    t_dep     = round(obs["t_dep"], 2),
    t_dep_p   = round(p_tdep, 3),
    F_ind     = round(obs["F_ind"], 2),
    F_ind_p   = round(p_find, 3),
    psi_LR    = round(unname(lr_psi["est"]), 4),
    p_psi_LR  = round(unname(lr_psi["p"]), 3),
    th_pos    = round(unname(lr_summary$theta_pos["est"]), 3),
    th_neg    = round(unname(lr_summary$theta_neg["est"]), 3),
    W_LR_p    = round(lr_summary$W_lr_p, 4),
    lm4_p     = round(lm4_p, 3),
    cusum     = paste0(cdiag$cusum_st, "/", cdiag$cusumq_st),
    decision  = decision,
    F_ov_cv5  = round(unname(stats::quantile(F_ov_b, 0.95)), 2),
    pss_fov   = pss_fov_i1,
    t_dep_cv5 = round(unname(stats::quantile(t_dep_b, 0.05)), 2),
    pss_tdep  = pss_tdep_i1,
    F_ind_cv5 = round(unname(stats::quantile(F_ind_b, 0.95)), 2)
  )
  
  list(
    row = summary_row, fit_lm = fit_lm, des = des, lr = lr_summary,
    df_in = df_in, g_part = g_part, w_mat = w_mat, keep_w = keep_w,
    include_b = include_b, type = type
  )
}

message("[Modulo 03] Rodando Checagem Tripla + Bootstrap VAR bivariado (B = ", B_BOOT, ") em 7 especificacoes...")

tc_list <- list(
  v3_ardl_A   = run_triple_check_v3(df_base70, "ARDL",  TRUE,  c("USRECQ", imp6_cols),
                                    "1. V3-ARDL (tau~b+g | USRECQ+imp6)"),
  v3_nardl_A  = run_triple_check_v3(df_base70, "NARDL", TRUE,  c("USRECQ", imp6_cols),
                                    "2. V3-NARDL (tau~b+g+- | USRECQ+imp6)"),
  v3_ardl_B   = run_triple_check_v3(df_base70, "ARDL",  TRUE,  c("output_gap_pct", imp6_cols),
                                    "3. V3-ARDL (tau~b+g | OutGap+imp6)"),
  v3_nardl_B  = run_triple_check_v3(df_base70, "NARDL", TRUE,  c("output_gap_pct", imp6_cols),
                                    "4. V3-NARDL (tau~b+g+- | OutGap+imp6)"),
  v3_nardl_r1 = run_triple_check_v3(df_reg1,   "NARDL", TRUE,  c("output_gap_pct"),
                                    "5. V3-NARDL (tau~b+g+- | R>1 70-09)"),
  v3_nardl_pc = run_triple_check_v3(df_precov, "NARDL", TRUE,  c("output_gap_pct"),
                                    "6. V3-NARDL (tau~b+g+- | Pre-COVID)"),
  bench_nob   = run_triple_check_v3(df_base70, "NARDL", FALSE, c("output_gap_pct", imp6_cols),
                                    "7. Bench s/ b_t (tau~g+- | OutGap+imp6)")
)

df_triple_check <- purrr::map_dfr(tc_list, "row")

# ------------------------------------------------------------------------------
# BLOCO 2: SISTEMA ACOPLADO CANAL 2 (SUR 2 EQUACOES: dtau_{t+1}, dg_{t+1})
#   - Gatilho exato Def. 1.2(1) & 1.3: d_t (TAR-Fiscal) e dd_t (MTAR-Fiscal)
#   - Erro pre-ajuste exato Def. 1.2(6): z_tilde_t usando b_{t+1} = b_pub_pct[t]
#   - Limiar endogeno Chan (1993) por min log det(Omega) do sistema conjunto
#   - Matriz HAC conjunta (Andrews 1991) + 4 ramos compostos lambda(r, sigma)
# ------------------------------------------------------------------------------
run_coupled_canal2_sur <- function(tc_obj, spec_name) {
  df_in  <- tc_obj$df_in
  tau_v  <- as.numeric(df_in$tau_pct)
  g_v    <- as.numeric(df_in$g_prim_pct)
  b_next <- as.numeric(df_in$b_pub_pct) # b_{t+1} ao final de t = divida herdada em t+1
  d_eff  <- as.numeric(df_in$d_eff)
  dd_eff <- as.numeric(df_in$dd_eff)
  g_pos  <- tc_obj$g_part[, 1L]
  g_neg  <- tc_obj$g_part[, 2L]
  w_mat  <- tc_obj$w_mat
  T_n    <- nrow(df_in)
  
  psi_h  <- unname(tc_obj$lr$psi["est"])
  th_pos <- unname(tc_obj$lr$theta_pos["est"])
  th_neg <- unname(tc_obj$lr$theta_neg["est"])
  
  # Erro pre-ajuste z_tilde_t = tau_t - [tau_0 + psi*b_{t+1} + theta+*g+_t + theta-*g-_t]
  zt_raw <- tau_v - (psi_h * b_next + th_pos * g_pos + th_neg * g_neg)
  zt     <- zt_raw - mean(zt_raw, na.rm = TRUE)
  
  dtau_all <- c(NA_real_, diff(tau_v))
  dg_all   <- c(NA_real_, diff(g_v))
  db_all   <- c(NA_real_, diff(as.numeric(df_in$b_lag))) # db_{t+1} = b_{t+1} - b_t (predeterminada)
  
  k_dyn   <- 2L
  start_t <- max(k_dyn + 2L, 4L)
  while (start_t < T_n && (is.na(d_eff[start_t - 1L]) || is.na(dd_eff[start_t - 1L]) || is.na(db_all[start_t]))) {
    start_t <- start_t + 1L
  }
  idx <- start_t:T_n
  
  fit_sur_rule <- function(rule = c("TAR", "MTAR"), thr_type = c("zero", "chan")) {
    rule     <- match.arg(rule)
    thr_type <- match.arg(thr_type)
    trig_var <- if (rule == "TAR") d_eff[idx - 1L] else dd_eff[idx - 1L]
    
    build_sys_df <- function(tau_lim) {
      I_up <- as.numeric(trig_var >= tau_lim)
      X_df <- tibble::tibble(
        zt_pos = I_up * zt[idx - 1L],
        zt_neg = (1 - I_up) * zt[idx - 1L]
      )
      for (i in seq_len(k_dyn)) {
        X_df[[paste0("dtau_l", i)]] <- dtau_all[idx - i]
        X_df[[paste0("dg_l", i)]]   <- dg_all[idx - i]
      }
      X_df$db_pred <- db_all[idx]
      if (!is.null(w_mat)) {
        for (cn in colnames(w_mat)) {
          v <- w_mat[idx, cn]
          if (stats::sd(v, na.rm = TRUE) > 0) X_df[[cn]] <- v
        }
      }
      X_df
    }
    
    if (thr_type == "zero") {
      tau_star <- 0
    } else {
      cand_grid <- sort(unique(trig_var))
      n_g <- length(cand_grid)
      cand_grid <- cand_grid[max(1L, floor(0.15 * n_g)):min(n_g, ceiling(0.85 * n_g))]
      logdets <- vapply(cand_grid, function(tl) {
        Xd <- build_sys_df(tl)
        if (sum(Xd$zt_pos != 0) < 15L || sum(Xd$zt_neg != 0) < 15L) return(Inf)
        Xm <- cbind(1, as.matrix(Xd))
        f1 <- stats::lm.fit(Xm, dtau_all[idx])
        f2 <- stats::lm.fit(Xm, dg_all[idx])
        E  <- cbind(f1$residuals, f2$residuals)
        S  <- crossprod(E) / nrow(E)
        as.numeric(determinant(S, logarithm = TRUE)$modulus)
      }, numeric(1))
      tau_star <- cand_grid[which.min(logdets)]
    }
    
    X_opt <- build_sys_df(tau_star)
    df_tau <- dplyr::bind_cols(tibble::tibble(dtau = dtau_all[idx]), X_opt)
    df_g   <- dplyr::bind_cols(tibble::tibble(dg   = dg_all[idx]),   X_opt)
    
    fit_tau <- stats::lm(dtau ~ ., data = df_tau)
    fit_g   <- stats::lm(dg   ~ ., data = df_g)
    vh      <- vcov_sur_hac_joint(fit_tau, fit_g)
    
    b_joint <- c(stats::coef(fit_tau), stats::coef(fit_g))
    names(b_joint) <- colnames(vh$V)
    df_res <- stats::df.residual(fit_tau)
    
    # Extracao dos 4 coeficientes estruturais de ajuste (alpha_tau+-, alpha_g+-)
    get_coef_p <- function(nm) {
      est <- unname(b_joint[nm])
      se  <- sqrt(max(0, vh$V[nm, nm]))
      pv  <- 2 * stats::pt(abs(est / se), df = df_res, lower.tail = FALSE)
      c(est = est, se = se, p = pv)
    }
    at_p <- get_coef_p("tau:zt_pos"); at_n <- get_coef_p("tau:zt_neg")
    ag_p <- get_coef_p("g:zt_pos");   ag_n <- get_coef_p("g:zt_neg")
    
    # Testes de Wald conjuntos a partir da matriz HAC conjunta (2m x 2m)
    p_tot <- length(b_joint)
    R_tau <- matrix(0, 1L, p_tot); R_tau[1L, which(names(b_joint) == "tau:zt_pos")] <- 1; R_tau[1L, which(names(b_joint) == "tau:zt_neg")] <- -1
    R_we  <- matrix(0, 2L, p_tot); R_we[1L,  which(names(b_joint) == "g:zt_pos")]   <- 1; R_we[2L,  which(names(b_joint) == "g:zt_neg")]   <-  1
    R_jnt <- matrix(0, 2L, p_tot)
    R_jnt[1L, which(names(b_joint) == "tau:zt_pos")] <- 1; R_jnt[1L, which(names(b_joint) == "tau:zt_neg")] <- -1
    R_jnt[2L, which(names(b_joint) == "g:zt_pos")]   <- 1; R_jnt[2L, which(names(b_joint) == "g:zt_neg")]   <- -1
    
    w_tau <- wald_from_V(b_joint, vh$V, R_tau, df_res = df_res)
    w_we  <- wald_from_V(b_joint, vh$V, R_we,  df_res = df_res)
    w_jnt <- wald_from_V(b_joint, vh$V, R_jnt, df_res = df_res)
    
    # 4 ramos compostos exatos da Def. 1.3: lambda(r, sigma) = alpha_tau^r - theta^sigma * alpha_g^r
    lam_pp <- at_p["est"] - th_pos * ag_p["est"]
    lam_pm <- at_p["est"] - th_neg * ag_p["est"]
    lam_mp <- at_n["est"] - th_pos * ag_n["est"]
    lam_mm <- at_n["est"] - th_neg * ag_n["est"]
    
    corr_res <- stats::cor(stats::residuals(fit_tau), stats::residuals(fit_g))
    lm4_tau  <- tryCatch(as.numeric(lmtest::bgtest(fit_tau, order = 4L)$p.value), error = function(e) NA_real_)
    lm4_g    <- tryCatch(as.numeric(lmtest::bgtest(fit_g,   order = 4L)$p.value), error = function(e) NA_real_)
    
    list(
      row = tibble::tibble(
        spec       = spec_name,
        rule       = paste0(rule, "-", thr_type),
        tau_lim    = round(tau_star, 3),
        bw         = vh$bw,
        a_tau_p    = round(unname(at_p["est"]), 3),
        p_atp      = round(unname(at_p["p"]), 3),
        a_tau_n    = round(unname(at_n["est"]), 3),
        p_atn      = round(unname(at_n["p"]), 3),
        a_g_p      = round(unname(ag_p["est"]), 3),
        a_g_n      = round(unname(ag_n["est"]), 3),
        W_tau_p    = round(w_tau$p_val, 4),
        WE_g_p     = round(w_we$p_val, 4),
        W_jnt_p    = round(w_jnt$p_val, 4),
        lam_pp     = round(unname(lam_pp), 3),
        lam_pm     = round(unname(lam_pm), 3),
        lam_mp     = round(unname(lam_mp), 3),
        lam_mm     = round(unname(lam_mm), 3),
        rho_eps    = round(corr_res, 3),
        lm4_tg     = sprintf("%.2f/%.2f", lm4_tau, lm4_g)
      ),
      fit_tau = fit_tau, fit_g = fit_g, V_joint = vh$V
    )
  }
  
  mods <- list(
    tar_0    = fit_sur_rule("TAR",  "zero"),
    tar_chan = fit_sur_rule("TAR",  "chan"),
    mtar_0   = fit_sur_rule("MTAR", "zero"),
    mtar_ch  = fit_sur_rule("MTAR", "chan")
  )
  list(table = purrr::map_dfr(mods, "row"), models = mods)
}

sur_full <- run_coupled_canal2_sur(tc_list$v3_nardl_B,  "Full (OutGap+imp6)")
sur_reg1 <- run_coupled_canal2_sur(tc_list$v3_nardl_r1, "Regime R>1 (70-09)")
sur_pc   <- run_coupled_canal2_sur(tc_list$v3_nardl_pc, "Pre-COVID (70-19)")

df_sur_all <- dplyr::bind_rows(sur_full$table, sur_reg1$table, sur_pc$table)

# ------------------------------------------------------------------------------
# BLOCO 3: FUNCAO DE REACAO DE BOHN (1998) SANEADA + DECOMPOSICAO EXATA DE CANAIS
# ------------------------------------------------------------------------------
fit_bohn_ref <- function(df_in, y_var, imp_cols, label) {
  act_imp <- imp_cols[vapply(imp_cols, function(v) sum(df_in[[v]] != 0) > 0, logical(1))]
  rhs  <- c("b_lag", "output_gap_pct", "gvar_orth", act_imp)
  form <- stats::as.formula(paste(y_var, "~", paste(rhs, collapse = " + ")))
  fit  <- stats::lm(form, data = df_in)
  va   <- vcov_andrews_safe(fit)
  ct   <- lmtest::coeftest(fit, vcov = va$V)
  
  psi_e <- unname(ct["b_lag", "Estimate"])
  psi_s <- unname(ct["b_lag", "Std. Error"])
  psi_p <- unname(ct["b_lag", "Pr(>|t|)"])
  list(
    row = tibble::tibble(
      model    = label,
      n        = stats::nobs(fit),
      bw       = va$bw,
      psi_ann  = round(psi_e, 4),
      se_hac   = round(psi_s, 4),
      p_psi    = round(psi_p, 4),
      psi_q    = round(0.25 * psi_e, 4),
      med_R_m1 = round(stats::median(df_in$R_pub_ann - 1, na.rm = TRUE), 4),
      beta_gap = round(unname(ct["output_gap_pct", "Estimate"]), 3),
      adj_R2   = round(summary(fit)$adj.r.squared, 3)
    ),
    psi_ann = psi_e
  )
}

bohn_ref <- list(
  s_full = fit_bohn_ref(df_base70, "prim_bal_pct", imp6_cols,    "B1. Saldo Primario s (Full 70-26)"),
  t_full = fit_bohn_ref(df_base70, "tau_pct",      imp6_cols,    "B1a. Canal Receita tau (Full 70-26)"),
  g_full = fit_bohn_ref(df_base70, "g_prim_pct",   imp6_cols,    "B1b. Canal Gasto g (Full 70-26)"),
  s_reg1 = fit_bohn_ref(df_reg1,   "prim_bal_pct", character(0), "B2. Saldo Primario s (R>1 70-09)"),
  t_reg1 = fit_bohn_ref(df_reg1,   "tau_pct",      character(0), "B2a. Canal Receita tau (R>1 70-09)"),
  g_reg1 = fit_bohn_ref(df_reg1,   "g_prim_pct",   character(0), "B2b. Canal Gasto g (R>1 70-09)"),
  s_reg2 = fit_bohn_ref(df_reg2,   "prim_bal_pct", imp6_cols,    "B3. Saldo Primario s (R<1 09-26)"),
  s_pc   = fit_bohn_ref(df_precov, "prim_bal_pct", character(0), "B4. Saldo Primario s (Pre-COVID)")
)

df_bohn_ref <- purrr::map_dfr(bohn_ref, "row")
check_decomp <- abs(bohn_ref$s_full$psi_ann - (bohn_ref$t_full$psi_ann - bohn_ref$g_full$psi_ann))
stopifnot(check_decomp < 1e-10)

# ------------------------------------------------------------------------------
# EXPORTACAO DE OBJETOS (INPUT DO MODULO 04) E TABELAS LATEX
# ------------------------------------------------------------------------------
saveRDS(
  list(
    collinearity = df_collin,
    triple_check = df_triple_check,
    tc_models    = tc_list,
    coupled_sur  = df_sur_all,
    bohn_ref     = df_bohn_ref
  ),
  file.path(dir_data_proc, "03_estimation_results.rds")
)

tex_esc <- function(x) gsub("_", "\\_", gsub("%", "\\%", x, fixed = TRUE), fixed = TRUE)

tc_rows <- df_triple_check %>%
  dplyr::transmute(line = sprintf(
    "%s & %s & %.2f [%.3f] & %.2f [%.3f] & %.2f [%.3f] & %.3f & %s & %s \\\\",
    tex_esc(spec), lags, F_ov, F_ov_p, t_dep, t_dep_p, F_ind, F_ind_p, lm4_p, cusum, tex_esc(decision)
  )) %>% dplyr::pull(line)

tex_tc <- paste0(
  "\\begin{table}[htbp]\n\\centering\n\\begin{threeparttable}\n",
  "\\caption{Architecture B v3 Triple-Check and Bivariate-VAR Residual Bootstrap Cointegration Tests ($B=", B_BOOT, "$)}\n",
  "\\label{tab:usa_triple_check}\n\\scriptsize\n\\setlength{\\tabcolsep}{2.8pt}\n",
  "\\begin{tabular}{lccccccc}\n\\toprule\n",
  "Specification & Lags & $F_{\\text{overall}}$ [$p$] & $t_{\\text{dep}}$ [$p$] & $F_{\\text{indep}}$ [$p$] & LM(4) $p$ & CUSUM/Q & Verdict \\\\\n",
  "\\midrule\n", paste(tc_rows, collapse = "\n"), "\n\\bottomrule\n\\end{tabular}\n",
  "\\begin{tablenotes}[flushleft]\n\\scriptsize\n",
  "\\item \\textit{Source:} Author's calculations from frozen FRED/NIPA snapshot.\n",
  "\\item \\textit{Notes:} Tests the full Architecture B v3 long-run norm $\\tau_t^* = \\tau_0 + \\psi b_t + \\theta^+ g_t^+ + \\theta^- g_t^-$ (Def.~1.2). Bootstrap $p$-values in brackets follow \\citet{McNown2018}, jointly simulating $(\\Delta g_t, \\Delta b_t)$ via a bivariate VAR and recomputing $(g_t^+, g_t^-)$ inside every draw. \\texttt{imp6} denotes quarterly COVID impulse dummies (2020-Q2--2021-Q3); CUSUM/Q computed via FWL on non-impulse observations.\n",
  "\\end{tablenotes}\n\\end{threeparttable}\n\\end{table}\n"
)
write_utf8_lf(file.path(dir_tables, "tab_usa_triple_check.tex"), tex_tc)

sur_rows <- df_sur_all %>%
  dplyr::transmute(line = sprintf(
    "%s & %s & %.2f & %.3f (%.3f) & %.3f (%.3f) & %.3f & %.3f & %.3f & %.3f & %.3f \\\\",
    tex_esc(spec), rule, tau_lim, a_tau_p, p_atp, a_tau_n, p_atn, a_g_p, a_g_n, W_tau_p, WE_g_p, W_jnt_p
  )) %>% dplyr::pull(line)

tex_sur <- paste0(
  "\\begin{table}[htbp]\n\\centering\n\\begin{threeparttable}\n",
  "\\caption{Coupled Two-Equation Channel 2 System ($\\Delta\\tau_{t+1}, \\Delta g_{t+1}$) with Effective Imbalance Trigger $d_t$ and Pre-Adjustment Error $\\tilde{z}_t$}\n",
  "\\label{tab:usa_coupled_canal2}\n\\scriptsize\n\\setlength{\\tabcolsep}{2.6pt}\n",
  "\\begin{tabular}{llccccccccc}\n\\toprule\n",
  "Sample & Rule & $\\tau_{\\lim}$ & $\\hat{\\alpha}_\\tau^+$ ($p$) & $\\hat{\\alpha}_\\tau^-$ ($p$) & $\\hat{\\alpha}_g^+$ & $\\hat{\\alpha}_g^-$ & $W_{\\alpha_\\tau}$ & $\\text{WE}_g$ & $W_{\\text{joint}}$ \\\\\n",
  "\\midrule\n", paste(sur_rows, collapse = "\n"), "\n\\bottomrule\n\\end{tabular}\n",
  "\\begin{tablenotes}[flushleft]\n\\scriptsize\n",
  "\\item \\textit{Source:} Author's calculations from frozen FRED/NIPA snapshot.\n",
  "\\item \\textit{Notes:} Joint two-equation SUR estimation with stacked Andrews (1991) HAC covariance. Trigger uses $d_t = (\\tau_t - g_t) - 4(R_{q,t}-1)b_t$ (TAR) or $\\Delta d_t$ (MTAR); Chan (1993) selects $\\tau_{\\lim}$ by minimizing $\\log\\det(\\hat{\\Omega})$. $\\text{WE}_g$ tests weak exogeneity $H_0: \\alpha_g^+ = \\alpha_g^- = 0$; $W_{\\text{joint}}$ tests joint Channel 2 symmetry across both equations.\n",
  "\\end{tablenotes}\n\\end{threeparttable}\n\\end{table}\n"
)
write_utf8_lf(file.path(dir_tables, "tab_usa_coupled_canal2.tex"), tex_sur)

bohn_rows <- df_bohn_ref %>%
  dplyr::transmute(line = sprintf(
    "%s & %d & %d & %.4f (%.4f) & %.4f & %.4f & %.3f & %.3f \\\\",
    tex_esc(model), n, bw, psi_ann, se_hac, p_psi, psi_q, beta_gap, adj_R2
  )) %>% dplyr::pull(line)

tex_bohn <- paste0(
  "\\begin{table}[htbp]\n\\centering\n\\begin{threeparttable}\n",
  "\\caption{Sanitized Bohn (1998) Reference Regressions and Exact Channel Decomposition ($\\hat{\\psi}_s = \\hat{\\psi}_\\tau - \\hat{\\psi}_g$)}\n",
  "\\label{tab:usa_bohn_reaction}\n\\scriptsize\n\\setlength{\\tabcolsep}{3.5pt}\n",
  "\\begin{tabular}{lccccccc}\n\\toprule\n",
  "Specification & $T$ & BW & $\\hat{\\psi}_{\\text{ann}}$ (HAC SE) & $p$-val & $\\hat{\\psi}_q$ & $\\hat{\\beta}_{\\text{gap}}$ & Adj. $R^2$ \\\\\n",
  "\\midrule\n", paste(bohn_rows, collapse = "\n"), "\n\\bottomrule\n\\end{tabular}\n",
  "\\begin{tablenotes}[flushleft]\n\\scriptsize\n",
  "\\item \\textit{Source:} Author's calculations from frozen FRED/NIPA snapshot.\n",
  "\\item \\textit{Notes:} Andrews (1991) automatic Bartlett HAC bandwidth (BW); orthogonalized Hamilton (2018) spending cycle and quarterly COVID impulses (\\texttt{imp6}).\n",
  "\\end{tablenotes}\n\\end{threeparttable}\n\\end{table}\n"
)
write_utf8_lf(file.path(dir_tables, "tab_usa_bohn_reaction.tex"), tex_bohn)

# ------------------------------------------------------------------------------
# RELATORIO COMPLETO NO CONSOLE E EM ARQUIVO
# ------------------------------------------------------------------------------
report_path <- file.path(dir_logs, "03_ardl_nardl_bohn_report.txt")
write_report <- function(path) {
  con <- file(path, open = "wt", encoding = "UTF-8")
  sink(con, split = TRUE)
  on.exit({
    if (sink.number() > 0) sink()
    if (isOpen(con)) close(con)
  }, add = TRUE)
  
  cat("================================================================================\n")
  cat(" FASE 2 — MODULO 03 (ARQUITETURA B v3): CHECAGEM TRIPLA, SUR CANAL 2 & BOHN\n")
  cat("================================================================================\n\n")
  
  cat("0. AUDITORIA DE COLINEARIDADE DA NORMA LONGO PRAZO (b_t, g+_t, g-_t):\n")
  print(as.data.frame(df_collin), row.names = FALSE)
  
  cat("\n1. CHECAGEM TRIPLA + BOOTSTRAP VAR BIVARIADO (B =", B_BOOT, ", NORMA tau*_t COMPLETA):\n")
  print(as.data.frame(df_triple_check %>%
                        dplyr::select(spec, lags, rho_hat, F_ov, F_ov_p, t_dep, t_dep_p, F_ind, F_ind_p, lm4_p, cusum, decision)),
        row.names = FALSE)
  
  cat("\n   --- Parametros de Longo Prazo Implicados (psi, theta+, theta-, W_LR) & CVs ---\n")
  print(as.data.frame(df_triple_check %>%
                        dplyr::select(spec, psi_LR, p_psi_LR, th_pos, th_neg, W_LR_p, F_ind_cv5, F_ov_cv5, pss_fov)),
        row.names = FALSE)
  
  cat("\n2. SISTEMA ACOPLADO CANAL 2 (SUR 2 EQUACOES: dtau_{t+1}, dg_{t+1} | GATILHO d_t, z_tilde_t):\n")
  cat("   --- Parte A: Velocidades (alpha_tau+-, alpha_g+-) e Testes de Wald Conjuntos HAC ---\n")
  print(as.data.frame(df_sur_all %>%
                        dplyr::select(spec, rule, tau_lim, bw, a_tau_p, p_atp, a_tau_n, p_atn, a_g_p, a_g_n, W_tau_p, WE_g_p, W_jnt_p)),
        row.names = FALSE)
  
  cat("\n   --- Parte B: 4 Ramos Compostos lambda(r, sigma) = alpha_tau^r - theta^sigma * alpha_g^r ---\n")
  print(as.data.frame(df_sur_all %>%
                        dplyr::select(spec, rule, lam_pp, lam_pm, lam_mp, lam_mm, rho_eps, lm4_tg)),
        row.names = FALSE)
  
  cat("\n3. REFERENCIA BOHN (1998) SANEADA (ANDREWS HAC + gvar_orth + imp6) & DECOMPOSICAO:\n")
  print(as.data.frame(df_bohn_ref), row.names = FALSE)
  cat(sprintf("   [Check algebrico] |psi_s - (psi_tau - psi_g)| = %.2e\n", check_decomp))
}

write_report(report_path)
message("\n[Modulo 03 v3 Concluido]")
message("  Relatorio : ", report_path)
message("  Tabelas   : tab_usa_triple_check.tex | tab_usa_coupled_canal2.tex | tab_usa_bohn_reaction.tex")
