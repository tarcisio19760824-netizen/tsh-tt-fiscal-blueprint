# ==============================================================================
# 02b_breaks_bai_perron.R — FASE 2 (COMPLEMENTO DO MODULO 02):
#   1. Raiz unitaria pre-COVID (1970-Q2--2019-Q4) + correcao I(0) vs I(0) w/ trend
#   2. Bai-Perron univariado (multiplas quebras endogenas: Volcker, 2001, 2008/10)
#   3. Bai-Perron bivariado (tau ~ g_prim e Bohn prim_bal ~ lag(b_pub))
#   4. Cointegracao residual com quebra endogena de Gregory-Hansen (1996)
#   5. Triagem previa de termos de Fourier (Enders & Lee, 2012, k = 1..3)
#   6. Correcao de tab_usa_unit_root_breaks.tex + registro do Alerta #5
# ==============================================================================

if (!requireNamespace("here", quietly = TRUE)) install.packages("here")
source(here::here("R", "00_setup.R"))
pacman::p_load(urca, strucchange)

dir_repo <- dirname(dirname(dir_root))

write_utf8_lf <- function(path, text) {
  txt <- paste0(sub("\n+$", "", gsub("\r\n", "\n", text, fixed = TRUE)), "\n")
  con <- file(path, open = "wb")
  on.exit(close(con), add = TRUE)
  writeBin(charToRaw(enc2utf8(txt)), con)
}

snap_path <- file.path(dir_data_proc, "usa_fiscal_quarterly_snapshot.csv")
df_snap   <- readr::read_csv(snap_path, show_col_types = FALSE) %>% dplyr::arrange(date)
df_base70 <- df_snap %>% dplyr::filter(in_baseline_70 == 1)
df_precov <- df_base70 %>% dplyr::filter(date <= as.Date("2019-10-01"))

stars_left <- function(stat, c1, c5, c10) {
  if (is.na(stat)) return("")
  if (stat < c1)  return("***")
  if (stat < c5)  return("**")
  if (stat < c10) return("*")
  ""
}
stars_right <- function(stat, c1, c5, c10) {
  if (is.na(stat)) return("")
  if (stat > c1)  return("***")
  if (stat > c5)  return("**")
  if (stat > c10) return("*")
  ""
}
fmt_stat <- function(stat, st) if (is.na(stat)) "NA" else sprintf("%.2f%s", stat, st)

get_adf_lag <- function(adf_obj) {
  max(1L, as.integer(length(grep("^z\\.diff\\.lag", rownames(stats::coef(adf_obj@testreg))))))
}

# ------------------------------------------------------------------------------
# 1. BATERIA DE RAIZ UNITARIA COM CLASSIFICACAO CORRIGIDA (I(0) vs I(0) w/ trend)
# ------------------------------------------------------------------------------
run_ur_clean <- function(df_in, var_name, label, role, za_model = "both", max_lag = 8L) {
  df_s <- df_in %>%
    dplyr::select(quarter, val = dplyr::all_of(var_name)) %>%
    dplyr::filter(!is.na(val))
  y  <- as.numeric(df_s$val)
  dy <- diff(y)
  q  <- df_s$quarter
  
  adf_c  <- urca::ur.df(y, type = "drift", lags = max_lag, selectlags = "AIC")
  k_c    <- get_adf_lag(adf_c)
  ers_c  <- urca::ur.ers(y, type = "DF-GLS", model = "constant", lag.max = k_c)
  pp_c   <- urca::ur.pp(y, type = "Z-tau", model = "constant", lags = "short")
  kpss_c <- urca::ur.kpss(y, type = "mu", lags = "short")
  
  adf_t  <- urca::ur.df(y, type = "trend", lags = max_lag, selectlags = "AIC")
  k_t    <- get_adf_lag(adf_t)
  ers_t  <- urca::ur.ers(y, type = "DF-GLS", model = "trend", lag.max = k_t)
  kpss_t <- urca::ur.kpss(y, type = "tau", lags = "short")
  
  k_za   <- if (za_model == "intercept") k_c else k_t
  za_obj <- tryCatch(urca::ur.za(y, model = za_model, lag = k_za), error = function(e) NULL)
  if (!is.null(za_obj)) {
    za_stat  <- as.numeric(za_obj@teststat)[1]
    za_cval  <- as.numeric(za_obj@cval)
    za_st    <- stars_left(za_stat, za_cval[1], za_cval[2], za_cval[3])
    za_rej5  <- za_stat < za_cval[2]
    za_break <- q[za_obj@bpoint]
  } else {
    za_stat <- NA_real_; za_st <- ""; za_rej5 <- FALSE; za_break <- "NA"
  }
  
  adf_d  <- urca::ur.df(dy, type = "drift", lags = max_lag, selectlags = "AIC")
  pp_d   <- urca::ur.pp(dy, type = "Z-tau", model = "constant", lags = "short")
  kpss_d <- urca::ur.kpss(dy, type = "mu", lags = "short")
  
  s_adf_c <- as.numeric(adf_c@teststat[1, 1]); cv_adf_c <- adf_c@cval[1, ]
  s_ers_c <- as.numeric(ers_c@teststat)[1];    cv_ers_c <- ers_c@cval[1, ]
  s_pp_c  <- as.numeric(pp_c@teststat)[1];     cv_pp_c  <- pp_c@cval[1, ]
  s_kp_c  <- as.numeric(kpss_c@teststat)[1];   cv_kp_c  <- kpss_c@cval[1, ]
  
  s_adf_t <- as.numeric(adf_t@teststat[1, 1]); cv_adf_t <- adf_t@cval[1, ]
  s_ers_t <- as.numeric(ers_t@teststat)[1];    cv_ers_t <- ers_t@cval[1, ]
  s_kp_t  <- as.numeric(kpss_t@teststat)[1];   cv_kp_t  <- kpss_t@cval[1, ]
  
  s_adf_d <- as.numeric(adf_d@teststat[1, 1]); cv_adf_d <- adf_d@cval[1, ]
  s_pp_d  <- as.numeric(pp_d@teststat)[1];     cv_pp_d  <- pp_d@cval[1, ]
  s_kp_d  <- as.numeric(kpss_d@teststat)[1];   cv_kp_d  <- kpss_d@cval[1, ]
  
  diff_ok    <- (s_adf_d < cv_adf_d["5pct"]) && (s_pp_d < cv_pp_d["5pct"]) && (s_kp_d < cv_kp_d["5pct"])
  lvl_stat_c <- (s_adf_c < cv_adf_c["5pct"]) && (s_ers_c < cv_ers_c["5pct"]) && (s_kp_c < cv_kp_c["5pct"])
  lvl_stat_t <- (s_adf_t < cv_adf_t["5pct"]) && (s_ers_t < cv_ers_t["5pct"]) && (s_kp_t < cv_kp_t["5pct"])
  lvl_border <- (s_adf_c < cv_adf_c["5pct"] || s_ers_c < cv_ers_c["5pct"])
  
  # Classificacao rigorosa: nunca rotula I(0) se KPSS em nivel (mu) rejeitar a 5%
  verdict <- if (!diff_ok) {
    if (s_adf_d < cv_adf_d["5pct"] && s_pp_d < cv_pp_d["5pct"]) "I(1) [KPSS-d>5%]" else "I(2) ALERT!"
  } else if (lvl_stat_c) {
    "I(0)"
  } else if (lvl_stat_t) {
    "I(0) w/ trend"
  } else if (za_rej5) {
    "I(0) w/ break"
  } else if (lvl_border) {
    "Borderline I(0)/I(1)"
  } else {
    "I(1)"
  }
  
  tibble::tibble(
    var = var_name, label = label, role = role, n_obs = length(y), k_c = k_c,
    adf_c  = fmt_stat(s_adf_c, stars_left(s_adf_c, cv_adf_c["1pct"], cv_adf_c["5pct"], cv_adf_c["10pct"])),
    ers_c  = fmt_stat(s_ers_c, stars_left(s_ers_c, cv_ers_c["1pct"], cv_ers_c["5pct"], cv_ers_c["10pct"])),
    pp_c   = fmt_stat(s_pp_c,  stars_left(s_pp_c,  cv_pp_c["1pct"],  cv_pp_c["5pct"],  cv_pp_c["10pct"])),
    kpss_c = fmt_stat(s_kp_c,  stars_right(s_kp_c, cv_kp_c["1pct"],  cv_kp_c["5pct"],  cv_kp_c["10pct"])),
    za_stat = fmt_stat(za_stat, za_st), za_break = za_break,
    adf_d  = fmt_stat(s_adf_d, stars_left(s_adf_d, cv_adf_d["1pct"], cv_adf_d["5pct"], cv_adf_d["10pct"])),
    kpss_d = fmt_stat(s_kp_d,  stars_right(s_kp_d, cv_kp_d["1pct"],  cv_kp_d["5pct"],  cv_kp_d["10pct"])),
    verdict = verdict
  )
}

specs_core <- tibble::tribble(
  ~var,             ~label,                            ~role,        ~za_model,
  "tau_pct",        "Receipts (tau, % GDP)",           "Baseline",   "intercept",
  "g_prim_pct",     "Primary Expenditures (g, % GDP)", "Baseline",   "both",
  "b_pub_pct",      "Public Debt (FYGFDPUN, % GDP)",   "Baseline",   "both",
  "prim_bal_pct",   "Primary Balance (% GDP)",         "Baseline",   "intercept",
  "R_pub_ann",      "Eff. Interest Factor (R_ann)",    "Alert #1",   "intercept",
  "sfa_pub_pct",    "Stock-Flow Adjustment (SFA)",     "Alert #2",   "intercept",
  "output_gap_pct", "CBO Output Gap (% Pot. GDP)",     "Alert #3",   "intercept"
)

df_ur_full   <- purrr::pmap_dfr(specs_core, ~ run_ur_clean(df_base70, ..1, ..2, ..3, ..4))
df_ur_precov <- purrr::pmap_dfr(specs_core, ~ run_ur_clean(df_precov, ..1, ..2, ..3, ..4))

# Atualiza tab_usa_unit_root_breaks.tex com rotulo corrigido (I(0) w/ trend)
tex_escape <- function(x) gsub("_", "\\_", gsub("%", "\\%", x, fixed = TRUE), fixed = TRUE)
tex_rows <- df_ur_full %>%
  dplyr::transmute(line = sprintf(
    "%s & %s & %s & %s & %s & %s (%s) & %s & %s & %s \\\\",
    tex_escape(label), adf_c, ers_c, pp_c, kpss_c, za_stat, za_break, adf_d, kpss_d, tex_escape(verdict)
  )) %>% dplyr::pull(line)

latex_ur_fixed <- paste0(
  "\\begin{table}[htbp]\n\\centering\n\\begin{threeparttable}\n",
  "\\caption{Unit Root and Endogenous Structural Break Tests (U.S. Federal Fiscal Series, 1970-Q2--2026-Q3)}\n",
  "\\label{tab:usa_unit_root_breaks}\n\\footnotesize\n\\setlength{\\tabcolsep}{3.5pt}\n",
  "\\begin{tabular}{lcccccccc}\n\\toprule\n",
  " & \\multicolumn{4}{c}{Levels (Constant)} & Zivot--Andrews & \\multicolumn{2}{c}{First Diff.} & \\\\\n",
  "\\cmidrule(lr){2-5} \\cmidrule(lr){7-8}\n",
  "Variable & ADF & DF-GLS & PP & KPSS & $t$-stat (Break) & ADF & KPSS & Class. \\\\\n\\midrule\n",
  paste(tex_rows, collapse = "\n"), "\n\\bottomrule\n\\end{tabular}\n",
  "\\begin{tablenotes}[flushleft]\n\\scriptsize\n",
  "\\item \\textit{Source:} Author's calculations from frozen FRED/NIPA snapshot (\\texttt{usa\\_fiscal\\_quarterly\\_snapshot.csv}, $T=226$).\n",
  "\\item \\textit{Notes:} All tests executed via \\texttt{urca} with AIC lag selection ($L_{\\max}=8$). ADF, DF-GLS (ERS), PP, and Zivot--Andrews test $H_0$: unit root; KPSS tests $H_0$: stationarity. ``I(0) w/ trend'' indicates rejection of unit root and non-rejection of KPSS only when a deterministic trend is included. *, **, *** denote rejection at 10\\%, 5\\%, and 1\\%.\n",
  "\\end{tablenotes}\n\\end{threeparttable}\n\\end{table}\n"
)
write_utf8_lf(file.path(dir_tables, "tab_usa_unit_root_breaks.tex"), latex_ur_fixed)

# ------------------------------------------------------------------------------
# 2. BAI-PERRON UNIVARIADO (MULTIPLAS QUEBRAS ENDOGENAS VIA BIC, h = 0.15)
# ------------------------------------------------------------------------------
run_bp_univ <- function(df_in, var_name) {
  y <- as.numeric(df_in[[var_name]])
  q <- df_in$quarter
  bp <- strucchange::breakpoints(y ~ 1, h = 0.15, breaks = 5)
  idx <- bp$breakpoints
  if (all(is.na(idx))) {
    return(tibble::tibble(var = var_name, m_opt = 0L, break_dates = "Nenhuma", regime_means = sprintf("%.2f", mean(y))))
  }
  seg <- strucchange::breakfactor(bp)
  means <- tapply(y, seg, mean)
  tibble::tibble(
    var          = var_name,
    m_opt        = length(idx),
    break_dates  = paste(q[idx], collapse = ", "),
    regime_means = paste(sprintf("%.2f", means), collapse = " -> ")
  )
}

bp_vars <- c("tau_pct", "g_prim_pct", "prim_bal_pct", "R_pub_ann", "sfa_pub_pct")
df_bp_full   <- purrr::map_dfr(bp_vars, ~ run_bp_univ(df_base70, .x))
df_bp_precov <- purrr::map_dfr(bp_vars, ~ run_bp_univ(df_precov, .x))

# ------------------------------------------------------------------------------
# 3. BAI-PERRON BIVARIADO NAS RELACOES ESTRUTURAIS (tau ~ g_prim e Bohn s ~ b_{t-1})
# ------------------------------------------------------------------------------
run_bp_rel <- function(df_in, form, y_name, x_name, label) {
  bp  <- strucchange::breakpoints(form, data = df_in, h = 0.15, breaks = 5)
  idx <- bp$breakpoints
  q   <- df_in$quarter
  if (all(is.na(idx))) {
    fit <- stats::lm(form, data = df_in)
    return(list(
      summary = tibble::tibble(relation = label, m_opt = 0L, break_dates = "Nenhuma"),
      regimes = tibble::tibble(regime = "Full", period = paste0(q[1], "--", q[nrow(df_in)]),
                               n = nrow(df_in), intercept = round(stats::coef(fit)[1], 3),
                               slope = round(stats::coef(fit)[2], 3))
    ))
  }
  seg <- strucchange::breakfactor(bp)
  bounds <- c(1L, idx + 1L)
  ends   <- c(idx, nrow(df_in))
  reg_df <- purrr::map_dfr(seq_along(bounds), function(i) {
    sub_df <- df_in[bounds[i]:ends[i], , drop = FALSE]
    fit <- stats::lm(form, data = sub_df)
    co  <- summary(fit)$coefficients
    tibble::tibble(
      regime    = paste0("R", i),
      period    = paste0(sub_df$quarter[1], "--", sub_df$quarter[nrow(sub_df)]),
      n         = nrow(sub_df),
      intercept = round(co[1, 1], 3),
      slope     = round(co[2, 1], 3),
      slope_p   = round(co[2, 4], 4)
    )
  })
  list(
    summary = tibble::tibble(relation = label, m_opt = length(idx), break_dates = paste(q[idx], collapse = ", ")),
    regimes = reg_df
  )
}

bp_rel_tg_full <- run_bp_rel(df_base70, tau_pct ~ g_prim_pct, "tau_pct", "g_prim_pct", "tau ~ g_prim (1970-2026)")
bp_rel_tg_pre  <- run_bp_rel(df_precov, tau_pct ~ g_prim_pct, "tau_pct", "g_prim_pct", "tau ~ g_prim (1970-2019)")

df_bohn_full <- df_base70 %>% dplyr::mutate(b_lag = dplyr::lag(b_pub_pct)) %>% dplyr::filter(!is.na(b_lag))
df_bohn_pre  <- df_precov %>% dplyr::mutate(b_lag = dplyr::lag(b_pub_pct)) %>% dplyr::filter(!is.na(b_lag))
bp_rel_bohn_full <- run_bp_rel(df_bohn_full, prim_bal_pct ~ b_lag, "prim_bal_pct", "b_lag", "Bohn: prim_bal ~ b_{t-1} (1970-2026)")
bp_rel_bohn_pre  <- run_bp_rel(df_bohn_pre,  prim_bal_pct ~ b_lag, "prim_bal_pct", "b_lag", "Bohn: prim_bal ~ b_{t-1} (1970-2019)")

# ------------------------------------------------------------------------------
# 4. GREGORY-HANSEN (1996) — COINTEGRACAO RESIDUAL COM QUEBRA ENDOGENA (m = 1)
#    Valores criticos exatos da Tabela 1 de Gregory & Hansen (1996, JoE, m = 1)
# ------------------------------------------------------------------------------
run_gregory_hansen <- function(df_in, y_var, x_var, sample_lbl, max_lag = 8L) {
  y <- as.numeric(df_in[[y_var]])
  x <- as.numeric(df_in[[x_var]])
  q <- df_in$quarter
  n <- length(y)
  t_idx <- seq_len(n)
  grid  <- seq.int(floor(0.15 * n), ceiling(0.85 * n))
  
  # CVs Table 1 (m=1): c(1%, 5%, 10%)
  cvs <- list(
    "C (Level)"       = c(-5.13, -4.61, -4.34),
    "C/T (Level+Tr)"  = c(-5.45, -4.99, -4.72),
    "C/S (Regime)"    = c(-5.47, -4.95, -4.68)
  )
  
  eval_model <- function(m_name) {
    best_stat <- Inf
    best_tb   <- NA_integer_
    best_fit  <- NULL
    for (tb in grid) {
      du <- as.integer(t_idx >= tb)
      fit <- if (m_name == "C (Level)") {
        stats::lm.fit(cbind(1, x, du), y)
      } else if (m_name == "C/T (Level+Tr)") {
        stats::lm.fit(cbind(1, x, t_idx, du), y)
      } else {
        stats::lm.fit(cbind(1, x, du, x * du), y)
      }
      adf_e <- urca::ur.df(fit$residuals, type = "none", lags = max_lag, selectlags = "AIC")
      st    <- as.numeric(adf_e@teststat[1, 1])
      if (st < best_stat) {
        best_stat <- st; best_tb <- tb; best_fit <- fit
      }
    }
    cv <- cvs[[m_name]]
    st_lbl <- stars_left(best_stat, cv[1], cv[2], cv[3])
    tibble::tibble(
      sample    = sample_lbl,
      pair      = paste0(y_var, " ~ ", x_var),
      gh_model  = m_name,
      adf_star  = fmt_stat(best_stat, st_lbl),
      cv_5pct   = cv[2],
      break_q   = q[best_tb],
      coint_5p  = ifelse(best_stat < cv[2], "Sim (rejeita H0)", "Nao")
    )
  }
  
  purrr::map_dfr(names(cvs), eval_model)
}

df_gh <- dplyr::bind_rows(
  run_gregory_hansen(df_base70, "tau_pct", "g_prim_pct", "1970-2026"),
  run_gregory_hansen(df_precov, "tau_pct", "g_prim_pct", "1970-2019"),
  run_gregory_hansen(df_base70, "g_prim_pct", "tau_pct", "1970-2026 (inv)")
)

# ------------------------------------------------------------------------------
# 5. TRIAGEM PREVIA DE TERMOS DE FOURIER (ENDERS & LEE, 2012, k = 1, 2, 3)
# ------------------------------------------------------------------------------
run_fourier_screen <- function(df_in, var_name, max_lag = 8L) {
  y  <- as.numeric(df_in[[var_name]])
  n  <- length(y)
  dy <- diff(y)
  p  <- get_adf_lag(urca::ur.df(y, type = "drift", lags = max_lag, selectlags = "AIC"))
  
  emb     <- stats::embed(dy, p + 1)
  dy_t    <- emb[, 1]
  dy_lags <- emb[, -1, drop = FALSE]
  y_l1    <- y[(p + 1):(n - 1)]
  t_seq   <- (p + 2):n
  
  fit_r <- stats::lm(dy_t ~ y_l1 + dy_lags)
  best  <- NULL
  for (k in 1:3) {
    s_k   <- sin(2 * pi * k * t_seq / n)
    c_k   <- cos(2 * pi * k * t_seq / n)
    fit_u <- stats::lm(dy_t ~ y_l1 + s_k + c_k + dy_lags)
    ssr   <- sum(stats::residuals(fit_u)^2)
    f_val <- stats::anova(fit_r, fit_u)$F[2]
    t_rho <- summary(fit_u)$coefficients["y_l1", "t value"]
    if (is.null(best) || ssr < best$ssr) {
      best <- list(k = k, ssr = ssr, F_k = f_val, t_rho = t_rho)
    }
  }
  tibble::tibble(
    var          = var_name,
    p_adf        = p,
    k_opt        = best$k,
    F_fourier    = round(best$F_k, 2),
    t_fadf       = round(best$t_rho, 2),
    hint_el2012  = ifelse(best$F_k >= 7.5, "Fourier relevante (F>=7.5)", "Fraco sob H0 I(1)")
  )
}

df_fourier <- purrr::map_dfr(c("tau_pct", "g_prim_pct", "prim_bal_pct", "R_pub_ann"),
                             ~ run_fourier_screen(df_base70, .x))

# ------------------------------------------------------------------------------
# 6. REGISTRAR ALERTA #5 DE FORMA IDEMPOTENTE NO THEORY_REVISION_LOG.md
# ------------------------------------------------------------------------------
rev_log_path <- file.path(dir_repo, "THEORY_REVISION_LOG.md")
if (file.exists(rev_log_path)) {
  rev_txt <- paste(readLines(rev_log_path, encoding = "UTF-8", warn = FALSE), collapse = "\n")
  if (!grepl("\\*\\*Alert #5\\*\\*", rev_txt)) {
    alert5_row <- paste0(
      "| **Alert #5** | Level 2/3 | Module 02 (`02_unit_root_breaks_report.txt`) | ",
      "U.S. federal receipts (`tau_pct`) are strongly stationary $I(0)$ (`ADF=-3.50***`, `KPSS=0.20`, break `2001-Q2`, consistent with Hauser's Law), while `g_prim_pct` and `b_pub_pct` drift upward. This triggers McNown et al. (2018) Degenerate Case I risk in standard ARDL/NARDL and challenges unconstrained linear $\\tau^* = \\tau_0 + \\theta^\\pm g_t$ in `v0.1-phase0`. | ",
      "Enforce Cleomar's Triple-Check (`F-overall`, `t-dependent`, `F-independent` + bootstrap) in Module 03; test whether bounded/ceiling revenue rule is needed in `v2.0`. |"
    )
    rev_txt <- paste(rev_txt, alert5_row, sep = "\n")
    write_utf8_lf(rev_log_path, rev_txt)
    message("[Log] Alert #5 registrado em THEORY_REVISION_LOG.md.")
  }
}

# Salva resultados estruturados
saveRDS(
  list(
    ur_full = df_ur_full, ur_precov = df_ur_precov,
    bp_univ_full = df_bp_full, bp_univ_precov = df_bp_precov,
    bp_rel_tg_full = bp_rel_tg_full, bp_rel_tg_pre = bp_rel_tg_pre,
    bp_rel_bohn_full = bp_rel_bohn_full, bp_rel_bohn_pre = bp_rel_bohn_pre,
    gregory_hansen = df_gh, fourier_screen = df_fourier
  ),
  file.path(dir_data_proc, "02b_breaks_results.rds")
)

# ------------------------------------------------------------------------------
# 7. RELATORIO LIMPO NO CONSOLE E EM ARQUIVO
# ------------------------------------------------------------------------------
report_path <- file.path(dir_logs, "02b_breaks_bai_perron_report.txt")
write_report <- function(path) {
  con <- file(path, open = "wt", encoding = "UTF-8")
  sink(con, split = TRUE)
  on.exit({
    if (sink.number() > 0) sink()
    if (isOpen(con)) close(con)
  }, add = TRUE)
  
  cat("==========================================================================\n")
  cat(" FASE 2 — MODULO 02b: PRE-COVID, BAI-PERRON, GREGORY-HANSEN & FOURIER\n")
  cat("==========================================================================\n\n")
  
  cat("1. RAIZ UNITARIA CORRIGIDA (FULL 1970-2026 vs. PRE-COVID 1970-2019):\n")
  cat("--- Full (T=226) ---\n")
  print(as.data.frame(df_ur_full %>% dplyr::select(var, adf_c, ers_c, kpss_c, za_stat, za_break, verdict)), row.names = FALSE)
  cat("\n--- Pre-COVID (T=199) ---\n")
  print(as.data.frame(df_ur_precov %>% dplyr::select(var, adf_c, ers_c, kpss_c, za_stat, za_break, verdict)), row.names = FALSE)
  
  cat("\n2. BAI-PERRON UNIVARIADO (MULTIPLAS QUEBRAS ENDOGENAS, BIC, h=0.15):\n")
  cat("--- Full (1970-2026) ---\n")
  print(as.data.frame(df_bp_full), row.names = FALSE)
  cat("\n--- Pre-COVID (1970-2019) ---\n")
  print(as.data.frame(df_bp_precov), row.names = FALSE)
  
  cat("\n3. BAI-PERRON BIVARIADO NAS RELACOES FISCAIS (COEFICIENTES POR REGIME):\n")
  cat("--- tau ~ g_prim (1970-2026) | Quebras:", bp_rel_tg_full$summary$break_dates, "---\n")
  print(as.data.frame(bp_rel_tg_full$regimes), row.names = FALSE)
  cat("\n--- tau ~ g_prim (1970-2019) | Quebras:", bp_rel_tg_pre$summary$break_dates, "---\n")
  print(as.data.frame(bp_rel_tg_pre$regimes), row.names = FALSE)
  cat("\n--- Bohn: prim_bal ~ b_{t-1} (1970-2026) | Quebras:", bp_rel_bohn_full$summary$break_dates, "---\n")
  print(as.data.frame(bp_rel_bohn_full$regimes), row.names = FALSE)
  cat("\n--- Bohn: prim_bal ~ b_{t-1} (1970-2019) | Quebras:", bp_rel_bohn_pre$summary$break_dates, "---\n")
  print(as.data.frame(bp_rel_bohn_pre$regimes), row.names = FALSE)
  
  cat("\n4. GREGORY-HANSEN (1996) — COINTEGRACAO RESIDUAL COM QUEBRA ENDOGENA:\n")
  print(as.data.frame(df_gh), row.names = FALSE)
  
  cat("\n5. TRIAGEM PREVIA DE FOURIER (ENDERS & LEE, 2012, k=1..3 | 1970-2026):\n")
  cat("   (Nota: sob H0 de raiz unitaria, o CV a 5% de F(k) fica em torno de 7.5--10.3, nao ~3.0.)\n")
  print(as.data.frame(df_fourier), row.names = FALSE)
}

write_report(report_path)
message("\n[Modulo 02b Concluido] Relatorio salvo em: ", report_path)
