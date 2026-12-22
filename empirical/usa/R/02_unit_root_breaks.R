# ==============================================================================
# 02_unit_root_breaks.R — FASE 2 (MODULO 02): Raiz Unitaria, DF-GLS e Quebras
#                         Estruturais Endogenas (Zivot-Andrews)
#
# Entrada exclusiva : data/processed/usa_fiscal_quarterly_snapshot.csv
# Saidas            : output/logs/02_unit_root_breaks_report.txt
#                     output/logs/02_unit_root_raw_urca.txt
#                     output/tables/tab_usa_unit_root_breaks.tex
#                     data/processed/02_unit_root_results.rds
# ==============================================================================

if (!requireNamespace("here", quietly = TRUE)) install.packages("here")
source(here::here("R", "00_setup.R"))
pacman::p_load(urca)

write_utf8_lf <- function(path, text) {
  txt <- paste0(sub("\n+$", "", gsub("\r\n", "\n", text, fixed = TRUE)), "\n")
  con <- file(path, open = "wb")
  on.exit(close(con), add = TRUE)
  writeBin(charToRaw(enc2utf8(txt)), con)
}

# 1. Leitura exclusiva do snapshot congelado (zero chamadas a API FRED)
snap_path <- file.path(dir_data_proc, "usa_fiscal_quarterly_snapshot.csv")
if (!file.exists(snap_path)) {
  stop("Snapshot congelado nao encontrado: ", snap_path)
}

df_snap <- readr::read_csv(snap_path, show_col_types = FALSE) %>%
  dplyr::arrange(date)

df_base70 <- df_snap %>% dplyr::filter(in_baseline_70 == 1)

# 2. Funcoes auxiliares de significancia e diagnostico (motor unico urca)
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

fmt_stat <- function(stat, st) {
  if (is.na(stat)) return("NA")
  sprintf("%.2f%s", stat, st)
}

get_adf_selected_lag <- function(adf_obj) {
  cn <- rownames(stats::coef(adf_obj@testreg))
  k  <- length(grep("^z\\.diff\\.lag", cn))
  max(1L, as.integer(k))
}

run_ur_battery <- function(df_in, var_name, label, role, za_model = "both", max_lag = 8L) {
  df_s <- df_in %>%
    dplyr::select(quarter, val = dplyr::all_of(var_name)) %>%
    dplyr::filter(!is.na(val))
  
  y  <- as.numeric(df_s$val)
  dy <- diff(y)
  q  <- df_s$quarter
  
  # --- Nivel: Constante (drift / mu) ---
  adf_c  <- urca::ur.df(y, type = "drift", lags = max_lag, selectlags = "AIC")
  k_c    <- get_adf_selected_lag(adf_c)
  ers_c  <- urca::ur.ers(y, type = "DF-GLS", model = "constant", lag.max = k_c)
  pp_c   <- urca::ur.pp(y, type = "Z-tau", model = "constant", lags = "short")
  kpss_c <- urca::ur.kpss(y, type = "mu", lags = "short")
  
  # --- Nivel: Constante + Tendencia (trend / tau) ---
  adf_t  <- urca::ur.df(y, type = "trend", lags = max_lag, selectlags = "AIC")
  k_t    <- get_adf_selected_lag(adf_t)
  ers_t  <- urca::ur.ers(y, type = "DF-GLS", model = "trend", lag.max = k_t)
  pp_t   <- urca::ur.pp(y, type = "Z-tau", model = "trend", lags = "short")
  kpss_t <- urca::ur.kpss(y, type = "tau", lags = "short")
  
  # --- Nivel: Zivot-Andrews (quebra estrutural endogena) ---
  k_za <- if (za_model == "intercept") k_c else k_t
  za_obj <- tryCatch(
    urca::ur.za(y, model = za_model, lag = k_za),
    error = function(e) NULL
  )
  if (!is.null(za_obj)) {
    za_stat  <- as.numeric(za_obj@teststat)[1]
    # ur.za@cval e vetor nao nomeado na ordem (1%, 5%, 10%)
    za_cval  <- as.numeric(za_obj@cval)
    za_st    <- stars_left(za_stat, za_cval[1], za_cval[2], za_cval[3])
    za_rej5  <- za_stat < za_cval[2]
    za_break <- q[za_obj@bpoint]
  } else {
    za_stat <- NA_real_; za_st <- ""; za_rej5 <- FALSE; za_break <- "NA"
  }
  
  # --- Primeira diferenca: Constante (triagem obrigatoria contra I(2)) ---
  adf_d  <- urca::ur.df(dy, type = "drift", lags = max_lag, selectlags = "AIC")
  k_d    <- get_adf_selected_lag(adf_d)
  ers_d  <- urca::ur.ers(dy, type = "DF-GLS", model = "constant", lag.max = k_d)
  pp_d   <- urca::ur.pp(dy, type = "Z-tau", model = "constant", lags = "short")
  kpss_d <- urca::ur.kpss(dy, type = "mu", lags = "short")
  
  # Extracao segura de estatisticas e valores criticos
  s_adf_c  <- as.numeric(adf_c@teststat[1, 1])
  cv_adf_c <- adf_c@cval[1, ]
  s_ers_c  <- as.numeric(ers_c@teststat)[1]
  cv_ers_c <- ers_c@cval[1, ]
  s_pp_c   <- as.numeric(pp_c@teststat)[1]
  cv_pp_c  <- pp_c@cval[1, ]
  s_kp_c   <- as.numeric(kpss_c@teststat)[1]
  cv_kp_c  <- kpss_c@cval[1, ]
  
  s_adf_t  <- as.numeric(adf_t@teststat[1, 1])
  cv_adf_t <- adf_t@cval[1, ]
  s_ers_t  <- as.numeric(ers_t@teststat)[1]
  cv_ers_t <- ers_t@cval[1, ]
  s_pp_t   <- as.numeric(pp_t@teststat)[1]
  cv_pp_t  <- pp_t@cval[1, ]
  s_kp_t   <- as.numeric(kpss_t@teststat)[1]
  cv_kp_t  <- kpss_t@cval[1, ]
  
  s_adf_d  <- as.numeric(adf_d@teststat[1, 1])
  cv_adf_d <- adf_d@cval[1, ]
  s_ers_d  <- as.numeric(ers_d@teststat)[1]
  cv_ers_d <- ers_d@cval[1, ]
  s_pp_d   <- as.numeric(pp_d@teststat)[1]
  cv_pp_d  <- pp_d@cval[1, ]
  s_kp_d   <- as.numeric(kpss_d@teststat)[1]
  cv_kp_d  <- kpss_d@cval[1, ]
  
  # Regra de classificacao transparente (nivel 5%)
  diff_stationary <- (s_adf_d < cv_adf_d["5pct"]) && (s_pp_d < cv_pp_d["5pct"]) &&
    (s_kp_d < cv_kp_d["5pct"])
  
  # Para razoes fiscais estacionarias, checa consenso em constante ou tendencia
  lvl_stat_c <- (s_adf_c < cv_adf_c["5pct"]) && (s_ers_c < cv_ers_c["5pct"]) &&
    (s_kp_c < cv_kp_c["5pct"])
  lvl_stat_t <- (s_adf_t < cv_adf_t["5pct"]) && (s_ers_t < cv_ers_t["5pct"]) &&
    (s_kp_t < cv_kp_t["5pct"])
  lvl_border <- (s_adf_c < cv_adf_c["5pct"] || s_adf_t < cv_adf_t["5pct"] ||
                   s_ers_c < cv_ers_c["5pct"] || s_ers_t < cv_ers_t["5pct"])
  
  verdict <- if (!diff_stationary) {
    if (s_adf_d < cv_adf_d["5pct"] && s_pp_d < cv_pp_d["5pct"]) {
      "I(1) [KPSS-d>5%]"
    } else {
      "I(2) ALERT!"
    }
  } else if (lvl_stat_c || lvl_stat_t) {
    "I(0)"
  } else if (za_rej5) {
    "I(0) w/ break"
  } else if (lvl_border) {
    "Borderline I(0)/I(1)"
  } else {
    "I(1)"
  }
  
  row <- tibble::tibble(
    var        = var_name,
    label      = label,
    role       = role,
    n_obs      = length(y),
    k_c        = k_c,
    adf_c      = fmt_stat(s_adf_c, stars_left(s_adf_c, cv_adf_c["1pct"], cv_adf_c["5pct"], cv_adf_c["10pct"])),
    ers_c      = fmt_stat(s_ers_c, stars_left(s_ers_c, cv_ers_c["1pct"], cv_ers_c["5pct"], cv_ers_c["10pct"])),
    pp_c       = fmt_stat(s_pp_c,  stars_left(s_pp_c,  cv_pp_c["1pct"],  cv_pp_c["5pct"],  cv_pp_c["10pct"])),
    kpss_c     = fmt_stat(s_kp_c,  stars_right(s_kp_c, cv_kp_c["1pct"],  cv_kp_c["5pct"],  cv_kp_c["10pct"])),
    k_t        = k_t,
    adf_t      = fmt_stat(s_adf_t, stars_left(s_adf_t, cv_adf_t["1pct"], cv_adf_t["5pct"], cv_adf_t["10pct"])),
    ers_t      = fmt_stat(s_ers_t, stars_left(s_ers_t, cv_ers_t["1pct"], cv_ers_t["5pct"], cv_ers_t["10pct"])),
    pp_t       = fmt_stat(s_pp_t,  stars_left(s_pp_t,  cv_pp_t["1pct"],  cv_pp_t["5pct"],  cv_pp_t["10pct"])),
    kpss_t     = fmt_stat(s_kp_t,  stars_right(s_kp_t, cv_kp_t["1pct"],  cv_kp_t["5pct"],  cv_kp_t["10pct"])),
    za_model   = za_model,
    za_stat    = fmt_stat(za_stat, za_st),
    za_break   = za_break,
    k_d        = k_d,
    adf_d      = fmt_stat(s_adf_d, stars_left(s_adf_d, cv_adf_d["1pct"], cv_adf_d["5pct"], cv_adf_d["10pct"])),
    ers_d      = fmt_stat(s_ers_d, stars_left(s_ers_d, cv_ers_d["1pct"], cv_ers_d["5pct"], cv_ers_d["10pct"])),
    pp_d       = fmt_stat(s_pp_d,  stars_left(s_pp_d,  cv_pp_d["1pct"],  cv_pp_d["5pct"],  cv_pp_d["10pct"])),
    kpss_d     = fmt_stat(s_kp_d,  stars_right(s_kp_d, cv_kp_d["1pct"],  cv_kp_d["5pct"],  cv_kp_d["10pct"])),
    verdict    = verdict
  )
  
  list(
    row = row,
    raw = list(
      adf_c = adf_c, ers_c = ers_c, pp_c = pp_c, kpss_c = kpss_c,
      adf_t = adf_t, ers_t = ers_t, pp_t = pp_t, kpss_t = kpss_t,
      za = za_obj, adf_d = adf_d, ers_d = ers_d, pp_d = pp_d, kpss_d = kpss_d
    )
  )
}

# 3. Especificacao da bateria (Baseline 1970-Q2--2026-Q3)
specs_base <- tibble::tribble(
  ~var,             ~label,                             ~role,         ~za_model,
  "tau_pct",        "Receipts (tau, % GDP)",            "Baseline",    "intercept",
  "g_prim_pct",     "Primary Expenditures (g, % GDP)",  "Baseline",    "both",
  "b_pub_pct",      "Public Debt (FYGFDPUN, % GDP)",    "Baseline",    "both",
  "prim_bal_pct",   "Primary Balance (% GDP)",          "Baseline",    "intercept",
  "R_pub_ann",      "Eff. Interest Factor (R_ann)",     "Alert #1",    "intercept",
  "sfa_pub_pct",    "Stock-Flow Adjustment (SFA)",      "Alert #2",    "intercept",
  "output_gap_pct", "CBO Output Gap (% Pot. GDP)",      "Alert #3",    "intercept",
  "g_prim_net_pct", "Primary Exp. Net Int. (% GDP)",    "Robustness",  "both",
  "b_tot_pct",      "Total Debt (GFDEBTN, % GDP)",      "Robustness",  "both"
)

res_base_list <- purrr::pmap(specs_base, function(var, label, role, za_model) {
  run_ur_battery(df_base70, var, label, role, za_model = za_model, max_lag = 8L)
})
df_res_base <- purrr::map_dfr(res_base_list, "row")

# 4. Verificacao na janela longa de fluxos (1960-Q1--2026-Q3, T = 267)
specs_long <- tibble::tribble(
  ~var,           ~label,                             ~role,       ~za_model,
  "tau_pct",      "Receipts (1960-2026)",             "Long 60+",  "intercept",
  "g_prim_pct",   "Primary Exp. (1960-2026)",         "Long 60+",  "both",
  "prim_bal_pct", "Primary Balance (1960-2026)",      "Long 60+",  "intercept"
)

res_long_list <- purrr::pmap(specs_long, function(var, label, role, za_model) {
  run_ur_battery(df_snap, var, label, role, za_model = za_model, max_lag = 8L)
})
df_res_long <- purrr::map_dfr(res_long_list, "row")

# 5. Salvar objeto estruturado para os proximos modulos
saveRDS(
  list(baseline_70 = df_res_base, long_60 = df_res_long, raw_baseline = res_base_list),
  file.path(dir_data_proc, "02_unit_root_results.rds")
)

# 6. Salvar logs brutos do urca (auditabilidade 1-para-1 com a tabela)
raw_log_path <- file.path(dir_logs, "02_unit_root_raw_urca.txt")
con_raw <- file(raw_log_path, open = "wt", encoding = "UTF-8")
sink(con_raw)
for (i in seq_along(res_base_list)) {
  r <- res_base_list[[i]]
  cat("======================================================================\n")
  cat(sprintf("VARIABLE: %s (%s) | Role: %s\n", r$row$var, r$row$label, r$row$role))
  cat("======================================================================\n")
  cat("\n--- ADF Level (drift, AIC) ---\n"); print(urca::summary(r$raw$adf_c))
  cat("\n--- DF-GLS Level (constant) ---\n"); print(urca::summary(r$raw$ers_c))
  cat("\n--- KPSS Level (mu) ---\n"); print(urca::summary(r$raw$kpss_c))
  cat("\n--- Zivot-Andrews Level ---\n"); if (!is.null(r$raw$za)) print(urca::summary(r$raw$za))
  cat("\n--- ADF First Diff (drift, AIC) ---\n"); print(urca::summary(r$raw$adf_d))
  cat("\n")
}
sink()
close(con_raw)

# 7. Exportar tabela LaTeX limpa (elsarticle + threeparttable + booktabs)
tex_escape <- function(x) {
  x <- gsub("%", "\\%", x, fixed = TRUE)
  x <- gsub("_", "\\_", x, fixed = TRUE)
  x
}

tex_rows <- df_res_base %>%
  dplyr::filter(role %in% c("Baseline", "Alert #1", "Alert #2", "Alert #3")) %>%
  dplyr::transmute(
    line = sprintf(
      "%s & %s & %s & %s & %s & %s (%s) & %s & %s & %s \\\\",
      tex_escape(label), adf_c, ers_c, pp_c, kpss_c,
      za_stat, za_break, adf_d, kpss_d, tex_escape(verdict)
    )
  ) %>%
  dplyr::pull(line)

latex_table <- paste0(
  "\\begin{table}[htbp]\n",
  "\\centering\n",
  "\\begin{threeparttable}\n",
  "\\caption{Unit Root and Endogenous Structural Break Tests (U.S. Federal Fiscal Series, 1970-Q2--2026-Q3)}\n",
  "\\label{tab:usa_unit_root_breaks}\n",
  "\\footnotesize\n",
  "\\setlength{\\tabcolsep}{3.5pt}\n",
  "\\begin{tabular}{lcccccccc}\n",
  "\\toprule\n",
  " & \\multicolumn{4}{c}{Levels (Constant)} & Zivot--Andrews & \\multicolumn{2}{c}{First Diff.} & \\\\\n",
  "\\cmidrule(lr){2-5} \\cmidrule(lr){7-8}\n",
  "Variable & ADF & DF-GLS & PP & KPSS & $t$-stat (Break) & ADF & KPSS & Class. \\\\\n",
  "\\midrule\n",
  paste(tex_rows, collapse = "\n"), "\n",
  "\\bottomrule\n",
  "\\end{tabular}\n",
  "\\begin{tablenotes}[flushleft]\n",
  "\\scriptsize\n",
  "\\item \\textit{Source:} Author's calculations from frozen FRED/NIPA snapshot (\\texttt{usa\\_fiscal\\_quarterly\\_snapshot.csv}, $T=226$).\n",
  "\\item \\textit{Notes:} All tests executed via \\texttt{urca} with AIC lag selection ($L_{\\max}=8$). ADF, DF-GLS (ERS), PP, and Zivot--Andrews test $H_0$: unit root; KPSS tests $H_0$: stationarity. *, **, *** denote rejection at 10\\%, 5\\%, and 1\\%.\n",
  "\\end{tablenotes}\n",
  "\\end{threeparttable}\n",
  "\\end{table}\n"
)

tex_path <- file.path(dir_tables, "tab_usa_unit_root_breaks.tex")
write_utf8_lf(tex_path, latex_table)

# 8. Relatorio resumido no console e em arquivo
report_path <- file.path(dir_logs, "02_unit_root_breaks_report.txt")
write_report <- function(path) {
  con <- file(path, open = "wt", encoding = "UTF-8")
  sink(con, split = TRUE)
  on.exit({
    if (sink.number() > 0) sink()
    if (isOpen(con)) close(con)
  }, add = TRUE)
  
  cat("==========================================================================\n")
  cat(" FASE 2 — MODULO 02: RAIZ UNITARIA E QUEBRAS ESTRUTURAIS (1970-Q2--2026-Q3)\n")
  cat("==========================================================================\n\n")
  
  cat("1. NIVEIS (CONSTANTE) + ZIVOT-ANDREWS + TRIAGEM I(2) [BASELINE T=226]:\n")
  print(
    as.data.frame(df_res_base %>%
                    dplyr::select(var, role, k_c, adf_c, ers_c, pp_c, kpss_c, za_stat, za_break, adf_d, kpss_d, verdict)),
    row.names = FALSE
  )
  
  cat("\n2. SENSIBILIDADE EM NIVEIS COM TENDENCIA DETERMINISTICA (CONST. + TREND):\n")
  print(
    as.data.frame(df_res_base %>%
                    dplyr::select(var, k_t, adf_t, ers_t, pp_t, kpss_t, za_model, za_stat, za_break)),
    row.names = FALSE
  )
  
  cat("\n3. ROBUSTEZ NA JANELA LONGA DE FLUXOS (1960-Q1--2026-Q3, T=267):\n")
  print(
    as.data.frame(df_res_long %>%
                    dplyr::select(var, n_obs, k_c, adf_c, ers_c, kpss_c, za_stat, za_break, adf_d, kpss_d, verdict)),
    row.names = FALSE
  )
  
  cat("\n4. CHECAGEM DE TRAVAS EX ANTE (PRE-REQUISITO DO MODULO 03 + ALERTAS #1-#3):\n")
  i2_vars <- df_res_base$var[grepl("I\\(2\\)", df_res_base$verdict)]
  cat(sprintf("   [Trava I(2) ARDL/NARDL] Variaveis I(2) detectadas: %s\n",
              if (length(i2_vars) == 0) "NENHUMA (Bounds Test valido)" else paste(i2_vars, collapse = ", ")))
  
  r_row   <- df_res_base %>% dplyr::filter(var == "R_pub_ann")
  sfa_row <- df_res_base %>% dplyr::filter(var == "sfa_pub_pct")
  gap_row <- df_res_base %>% dplyr::filter(var == "output_gap_pct")
  
  cat(sprintf("   [Alerta #1 — R_pub_ann]     Class: %-18s | ZA: %s em %s\n",
              r_row$verdict, r_row$za_stat, r_row$za_break))
  cat(sprintf("   [Alerta #2 — sfa_pub_pct]   Class: %-18s | ADF-c: %s | KPSS-c: %s\n",
              sfa_row$verdict, sfa_row$adf_c, sfa_row$kpss_c))
  cat(sprintf("   [Alerta #3 — output_gap]    Class: %-18s | ADF-c: %s | KPSS-c: %s\n",
              gap_row$verdict, gap_row$adf_c, gap_row$kpss_c))
}

write_report(report_path)
message("\n[Modulo 02 Concluido]")
message("  Relatorio : ", report_path)
message("  Logs urca : ", raw_log_path)
message("  Tabela TeX: ", tex_path)
