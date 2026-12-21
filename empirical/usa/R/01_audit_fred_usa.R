# ==============================================================================
# 01_audit_fred_usa.R — BLOCO 3: Auditoria Contabil, Janelas e R_t (EUA / FRED)
# ==============================================================================

if (!requireNamespace("here", quietly = TRUE)) install.packages("here")
source(here::here("R", "00_setup.R"))

fredr::fredr_set_key(get_fred_key())

series_ids <- c(
  "FGRECPT",          # Federal Government Current Receipts (Bi USD, SAAR)
  "FGEXPND",          # Federal Government Current Expenditures (Bi USD, SAAR)
  "A091RC1Q027SBEA",  # Federal Current Expenditures: Interest Payments (Bi USD, SAAR)
  "M318501Q027NBEA",  # Federal Net Lending or Net Borrowing (Bi USD, SAAR)
  "GFDEBTN",          # Federal Debt: Total Public Debt (Mi USD, EOP, NSA)
  "FYGFDPUN",         # Federal Debt Held by the Public (Mi USD, EOP, NSA)
  "GFDEGDQ188S",      # Federal Debt: Total Public Debt as % of GDP (SA)
  "GDP",              # Nominal GDP (Bi USD, SAAR)
  "GDPDEF",           # GDP Implicit Price Deflator (2017=100, SA)
  "USRECQ"            # NBER Recession Indicator (Quarterly)
)

cache_raw_path  <- file.path(dir_data_raw, "fred_usa_raw_audit.rds")
cache_meta_path <- file.path(dir_data_raw, "fred_usa_metadata.rds")

if (file.exists(cache_raw_path) && file.exists(cache_meta_path)) {
  message("[Cache] Lendo series brutas e metadados de: ", cache_raw_path)
  df_raw  <- readRDS(cache_raw_path)
  df_meta <- readRDS(cache_meta_path)
} else {
  message("[FRED API] Baixando metadados e series trimestrais nativas...")
  df_meta <- purrr::map_dfr(series_ids, ~ {
    m <- fredr::fredr_series(series_id = .x)
    tibble::tibble(
      series_id           = m$id,
      frequency           = m$frequency_short,
      units               = m$units_short,
      seasonal_adjustment = m$seasonal_adjustment_short,
      meta_start          = as.character(m$observation_start),
      meta_end            = as.character(m$observation_end)
    )
  })
  
  df_raw <- purrr::map_dfr(series_ids, ~ {
    fredr::fredr(
      series_id         = .x,
      observation_start = as.Date("1947-01-01")
    ) %>%
      dplyr::select(date, series_id, value)
  })
  
  saveRDS(df_raw, cache_raw_path)
  saveRDS(df_meta, cache_meta_path)
  message("[Cache] Salvo em: ", cache_raw_path)
}

# 1. Cobertura efetiva por serie
df_cov <- df_raw %>%
  dplyr::filter(!is.na(value)) %>%
  dplyr::group_by(series_id) %>%
  dplyr::summarise(
    obs_start = as.character(min(date)),
    obs_end   = as.character(max(date)),
    n_obs     = dplyr::n(),
    .groups   = "drop"
  ) %>%
  dplyr::left_join(df_meta, by = "series_id") %>%
  dplyr::select(series_id, frequency, units, seasonal_adjustment, obs_start, obs_end, n_obs)

# 2. Painel trimestral puro (SEM media movel)
df_wide <- df_raw %>%
  tidyr::pivot_wider(names_from = series_id, values_from = value) %>%
  dplyr::arrange(date) %>%
  dplyr::mutate(
    yq            = zoo::as.yearqtr(date),
    year          = as.integer(format(date, "%Y")),
    decade        = paste0(floor(year / 10) * 10, "s"),
    # Conversao de unidades: GFDEBTN e FYGFDPUN em Milhoes USD -> Bilhoes USD
    debt_tot_bi   = GFDEBTN / 1000,
    debt_pub_bi   = FYGFDPUN / 1000,
    # Gasto primario corrente = Gasto corrente total - Juros correntes
    g_prim_bi     = FGEXPND - A091RC1Q027SBEA,
    curr_bal_bi   = FGRECPT - FGEXPND,
    prim_bal_bi   = FGRECPT - g_prim_bi,
    # Proporcoes do PIB nominal (equivalentes as reais no mesmo trimestre: GDPDEF cancela)
    tau_pct       = 100 * FGRECPT / GDP,
    g_tot_pct     = 100 * FGEXPND / GDP,
    g_prim_pct    = 100 * g_prim_bi / GDP,
    int_pct       = 100 * A091RC1Q027SBEA / GDP,
    curr_bal_pct  = 100 * curr_bal_bi / GDP,
    prim_bal_pct  = 100 * prim_bal_bi / GDP,
    net_lend_pct  = 100 * M318501Q027NBEA / GDP,
    b_tot_pct     = 100 * debt_tot_bi / GDP,
    b_pub_pct     = 100 * debt_pub_bi / GDP,
    gap_flow_pct  = curr_bal_pct - net_lend_pct,
    gap_debt_pct  = b_tot_pct - GFDEGDQ188S,
    # Dinamica trimestral da divida (fluxos SAAR -> fator 1/4 no trimestre)
    gdp_growth_q  = (GDP / dplyr::lag(GDP)) - 1,
    # Versao A: Divida Total (GFDEBTN)
    i_eff_tot_q   = (A091RC1Q027SBEA / 4) / dplyr::lag(debt_tot_bi),
    R_tot_q       = (1 + i_eff_tot_q) / (1 + gdp_growth_q),
    R_tot_ann     = R_tot_q^4,
    db_tot_obs    = b_tot_pct - dplyr::lag(b_tot_pct),
    db_tot_pred   = (R_tot_q - 1) * dplyr::lag(b_tot_pct) + 0.25 * (g_prim_pct - tau_pct),
    sfa_tot_pct   = db_tot_obs - db_tot_pred,
    db_tot_pred_nl = -(gdp_growth_q / (1 + gdp_growth_q)) * dplyr::lag(b_tot_pct) - 0.25 * net_lend_pct,
    sfa_tot_nl    = db_tot_obs - db_tot_pred_nl,
    # Versao B: Divida Detida pelo Publico (FYGFDPUN)
    i_eff_pub_q   = (A091RC1Q027SBEA / 4) / dplyr::lag(debt_pub_bi),
    R_pub_q       = (1 + i_eff_pub_q) / (1 + gdp_growth_q),
    R_pub_ann     = R_pub_q^4,
    db_pub_obs    = b_pub_pct - dplyr::lag(b_pub_pct),
    db_pub_pred   = (R_pub_q - 1) * dplyr::lag(b_pub_pct) + 0.25 * (g_prim_pct - tau_pct),
    sfa_pub_pct   = db_pub_obs - db_pub_pred,
    db_pub_pred_nl = -(gdp_growth_q / (1 + gdp_growth_q)) * dplyr::lag(b_pub_pct) - 0.25 * net_lend_pct,
    sfa_pub_nl    = db_pub_obs - db_pub_pred_nl
  )

df_comp_tot <- df_wide %>%
  dplyr::filter(!is.na(tau_pct), !is.na(g_prim_pct), !is.na(sfa_tot_pct), !is.na(R_tot_q))

df_comp_pub <- df_wide %>%
  dplyr::filter(!is.na(tau_pct), !is.na(g_prim_pct), !is.na(sfa_pub_pct), !is.na(R_pub_q))

# 3. Efeito da media movel 4-Q do preprint (1960-Q1 a 2025-Q4)
df_ma_check <- df_wide %>%
  dplyr::mutate(
    rec_real     = FGRECPT / (GDPDEF / 100),
    exp_real     = FGEXPND / (GDPDEF / 100),
    gdp_real     = GDP / (GDPDEF / 100),
    rec_real_ma4 = zoo::rollapply(rec_real, 4, mean, na.rm = TRUE, fill = NA, align = "right"),
    exp_real_ma4 = zoo::rollapply(exp_real, 4, mean, na.rm = TRUE, fill = NA, align = "right"),
    gdp_real_ma4 = zoo::rollapply(gdp_real, 4, mean, na.rm = TRUE, fill = NA, align = "right"),
    tau_ma4      = 100 * rec_real_ma4 / gdp_real_ma4,
    g_tot_ma4    = 100 * exp_real_ma4 / gdp_real_ma4
  ) %>%
  dplyr::filter(yq >= zoo::as.yearqtr("1960 Q1"), yq <= zoo::as.yearqtr("2025 Q4"))

acf_1_4 <- function(x) {
  dx <- diff(na.omit(x))
  round(as.numeric(acf(dx, lag.max = 4, plot = FALSE)$acf[2:5]), 3)
}

df_acf_comp <- tibble::tibble(
  Serie = c("d(tau) puro", "d(tau) MA-4Q (preprint)", "d(g_tot) puro", "d(g_tot) MA-4Q (preprint)"),
  Lag1  = c(acf_1_4(df_ma_check$tau_pct)[1], acf_1_4(df_ma_check$tau_ma4)[1],
            acf_1_4(df_ma_check$g_tot_pct)[1], acf_1_4(df_ma_check$g_tot_ma4)[1]),
  Lag2  = c(acf_1_4(df_ma_check$tau_pct)[2], acf_1_4(df_ma_check$tau_ma4)[2],
            acf_1_4(df_ma_check$g_tot_pct)[2], acf_1_4(df_ma_check$g_tot_ma4)[2]),
  Lag3  = c(acf_1_4(df_ma_check$tau_pct)[3], acf_1_4(df_ma_check$tau_ma4)[3],
            acf_1_4(df_ma_check$g_tot_pct)[3], acf_1_4(df_ma_check$g_tot_ma4)[3]),
  Lag4  = c(acf_1_4(df_ma_check$tau_pct)[4], acf_1_4(df_ma_check$tau_ma4)[4],
            acf_1_4(df_ma_check$g_tot_pct)[4], acf_1_4(df_ma_check$g_tot_ma4)[4])
)

# 4. Distribuicao de R_t por decada (Divida Detida pelo Publico vs Total)
df_R_decade <- df_comp_tot %>%
  dplyr::group_by(decade) %>%
  dplyr::summarise(
    n_q            = dplyr::n(),
    pct_Rtot_gt_1  = round(100 * mean(R_tot_q > 1, na.rm = TRUE), 1),
    med_Rtot_ann   = round(median(R_tot_ann, na.rm = TRUE), 4),
    pct_Rpub_gt_1  = round(100 * mean(R_pub_q > 1, na.rm = TRUE), 1),
    med_Rpub_ann   = round(median(R_pub_ann, na.rm = TRUE), 4),
    mean_g_nom_ann = round(100 * mean((1 + gdp_growth_q)^4 - 1, na.rm = TRUE), 2),
    .groups        = "drop"
  )

saveRDS(df_wide, file.path(dir_data_proc, "usa_fiscal_quarterly_audited.rds"))

# 5. Relatorio seguro com fechamento garantido de sink()
write_audit_report <- function(path) {
  con <- file(path, open = "wt", encoding = "UTF-8")
  sink(con, split = TRUE)
  on.exit({
    if (sink.number() > 0) sink()
    if (isOpen(con)) close(con)
  }, add = TRUE)
  
  cat("======================================================================\n")
  cat(" BLOCO 3 — AUDITORIA DAS SERIES FRED (EUA, TRIMESTRAL PURO SEM MA-4Q)\n")
  cat("======================================================================\n\n")
  
  cat("1. METADADOS E COBERTURA OBSERVADA POR SERIE:\n")
  print(as.data.frame(df_cov), row.names = FALSE)
  
  cat("\n2. JANELAS COMPLETAS COM DIVIDA E JUROS:\n")
  cat(sprintf("   Divida Total (GFDEBTN)   : %s a %s (%d trimestres)\n",
              format(min(df_comp_tot$yq), "%Y-Q%q"),
              format(max(df_comp_tot$yq), "%Y-Q%q"), nrow(df_comp_tot)))
  cat(sprintf("   Divida Publica (FYGFDPUN): %s a %s (%d trimestres)\n",
              format(min(df_comp_pub$yq), "%Y-Q%q"),
              format(max(df_comp_pub$yq), "%Y-Q%q"), nrow(df_comp_pub)))
  
  cat("\n3. IDENTIDADE DE FLUXO (FGRECPT - FGEXPND vs. M318501Q027NBEA, % PIB):\n")
  cat(sprintf("   Gap medio (corrente - net_lending): %+.3f p.p. | Mediana: %+.3f | Max |gap|: %.3f\n",
              mean(df_comp_tot$gap_flow_pct, na.rm = TRUE),
              median(df_comp_tot$gap_flow_pct, na.rm = TRUE),
              max(abs(df_comp_tot$gap_flow_pct), na.rm = TRUE)))
  cat(sprintf("   Juros medios (A091RC1Q027SBEA/PIB):  %.3f%% | Max: %.3f%%\n",
              mean(df_comp_tot$int_pct, na.rm = TRUE), max(df_comp_tot$int_pct, na.rm = TRUE)))
  cat(sprintf("   Conferencia GFDEBTN/GDP vs GFDEGDQ188S — Max |gap|: %.4f p.p.\n",
              max(abs(df_comp_tot$gap_debt_pct), na.rm = TRUE)))
  
  cat("\n4. IDENTIDADE ESTOQUE-FLUXO DA DIVIDA (TEOREMA 1a, p.p. PIB/trimestre):\n")
  cat(sprintf("   [GFDEBTN  + Primario] Media=%+.3f | Med=%+.3f | DP=%.3f | Max|SFA|=%.3f\n",
              mean(df_comp_tot$sfa_tot_pct), median(df_comp_tot$sfa_tot_pct),
              sd(df_comp_tot$sfa_tot_pct), max(abs(df_comp_tot$sfa_tot_pct))))
  cat(sprintf("   [GFDEBTN  + NetLend ] Media=%+.3f | Med=%+.3f | DP=%.3f | Max|SFA|=%.3f\n",
              mean(df_comp_tot$sfa_tot_nl), median(df_comp_tot$sfa_tot_nl),
              sd(df_comp_tot$sfa_tot_nl), max(abs(df_comp_tot$sfa_tot_nl))))
  cat(sprintf("   [FYGFDPUN + Primario] Media=%+.3f | Med=%+.3f | DP=%.3f | Max|SFA|=%.3f\n",
              mean(df_comp_pub$sfa_pub_pct), median(df_comp_pub$sfa_pub_pct),
              sd(df_comp_pub$sfa_pub_pct), max(abs(df_comp_pub$sfa_pub_pct))))
  cat(sprintf("   [FYGFDPUN + NetLend ] Media=%+.3f | Med=%+.3f | DP=%.3f | Max|SFA|=%.3f\n",
              mean(df_comp_pub$sfa_pub_nl), median(df_comp_pub$sfa_pub_nl),
              sd(df_comp_pub$sfa_pub_nl), max(abs(df_comp_pub$sfa_pub_nl))))
  cat("   Top 5 trimestres de maior |SFA| (FYGFDPUN + Primario):\n")
  print(
    df_comp_pub %>%
      dplyr::mutate(trimestre = format(yq, "%Y-Q%q")) %>%
      dplyr::arrange(dplyr::desc(abs(sfa_pub_pct))) %>%
      dplyr::select(trimestre, b_pub_pct, db_pub_obs, db_pub_pred, sfa_pub_pct) %>%
      dplyr::mutate(dplyr::across(where(is.numeric), ~ round(.x, 2))) %>%
      head(5) %>%
      as.data.frame(),
    row.names = FALSE
  )
  
  cat("\n5. DOMINIO DE R_t = (1 + i_eff) / (1 + g_PIB) [ALERTA DE REVISAO TEORICA]:\n")
  cat(sprintf("   GFDEBTN : %.1f%% com R_t > 1 | Mediana R_ann = %.4f | Q75 = %.4f | Q25 = %.4f\n",
              100 * mean(df_comp_tot$R_tot_q > 1),
              median(df_comp_tot$R_tot_ann),
              quantile(df_comp_tot$R_tot_ann, 0.75),
              quantile(df_comp_tot$R_tot_ann, 0.25)))
  cat(sprintf("   FYGFDPUN: %.1f%% com R_t > 1 | Mediana R_ann = %.4f | Q75 = %.4f | Q25 = %.4f\n",
              100 * mean(df_comp_pub$R_pub_q > 1),
              median(df_comp_pub$R_pub_ann),
              quantile(df_comp_pub$R_pub_ann, 0.75),
              quantile(df_comp_pub$R_pub_ann, 0.25)))
  print(as.data.frame(df_R_decade), row.names = FALSE)
  
  cat("\n6. DISTORCAO DA MEDIA MOVEL 4-Q DO PREPRINT (ACF lags 1 a 4 da 1a diferenca):\n")
  print(as.data.frame(df_acf_comp), row.names = FALSE)
}

report_path <- file.path(dir_logs, "01_fred_audit_report.txt")
write_audit_report(report_path)
message("\n[Bloco 3 Concluido] Relatorio salvo em: ", report_path)
