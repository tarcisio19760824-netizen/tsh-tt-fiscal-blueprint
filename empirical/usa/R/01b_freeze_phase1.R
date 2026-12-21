# ==============================================================================
# 01b_freeze_phase1.R — Fechamento da Fase 1: Controles Ex Ante, Snapshot CSV,
#                       Plano de Pre-Analise e Diario de Revisao Teorica
# ==============================================================================

if (!requireNamespace("here", quietly = TRUE)) install.packages("here")
source(here::here("R", "00_setup.R"))

dir_repo <- dirname(dirname(dir_root))
stopifnot(
  "Raiz do repositorio Git nao encontrada." = dir.exists(file.path(dir_repo, ".git"))
)

write_utf8_lf <- function(path, text) {
  txt <- paste0(sub("\n+$", "", gsub("\r\n", "\n", text, fixed = TRUE)), "\n")
  con <- file(path, open = "wb")
  on.exit(close(con), add = TRUE)
  writeBin(charToRaw(enc2utf8(txt)), con)
}

# 1. Carregar base auditada do Bloco 3
audited_rds <- file.path(dir_data_proc, "usa_fiscal_quarterly_audited.rds")
if (!file.exists(audited_rds)) {
  stop("Base auditada nao encontrada. Rode R/01_audit_fred_usa.R primeiro.")
}
df_base <- readRDS(audited_rds)

# 2. Baixar 3 series complementares de robustez (hiato CBO + juros recebidos NIPA)
ctrl_ids <- c(
  "GDPC1",           # Real GDP (Bi Chained 2017 USD, SAAR)
  "GDPPOT",          # CBO Real Potential GDP (Bi Chained 2017 USD)
  "B094RC1Q027SBEA"  # Federal Current Receipts: Interest Receipts (Bi USD, SAAR)
)
ctrl_cache <- file.path(dir_data_raw, "fred_usa_controls_audit.rds")

if (file.exists(ctrl_cache)) {
  message("[Cache] Lendo controles complementares de: ", ctrl_cache)
  df_ctrl_raw <- readRDS(ctrl_cache)
} else {
  fredr::fredr_set_key(get_fred_key())
  message("[FRED API] Baixando controles de robustez (GDPC1, GDPPOT, B094RC1Q027SBEA)...")
  df_ctrl_raw <- purrr::map_dfr(ctrl_ids, ~ {
    fredr::fredr(series_id = .x, observation_start = as.Date("1947-01-01")) %>%
      dplyr::select(date, series_id, value)
  })
  saveRDS(df_ctrl_raw, ctrl_cache)
}

df_ctrl_wide <- df_ctrl_raw %>%
  tidyr::pivot_wider(names_from = series_id, values_from = value) %>%
  dplyr::arrange(date)

# 3. Consolidar base mestre (1960-Q1 a 2026-Q3) e exportar snapshot CSV congelado
df_master <- df_base %>%
  dplyr::left_join(df_ctrl_wide, by = "date") %>%
  dplyr::mutate(
    quarter         = format(yq, "%Y-Q%q"),
    output_gap_pct  = 100 * (GDPC1 - GDPPOT) / GDPPOT,
    int_rec_pct     = 100 * B094RC1Q027SBEA / GDP,
    net_int_pct     = 100 * (A091RC1Q027SBEA - B094RC1Q027SBEA) / GDP,
    g_prim_net_pct  = 100 * (FGEXPND - (A091RC1Q027SBEA - B094RC1Q027SBEA)) / GDP,
    covid_sfa_dummy = as.integer(yq >= zoo::as.yearqtr("2020 Q2") & yq <= zoo::as.yearqtr("2021 Q3")),
    regime_post2009 = as.integer(yq >= zoo::as.yearqtr("2010 Q1")),
    in_baseline_70  = as.integer(yq >= zoo::as.yearqtr("1970 Q2") & yq <= zoo::as.yearqtr("2026 Q3"))
  ) %>%
  dplyr::filter(yq >= zoo::as.yearqtr("1960 Q1"), yq <= zoo::as.yearqtr("2026 Q3")) %>%
  dplyr::arrange(date)

saveRDS(df_master, file.path(dir_data_proc, "usa_fiscal_quarterly_master.rds"))

cols_export <- c(
  "date", "quarter", "year", "in_baseline_70", "regime_post2009",
  "USRECQ", "covid_sfa_dummy",
  "FGRECPT", "FGEXPND", "A091RC1Q027SBEA", "B094RC1Q027SBEA",
  "FYGFDPUN", "GFDEBTN", "GDP", "GDPDEF", "GDPC1", "GDPPOT",
  "tau_pct", "g_tot_pct", "g_prim_pct", "g_prim_net_pct",
  "int_pct", "int_rec_pct", "net_int_pct", "prim_bal_pct", "curr_bal_pct",
  "b_pub_pct", "b_tot_pct", "output_gap_pct",
  "gdp_growth_q", "i_eff_pub_q", "R_pub_q", "R_pub_ann", "sfa_pub_pct",
  "i_eff_tot_q", "R_tot_q", "R_tot_ann", "sfa_tot_pct"
)

snapshot_csv <- file.path(dir_data_proc, "usa_fiscal_quarterly_snapshot.csv")
df_snap <- df_master %>% dplyr::select(dplyr::all_of(cols_export))
readr::write_csv(df_snap, snapshot_csv)

snap_hash <- if (requireNamespace("openssl", quietly = TRUE)) {
  paste0("SHA-256: ", as.character(openssl::sha256(file(snapshot_csv, open = "rb"))))
} else {
  paste0("MD5: ", unname(tools::md5sum(snapshot_csv)))
}

# Garantir que .rds processados fiquem fora do Git (apenas o CSV snapshot e versionado)
gi_path <- file.path(dir_repo, ".gitignore")
gi_txt  <- paste(readLines(gi_path, encoding = "UTF-8", warn = FALSE), collapse = "\n")
if (!grepl("empirical/usa/data/processed/\\*\\.rds", gi_txt)) {
  gi_txt <- paste(gi_txt, "empirical/usa/data/processed/*.rds", sep = "\n")
  write_utf8_lf(gi_path, gi_txt)
}

# 4. Gravar EMPIRICAL_DESIGN.md (Pre-Analysis Plan)
design_md <- paste0(
"# Empirical Design & Pre-Analysis Plan — U.S. Federal Fiscal Dynamics (Phase 1)\n\n",
"- **Status:** Frozen ex ante prior to Phase 2 econometric estimation.\n",
"- **Theoretical Benchmark:** Lean 4 release `v0.1-phase0` (commit `1d9ddff`, 26 audited theorems).\n",
"- **Frozen Data Snapshot:** `data/processed/usa_fiscal_quarterly_snapshot.csv` (", nrow(df_snap), " quarters, `1960-Q1` to `2026-Q3`; ", snap_hash, ").\n\n",
"## 1. Accounting Choices Locked by Block 3 Audit\n\n",
"- **No 4-quarter rolling average:** Native quarterly SAAR NIPA series are used directly. The 4-Q MA used in an earlier preprint induced mechanical MA(3) autocorrelation in first differences (`ACF(1..3) = 0.745, 0.541, 0.282` vs. `-0.109, 0.158, -0.005` in pure quarterly revenue).\n",
"- **Retired series:** `M318501Q027NBEA` is excluded because it is non-annualized NSA (4x scale distortion when divided by SAAR `GDP`).\n",
"- **Debt & primary expenditure:** Baseline uses Debt Held by the Public (`FYGFDPUN`) paired with primary current expenditure (`FGEXPND - A091RC1Q027SBEA`), closing the Theorem 1a stock-flow identity with mean SFA = `-0.021` p.p./quarter (median `-0.018` p.p.) over `1970-Q2` to `2026-Q3`.\n\n",
"## 2. Baseline vs. Robustness Matrix\n\n",
"| Dimension | Baseline Specification | Pre-Specified Robustness |\n",
"| :--- | :--- | :--- |\n",
"| **Sample** | `1970-Q2` to `2026-Q3` ($T = 226$) | Long flow window `1960-Q1` to `2026-Q3` ($T = 267$); Pre-COVID `1970-Q2` to `2019-Q4`; Regime split `1970-Q2`--`2009-Q4` ($R>1$) vs. `2010-Q1`--`2026-Q3` ($R<1$) |\n",
"| **Fiscal variables** | Pure quarterly SAAR (% GDP): `tau_pct`, `g_prim_pct`, `b_pub_pct` | Total debt `b_tot_pct` (`GFDEBTN`); net-interest-adjusted primary spending `g_prim_net_pct` |\n",
"| **Controls** | `USRECQ` + `covid_sfa_dummy` (`2020-Q2`--`2021-Q3`) | Continuous CBO `output_gap_pct`; baseline without `covid_sfa_dummy` |\n",
"| **Core estimator** | Unified Threshold-NARDL (`tau_pct` with $g_t^+, g_t^-$ and TAR/MTAR regime-split $\\hat{z}_{t-1}$) | Nested ARDL (Pure TSH), NARDL (Channel 1), TAR/MTAR (Channel 2); $\\tau_{\\lim}=0$ and Chan (1993) threshold |\n",
"| **Structural checks** | Weak exogeneity test ($\\alpha_g^\\pm = 0$); Schur-Cohn Corridor (Thm 2b); $2\\times 2$ CQLF LMI + bootstrap (Thm 2c); Barro welfare ratio (Thm 6) | Escalate to bivariate Threshold-VECM if $\\alpha_g^\\pm = 0$ is rejected at 5% |\n"
)
write_utf8_lf(file.path(dir_root, "EMPIRICAL_DESIGN.md"), design_md)

# 5. Gravar THEORY_REVISION_LOG.md na raiz do repositorio (Open Laboratory Notebook)
rev_log_md <- paste0(
"# Theory Revision Log (Open Laboratory Notebook)\n\n",
"This log tracks empirical anomalies that challenge the deterministic Lean 4 kernel, separating **ex ante** theoretical predictions (`v0.1-phase0`) from **ex post** model revisions to prevent HARKing.\n\n",
"## Frozen Ex Ante Baseline\n\n",
"- **Version:** `v0.1-phase0` (commit `1d9ddff`, CI hardened in `80c93cf`).\n",
"- **Scope:** Two-channel coupled fiscal dynamics (Propositions 0 and Theorems 1--6) under constant $R > 1$, closed accounting identity ($\\text{SFA}_t \\equiv 0$), and exogenous business cycle.\n\n",
"## Escalation Protocol\n\n",
"- **Level 1 (Stochastic):** Noise, lags, heteroskedasticity, one-off breaks -> handled strictly in econometrics; Lean unchanged.\n",
"- **Level 2 (Domain/Boundary):** Core two-channel mechanism holds, but a domain assumption breaks empirically -> triggers documented `v1.x` extension.\n",
"- **Level 3 (Structural Rupture):** Piecewise-linear mechanics or exogenous $R$ fail qualitatively -> triggers `v2.0` reconstruction validated on new empirical implications/samples.\n\n",
"## Active Ex Ante Alerts (Logged Before Phase 2 Estimation)\n\n",
"| ID | Level | Source | Empirical Tension vs. `v0.1-phase0` | Phase 2 Diagnostic Trigger |\n",
"| :--- | :---: | :--- | :--- | :--- |\n",
"| **Alert #1** | Level 2 | Block 3 Audit (`01_fred_audit_report.txt`) | Effective $R_t > 1$ holds in 71.7% of `1970-Q2`--`2026-Q3` (`FYGFDPUN`), but drops to 35.0% in 2010s (median `0.9936`) and 14.8% in 2020s (median `0.9717`). | Test structural stability and tilting asymmetry across `1970-2009` ($R>1$) vs. `2010-2026` ($R<1$). |\n",
"| **Alert #2** | Level 1->2 | Block 3 Audit (`01_fred_audit_report.txt`) | Mean SFA is near zero (`-0.021` p.p./quarter), but SD = `1.030` p.p. with crisis spikes up to `+9.92` p.p. (`2020-Q2`), challenging exact $\\text{SFA}_t \\equiv 0$ in Theorem 1a. | Test whether SFA is stationary transitory noise or introduces permanent drift into $b_t$ vs. $z_t$. |\n",
"| **Alert #3** | Level 2 | Pre-estimation design review | `v0.1-phase0` omits an output-gap state variable; progressive taxes and automatic stabilizers may mimic asymmetric Tax Tilting in quarterly data. | Compare estimated asymmetry controlling for `USRECQ` alone vs. continuous CBO `output_gap_pct`. |\n",
"| **Alert #4** | Level 2/3 | Pre-estimation design review | Uniequational NARDL requires weak exogeneity ($\\alpha_g^\\pm = 0$); high post-2020 debt (`>100%` GDP) may also make $R(b_t)$ endogenous. | Test $\\alpha_g^+ = \\alpha_g^- = 0$ directly in Module 03; monitor nonlinear debt feedback on $R_t$. |\n"
)
write_utf8_lf(file.path(dir_repo, "THEORY_REVISION_LOG.md"), rev_log_md)

# Resumo de verificacao
cat("\n=== FECHAMENTO DA FASE 1 CONCLUIDO ===\n")
cat("Snapshot CSV :", snapshot_csv, "\n")
cat("Dimensoes    :", nrow(df_snap), "linhas x", ncol(df_snap), "colunas\n")
cat("Cobertura    :", min(df_snap$quarter), "a", max(df_snap$quarter), "\n")
cat("Baseline 70+ :", sum(df_snap$in_baseline_70 == 1), "trimestres\n")
cat("NAs em output_gap_pct (baseline 70+):", sum(is.na(df_snap$output_gap_pct[df_snap$in_baseline_70 == 1])), "\n")
cat("NAs em g_prim_net_pct (baseline 70+):", sum(is.na(df_snap$g_prim_net_pct[df_snap$in_baseline_70 == 1])), "\n")
cat("Hash         :", snap_hash, "\n")
cat("Design MD    :", file.exists(file.path(dir_root, "EMPIRICAL_DESIGN.md")), "\n")
cat("Revision Log :", file.exists(file.path(dir_repo, "THEORY_REVISION_LOG.md")), "\n")
