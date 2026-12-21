# Empirical Design & Pre-Analysis Plan — U.S. Federal Fiscal Dynamics (Phase 1)

- **Status:** Frozen ex ante prior to Phase 2 econometric estimation.
- **Theoretical Benchmark:** Lean 4 release `v0.1-phase0` (commit `1d9ddff`, 26 audited theorems).
- **Frozen Data Snapshot:** `data/processed/usa_fiscal_quarterly_snapshot.csv` (267 quarters, `1960-Q1` to `2026-Q3`; SHA-256: 048de81c3f2040c8a75bf4113bd337cda9ae9b2ceb48b087069cb8a21454aa5f).

## 1. Accounting Choices Locked by Block 3 Audit

- **No 4-quarter rolling average:** Native quarterly SAAR NIPA series are used directly. The 4-Q MA used in an earlier preprint induced mechanical MA(3) autocorrelation in first differences (`ACF(1..3) = 0.745, 0.541, 0.282` vs. `-0.109, 0.158, -0.005` in pure quarterly revenue).
- **Retired series:** `M318501Q027NBEA` is excluded because it is non-annualized NSA (4x scale distortion when divided by SAAR `GDP`).
- **Debt & primary expenditure:** Baseline uses Debt Held by the Public (`FYGFDPUN`) paired with primary current expenditure (`FGEXPND - A091RC1Q027SBEA`), closing the Theorem 1a stock-flow identity with mean SFA = `-0.021` p.p./quarter (median `-0.018` p.p.) over `1970-Q2` to `2026-Q3`.

## 2. Baseline vs. Robustness Matrix

| Dimension | Baseline Specification | Pre-Specified Robustness |
| :--- | :--- | :--- |
| **Sample** | `1970-Q2` to `2026-Q3` ($T = 226$) | Long flow window `1960-Q1` to `2026-Q3` ($T = 267$); Pre-COVID `1970-Q2` to `2019-Q4`; Regime split `1970-Q2`--`2009-Q4` ($R>1$) vs. `2010-Q1`--`2026-Q3` ($R<1$) |
| **Fiscal variables** | Pure quarterly SAAR (% GDP): `tau_pct`, `g_prim_pct`, `b_pub_pct` | Total debt `b_tot_pct` (`GFDEBTN`); net-interest-adjusted primary spending `g_prim_net_pct` |
| **Controls** | `USRECQ` + `covid_sfa_dummy` (`2020-Q2`--`2021-Q3`) | Continuous CBO `output_gap_pct`; baseline without `covid_sfa_dummy` |
| **Core estimator** | Unified Threshold-NARDL (`tau_pct` with $g_t^+, g_t^-$ and TAR/MTAR regime-split $\hat{z}_{t-1}$) | Nested ARDL (Pure TSH), NARDL (Channel 1), TAR/MTAR (Channel 2); $\tau_{\lim}=0$ and Chan (1993) threshold |
| **Structural checks** | Weak exogeneity test ($\alpha_g^\pm = 0$); Schur-Cohn Corridor (Thm 2b); $2\times 2$ CQLF LMI + bootstrap (Thm 2c); Barro welfare ratio (Thm 6) | Escalate to bivariate Threshold-VECM if $\alpha_g^\pm = 0$ is rejected at 5% |
