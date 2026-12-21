# Theory Revision Log (Open Laboratory Notebook)

This log tracks empirical anomalies that challenge the deterministic Lean 4 kernel, separating **ex ante** theoretical predictions (`v0.1-phase0`) from **ex post** model revisions to prevent HARKing.

## Frozen Ex Ante Baseline

- **Version:** `v0.1-phase0` (commit `1d9ddff`, CI hardened in `80c93cf`).
- **Scope:** Two-channel coupled fiscal dynamics (Propositions 0 and Theorems 1--6) under constant $R > 1$, closed accounting identity ($\text{SFA}_t \equiv 0$), and exogenous business cycle.

## Escalation Protocol

- **Level 1 (Stochastic):** Noise, lags, heteroskedasticity, one-off breaks -> handled strictly in econometrics; Lean unchanged.
- **Level 2 (Domain/Boundary):** Core two-channel mechanism holds, but a domain assumption breaks empirically -> triggers documented `v1.x` extension.
- **Level 3 (Structural Rupture):** Piecewise-linear mechanics or exogenous $R$ fail qualitatively -> triggers `v2.0` reconstruction validated on new empirical implications/samples.

## Active Ex Ante Alerts (Logged Before Phase 2 Estimation)

| ID | Level | Source | Empirical Tension vs. `v0.1-phase0` | Phase 2 Diagnostic Trigger |
| :--- | :---: | :--- | :--- | :--- |
| **Alert #1** | Level 2 | Block 3 Audit (`01_fred_audit_report.txt`) | Effective $R_t > 1$ holds in 71.7% of `1970-Q2`--`2026-Q3` (`FYGFDPUN`), but drops to 35.0% in 2010s (median `0.9936`) and 14.8% in 2020s (median `0.9717`). | Test structural stability and tilting asymmetry across `1970-2009` ($R>1$) vs. `2010-2026` ($R<1$). |
| **Alert #2** | Level 1->2 | Block 3 Audit (`01_fred_audit_report.txt`) | Mean SFA is near zero (`-0.021` p.p./quarter), but SD = `1.030` p.p. with crisis spikes up to `+9.92` p.p. (`2020-Q2`), challenging exact $\text{SFA}_t \equiv 0$ in Theorem 1a. | Test whether SFA is stationary transitory noise or introduces permanent drift into $b_t$ vs. $z_t$. |
| **Alert #3** | Level 2 | Pre-estimation design review | `v0.1-phase0` omits an output-gap state variable; progressive taxes and automatic stabilizers may mimic asymmetric Tax Tilting in quarterly data. | Compare estimated asymmetry controlling for `USRECQ` alone vs. continuous CBO `output_gap_pct`. |
| **Alert #4** | Level 2/3 | Pre-estimation design review | Uniequational NARDL requires weak exogeneity ($\alpha_g^\pm = 0$); high post-2020 debt (`>100%` GDP) may also make $R(b_t)$ endogenous. | Test $\alpha_g^+ = \alpha_g^- = 0$ directly in Module 03; monitor nonlinear debt feedback on $R_t$. |
