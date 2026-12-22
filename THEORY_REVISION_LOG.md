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
| **Alert #5** | Level 2/3 | Module 02 (`02_unit_root_breaks_report.txt`) | U.S. federal receipts (`tau_pct`) are strongly stationary $I(0)$ (`ADF=-3.50***`, `KPSS=0.20`, break `2001-Q2`, consistent with Hauser's Law), while `g_prim_pct` and `b_pub_pct` drift upward. This triggers McNown et al. (2018) Degenerate Case I risk in standard ARDL/NARDL and challenges unconstrained linear $\tau^* = \tau_0 + \theta^\pm g_t$ in `v0.1-phase0`. | Enforce Cleomar's Triple-Check (`F-overall`, `t-dependent`, `F-independent` + bootstrap) in Module 03; test whether bounded/ceiling revenue rule is needed in `v2.0`. |

## Phase 2 Empirical Stylized Facts & Theoretical Tensions (U.S. Canonical Case)

- **Stylized Fact 1 — Hauser's Law Revenue Ceiling (Tension with Unconstrained $\tau_t^*$):** U.S. federal receipts ($\tau_t$) are stationary $I(0)$ within a 17--19% of GDP political band across 1960--2026. Both the full Architecture B v3 long-run norm $\tau_t^* = \tau_0 + \psi b_t + \theta^+ g_t^+ + \theta^- g_t^-$ (1970--2026) and the 67-year flow window (`L4`: $F_{\text{ind}}$ bootstrap $p = 0.687$) fail cointegration via Degenerate Case I, and unrestricted joint estimation of $(\bar{\theta}, \Delta_\theta)$ collapses to the boundary in all 9 specifications.
- **Stylized Fact 2 — Endogenous Two-Sided Fiscal Adjustment ($\alpha_g \neq 0$):** One-step joint estimation of $(\Delta\tau_{t+1}, \Delta g_{t+1})$ under the exact effective imbalance trigger $d_t$ strongly rejects weak exogeneity of primary spending ($\text{WE}_g$ $p \le 0.001$ in 1970--2009 and $p \le 0.008$ full-sample), with signs matching Proposition 1.5 ($\hat{\alpha}_\tau < 0$, $\hat{\alpha}_g > 0$).
- **Stylized Fact 3 — Structural Shift to the Blanchard Regime ($R_t < 1$) at `2009-Q3` and Loss of Stability:** Under the classical $R>1$ regime (1970-Q2--2009-Q3; median $R_{\text{ann}} = 1.0457$), the coupled U.S. system operated inside the Schur--Cohn Corridor (`C5`: $\hat{\psi}_{\text{ann}} = +0.0569$ to $+0.0782$, CQLF $\rho^* = 0.9936$, $\mathbb{P}(\rho^*<1) = 64.2\%$ at median $R$). Post-2009-Q3 (median $R_{\text{ann}} = 0.9907$), stabilizing feedback turned negative (`C1`: full-sample $\hat{\psi}_{\text{ann}} = -0.0393$, $\mathbb{P}(\rho^*<1) = 0.0\%$; `C10`: post-2009 $\mathbb{P}(\rho^*<1) = 7.6\%$; `C11`: stress $R=1.03$ $\mathbb{P}(\rho^*<1) = 4.0\%$), showing empirically that $R < 1$ does not guarantee stability when $\psi < R - 1 < 0$.
- **Stylized Fact 4 — No Statistically Significant Sovereign Debt Risk Premium in the U.S.:** Within both regimes, lagged debt $b_{t-1}$ has a precisely estimated near-zero direct effect on $R_{\text{ann},t}$ ($\hat{\gamma}_b = +0.00006$, $p = 0.868$ in $R>1$; $\hat{\gamma}_b = -0.00017$, $p = 0.700$ in $R<1$), positioning the U.S. at the safe-asset boundary ($\gamma_b \approx 0$) of a general endogenous-rate model.
- **Post-Empirical Mandate for `v2.0` (`TSHTT/ExtensionsV2.lean`):** Preserve `v0.1-phase0` frozen as the ex-ante benchmark and formalize four modular extensions: (i) unified Schur--Cohn stability boundary $\psi > R - 1$ for arbitrary $R \lessgtr 1$ and the Blanchard trap, (ii) Hauser revenue-ceiling dichotomy and spectral collapse of $M(0)$ under $\alpha_g = 0$, (iii) domain boundary of Barro intertemporal welfare ($R > 1$), and (iv) endogenous risk premium $\tilde{R}(b) = \tilde{R}_0 + \gamma_b(b - b_0)$ with its global 2D divergence cone above $b_{\text{crit}} = (\psi - r_0^*)/\gamma_b$.
