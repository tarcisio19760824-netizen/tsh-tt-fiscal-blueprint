# Laboratory Log — TSH-TT Fiscal Blueprint

## Entry 01 — Phase 2 Closure (U.S.) and Post-Empirical Mandate for v2.0

- **Date:** December 22, 2026
- **Ex-ante formal benchmark:** `v0.1-phase0` (Architecture B v3 — 26 formally verified Lean 4 theorems, kept frozen and immutable)
- **Milestone tag:** `v0.2-phase2-usa` (freezes the U.S. empirical battery **prior** to writing any code in `TSHTT/ExtensionsV2.lean`)
- **Frozen dataset:** `empirical/usa/data/processed/usa_fiscal_quarterly_snapshot.csv` (FRED/NIPA; baseline `1970-Q2--2026-Q3`, $T = 226$; long flow window `1960-Q1--2026-Q3`, $T = 267$)

---

### 1. Methodological Protocol (Anti-HARKing and Anti-Double-Dipping)

This entry enforces a strict separation between **confirmatory testing** of the pre-registered theory (`v0.1-phase0`) and **post-empirical theoretical extension** (`v2.0`):

1. The 10 Lean modules in `v0.1-phase0` are never modified retroactively; they remain the deductive ex-ante benchmark.
2. The four stylized facts below record exclusively economic evidence and structural tensions found in U.S. federal fiscal data (Modules `02`--`05`), sealed under tag `v0.2-phase2-usa`.
3. Formal extensions to be implemented in `TSHTT/ExtensionsV2.lean` (future tag `v0.3-theory-v2`) rationalize these stylized facts *ex post* and generate new out-of-sample falsifiable predictions. They must **not** be claimed in the manuscript as "confirmed" by the same U.S. sample that motivated them.

---

### 2. Empirical Stylized Facts and Tensions with `v0.1-phase0`

#### Stylized Fact 1 — Hauser's Law (Political Revenue Ceiling) and Falsification of the Unconstrained Norm $\tau_t^*$
- **Evidence:** U.S. federal receipts ($\tau_t$, % of GDP) are stationary $I(0)$ within a narrow 17--19% of GDP political band over 67 years (`1960--2026`), whereas primary expenditures ($g_t$) and debt held by the public ($b_t$, `FYGFDPUN`) drift upward.
- **Confirmatory outcome:** The unconstrained long-run norm $\tau_t^* = \tau_0 + \psi(b_t - b_0) + \theta^+ g_t^+ + \theta^- g_t^-$ fails the McNown et al. (2018) bivariate-VAR bootstrap Triple-Check ($B = 1000$) across all 7 baseline specifications ($p_{F_{\text{ind}}} \in [0.066, 0.672]$) and the 1960--2026 flow window (`L1`--`L4`: Degenerate Case I, $p_{F_{\text{ind}}} \in [0.363, 0.941]$). Under one-step joint estimation (unrestricted System B), free $(\bar{\theta}, \Delta_\theta)$ collapses to the boundary in **9 of 9 specifications** ($\hat{\bar{\theta}} = 5.00$, $\text{rcond}(H) \sim 10^{-7}\text{--}10^{-9}$).
- **Theoretical tension:** Under a binding political tax ceiling, $\tau_t$ decouples from $(g_t, b_t)$ and the unconstrained norm becomes unidentifiable; the only well-identified structural specification in the U.S. is the coupled Bohn system (System A: $\bar{\theta} = 1, \Delta_\theta = 0$).

#### Stylized Fact 2 — Endogenous Two-Sided Fiscal Adjustment ($\alpha_g \neq 0$)
- **Evidence:** One-step joint estimation of $(\Delta\tau_{t+1}, \Delta g_{t+1})$ (profiled SUR-NLS/QMLE with additive-outlier pandemic impulses $\Phi(L)\omega_t$ and Andrews HAC sandwich) strongly rejects weak exogeneity of primary spending: $\text{WE}_g$ $p \le 0.0011$ (`1970--2009`), $p \le 0.0083$ (`1970--2026`), and $p \le 0.0015$ (`1970--2019`).
- **Confirmatory outcome:** Coupled adjustment speeds match Proposition 1.5 signs ($\hat{\alpha}_\tau < 0$, $\hat{\alpha}_g > 0$; e.g., `1970--2009` `TAR-0`: $\hat{\alpha}_\tau^+ = -0.084$, $\hat{\alpha}_\tau^- = -0.073$, $\hat{\alpha}_g^+ = +0.065$, $\hat{\alpha}_g^- = +0.095$). Pre-2009 U.S. stabilization operated bilaterally through both revenues and spending restraint.
- **Theoretical tension:** Imposing $\alpha_g = 0$ in solvency and welfare theorems directly conflicts with Hauser's Law: when $\tau_t$ is capped, stabilization critically requires $\alpha_g > 0$.

#### Stylized Fact 3 — Structural Shift at `2009-Q3` (Blanchard Regime $R_t < 1$) and Loss of Corridor Stability
- **Evidence:** Bai--Perron detects a break in $R_t = (1 + i_{\text{eff},t})/(1 + g_{\text{GDP},t})$ at **`2009-Q3`**. Median annualized $R_{\text{ann}}$ drops from **`1.0457`** (`1970-Q2--2009-Q3`; 91.1% of quarters with $R > 1$) to **`0.9907`** (`2009-Q4--2026-Q3`; 26.5% with $R > 1$; net-interest mirror: `1.0388` to `0.9874`).
- **Stability map (Schur--Cohn Corridor & $2\times 2$ CQLF with joint HAC covariance, $B = 500$):**
  - *Classical Regime $R > 1$ (`1970--2009`):* the coupled system operated **inside** the Corridor ($\hat{\psi}_{\text{ann}} = +0.0569$ `TAR-0`; $+0.0782$, $p = 0.0239$ `TAR-chan`; $+0.0692$, $p = 0.0293$ `MTAR-chan`), with CQLF $\rho^* = 0.9936$ and $\mathbb{P}(\rho^* < 1) = 64.2\%$ at median $R$ (`79.6%` at Q25; `68.8%` under `TAR-chan`).
  - *Post-`2009-Q3` and Full Sample (`1970--2026`):* stabilizing feedback turns negative (`Full TAR-0`: $\hat{\psi}_{\text{ann}} = -0.0393$, $p = 0.0232$, $\mathbb{P}(\rho^* < 1) = 0.0\%$; `Regime R < 1`: $\hat{\psi}_{\text{ann}} = -0.1059$, $\mathbb{P}(\rho^* < 1) = 7.6\%$, with short-run asymmetry $\hat{\alpha}_\tau^+ = -0.133$ vs. $\hat{\alpha}_\tau^- = +0.001$, $W_{\text{C2}} = 0.0574$). Under repricing stress $R_{\text{ann}} = 1.03$, $\mathbb{P}(\rho^* < 1)$ falls to **`4.0%`**.
- **Robustness:** Results hold under net interest (`Full` $-0.0367$, `R > 1` $+0.0554$, `R < 1` $-0.0980$) and full-sample gross total debt `GFDEBTN` ($-0.0386$, $p = 0.0008$). The isolated `GFDEBTN` sign flip in `1970--2009` ($-0.0222$, $p = 0.4130$) reflects intragovernmental Social Security Trust Fund accounting (1983--2009), validating Bohn's (1998) focus on publicly held debt (`FYGFDPUN`).
- **Theoretical tension:** The fixed $\tilde{R} > 1$ restriction in `v0.1-phase0` excludes the post-2009 regime; conversely, $\tilde{R} < 1$ does **not** guarantee stability whenever $\psi < \tilde{R} - 1 < 0$.

#### Stylized Fact 4 — Precisely Estimated Near-Zero U.S. Sovereign Debt Risk Premium ($\hat{\gamma}_{b_{t-1}} \approx 0$)
- **Evidence:** In the four-variable VAR $(\Delta b_t, \tau_t, g_t, R_{\text{ann},t})$, lagged debt $b_{t-1}$ shows no statistically significant direct effect on $R_{\text{ann},t}$ within either regime, with tight 95% confidence intervals around zero: $\hat{\gamma}_b = +0.00006$ ($\text{SE} = 0.00035$, $p = 0.8677$) in `1970--2009` and $\hat{\gamma}_b = -0.00017$ ($\text{SE} = 0.00045$, $p = 0.6998$) in `2009--2026`. The negative full-sample coefficient ($-0.00051$, $p = 0.0011$) is a regime-composition artifact, while fiscal-to-$R_t$ Granger causality ($p = 0.0020$ in $R > 1$) reflects macro/Fed growth and cyclical rate channels rather than default risk premia.
- **Theoretical implication:** The U.S. sits at the safe-asset boundary ($\gamma_b \approx 0$), explaining why post-2009 debt drift has not triggered an immediate interest-rate spiral, while motivating explicit parameterization of $\gamma_b \ge 0$ to capture both the safe-asset limit and finite debt tipping points.

---

### 3. Formal Mandate for `v2.0` (`TSHTT/ExtensionsV2.lean`)

1. **Theorem V2.1 — Unified Schur--Cohn Corridor ($\tilde{R} > 0$) and Blanchard Trap:** drops $\tilde{R} > 1$ and $\psi > 0$; proves $\psi > r^* = \tilde{R} - 1$ and $|\lambda| > \max(0, r^*/\tilde{R})$, instability under $\tilde{R} < 1$ when $\psi < r^* < 0$, and immediate instability upon repricing to $\tilde{R}_H \ge 1 + \psi$.
2. **Theorem V2.2 — Hauser Ceiling Dichotomy ($\bar{\tau}_{\text{pol}}$) and Spectral Collapse of $M(0)$:** proves exact equivalence to `v0.1-phase0` when the ceiling is slack, and collapse of $M(0)$ to eigenvalues $\{1, \tilde{R}\}$ regardless of $\psi$ when the ceiling binds with $\alpha_g = 0$, making $\alpha_g > 0$ necessary for stabilization.
3. **Proposition V2.3 — Domain Boundary of Barro Welfare:** proves normalized intertemporal weights $w_k = r^*\tilde{R}^{-(k+1)}$ ($\sum w_k = 1$) exist if and only if $\tilde{R} > 1$.
4. **Theorem V2.4 — Endogenous Risk Premium $\tilde{R}(b) = \tilde{R}_0 + \gamma_b(b - b_0)$ and Global 2D Divergence Cone:** proves local Jacobian equivalence to $M(\lambda)$ at $r_{\text{eff}}^* = r_0^* + \gamma_b b_0$ (recovering the U.S. safe-asset limit at $\gamma_b = 0$) and existence of an invariant divergent 2D cone above $b_{\text{crit}} = (\psi - r_0^*)/\gamma_b$ under arbitrary regime switching for $\gamma_b > 0$, with $b_{\text{crit}} \to +\infty$ as $\gamma_b \to 0^+$.

---

## Entry 02 -- Phase 3A Closure (`v0.3-theory-v2`) and English Blueprint Unification

- **Date:** December 22, 2026
- **Formalization tag:** `v0.3-theory-v2` (commit `0c9dd9b`, preserved immutable)
- **Frozen dependencies:** `v0.1-phase0` (10 core modules, untouched) and `v0.2-phase2-usa` (U.S. empirical battery)

### 1. Machine-Checked Results Delivered (`TSHTT/ExtensionsV2.lean` & `TSHTT/Audit.lean`)

1. **Theorem V2.1 (`theorem_v2_1_unified_schur_cohn`, `corollary_v2_1_blanchard_trap`, `corollary_v2_1_repricing_collapse`):** Unified Schur--Cohn stability corridor for arbitrary $\tilde{R} > 0$, proving that under $0 < \tilde{R} \le 1$ stability reduces strictly to $\psi > \tilde{R} - 1$, while $\psi < \tilde{R} - 1$ or repricing to $\tilde{R}_H > 1 + \psi$ yields an explicit explosive real eigenvalue $\mu > 1$.
2. **Theorem V2.2 & KKT Microfoundation (`theorem_v2_2_hauser_*`, `corollary_v2_2_spending_necessity`, `prop_v2_2_hauser_kkt_microfoundation`):** Proves slack equivalence, binding-ceiling dynamics under $M(-\theta^\sigma\alpha_g)$, spectral collapse of $M(0)$ to eigenvalues $\{1, \tilde{R}\}$, necessity of $\alpha_g > 0$, and exact sum-of-squares KKT optimality showing fiscal crowding-in ($\alpha_g^{\mathrm{cap}} > \alpha_g^{\mathrm{free}}$) alongside incomplete net-speed substitution ($-1 < \lambda^{\mathrm{free}} < \lambda^{\mathrm{cap}} < 0$).
3. **Proposition V2.3 (`theorem_v2_3_barro_domain_iff`):** Establishes $\sum_{k=0}^\infty w_k = 1 \iff \tilde{R} > 1$ and non-summability for $0 < \tilde{R} < 1$.
4. **Theorem V2.4 (`theorem_v2_4_local_jacobian_eq`, `theorem_v2_4_global_divergence_cone`, `corollary_v2_4_safe_asset_limit`):** Proves the exact quadratic decomposition around $r_{\mathrm{eff}}^* = (\tilde{R}_0 - 1) + \gamma_b b_0$, global invariance and exponential divergence in $\{z \le 0,\; b > \max(b_0, b_{\mathrm{crit}})\}$ under arbitrary regime switching, and escape $b_{\mathrm{crit}} \to +\infty$ as $\gamma_b \to 0^+$.
5. **Theorem V2.5 (`theorem_v2_5_operator_unification`, `theorem_v2_5_unified_divergence_cone`, `theorem_v2_5_hauser_crisis_acceleration`):** Unifies `step`, `stepHauser`, and `stepRiskPremium` into a single master operator `stepV2`, extends the invariant 2D divergence cone to arbitrary optional ceilings `τ_cap : Option ℝ`, and proves strict two-period debt-crisis acceleration ($b_{t+2}^{\mathrm{cap}} - b_{t+2}^{\mathrm{free}} = \tau_{t+1}^{\mathrm{free}} - c > 0$) whenever the ceiling binds strictly.

### 2. Verification Audit and Explicit Scope Boundaries

- **Axiom audit:** All **41 audited theorems** (26 frozen `v0.1-phase0` + 15 `v2.0`) depend strictly on `[propext, Classical.choice, Quot.sound]` with zero `sorryAx`.
- **End-to-end non-vacuity:** Concrete `FiscalState` witnesses (`hauserBinding_end_to_end`, `hauserKKT_end_to_end`, `riskPremiumCone_end_to_end`) instantiate all theorem hypotheses directly, including strict ceiling binding ($\alpha_\tau = -1/5$) and simultaneous divergence-cone plus two-period acceleration.
- **Scope boundaries recorded for manuscript discipline:**
  1. *Lucas critique:* Proposition V2.2e microfounds constrained policy within the one-period myopic quadratic loss of Proposition 0; forward-looking anticipation of $b_{\mathrm{crit}}$ under $\gamma_b > 0$ lies outside the formalized scope and would trigger preventive austerity strictly below $b_{\mathrm{crit}}$.
  2. *Stochastic SUR-VECM bridge:* `stepV2` is formalized as the noise-free structural drift skeleton embedded in the empirical SUR-NLS/QMLE system, not as a literal isomorphism; short-run lags $\Gamma(L)\Delta y_t$, pandemic impulses $\Phi(L)\omega_t$, correlated errors $\Sigma$, and $\mathrm{SFA}_{t+1}$ live in the econometric layer.
  3. *Nature of the Hauser ceiling:* For the U.S., $\bar{\tau}_{\mathrm{pol}}$ models an effective empirical political revenue band rather than a statutory cap; smooth state-dependent political costs $\phi_\tau(\tau_t)$ and statutory base-specific caps (e.g., Brazil's consumption-tax reference ceiling under Constitutional Amendment EC 132/2023) are deferred to subsequent work.

### 3. Documentation & Blueprint Synchronization

- Unified all Blueprint sources (`blueprint/src/print.tex`, `web.tex`, `macros/*.tex`, `content.tex`) into English, separating frozen `v0.1-phase0` (Chapter 1) from post-empirical `v2.0` (Chapter 2) while preserving all `\label`, `\lean`, and `\uses` identifiers.
- Verified 100% of `\lean{...}` declarations in `blueprint/src/content.tex` via automated `#check` against `TSHTT` and recompiled `blueprint/print/print.pdf` locally with `pdflatex`.
