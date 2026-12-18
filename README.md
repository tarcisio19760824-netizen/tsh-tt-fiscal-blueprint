# Formal Verification of the Two-Channel Fiscal Model (TSH & Tax Tilting)

[![Lean 4](https://img.shields.io/badge/Lean-4-blue.svg)](https://lean-lang.org/)
[![Mathlib](https://img.shields.io/badge/Mathlib-v4.37.0-informational.svg)](https://github.com/leanprover-community/mathlib4)

Machine-checked formalization in **Lean 4 / Mathlib** of the coupled two-channel fiscal dynamics model for the **Tax Smoothing Hypothesis (TSH)** and **Tax Tilting (TT)**, companion to the interactive Lean Blueprint (`blueprint/src/content.tex`).

## Authorship, Methodology, and AI Transparency ("Open Laboratory Notebook")

This repository is maintained as an **open research laboratory notebook** with explicit disclosure of human authorship and AI assistance:

* **Economic Modeling & Research Agenda (Human Authorship):** Developed by an economist working in fiscal macroeconomics (not a formally trained mathematician). The institutional specification of the fiscal rules, the two-channel decomposition of Tax Tilting, the formulation of the **Asymmetric Sustainable Corridor** (*Corredor Assimétrico Sustentável*), and the **3rd Pillar** originating from the author's Master's dissertation (identifying long-run parameter symmetry, $\theta^+ = \theta^-$, alongside short-run speed symmetry as a joint requirement for Pure TSH) are solely the author's intellectual conception and responsibility.
* **Proof Engineering & Lean 4 Translation (AI-Assisted):** Translation of proofs into Lean 4 syntax, tactic engineering, Mathlib compatibility fixes, and modular refactoring were carried out with AI assistance under iterative human review and error auditing.
* **Why Formal Verification Removes the "Black Box":** The Lean 4 kernel is completely indifferent to whether a tactic script was written by a mathematician or an AI tool. Every theorem that compiles without `sorry` and depends only on Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) is mechanically certified as logically valid. Human scrutiny is therefore focused where it belongs in economics: **the definitions, the institutional realism of the assumptions, non-vacuity of the parameter space, and the explicitly documented open limitations**.

---

## Repository Architecture (Phase 0 — Modular Layout)

To keep incremental builds fast on local machines and allow economists to inspect definitions without parsing thousands of tactic lines, the original monolithic file was split into **10 focused modules** under `TSHTT/`, all sharing `namespace TSHTT.FiscalModel`. The file `TSHTT/FiscalModel.lean` is preserved strictly as an import aggregator so that `TSHTT.lean` and the GitHub Blueprint `checkdecls` workflow remain unbroken.

| File | Economic / Dissertation Mapping | Core Formalized Results |
| :--- | :--- | :--- |
| `TSHTT/Defs.lean` | Model primitives, shock schedules, and counterfactual symmetrization | `RegimeRule`, `FiscalParams`, `FiscalState`, `fiscalDiseq`, `bohnDiseq`, `tiltingWedge`, `cointError`, `step`, `run`, `symmetrizeParams` |
| `TSHTT/Prop0.lean` | Microfoundation of gradualism and political rigidity | `prop0_cpo_gradualism`, `prop0_cpo_political_asymmetry` |
| `TSHTT/Thm1_Accounting.lean` | Exact stock-flow accounting and coupled 2×2 system | `theorem1a_accounting_invariant`, `theorem1b_bridge_identity`, `theorem1c_matrix_dynamics` |
| `TSHTT/Thm2_Stability.lean` | **Pillar 1** — Unanchored stability, **Asymmetric Sustainable Corridor**, and switched CQLF | `theorem2a_unanchored_lyapunov`, `theorem2b_schur_cohn_corridor`, `theorem2c_cqlf_switched_convergence` |
| `TSHTT/Thm3_Gradualism.lean` | **Pillar 2** — Tax smoothing, no overshooting, volatility damping | `theorem3a_no_tax_overshooting`, `theorem3b_volatility_damping`, `theorem3c_error_monotonicity` |
| `TSHTT/Thm4_Tilting.lean` | **Pillar 3** — Two channels of Tax Tilting, hidden deficit regime capture, and **Pure TSH** (long-run $\theta^+ = \theta^-$ + short-run speed symmetry) | `theorem4a_nardl_ratchet`, `theorem4b_mtar_impact_bias`, `theorem4b_tar_multihorizon_bias`, `theorem4b_mtar_flip_threshold`, `theorem4c_hidden_deficit_capture`, `corollary_pure_tsh_sufficiency`, `corollary_pure_tsh_necessity` |
| `TSHTT/Companion.lean` | Companion-form Lyapunov machinery | `lemma_companion_contraction`, `linear_matrix_tendsto_zero` |
| `TSHTT/Thm5_Solvency.lean` | Intertemporal solvency, Quintos weak sustainability, permanent plateau, and recurrent-cycle ceiling breach | `theorem5a_transversality_failure`, `theorem5b_weak_sustainability_spectral`, `theorem5c_permanent_plateau` (generalized to `|δ|`), `recurrent_cycle_orbit_decomposition`, `theorem5c_recurrent_ceiling_breach` |
| `TSHTT/Thm6a_Jensen.lean` | Standalone Barro intertemporal Jensen inequality | `barroWeight_tsum_one`, `theorem6a_jensen_intertemporal_strict` |
| `TSHTT/Thm6_Welfare.lean` | Orthogonal odd/even decomposition, ex ante dominance, and intergenerational divergence | `theorem6b_odd_even_decomposition`, `theorem6b_ex_ante_symmetry_dominance`, `theorem6c_recurrent_welfare_divergence` |
| `TSHTT/FiscalModel.lean` | Import aggregator for `TSHTT.lean` and Blueprint `checkdecls` | Re-exports all 10 modules under `TSHTT.FiscalModel` |
| `TSHTT/Audit.lean` | Standalone verification & accountability script (not imported by default) | Concrete numerical non-vacuity witnesses (including an explicit CQLF certificate) and `#print axioms` |

---

## Laboratory Log & Known Open Limitations

In accordance with open-science standards, errors caught during formalization and unresolved theoretical gaps are recorded explicitly:

1. **Sign Bug Caught by Lean 4 (`theorem5c_permanent_plateau`):** The initial draft stated the permanent debt plateau after a single cycle $(\delta, -\delta)$ as $b_\infty = b_0 + \frac{(\theta^- - \theta^+)\delta}{\psi - r^*}$ for arbitrary $\delta \in \mathbb{R}$. During Phase 0 verification, Lean 4 rejected the $\delta \le 0$ branch because the ratchet depends on the cycle amplitude $|\delta|$, not the initial sign. The theorem was corrected and generalized to $|\delta|$.
2. **Proof Bound Refinement (`theorem6c_recurrent_welfare_divergence`):** The auxiliary threshold `max 1 (|M| + 1)` failed to guarantee $M < \frac{1}{2}\tau^2$ for $M \in [1, 2)$ and was tightened to `max 2 (|M| + 1)`.
3. **Open Limitation — Endogenous Intertemporal Budget Constraint in `theorem6b_ex_ante_symmetry_dominance`:** The current formalization assumes `hibc_diff` (zero present-value difference in taxes) as an external hypothesis rather than deriving it endogenously from `CorridorCond` and `theorem5c`. Closing this link is scheduled for the next research phase.
4. **Open Limitation — Scope of `corollary_pure_tsh_necessity`:** Necessity currently fixes $\theta^+ = 1$, $\alpha_g = 0$, and evaluates a one-step M-TAR perturbation from $d_{\text{prev}} = 0$, identifying $\theta^+ = \theta^-$ and the net difference $\alpha_\tau^+ - \alpha_g^+ = \alpha_\tau^- - \alpha_g^-$ rather than each adjustment parameter separately.

---

## Local Build & Audit Instructions

```bash
# 1. Fetch precompiled Mathlib binaries (avoids compiling Mathlib from scratch)
lake exe cache get

# 2. Build all 10 modules + FiscalModel aggregator
lake build TSHTT

# 3. Run the standalone non-vacuity and axiom audit
lake env lean TSHTT/Audit.lean
