import TSHTT.FiscalModel

/-!
# Post-Empirical Theoretical Extensions v2.0 (`TSHTT.ExtensionsV2`)

Recorded *ex post* relative to `v0.1-phase0` and `v0.2-phase2-usa` (see `docs/LAB_LOG.md`).
All 10 core modules in `TSHTT.FiscalModel` remain strictly frozen.

Results formalized without `sorry`:
1. **Theorem V2.1** (`theorem_v2_1_unified_schur_cohn`, `corollary_v2_1_blanchard_trap`,
   `corollary_v2_1_repricing_collapse`): Unified Schur--Cohn corridor for arbitrary `R > 0`,
   Blanchard trap (`R < 1` with `ψ < R - 1 < 0`), and repricing collapse.
2. **Theorem V2.2 & KKT Microfoundation** (`theorem_v2_2_hauser_slack_eq`,
   `theorem_v2_2_hauser_binding_dynamics`, `theorem_v2_2_hauser_spectral_collapse`,
   `corollary_v2_2_spending_necessity`, `prop_v2_2_hauser_kkt_microfoundation`):
   Political revenue ceiling (`τ_cap`, Hauser's Law), spectral collapse of `M(0)` to
   eigenvalues `{1, R}`, necessity of `α_g > 0`, and KKT spending crowding-in with
   incomplete net-speed substitution.
3. **Proposition V2.3** (`theorem_v2_3_barro_domain_iff`): Exact domain boundary `1 < R`
   for Barro intertemporal welfare weights and non-summability in the Blanchard regime.
4. **Theorem V2.4** (`theorem_v2_4_local_jacobian_eq`, `theorem_v2_4_global_divergence_cone`,
   `corollary_v2_4_safe_asset_limit`): Endogenous debt risk premium `R(b) = R + γ_b (b - b₀)`,
   exact local Jacobian shift `r_eff* = (R - 1) + γ_b b₀`, invariant 2D divergence cone above
   `b_crit = (ψ - (R - 1)) / γ_b` under arbitrary regime switching, and the safe-asset limit
   `γ_b → 0⁺`.
5. **Theorem V2.5** (`theorem_v2_5_operator_unification`, `theorem_v2_5_unified_divergence_cone`,
   `theorem_v2_5_hauser_crisis_acceleration`): Master unified operator `stepV2` subsuming
   `step`, `stepHauser`, and `stepRiskPremium`; invariance of the 2D divergence cone under
   arbitrary `τ_cap : Option ℝ`; and strict two-period debt-crisis acceleration whenever the
   Hauser ceiling binds strictly.
-/

namespace TSHTT.ExtensionsV2

open Classical Filter Topology TSHTT.FiscalModel

noncomputable section

/-! ## 1. Theorem V2.1 — Unified Schur--Cohn Corridor (`R > 0`) & Blanchard Trap -/

/-- Unified corridor condition valid for both classical (`R > 1`) and Blanchard (`0 < R ≤ 1`)
regimes: `ψ > R - 1` and `-λ > max(0, (R - 1) / R)`. -/
def UnifiedCorridorCond (p : FiscalParams) (lam : ℝ) : Prop :=
  p.R - 1 < p.ψ ∧ max 0 ((p.R - 1) / p.R) < -lam

/-- **Theorem V2.1 (Unified Schur--Cohn Corridor for arbitrary `R > 0`):**
Removes `1 < p.R` and `0 < p.ψ` from Theorem 2b. In the Blanchard regime (`0 < R ≤ 1`),
the adjustment-speed floor vanishes and stability reduces strictly to `R - 1 < ψ`. -/
theorem theorem_v2_1_unified_schur_cohn (p : FiscalParams) (lam : ℝ)
    (hR : 0 < p.R) (hlo : -1 < lam) (hhi : lam < 0) (hψ_ub : p.ψ ≤ 2 + (p.R - 1)) :
    (SchurCohnStable p lam ↔ UnifiedCorridorCond p lam) ∧
    (p.R ≤ 1 → (SchurCohnStable p lam ↔ p.R - 1 < p.ψ)) := by
  rcases lemma_charpoly_identities p lam with ⟨hdet, hp1, hpm1, _⟩
  have hdet_pos : 0 < matDet p lam := by rw [hdet]; nlinarith
  have hequiv : SchurCohnStable p lam ↔ UnifiedCorridorCond p lam := by
    constructor
    · rintro ⟨habs, h1, _⟩
      rw [abs_of_pos hdet_pos, hdet] at habs
      rw [hp1] at h1
      refine ⟨by nlinarith, max_lt (by linarith) ?_⟩
      rw [div_lt_iff₀ hR]
      linarith
    · rintro ⟨hψ_gt, hlam_gt⟩
      have hdiv : (p.R - 1) / p.R < -lam := (max_lt_iff.mp hlam_gt).2
      rw [div_lt_iff₀ hR] at hdiv
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_pos hdet_pos, hdet]; linarith
      · rw [hp1]; nlinarith
      · by_cases hs : 0 ≤ 1 + p.R + p.ψ
        · have hid : charPoly p lam (-1) =
              (1 + lam) * (1 + p.R + p.ψ) + (1 + p.R - p.ψ) := by
            rw [hpm1]; ring
          by_cases hz : 1 + p.R + p.ψ = 0
          · linarith
          · have hpos : 0 < 1 + p.R + p.ψ := lt_of_le_of_ne hs (Ne.symm hz)
            nlinarith
        · have hneg : 1 + p.R + p.ψ < 0 := lt_of_not_ge hs
          have hid : charPoly p lam (-1) = 2 + 2 * p.R + lam * (1 + p.R + p.ψ) := by
            rw [hpm1]; ring
          nlinarith
  refine ⟨hequiv, fun hR1 => ?_⟩
  rw [hequiv]
  unfold UnifiedCorridorCond
  have hdiv_np : (p.R - 1) / p.R ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (le_of_lt hR)
  rw [max_eq_left hdiv_np]
  exact ⟨fun h => h.1, fun h => ⟨h, by linarith⟩⟩

/-- **Corollary V2.1a (Blanchard Trap):**
Even when `0 < p.R < 1`, if `p.ψ < p.R - 1` (with `lam < 0`), Schur--Cohn stability fails and
`M(lam)` possesses an explicit explosive real eigenvalue `μ > 1` with eigenvector
`(R - ψ - μ, 1)`. -/
theorem corollary_v2_1_blanchard_trap (p : FiscalParams) (lam : ℝ)
    (hhi : lam < 0) (hfail : p.ψ < p.R - 1) :
    ¬ SchurCohnStable p lam ∧
    ∃ μ : ℝ, 1 < μ ∧ charPoly p lam μ = 0 ∧
      transMatrix p lam (p.R - p.ψ - μ, 1) = (μ * (p.R - p.ψ - μ), μ * 1) := by
  rcases lemma_charpoly_identities p lam with ⟨_, hp1, _, _⟩
  have hP1 : charPoly p lam 1 < 0 := by rw [hp1]; nlinarith
  constructor
  · rintro ⟨_, h1, _⟩
    linarith
  · set T := matTrace p lam
    set D := matDet p lam
    set Δ := T ^ 2 - 4 * D
    have hΔ_id : Δ = (T - 2) ^ 2 - 4 * charPoly p lam 1 := by
      unfold charPoly; dsimp only [Δ, T, D]; ring
    have hΔ_pos : 0 < Δ := by nlinarith [sq_nonneg (T - 2)]
    have hsq : (Real.sqrt Δ) ^ 2 = Δ := Real.sq_sqrt (le_of_lt hΔ_pos)
    have hs_pos : 0 < Real.sqrt Δ := Real.sqrt_pos.mpr hΔ_pos
    set μ := (T + Real.sqrt Δ) / 2
    have hμ_gt : 1 < μ := by
      have h2 : 2 - T < Real.sqrt Δ := by
        by_cases hT : 2 - T ≤ 0
        · linarith
        · nlinarith [Real.sqrt_nonneg Δ]
      dsimp only [μ]; linarith
    have hroot : charPoly p lam μ = 0 := by
      have hpoly : charPoly p lam μ = ((Real.sqrt Δ) ^ 2 - Δ) / 4 := by
        unfold charPoly; dsimp only [μ, Δ, T, D]; ring
      rw [hpoly, hsq, sub_self, zero_div]
    refine ⟨μ, hμ_gt, hroot, ?_⟩
    apply Prod.ext
    · have h1 : (transMatrix p lam (p.R - p.ψ - μ, 1)).1 - μ * (p.R - p.ψ - μ) =
          charPoly p lam μ := by
        unfold transMatrix charPoly matTrace matDet; ring
      linarith
    · unfold transMatrix; ring

/-- **Corollary V2.1b (Repricing Collapse):**
Any fiscal rule with `ψ ≤ 0` loses Schur--Cohn stability immediately once interest-growth
repricing pushes `R_H ≥ 1 + ψ`, and acquires an explosive real eigenvalue `μ > 1` whenever
`R_H > 1 + ψ`. -/
theorem corollary_v2_1_repricing_collapse (p : FiscalParams) (lam R_H : ℝ)
    (hhi : lam < 0) :
    (1 + p.ψ ≤ R_H → ¬ SchurCohnStable { p with R := R_H } lam) ∧
    (1 + p.ψ < R_H →
      ∃ μ : ℝ, 1 < μ ∧ charPoly { p with R := R_H } lam μ = 0 ∧
        transMatrix { p with R := R_H } lam (R_H - p.ψ - μ, 1) =
          (μ * (R_H - p.ψ - μ), μ * 1)) := by
  constructor
  · intro hle hstab
    have hp1 := (lemma_charpoly_identities { p with R := R_H } lam).2.1
    have h1 := hstab.2.1
    rw [hp1] at h1
    dsimp only at h1
    nlinarith
  · intro hlt
    exact (corollary_v2_1_blanchard_trap { p with R := R_H } lam hhi
      (by dsimp only; linarith)).2

/-! ## 2. Theorem V2.2 — Hauser Political Revenue Ceiling (`τ_cap`), Collapse of `M(0)`, & KKT -/

/-- One-period transition operator with a political revenue ceiling `τ_cap` (Hauser's Law):
realized next-period tax ratio is capped at `min (s.τ + alphaTau p s * zt) τ_cap`. -/
def stepHauser (p : FiscalParams) (τ_cap : ℝ) (s : FiscalState) (δ_g : ℝ) : FiscalState :=
  let d  := fiscalDiseq p s
  let zt := preAdjError p s
  let b' := s.b - d
  let τ' := min (s.τ + alphaTau p s * zt) τ_cap
  let dg := alphaG p s * zt + δ_g
  { τ      := τ'
    g      := s.g + dg
    g_pos  := s.g_pos + max dg 0
    g_neg  := s.g_neg + min dg 0
    b      := b'
    d_prev := d }

lemma stepHauser_preserves_accounting (p : FiscalParams) (τ_cap : ℝ) (s : FiscalState) (δ_g : ℝ)
    (h : AccountingInvariant p s) :
    AccountingInvariant p (stepHauser p τ_cap s δ_g) := by
  unfold AccountingInvariant stepHauser at *
  dsimp only
  have hsplit := max_zero_add_min_zero (alphaG p s * preAdjError p s + δ_g)
  linarith

/-- **Theorem V2.2a (Slack-Ceiling Equivalence):**
Whenever the unconstrained revenue update lies below `τ_cap`, `stepHauser` coincides
identically with the frozen `v0.1-phase0` operator `step`. -/
theorem theorem_v2_2_hauser_slack_eq (p : FiscalParams) (τ_cap : ℝ) (s : FiscalState) (δ_g : ℝ)
    (hslack : s.τ + alphaTau p s * preAdjError p s ≤ τ_cap) :
    stepHauser p τ_cap s δ_g = step p s δ_g := by
  unfold stepHauser step
  simp only [min_eq_left hslack]

/-- **Theorem V2.2b (Binding-Ceiling Dynamics):**
When the economy sits on the political tax ceiling (`s.τ = τ_cap`) and upward tax adjustment
binds (`τ_cap ≤ s.τ + alphaTau p s * zt`), effective tax adjustment vanishes (`Δτ = 0`) and
autonomous dynamics evolve under `M(λ_cap)` with `λ_cap = -θ^σ α_g`. -/
theorem theorem_v2_2_hauser_binding_dynamics (p : FiscalParams) (τ_cap : ℝ) (s : FiscalState)
    (hacc : AccountingInvariant p s)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hon : s.τ = τ_cap)
    (hbind : τ_cap ≤ s.τ + alphaTau p s * preAdjError p s) :
    ∃ σ : Bool,
      let lam := -(if σ then p.θ_pos else p.θ_neg) * alphaG p s
      let v' := transMatrix p lam (cointError p s, s.b - p.b₀)
      cointError p (stepHauser p τ_cap s 0) = v'.1 - (1 + lam) * p.ψ * tiltingWedge p s ∧
      (stepHauser p τ_cap s 0).b - p.b₀ = v'.2 + tiltingWedge p s := by
  have hd := (theorem1b_bridge_identity p s hacc heq0).2
  have hzt : preAdjError p s =
      (1 + p.ψ) * cointError p s + p.ψ * (p.ψ - (p.R - 1)) * (s.b - p.b₀) -
      p.ψ * tiltingWedge p s := by
    unfold preAdjError; rw [hd]; ring
  have hb : (stepHauser p τ_cap s 0).b - p.b₀ =
      -cointError p s + (p.R - p.ψ) * (s.b - p.b₀) + tiltingWedge p s := by
    unfold stepHauser; dsimp only; rw [hd]; ring
  have hz_raw : cointError p (stepHauser p τ_cap s 0) =
      preAdjError p s -
      (p.θ_pos * max (alphaG p s * preAdjError p s) 0 +
       p.θ_neg * min (alphaG p s * preAdjError p s) 0) := by
    unfold cointError targetRev stepHauser
    dsimp only
    rw [min_eq_right hbind, ← hon, add_zero]
    unfold preAdjError cointError targetRev
    ring
  by_cases hdg : 0 ≤ alphaG p s * preAdjError p s
  · refine ⟨true, ?_, by simpa [transMatrix] using hb⟩
    rw [hz_raw, max_eq_left hdg, min_eq_right hdg, hzt]
    simp only [transMatrix, ite_true]; ring
  · have hdg' : alphaG p s * preAdjError p s ≤ 0 := le_of_not_ge hdg
    refine ⟨false, ?_, by simpa [transMatrix] using hb⟩
    rw [hz_raw, max_eq_right hdg', min_eq_left hdg', hzt]
    simp only [transMatrix, Bool.false_eq_true, ite_false]; ring

/-- **Theorem V2.2c (Spectral Collapse of `M(0)` under Binding Hauser Ceiling + Exogenous Spending):**
When both effective tax adjustment (`Δτ = 0`) and spending adjustment (`α_g = 0`) vanish,
`λ = 0` and the characteristic polynomial collapses to `(x - 1)(x - R)` independently of `ψ`.
Bohn's anchor `ψ` becomes spectrally inert, `SchurCohnStable p 0` fails universally, and
`M(0)` has explicit eigenvalues `1` (unit root) and `R`. -/
theorem theorem_v2_2_hauser_spectral_collapse (p : FiscalParams) :
    (∀ x : ℝ, charPoly p 0 x = (x - 1) * (x - p.R)) ∧
    matDet p 0 = p.R ∧
    ¬ SchurCohnStable p 0 ∧
    transMatrix p 0 (p.R - p.ψ - 1, 1) = (p.R - p.ψ - 1, 1) ∧
    transMatrix p 0 (-p.ψ, 1) = (p.R * (-p.ψ), p.R * 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x; unfold charPoly matTrace matDet; ring
  · unfold matDet; ring
  · rintro ⟨_, h1, _⟩
    have h0 := (lemma_charpoly_identities p 0).2.1
    rw [h0] at h1
    linarith
  · apply Prod.ext <;> (unfold transMatrix; ring)
  · apply Prod.ext <;> (unfold transMatrix; ring)

/-- **Corollary V2.2d (Necessity of Endogenous Spending Adjustment `α_g > 0`):**
Under a binding Hauser ceiling (`λ_cap = -θ α_g`, `θ > 0`, `λ_cap > -1`), Schur--Cohn
stability (with either `R - 1 < ψ` or `1 ≤ R`) strictly requires positive spending
consolidation `α_g > 0` exceeding the corridor floor `max(0, (R - 1) / R) / θ`. -/
theorem corollary_v2_2_spending_necessity (p : FiscalParams) (θ α_g : ℝ)
    (hR : 0 < p.R) (hθ : 0 < θ) (hlo : -1 < -(θ * α_g))
    (hcond : p.R - 1 < p.ψ ∨ 1 ≤ p.R)
    (hstab : SchurCohnStable p (-(θ * α_g))) :
    0 < α_g ∧ max 0 ((p.R - 1) / p.R) < θ * α_g := by
  rcases lemma_charpoly_identities p (-(θ * α_g)) with ⟨hdet, hp1, _, _⟩
  rcases hstab with ⟨habs, h1, _⟩
  have hdet_pos : 0 < matDet p (-(θ * α_g)) := by rw [hdet]; nlinarith
  rw [abs_of_pos hdet_pos, hdet] at habs
  rw [hp1] at h1
  have hθag_pos : 0 < θ * α_g := by
    rcases hcond with hanchor | hR1
    · nlinarith
    · nlinarith
  have hαg_pos : 0 < α_g := by nlinarith
  have hdiv : (p.R - 1) / p.R < θ * α_g := by
    rw [div_lt_iff₀ hR]; linarith
  exact ⟨hαg_pos, max_lt hθag_pos hdiv⟩

/-- One-period quadratic policy loss underlying `Prop0` (`TSHTT.FiscalModel.optAlphaTau`,
`optAlphaG`): target-error quadratic penalty plus convex adjustment costs on `Δτ` and `Δg`. -/
def myopicLoss (φ_τ φ_g θ zt dτ dg : ℝ) : ℝ :=
  (1 / 2) * (zt + dτ - θ * dg) ^ 2 + (1 / 2) * φ_τ * dτ ^ 2 + (1 / 2) * φ_g * dg ^ 2

/-- KKT-optimal spending adjustment speed when the Hauser ceiling binds (`Δτ = 0`). -/
def optAlphaGCap (φ_g θ : ℝ) : ℝ :=
  (θ / φ_g) / (1 + θ ^ 2 / φ_g)

/-- Net KKT-optimal adjustment speed under a binding Hauser ceiling (`λ_cap = -θ α_g^cap`). -/
def optLambdaCap (φ_g θ : ℝ) : ℝ :=
  -(θ * optAlphaGCap φ_g θ)

/-- **Proposition V2.2e (KKT Microfoundation under a Binding Hauser Ceiling):**
Extends `Prop0` to the inequality constraint `Δτ ≤ 0` when the economy sits on the political
revenue ceiling with `zt < 0`. Proves: (1) global unconstrained optimality of `Prop0`;
(2) global KKT optimality of `(0, optAlphaGCap * zt)` over all feasible `Δτ ≤ 0`;
(3) optimal fiscal crowding-in to spending (`optAlphaG < optAlphaGCap`); and
(4) incomplete net-speed substitution (`-1 < optLambda < optLambdaCap < 0`). -/
theorem prop_v2_2_hauser_kkt_microfoundation (φ_τ φ_g θ : ℝ)
    (hφτ : 0 < φ_τ) (hφg : 0 < φ_g) (hθ : 0 < θ) :
    (∀ zt dτ dg : ℝ,
      myopicLoss φ_τ φ_g θ zt (optAlphaTau φ_τ φ_g θ * zt) (optAlphaG φ_τ φ_g θ * zt) ≤
      myopicLoss φ_τ φ_g θ zt dτ dg) ∧
    (∀ zt dτ dg : ℝ, zt < 0 → dτ ≤ 0 →
      myopicLoss φ_τ φ_g θ zt 0 (optAlphaGCap φ_g θ * zt) ≤
      myopicLoss φ_τ φ_g θ zt dτ dg) ∧
    optAlphaG φ_τ φ_g θ < optAlphaGCap φ_g θ ∧
    (-1 < optLambda φ_τ φ_g θ ∧ optLambda φ_τ φ_g θ < optLambdaCap φ_g θ ∧
      optLambdaCap φ_g θ < 0) := by
  set D := 1 + 1 / φ_τ + θ ^ 2 / φ_g with hD_def
  set Dc := 1 + θ ^ 2 / φ_g with hDc_def
  have h1t : 0 < 1 / φ_τ := one_div_pos.mpr hφτ
  have h2g : 0 < θ ^ 2 / φ_g := div_pos (sq_pos_of_pos hθ) hφg
  have hD : 0 < D := by linarith
  have hDc : 0 < Dc := by linarith
  have h1_free : 1 + optAlphaTau φ_τ φ_g θ - θ * optAlphaG φ_τ φ_g θ = 1 / D := by
    unfold optAlphaTau optAlphaG
    rw [← hD_def]
    have hnum : 1 + -(1 / φ_τ) / D - θ * ((θ / φ_g) / D) =
        (D - (1 / φ_τ + θ ^ 2 / φ_g)) / D := by field_simp; ring
    rw [hnum, hD_def]; congr 1; ring
  have hfoc_t : (1 + optAlphaTau φ_τ φ_g θ - θ * optAlphaG φ_τ φ_g θ) +
      φ_τ * optAlphaTau φ_τ φ_g θ = 0 := by
    rw [h1_free]; unfold optAlphaTau; rw [← hD_def]; field_simp; ring
  have hfoc_g : -θ * (1 + optAlphaTau φ_τ φ_g θ - θ * optAlphaG φ_τ φ_g θ) +
      φ_g * optAlphaG φ_τ φ_g θ = 0 := by
    rw [h1_free]; unfold optAlphaG; rw [← hD_def]; field_simp; ring
  have h1_cap : 1 - θ * optAlphaGCap φ_g θ = 1 / Dc := by
    unfold optAlphaGCap
    rw [← hDc_def]
    have hnum : 1 - θ * ((θ / φ_g) / Dc) = (Dc - θ ^ 2 / φ_g) / Dc := by field_simp
    rw [hnum, hDc_def]; congr 1; ring
  have hfoc_gc : -θ * (1 - θ * optAlphaGCap φ_g θ) + φ_g * optAlphaGCap φ_g θ = 0 := by
    rw [h1_cap]; unfold optAlphaGCap; rw [← hDc_def]; field_simp; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro zt dτ dg
    set et := dτ - optAlphaTau φ_τ φ_g θ * zt
    set eg := dg - optAlphaG φ_τ φ_g θ * zt
    have hid : myopicLoss φ_τ φ_g θ zt dτ dg -
        myopicLoss φ_τ φ_g θ zt (optAlphaTau φ_τ φ_g θ * zt) (optAlphaG φ_τ φ_g θ * zt) =
        (1 / 2) * (et - θ * eg) ^ 2 + (1 / 2) * φ_τ * et ^ 2 + (1 / 2) * φ_g * eg ^ 2 +
        zt * et * ((1 + optAlphaTau φ_τ φ_g θ - θ * optAlphaG φ_τ φ_g θ) +
          φ_τ * optAlphaTau φ_τ φ_g θ) +
        zt * eg * (-θ * (1 + optAlphaTau φ_τ φ_g θ - θ * optAlphaG φ_τ φ_g θ) +
          φ_g * optAlphaG φ_τ φ_g θ) := by
      unfold myopicLoss; dsimp only [et, eg]; ring
    rw [hfoc_t, hfoc_g, mul_zero, mul_zero, add_zero, add_zero] at hid
    have hnn : 0 ≤ (1 / 2) * (et - θ * eg) ^ 2 + (1 / 2) * φ_τ * et ^ 2 +
        (1 / 2) * φ_g * eg ^ 2 := by positivity
    linarith
  · intro zt dτ dg hzt hdτ
    set egc := dg - optAlphaGCap φ_g θ * zt
    have hid : myopicLoss φ_τ φ_g θ zt dτ dg -
        myopicLoss φ_τ φ_g θ zt 0 (optAlphaGCap φ_g θ * zt) =
        (1 - θ * optAlphaGCap φ_g θ) * zt * dτ +
        (1 / 2) * (dτ - θ * egc) ^ 2 + (1 / 2) * φ_τ * dτ ^ 2 + (1 / 2) * φ_g * egc ^ 2 +
        zt * egc * (-θ * (1 - θ * optAlphaGCap φ_g θ) + φ_g * optAlphaGCap φ_g θ) := by
      unfold myopicLoss; dsimp only [egc]; ring
    rw [hfoc_gc, mul_zero, add_zero] at hid
    have hmult_pos : 0 < 1 - θ * optAlphaGCap φ_g θ := by rw [h1_cap]; positivity
    have hlin_np : (1 - θ * optAlphaGCap φ_g θ) * zt ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hmult_pos) (le_of_lt hzt)
    have hkkt : 0 ≤ (1 - θ * optAlphaGCap φ_g θ) * zt * dτ :=
      mul_nonneg_of_nonpos_of_nonpos hlin_np hdτ
    have hsq : 0 ≤ (1 / 2) * (dτ - θ * egc) ^ 2 + (1 / 2) * φ_τ * dτ ^ 2 +
        (1 / 2) * φ_g * egc ^ 2 := by positivity
    linarith
  · unfold optAlphaG optAlphaGCap
    exact div_lt_div_of_pos_left (div_pos hθ hφg) hDc (by linarith)
  · set Sc := θ ^ 2 / φ_g with hSc_def
    set Sf := 1 / φ_τ + θ ^ 2 / φ_g with hSf_def
    have hSc_pos : 0 < Sc := h2g
    have hSf_gt : Sc < Sf := by dsimp only [Sc, Sf]; linarith
    have hlc : optLambdaCap φ_g θ = -Sc / (1 + Sc) := by
      unfold optLambdaCap optAlphaGCap
      have hDc_eq : 1 + θ ^ 2 / φ_g = 1 + Sc := rfl
      rw [hDc_eq, ← mul_div_assoc, ← neg_div]; congr 1; dsimp only [Sc]; ring
    have hlf : optLambda φ_τ φ_g θ = -Sf / (1 + Sf) := by
      unfold optLambda optAlphaTau optAlphaG
      have hD_eq : 1 + 1 / φ_τ + θ ^ 2 / φ_g = 1 + Sf := by dsimp only [Sf]; ring
      rw [hD_eq, ← mul_div_assoc, ← sub_div]; congr 1; dsimp only [Sf]; ring
    refine ⟨(prop0_cpo_gradualism φ_τ φ_g θ hφτ hφg hθ).2.2.1, ?_, ?_⟩
    · rw [hlf, hlc, div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    · rw [hlc]
      exact div_neg_of_neg_of_pos (by linarith) (by linarith)

/-! ## 3. Proposition V2.3 — Domain Boundary of Barro Intertemporal Welfare -/

/-- **Proposition V2.3 (Exact Domain Boundary of Barro Intertemporal Welfare):**
For `R > 0`, the normalized Barro weight sequence `w_k = (R - 1) R^{-(k+1)}` sums to `1`
if and only if `1 < R`. In the Blanchard regime (`0 < R < 1`), the weight sequence is not
even summable. -/
theorem theorem_v2_3_barro_domain_iff (R : ℝ) (hR : 0 < R) :
    (R < 1 → ¬ Summable (barroWeight R)) ∧
    (HasSum (barroWeight R) 1 ↔ 1 < R) := by
  have hnot_sum : R < 1 → ¬ Summable (barroWeight R) := by
    intro hR1 hs
    have hinv : 1 ≤ R⁻¹ := by
      have hmul : R * R⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hR)
      nlinarith [inv_pos.mpr hR]
    have hpow : ∀ m : ℕ, 1 ≤ R⁻¹ ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ k ih => rw [pow_succ]; nlinarith
    have hle : ∀ k : ℕ, barroWeight R k ≤ R - 1 := by
      intro k
      unfold barroWeight
      nlinarith [hpow (k + 1)]
    have h0 : (0 : ℝ) ≤ R - 1 :=
      le_of_tendsto hs.tendsto_atTop_zero (Filter.Eventually.of_forall hle)
    linarith
  refine ⟨hnot_sum, ⟨fun hsum => ?_, barroWeight_tsum_one⟩⟩
  by_contra hle
  push Not at hle
  rcases lt_or_eq_of_le hle with hlt | heq
  · exact hnot_sum hlt hsum.summable
  · subst heq
    have hz : barroWeight 1 = fun _ => 0 := by
      ext k; unfold barroWeight; simp
    rw [hz] at hsum
    have h10 : (1 : ℝ) = 0 := hsum.unique hasSum_zero
    norm_num at h10

/-! ## 4. Theorem V2.4 — Endogenous Risk Premium `γ_b` & Global 2D Divergence Cone -/

/-- Endogenous effective interest-growth factor `R(b) = R₀ + γ_b (b - b₀)`. -/
def endogR (p : FiscalParams) (γ_b b : ℝ) : ℝ :=
  p.R + γ_b * (b - p.b₀)

/-- Effective fiscal disequilibrium under endogenous risk premium `γ_b`. -/
def fiscalDiseqRP (p : FiscalParams) (γ_b : ℝ) (s : FiscalState) : ℝ :=
  (s.τ - s.g) - (endogR p γ_b s.b - 1) * s.b

/-- Pre-adjustment cointegration error under endogenous risk premium `γ_b`. -/
def preAdjErrorRP (p : FiscalParams) (γ_b : ℝ) (s : FiscalState) : ℝ :=
  cointError p s + p.ψ * fiscalDiseqRP p γ_b s

/-- Regime-switching predicate under endogenous risk premium `γ_b`. -/
def inUpperRegimeRP (p : FiscalParams) (γ_b : ℝ) (s : FiscalState) : Prop :=
  match p.rule with
  | RegimeRule.TAR_Fiscal  => fiscalDiseqRP p γ_b s ≥ p.τ_lim
  | RegimeRule.MTAR_Fiscal => fiscalDiseqRP p γ_b s - s.d_prev ≥ p.τ_lim

def alphaTauRP (p : FiscalParams) (γ_b : ℝ) (s : FiscalState) : ℝ :=
  if inUpperRegimeRP p γ_b s then p.α_τ_pos else p.α_τ_neg

def alphaGRP (p : FiscalParams) (γ_b : ℝ) (s : FiscalState) : ℝ :=
  if inUpperRegimeRP p γ_b s then p.α_g_pos else p.α_g_neg

lemma fiscalDiseqRP_zero (p : FiscalParams) (s : FiscalState) :
    fiscalDiseqRP p 0 s = fiscalDiseq p s := by
  unfold fiscalDiseqRP fiscalDiseq endogR; ring

lemma preAdjErrorRP_zero (p : FiscalParams) (s : FiscalState) :
    preAdjErrorRP p 0 s = preAdjError p s := by
  unfold preAdjErrorRP preAdjError; rw [fiscalDiseqRP_zero]

lemma inUpperRegimeRP_zero (p : FiscalParams) (s : FiscalState) :
    inUpperRegimeRP p 0 s ↔ inUpperRegime p s := by
  unfold inUpperRegimeRP inUpperRegime; cases p.rule <;> simp [fiscalDiseqRP_zero]

lemma alphaTauRP_zero (p : FiscalParams) (s : FiscalState) :
    alphaTauRP p 0 s = alphaTau p s := by
  unfold alphaTauRP alphaTau; simp [inUpperRegimeRP_zero]

lemma alphaGRP_zero (p : FiscalParams) (s : FiscalState) :
    alphaGRP p 0 s = alphaG p s := by
  unfold alphaGRP alphaG; simp [inUpperRegimeRP_zero]

/-- One-period transition operator under endogenous risk premium `γ_b`. -/
def stepRiskPremium (p : FiscalParams) (γ_b : ℝ) (s : FiscalState) (δ_g : ℝ) : FiscalState :=
  let d  := fiscalDiseqRP p γ_b s
  let zt := preAdjErrorRP p γ_b s
  let b' := s.b - d
  let dτ := alphaTauRP p γ_b s * zt
  let dg := alphaGRP p γ_b s * zt + δ_g
  { τ      := s.τ + dτ
    g      := s.g + dg
    g_pos  := s.g_pos + max dg 0
    g_neg  := s.g_neg + min dg 0
    b      := b'
    d_prev := d }

/-- Autonomous trajectory under endogenous risk premium `γ_b`. -/
def runAutonomousRP (p : FiscalParams) (γ_b : ℝ) (s₀ : FiscalState) : ℕ → FiscalState
  | 0     => s₀
  | n + 1 => stepRiskPremium p γ_b (runAutonomousRP p γ_b s₀ n) 0

/-- Locally linearized parameter bundle replacing `R` by `R_eff = R + γ_b b₀`. -/
def effectiveLocalParams (p : FiscalParams) (γ_b : ℝ) : FiscalParams :=
  { p with R := p.R + γ_b * p.b₀ }

/-- Finite sovereign debt tipping point `b_crit = (ψ - (R - 1)) / γ_b`. -/
def debtTippingPoint (p : FiscalParams) (γ_b : ℝ) : ℝ :=
  (p.ψ - (p.R - 1)) / γ_b

lemma stepRiskPremium_preserves_accounting (p : FiscalParams) (γ_b : ℝ)
    (s : FiscalState) (δ_g : ℝ) (h : AccountingInvariant p s) :
    AccountingInvariant p (stepRiskPremium p γ_b s δ_g) := by
  unfold AccountingInvariant stepRiskPremium at *
  dsimp only
  have hsplit := max_zero_add_min_zero (alphaGRP p γ_b s * preAdjErrorRP p γ_b s + δ_g)
  linarith

lemma runAutonomousRP_preserves_accounting (p : FiscalParams) (γ_b : ℝ)
    (s₀ : FiscalState) (h₀ : AccountingInvariant p s₀) :
    ∀ n : ℕ, AccountingInvariant p (runAutonomousRP p γ_b s₀ n) := by
  intro n
  induction n with
  | zero => exact h₀
  | succ k ih => exact stepRiskPremium_preserves_accounting p γ_b _ 0 ih

lemma fiscalDiseqRP_exact_decomp (p : FiscalParams) (γ_b : ℝ) (s : FiscalState)
    (hacc : AccountingInvariant p s)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀) :
    fiscalDiseqRP p γ_b s =
      cointError p s +
      (p.ψ - ((effectiveLocalParams p γ_b).R - 1)) * (s.b - p.b₀) -
      γ_b * (s.b - p.b₀) ^ 2 - tiltingWedge p s := by
  unfold AccountingInvariant at hacc
  unfold fiscalDiseqRP endogR effectiveLocalParams cointError targetRev tiltingWedge
  dsimp only
  nlinarith

/-- **Theorem V2.4a (Exact Nonlinear Decomposition & Local Jacobian Equivalence):**
Under `R(b) = R + γ_b (b - b₀)`, the autonomous 2D step decomposes identically into the
linearized transition matrix `M(λ; R + γ_b b₀, ψ)` plus a pure quadratic debt remainder
`O((b - b₀)²)` and the Tax Tilting wedge. Hence the local Bohn margin shrinks by `γ_b b₀`. -/
theorem theorem_v2_4_local_jacobian_eq (p : FiscalParams) (γ_b : ℝ) (s : FiscalState)
    (hacc : AccountingInvariant p s)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀) :
    ∃ (r σ : Bool),
      let lam := effLambda p r σ
      let p_eff := effectiveLocalParams p γ_b
      let x := s.b - p.b₀
      let v' := transMatrix p_eff lam (cointError p s, x)
      cointError p (stepRiskPremium p γ_b s 0) =
        v'.1 - (1 + lam) * p.ψ * γ_b * x ^ 2 - (1 + lam) * p.ψ * tiltingWedge p s ∧
      (stepRiskPremium p γ_b s 0).b - p.b₀ =
        v'.2 + γ_b * x ^ 2 + tiltingWedge p s := by
  have hd := fiscalDiseqRP_exact_decomp p γ_b s hacc heq0
  have hzt : preAdjErrorRP p γ_b s =
      (1 + p.ψ) * cointError p s +
      p.ψ * (p.ψ - ((effectiveLocalParams p γ_b).R - 1)) * (s.b - p.b₀) -
      p.ψ * γ_b * (s.b - p.b₀) ^ 2 - p.ψ * tiltingWedge p s := by
    unfold preAdjErrorRP; rw [hd]; ring
  have hb : (stepRiskPremium p γ_b s 0).b - p.b₀ =
      -cointError p s + ((effectiveLocalParams p γ_b).R - p.ψ) * (s.b - p.b₀) +
      γ_b * (s.b - p.b₀) ^ 2 + tiltingWedge p s := by
    unfold stepRiskPremium; dsimp only; rw [hd]; ring
  have hz_raw : cointError p (stepRiskPremium p γ_b s 0) =
      preAdjErrorRP p γ_b s + alphaTauRP p γ_b s * preAdjErrorRP p γ_b s -
      (p.θ_pos * max (alphaGRP p γ_b s * preAdjErrorRP p γ_b s) 0 +
       p.θ_neg * min (alphaGRP p γ_b s * preAdjErrorRP p γ_b s) 0) := by
    unfold cointError targetRev stepRiskPremium
    dsimp only
    simp only [add_zero]
    unfold preAdjErrorRP cointError targetRev
    ring
  by_cases hr : inUpperRegimeRP p γ_b s
  · have hατ : alphaTauRP p γ_b s = p.α_τ_pos := ite_eq_left hr
    have hαg : alphaGRP p γ_b s = p.α_g_pos := ite_eq_left hr
    by_cases hdg : 0 ≤ p.α_g_pos * preAdjErrorRP p γ_b s
    · refine ⟨true, true, ?_, by simpa [transMatrix, effectiveLocalParams] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_left hdg, min_eq_right hdg, hzt]
      simp only [transMatrix, effectiveLocalParams, effLambda, ite_true]; ring
    · have hdg' : p.α_g_pos * preAdjErrorRP p γ_b s ≤ 0 := le_of_not_ge hdg
      refine ⟨true, false, ?_, by simpa [transMatrix, effectiveLocalParams] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_right hdg', min_eq_left hdg', hzt]
      simp only [transMatrix, effectiveLocalParams, effLambda, ite_true,
        Bool.false_eq_true, ite_false]; ring
  · have hατ : alphaTauRP p γ_b s = p.α_τ_neg := ite_eq_right hr
    have hαg : alphaGRP p γ_b s = p.α_g_neg := ite_eq_right hr
    by_cases hdg : 0 ≤ p.α_g_neg * preAdjErrorRP p γ_b s
    · refine ⟨false, true, ?_, by simpa [transMatrix, effectiveLocalParams] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_left hdg, min_eq_right hdg, hzt]
      simp only [transMatrix, effectiveLocalParams, effLambda,
        Bool.false_eq_true, ite_false, ite_true]; ring
    · have hdg' : p.α_g_neg * preAdjErrorRP p γ_b s ≤ 0 := le_of_not_ge hdg
      refine ⟨false, false, ?_, by simpa [transMatrix, effectiveLocalParams] using hb⟩
      rw [hz_raw, hατ, hαg, max_eq_right hdg', min_eq_left hdg', hzt]
      simp only [transMatrix, effectiveLocalParams, effLambda,
        Bool.false_eq_true, ite_false]; ring

/-- **Theorem V2.4b (Global 2D Invariant Divergence Cone under Arbitrary Regime Switching):**
Even when the equilibrium is locally stable (`ψ > (R - 1) + γ_b b₀`), for `γ_b > 0`, `ψ ≥ 0`,
and coupled Bohn weights (`θ⁺ = θ⁻ = 1`) with non-overshooting speeds (`-1 ≤ effLambda`),
the cone `{z ≤ 0, b > max(b₀, b_crit)}` is forward-invariant under arbitrary regime switching,
and public debt diverges exponentially to `+∞`. -/
theorem theorem_v2_4_global_divergence_cone (p : FiscalParams) (γ_b : ℝ) (s₀ : FiscalState)
    (hγ : 0 < γ_b) (hψ : 0 ≤ p.ψ)
    (hθp : p.θ_pos = 1) (hθn : p.θ_neg = 1)
    (hlam : ∀ r σ : Bool, -1 ≤ effLambda p r σ)
    (hacc : AccountingInvariant p s₀)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hz₀ : cointError p s₀ ≤ 0)
    (hx₀ : 0 < s₀.b - p.b₀)
    (hcrit : debtTippingPoint p γ_b < s₀.b) :
    let δ₀ := γ_b * (s₀.b - debtTippingPoint p γ_b)
    0 < δ₀ ∧
    (∀ n : ℕ,
      cointError p (runAutonomousRP p γ_b s₀ n) ≤ 0 ∧
      (1 + δ₀) ^ n * (s₀.b - p.b₀) ≤ (runAutonomousRP p γ_b s₀ n).b - p.b₀) ∧
    (∀ B_max : ℝ, ∃ N : ℕ, B_max < (runAutonomousRP p γ_b s₀ N).b) := by
  set δ₀ := γ_b * (s₀.b - debtTippingPoint p γ_b)
  have hδ_pos : 0 < δ₀ := mul_pos hγ (by linarith)
  have hδ_eq : δ₀ = γ_b * (s₀.b - p.b₀) - (p.ψ - ((effectiveLocalParams p γ_b).R - 1)) := by
    unfold δ₀ debtTippingPoint effectiveLocalParams
    dsimp only
    field_simp [ne_of_gt hγ]
    ring
  have hpow_ge : ∀ n : ℕ, 1 ≤ (1 + δ₀) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; nlinarith
  have hcone : ∀ n : ℕ,
      cointError p (runAutonomousRP p γ_b s₀ n) ≤ 0 ∧
      (1 + δ₀) ^ n * (s₀.b - p.b₀) ≤ (runAutonomousRP p γ_b s₀ n).b - p.b₀ := by
    intro n
    induction n with
    | zero =>
      simp [runAutonomousRP, hz₀]
    | succ k ih =>
      set s_k := runAutonomousRP p γ_b s₀ k
      have hacc_k : AccountingInvariant p s_k :=
        runAutonomousRP_preserves_accounting p γ_b s₀ hacc k
      have htw_k : tiltingWedge p s_k = 0 := by
        unfold tiltingWedge; rw [hθp, hθn]; ring
      have hz_k : cointError p s_k ≤ 0 := ih.1
      have hx_k : (1 + δ₀) ^ k * (s₀.b - p.b₀) ≤ s_k.b - p.b₀ := ih.2
      have hx_ge : s₀.b - p.b₀ ≤ s_k.b - p.b₀ := by
        have h1 := mul_le_mul_of_nonneg_right (hpow_ge k) (le_of_lt hx₀)
        linarith
      have hx_pos : 0 < s_k.b - p.b₀ := by linarith
      have hd_k := fiscalDiseqRP_exact_decomp p γ_b s_k hacc_k heq0
      rw [htw_k, sub_zero] at hd_k
      have hrate_ge : δ₀ ≤ γ_b * (s_k.b - p.b₀) - (p.ψ - ((effectiveLocalParams p γ_b).R - 1)) := by
        nlinarith
      have hd_le : fiscalDiseqRP p γ_b s_k ≤ -(δ₀ * (s_k.b - p.b₀)) := by
        nlinarith
      have hd_np : fiscalDiseqRP p γ_b s_k ≤ 0 := by nlinarith
      rcases theorem_v2_4_local_jacobian_eq p γ_b s_k hacc_k heq0 with ⟨r, σ, hz_upd, _⟩
      have hz_next : cointError p (stepRiskPremium p γ_b s_k 0) =
          (1 + effLambda p r σ) * (cointError p s_k + p.ψ * fiscalDiseqRP p γ_b s_k) := by
        rw [hz_upd, hd_k, htw_k]
        unfold transMatrix effectiveLocalParams
        dsimp only
        ring
      have h1lam : 0 ≤ 1 + effLambda p r σ := by linarith [hlam r σ]
      have hz_succ : cointError p (stepRiskPremium p γ_b s_k 0) ≤ 0 := by
        rw [hz_next]
        exact mul_nonpos_of_nonneg_of_nonpos h1lam
          (add_nonpos hz_k (mul_nonpos_of_nonneg_of_nonpos hψ hd_np))
      have hb_succ : (1 + δ₀) ^ (k + 1) * (s₀.b - p.b₀) ≤
          (stepRiskPremium p γ_b s_k 0).b - p.b₀ := by
        have hstep_b : (stepRiskPremium p γ_b s_k 0).b - p.b₀ =
            (s_k.b - p.b₀) - fiscalDiseqRP p γ_b s_k := by
          unfold stepRiskPremium; dsimp only; ring
        have hgrow : (1 + δ₀) * (s_k.b - p.b₀) ≤ (stepRiskPremium p γ_b s_k 0).b - p.b₀ := by
          linarith
        have hpow_mul : (1 + δ₀) * ((1 + δ₀) ^ k * (s₀.b - p.b₀)) ≤
            (1 + δ₀) * (s_k.b - p.b₀) :=
          mul_le_mul_of_nonneg_left hx_k (by linarith)
        rw [pow_succ']
        linarith
      exact ⟨hz_succ, hb_succ⟩
  refine ⟨hδ_pos, hcone, ?_⟩
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ₀ ≤ (1 + δ₀) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have h1 : (1 + (k : ℝ) * δ₀) * (1 + δ₀) ≤ (1 + δ₀) ^ k * (1 + δ₀) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (k : ℝ) * δ₀ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ₀)
      have hexp : (1 + (k : ℝ) * δ₀) * (1 + δ₀) =
          1 + ((k : ℝ) + 1) * δ₀ + (k : ℝ) * δ₀ ^ 2 := by ring
      linarith
  intro B_max
  have hdx_pos : 0 < δ₀ * (s₀.b - p.b₀) := mul_pos hδ_pos hx₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((B_max - p.b₀) / (δ₀ * (s₀.b - p.b₀)))
  rw [div_lt_iff₀ hdx_pos] at hN
  refine ⟨N, ?_⟩
  have hconeN := (hcone N).2
  have hmul : (1 + (N : ℝ) * δ₀) * (s₀.b - p.b₀) ≤ (1 + δ₀) ^ N * (s₀.b - p.b₀) :=
    mul_le_mul_of_nonneg_right (hbern N) (le_of_lt hx₀)
  linarith

/-- **Corollary V2.4c (Safe-Asset Limit `γ_b → 0⁺`):**
At `γ_b = 0`, the endogenous-rate dynamics coincide literally with `v0.1-phase0`.
Moreover, whenever `R - 1 < ψ`, the finite debt tipping point `b_crit` escapes to `+∞`
as `γ_b → 0⁺`. -/
theorem corollary_v2_4_safe_asset_limit (p : FiscalParams) :
    (∀ s δ_g, stepRiskPremium p 0 s δ_g = step p s δ_g) ∧
    effectiveLocalParams p 0 = p ∧
    (p.R - 1 < p.ψ → ∀ M : ℝ, ∃ ε : ℝ, 0 < ε ∧
      ∀ γ_b : ℝ, 0 < γ_b → γ_b < ε → M < debtTippingPoint p γ_b) := by
  refine ⟨?_, ?_, ?_⟩
  · intro s δ_g
    unfold stepRiskPremium step
    simp [fiscalDiseqRP_zero, preAdjErrorRP_zero, alphaTauRP_zero, alphaGRP_zero]
  · unfold effectiveLocalParams
    cases p; simp
  · intro hψ M
    set m := p.ψ - (p.R - 1)
    have hm : 0 < m := by dsimp only [m]; linarith
    set K := max M 0 + 1
    have hK : 0 < K := by dsimp only [K]; linarith [le_max_right M 0]
    refine ⟨m / K, div_pos hm hK, fun γ_b hγ hlt => ?_⟩
    unfold debtTippingPoint
    have hmul : γ_b * K < m := by
      rwa [lt_div_iff₀ hK] at hlt
    have hK_lt : K < m / γ_b := by
      rw [lt_div_iff₀ hγ]; linarith
    have hM_lt : M < K := by dsimp only [K]; linarith [le_max_left M 0]
    dsimp only [m] at hK_lt
    linarith

/-! ## 5. Theorem V2.5 — Master Unified Operator `stepV2` & Hauser--Risk-Premium Accelerator -/

/-- Master unified v2.0 transition operator simultaneously incorporating an optional
Hauser political revenue ceiling (`τ_cap : Option ℝ`) and an endogenous debt risk premium
(`γ_b : ℝ`). -/
def stepV2 (p : FiscalParams) (τ_cap : Option ℝ) (γ_b : ℝ)
    (s : FiscalState) (δ_g : ℝ) : FiscalState :=
  let d  := fiscalDiseqRP p γ_b s
  let zt := preAdjErrorRP p γ_b s
  let b' := s.b - d
  let τu := s.τ + alphaTauRP p γ_b s * zt
  let τ' := match τ_cap with
            | none   => τu
            | some c => min τu c
  let dg := alphaGRP p γ_b s * zt + δ_g
  { τ      := τ'
    g      := s.g + dg
    g_pos  := s.g_pos + max dg 0
    g_neg  := s.g_neg + min dg 0
    b      := b'
    d_prev := d }

/-- Autonomous trajectory under the unified v2.0 transition operator `stepV2`. -/
def runAutonomousV2 (p : FiscalParams) (τ_cap : Option ℝ) (γ_b : ℝ)
    (s₀ : FiscalState) : ℕ → FiscalState
  | 0     => s₀
  | n + 1 => stepV2 p τ_cap γ_b (runAutonomousV2 p τ_cap γ_b s₀ n) 0

lemma stepV2_preserves_accounting (p : FiscalParams) (τ_cap : Option ℝ) (γ_b : ℝ)
    (s : FiscalState) (δ_g : ℝ) (h : AccountingInvariant p s) :
    AccountingInvariant p (stepV2 p τ_cap γ_b s δ_g) := by
  unfold AccountingInvariant stepV2 at *
  dsimp only
  have hsplit := max_zero_add_min_zero (alphaGRP p γ_b s * preAdjErrorRP p γ_b s + δ_g)
  linarith

lemma runAutonomousV2_preserves_accounting (p : FiscalParams) (τ_cap : Option ℝ) (γ_b : ℝ)
    (s₀ : FiscalState) (h₀ : AccountingInvariant p s₀) :
    ∀ n : ℕ, AccountingInvariant p (runAutonomousV2 p τ_cap γ_b s₀ n) := by
  intro n
  induction n with
  | zero => exact h₀
  | succ k ih => exact stepV2_preserves_accounting p τ_cap γ_b _ 0 ih

lemma stepV2_le_stepRiskPremium (p : FiscalParams) (τ_cap : Option ℝ) (γ_b : ℝ)
    (s : FiscalState) (δ_g : ℝ) :
    (stepV2 p τ_cap γ_b s δ_g).b = (stepRiskPremium p γ_b s δ_g).b ∧
    (stepV2 p τ_cap γ_b s δ_g).g = (stepRiskPremium p γ_b s δ_g).g ∧
    (stepV2 p τ_cap γ_b s δ_g).g_pos = (stepRiskPremium p γ_b s δ_g).g_pos ∧
    (stepV2 p τ_cap γ_b s δ_g).g_neg = (stepRiskPremium p γ_b s δ_g).g_neg ∧
    (stepV2 p τ_cap γ_b s δ_g).τ ≤ (stepRiskPremium p γ_b s δ_g).τ ∧
    cointError p (stepV2 p τ_cap γ_b s δ_g) ≤ cointError p (stepRiskPremium p γ_b s δ_g) := by
  cases τ_cap with
  | none =>
    refine ⟨rfl, rfl, rfl, rfl, le_rfl, le_rfl⟩
  | some c =>
    refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
    · unfold stepV2 stepRiskPremium; dsimp only; exact min_le_left _ _
    · unfold cointError targetRev stepV2 stepRiskPremium; dsimp only
      linarith [min_le_left (s.τ + alphaTauRP p γ_b s * preAdjErrorRP p γ_b s) c]

/-- **Theorem V2.5a (Exact Operator Unification):**
`stepV2` strictly subsumes the frozen `v0.1-phase0` operator `step`, the Hauser operator
`stepHauser`, and the endogenous risk-premium operator `stepRiskPremium`. -/
theorem theorem_v2_5_operator_unification (p : FiscalParams) (s : FiscalState) (δ_g : ℝ) :
    stepV2 p none 0 s δ_g = step p s δ_g ∧
    (∀ c : ℝ, stepV2 p (some c) 0 s δ_g = stepHauser p c s δ_g) ∧
    (∀ γ_b : ℝ, stepV2 p none γ_b s δ_g = stepRiskPremium p γ_b s δ_g) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold stepV2 step
    simp [fiscalDiseqRP_zero, preAdjErrorRP_zero, alphaTauRP_zero, alphaGRP_zero]
  · intro c
    unfold stepV2 stepHauser
    simp [fiscalDiseqRP_zero, preAdjErrorRP_zero, alphaTauRP_zero, alphaGRP_zero]
  · intro γ_b; rfl

/-- **Theorem V2.5b (Unified 2D Divergence Cone under Simultaneous Hauser Ceiling & Risk Premium):**
Inside `{z ≤ 0, b > max(b₀, b_crit)}`, introducing **any** political revenue ceiling
`τ_cap : Option ℝ` preserves forward invariance and exponential debt divergence to `+∞`
under arbitrary regime switching. -/
theorem theorem_v2_5_unified_divergence_cone (p : FiscalParams) (τ_cap : Option ℝ)
    (γ_b : ℝ) (s₀ : FiscalState)
    (hγ : 0 < γ_b) (hψ : 0 ≤ p.ψ)
    (hθp : p.θ_pos = 1) (hθn : p.θ_neg = 1)
    (hlam : ∀ r σ : Bool, -1 ≤ effLambda p r σ)
    (hacc : AccountingInvariant p s₀)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hz₀ : cointError p s₀ ≤ 0)
    (hx₀ : 0 < s₀.b - p.b₀)
    (hcrit : debtTippingPoint p γ_b < s₀.b) :
    let δ₀ := γ_b * (s₀.b - debtTippingPoint p γ_b)
    0 < δ₀ ∧
    (∀ n : ℕ,
      cointError p (runAutonomousV2 p τ_cap γ_b s₀ n) ≤ 0 ∧
      (1 + δ₀) ^ n * (s₀.b - p.b₀) ≤ (runAutonomousV2 p τ_cap γ_b s₀ n).b - p.b₀) ∧
    (∀ B_max : ℝ, ∃ N : ℕ, B_max < (runAutonomousV2 p τ_cap γ_b s₀ N).b) := by
  set δ₀ := γ_b * (s₀.b - debtTippingPoint p γ_b)
  have hδ_pos : 0 < δ₀ := mul_pos hγ (by linarith)
  have hδ_eq : δ₀ = γ_b * (s₀.b - p.b₀) - (p.ψ - ((effectiveLocalParams p γ_b).R - 1)) := by
    unfold δ₀ debtTippingPoint effectiveLocalParams
    dsimp only
    field_simp [ne_of_gt hγ]
    ring
  have hpow_ge : ∀ n : ℕ, 1 ≤ (1 + δ₀) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih => rw [pow_succ]; nlinarith
  have hcone : ∀ n : ℕ,
      cointError p (runAutonomousV2 p τ_cap γ_b s₀ n) ≤ 0 ∧
      (1 + δ₀) ^ n * (s₀.b - p.b₀) ≤ (runAutonomousV2 p τ_cap γ_b s₀ n).b - p.b₀ := by
    intro n
    induction n with
    | zero =>
      simp [runAutonomousV2, hz₀]
    | succ k ih =>
      set s_k := runAutonomousV2 p τ_cap γ_b s₀ k
      have hacc_k : AccountingInvariant p s_k :=
        runAutonomousV2_preserves_accounting p τ_cap γ_b s₀ hacc k
      have htw_k : tiltingWedge p s_k = 0 := by
        unfold tiltingWedge; rw [hθp, hθn]; ring
      have hz_k : cointError p s_k ≤ 0 := ih.1
      have hx_k : (1 + δ₀) ^ k * (s₀.b - p.b₀) ≤ s_k.b - p.b₀ := ih.2
      have hx_ge : s₀.b - p.b₀ ≤ s_k.b - p.b₀ := by
        have h1 := mul_le_mul_of_nonneg_right (hpow_ge k) (le_of_lt hx₀)
        linarith
      have hx_pos : 0 < s_k.b - p.b₀ := by linarith
      have hd_k := fiscalDiseqRP_exact_decomp p γ_b s_k hacc_k heq0
      rw [htw_k, sub_zero] at hd_k
      have hrate_ge : δ₀ ≤ γ_b * (s_k.b - p.b₀) - (p.ψ - ((effectiveLocalParams p γ_b).R - 1)) := by
        nlinarith
      have hd_le : fiscalDiseqRP p γ_b s_k ≤ -(δ₀ * (s_k.b - p.b₀)) := by
        nlinarith
      have hd_np : fiscalDiseqRP p γ_b s_k ≤ 0 := by nlinarith
      rcases theorem_v2_4_local_jacobian_eq p γ_b s_k hacc_k heq0 with ⟨r, σ, hz_upd, _⟩
      have hz_free_eq : cointError p (stepRiskPremium p γ_b s_k 0) =
          (1 + effLambda p r σ) * (cointError p s_k + p.ψ * fiscalDiseqRP p γ_b s_k) := by
        rw [hz_upd, hd_k, htw_k]
        unfold transMatrix effectiveLocalParams
        dsimp only
        ring
      have h1lam : 0 ≤ 1 + effLambda p r σ := by linarith [hlam r σ]
      have hz_free : cointError p (stepRiskPremium p γ_b s_k 0) ≤ 0 := by
        rw [hz_free_eq]
        exact mul_nonpos_of_nonneg_of_nonpos h1lam
          (add_nonpos hz_k (mul_nonpos_of_nonneg_of_nonpos hψ hd_np))
      have hcmp := stepV2_le_stepRiskPremium p τ_cap γ_b s_k 0
      have hz_succ : cointError p (stepV2 p τ_cap γ_b s_k 0) ≤ 0 :=
        le_trans hcmp.2.2.2.2.2 hz_free
      have hb_succ : (1 + δ₀) ^ (k + 1) * (s₀.b - p.b₀) ≤
          (stepV2 p τ_cap γ_b s_k 0).b - p.b₀ := by
        rw [hcmp.1]
        have hstep_b : (stepRiskPremium p γ_b s_k 0).b - p.b₀ =
            (s_k.b - p.b₀) - fiscalDiseqRP p γ_b s_k := by
          unfold stepRiskPremium; dsimp only; ring
        have hgrow : (1 + δ₀) * (s_k.b - p.b₀) ≤ (stepRiskPremium p γ_b s_k 0).b - p.b₀ := by
          linarith
        have hpow_mul : (1 + δ₀) * ((1 + δ₀) ^ k * (s₀.b - p.b₀)) ≤
            (1 + δ₀) * (s_k.b - p.b₀) :=
          mul_le_mul_of_nonneg_left hx_k (by linarith)
        rw [pow_succ']
        linarith
      exact ⟨hz_succ, hb_succ⟩
  refine ⟨hδ_pos, hcone, ?_⟩
  have hbern : ∀ n : ℕ, 1 + (n : ℝ) * δ₀ ≤ (1 + δ₀) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, pow_succ]
      have h1 : (1 + (k : ℝ) * δ₀) * (1 + δ₀) ≤ (1 + δ₀) ^ k * (1 + δ₀) :=
        mul_le_mul_of_nonneg_right ih (by linarith)
      have h2 : 0 ≤ (k : ℝ) * δ₀ ^ 2 := mul_nonneg (Nat.cast_nonneg k) (sq_nonneg δ₀)
      have hexp : (1 + (k : ℝ) * δ₀) * (1 + δ₀) =
          1 + ((k : ℝ) + 1) * δ₀ + (k : ℝ) * δ₀ ^ 2 := by ring
      linarith
  intro B_max
  have hdx_pos : 0 < δ₀ * (s₀.b - p.b₀) := mul_pos hδ_pos hx₀
  obtain ⟨N, hN⟩ := exists_nat_gt ((B_max - p.b₀) / (δ₀ * (s₀.b - p.b₀)))
  rw [div_lt_iff₀ hdx_pos] at hN
  refine ⟨N, ?_⟩
  have hconeN := (hcone N).2
  have hmul : (1 + (N : ℝ) * δ₀) * (s₀.b - p.b₀) ≤ (1 + δ₀) ^ N * (s₀.b - p.b₀) :=
    mul_le_mul_of_nonneg_right (hbern N) (le_of_lt hx₀)
  linarith

/-- **Theorem V2.5c (Strict Crisis Acceleration under a Binding Hauser Ceiling):**
Whenever the political revenue ceiling strictly binds at `s` (`c < τ_{t+1}^{free}`),
next-period cointegration shortfall deepens strictly (`z_{t+1}^{cap} < z_{t+1}^{free}`)
and two-period-ahead public debt exceeds the uncapped path by the exact revenue gap
`τ_{t+1}^{free} - c > 0`, for any subsequent ceiling choices. -/
theorem theorem_v2_5_hauser_crisis_acceleration (p : FiscalParams) (γ_b c : ℝ)
    (s : FiscalState) (τ_cap₁ τ_cap₂ : Option ℝ)
    (hbind : c < s.τ + alphaTauRP p γ_b s * preAdjErrorRP p γ_b s) :
    let s_cap  := stepV2 p (some c) γ_b s 0
    let s_free := stepV2 p none γ_b s 0
    cointError p s_cap < cointError p s_free ∧
    (stepV2 p τ_cap₁ γ_b s_cap 0).b - (stepV2 p τ_cap₂ γ_b s_free 0).b =
      s_free.τ - c ∧
    (stepV2 p τ_cap₂ γ_b s_free 0).b < (stepV2 p τ_cap₁ γ_b s_cap 0).b := by
  dsimp only
  have hmin : min (s.τ + alphaTauRP p γ_b s * preAdjErrorRP p γ_b s) c = c :=
    min_eq_right (le_of_lt hbind)
  have hz_lt : cointError p (stepV2 p (some c) γ_b s 0) <
      cointError p (stepV2 p none γ_b s 0) := by
    unfold cointError targetRev stepV2; dsimp only; rw [hmin]; linarith
  have hb_eq : (stepV2 p τ_cap₁ γ_b (stepV2 p (some c) γ_b s 0) 0).b -
      (stepV2 p τ_cap₂ γ_b (stepV2 p none γ_b s 0) 0).b =
      (stepV2 p none γ_b s 0).τ - c := by
    cases τ_cap₁ <;> cases τ_cap₂ <;>
      (unfold stepV2 fiscalDiseqRP endogR; dsimp only; rw [hmin]; ring)
  refine ⟨hz_lt, hb_eq, ?_⟩
  have hgap : 0 < (stepV2 p none γ_b s 0).τ - c := by
    unfold stepV2; dsimp only; linarith
  linarith

end

end TSHTT.ExtensionsV2
