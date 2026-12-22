import TSHTT.FiscalModel
import TSHTT.ExtensionsV2

/-!
# Non-Vacuity & Axiom Audit (`TSHTT.Audit`)

1. Instantiates rational witnesses for `v0.1-phase0` (explicit diagonal CQLF `P = diag(6, 1)`
   under asymmetric speeds `λ⁺ = -3/5` and `λ⁻ = -1/2`).
2. Instantiates end-to-end concrete `FiscalState` witnesses invoking the actual `v2.0`
   theorems (Blanchard trap, repricing collapse, strict Hauser binding dynamics, KKT
   spending crowding-in, endogenous risk-premium 2D divergence cone, and unified `stepV2`
   strict crisis acceleration).
3. Emits `#print axioms` for all 26 frozen `v0.1-phase0` theorems and all 14 `v2.0` theorems.
-/

namespace TSHTT.Audit

open TSHTT.FiscalModel
open TSHTT.ExtensionsV2

noncomputable section

/-! ### Frozen Core v0.1-phase0 Witnesses -/

/-- Asymmetric rational witness inside the Corridor (`R = 1.1`, `ψ = 0.5`, `α_τ⁺ = -0.6`, `α_τ⁻ = -0.5`). -/
def corridorWitness : FiscalParams where
  τ₀ := 1 / 5
  g₀ := 3 / 20
  b₀ := 1 / 2
  R := 11 / 10
  ψ := 1 / 2
  θ_pos := 4 / 5
  θ_neg := 1
  α_τ_pos := -3 / 5
  α_τ_neg := -1 / 2
  α_g_pos := 0
  α_g_neg := 0
  τ_lim := 0
  rule := RegimeRule.MTAR_Fiscal

lemma corridorWitness_eq0 :
    corridorWitness.τ₀ - corridorWitness.g₀ = (corridorWitness.R - 1) * corridorWitness.b₀ := by
  unfold corridorWitness; norm_num

lemma corridorWitness_in_corridor_pos : CorridorCond corridorWitness (-3 / 5) := by
  unfold CorridorCond corridorWitness; norm_num

lemma corridorWitness_in_corridor_neg : CorridorCond corridorWitness (-1 / 2) := by
  unfold CorridorCond corridorWitness; norm_num

lemma corridorWitness_schurCohn_pos : SchurCohnStable corridorWitness (-3 / 5) :=
  (theorem2b_schur_cohn_corridor corridorWitness (-3 / 5)
    (by unfold corridorWitness; norm_num) (by norm_num) (by norm_num)
    (by unfold corridorWitness; norm_num)).1.mpr corridorWitness_in_corridor_pos

lemma corridorWitness_effLambda_true (σ : Bool) :
    effLambda corridorWitness true σ = -3 / 5 := by
  cases σ <;> simp [effLambda, corridorWitness]

lemma corridorWitness_effLambda_false (σ : Bool) :
    effLambda corridorWitness false σ = -1 / 2 := by
  cases σ <;> simp [effLambda, corridorWitness]

/-- Explicit non-vacuous CQLF certificate `P = diag(6, 1)`, `cmin = 1`, `ρ = 19/20`
across all four branches under asymmetric speeds `λ⁺ = -3/5`, `λ⁻ = -1/2`. -/
def corridorWitnessCQLF : CQLFCertificate corridorWitness where
  p11 := 6
  p12 := 0
  p22 := 1
  cmin := 1
  ρ := 19 / 20
  hcmin := by norm_num
  hρ0 := by norm_num
  hρ1 := by norm_num
  hpd := fun v => by
    have hdiff : quadForm2 6 0 1 v - 1 * (v.1 ^ 2 + v.2 ^ 2) = 5 * v.1 ^ 2 := by
      unfold quadForm2; ring
    have hnn : 0 ≤ (5 : ℝ) * v.1 ^ 2 := by positivity
    linarith
  hdec := fun r σ v => by
    cases r with
    | true =>
      rw [corridorWitness_effLambda_true σ]
      have hdiff :
          (19 / 20 : ℝ) * quadForm2 6 0 1 v -
          quadForm2 6 0 1 (transMatrix corridorWitness (-3 / 5) v) =
          (39 / 25 : ℝ) * (v.1 + v.2 / 5) ^ 2 + (49 / 50 : ℝ) * v.1 ^ 2 + (1223 / 2500 : ℝ) * v.2 ^ 2 := by
        unfold quadForm2 transMatrix corridorWitness; dsimp only; ring
      have hnn : 0 ≤ (39 / 25 : ℝ) * (v.1 + v.2 / 5) ^ 2 +
                     (49 / 50 : ℝ) * v.1 ^ 2 + (1223 / 2500 : ℝ) * v.2 ^ 2 := by
        positivity
      linarith
    | false =>
      rw [corridorWitness_effLambda_false σ]
      have hdiff :
          (19 / 20 : ℝ) * quadForm2 6 0 1 v -
          quadForm2 6 0 1 (transMatrix corridorWitness (-1 / 2) v) =
          (3 / 4 : ℝ) * (v.1 + v.2 / 5) ^ 2 + (23 / 40 : ℝ) * v.1 ^ 2 + (1 / 2 : ℝ) * v.2 ^ 2 := by
        unfold quadForm2 transMatrix corridorWitness; dsimp only; ring
      have hnn : 0 ≤ (3 / 4 : ℝ) * (v.1 + v.2 / 5) ^ 2 +
                     (23 / 40 : ℝ) * v.1 ^ 2 + (1 / 2 : ℝ) * v.2 ^ 2 := by
        positivity
      linarith

/-- Symmetric-speed witness `μ = 1/2` inside the Corridor (Theorems 5c and 6c). -/
def symmetricSpeedWitness : FiscalParams :=
  { corridorWitness with α_τ_pos := -1 / 2, α_τ_neg := -1 / 2 }

lemma symmetricSpeedWitness_nonvacuous_5c_6c :
    1 < symmetricSpeedWitness.R ∧
    symmetricSpeedWitness.τ₀ - symmetricSpeedWitness.g₀ =
      (symmetricSpeedWitness.R - 1) * symmetricSpeedWitness.b₀ ∧
    CorridorCond symmetricSpeedWitness (-(1 / 2 : ℝ)) ∧
    symmetricSpeedWitness.θ_pos < symmetricSpeedWitness.θ_neg := by
  unfold CorridorCond symmetricSpeedWitness corridorWitness
  norm_num

/-! ### Post-Empirical Extension v2.0 End-to-End Non-Vacuity Witnesses -/

/-- U.S. post-2009 Blanchard trap witness (`R = 0.99`, `ψ = -0.025 < R - 1`, `λ = -0.10`). -/
def blanchardTrapWitness : FiscalParams :=
  { corridorWitness with
    τ₀ := 18 / 100, g₀ := 186 / 1000, b₀ := 6 / 10
    R := 99 / 100, ψ := -1 / 40, θ_pos := 1, θ_neg := 1
    α_τ_pos := -1 / 10, α_τ_neg := -1 / 10, α_g_pos := 0, α_g_neg := 0 }

lemma blanchardTrapWitness_explosive :
    ¬ SchurCohnStable blanchardTrapWitness (-1 / 10) ∧
    ∃ μ : ℝ, 1 < μ ∧ charPoly blanchardTrapWitness (-1 / 10) μ = 0 ∧
      transMatrix blanchardTrapWitness (-1 / 10)
        (blanchardTrapWitness.R - blanchardTrapWitness.ψ - μ, 1) =
        (μ * (blanchardTrapWitness.R - blanchardTrapWitness.ψ - μ), μ * 1) :=
  corollary_v2_1_blanchard_trap blanchardTrapWitness (-1 / 10) (by norm_num)
    (by unfold blanchardTrapWitness; norm_num)

/-- Blanchard-stable rule (`R = 0.99`, `ψ = -0.005`) that collapses under repricing `R_H = 1.03`. -/
def repricingWitness : FiscalParams :=
  { blanchardTrapWitness with ψ := -1 / 200 }

lemma repricingWitness_stable_then_collapses :
    SchurCohnStable repricingWitness (-1 / 10) ∧
    ¬ SchurCohnStable { repricingWitness with R := 103 / 100 } (-1 / 10) := by
  constructor
  · exact ((theorem_v2_1_unified_schur_cohn repricingWitness (-1 / 10)
      (by unfold repricingWitness blanchardTrapWitness; norm_num)
      (by norm_num) (by norm_num)
      (by unfold repricingWitness blanchardTrapWitness; norm_num)).2
      (by unfold repricingWitness blanchardTrapWitness; norm_num)).mpr
      (by unfold repricingWitness blanchardTrapWitness; norm_num)
  · exact (corollary_v2_1_repricing_collapse repricingWitness (-1 / 10) (103 / 100)
      (by norm_num)).1 (by unfold repricingWitness blanchardTrapWitness; norm_num)

/-- Hauser spending-stabilization witness (`τ₀ = 18%`, `R = 1.05`, `α_τ = 0`, `α_g = 0.10`). -/
def hauserSpendingWitness : FiscalParams :=
  { corridorWitness with
    τ₀ := 18 / 100, g₀ := 15 / 100, b₀ := 6 / 10
    R := 105 / 100, ψ := 1 / 10, θ_pos := 1, θ_neg := 1
    α_τ_pos := 0, α_τ_neg := 0, α_g_pos := 1 / 10, α_g_neg := 1 / 10 }

lemma hauserSpendingWitness_stabilizes :
    SchurCohnStable hauserSpendingWitness (-(1 * (1 / 10))) ∧
    ¬ SchurCohnStable hauserSpendingWitness 0 := by
  constructor
  · exact ((theorem_v2_1_unified_schur_cohn hauserSpendingWitness (-(1 * (1 / 10)))
      (by unfold hauserSpendingWitness; norm_num)
      (by norm_num) (by norm_num)
      (by unfold hauserSpendingWitness; norm_num)).1).mpr
      (by unfold UnifiedCorridorCond hauserSpendingWitness; norm_num)
  · exact (theorem_v2_2_hauser_spectral_collapse hauserSpendingWitness).2.2.1

/-- Strict Hauser binding parameters (`α_τ = -0.20 < 0`, `α_g = 0.10 > 0`) and state on
`τ_cap = 18%` where unconstrained tax adjustment would push `τ_{t+1} = 19.1% > 18%`. -/
def hauserBindingParams : FiscalParams :=
  { hauserSpendingWitness with α_τ_pos := -1 / 5, α_τ_neg := -1 / 5 }

def hauserBindingState : FiscalState where
  τ := 18 / 100
  g := 20 / 100
  g_pos := 5 / 100
  g_neg := 0
  b := 6 / 10
  d_prev := 0

/-- End-to-end non-vacuity of `theorem_v2_2_hauser_binding_dynamics` with strict binding. -/
lemma hauserBinding_end_to_end :
    (18 / 100 : ℝ) < hauserBindingState.τ +
      alphaTau hauserBindingParams hauserBindingState *
      preAdjError hauserBindingParams hauserBindingState ∧
    ∃ σ : Bool,
      let lam := -(if σ then hauserBindingParams.θ_pos else hauserBindingParams.θ_neg) *
        alphaG hauserBindingParams hauserBindingState
      let v' := transMatrix hauserBindingParams lam
        (cointError hauserBindingParams hauserBindingState,
         hauserBindingState.b - hauserBindingParams.b₀)
      cointError hauserBindingParams
          (stepHauser hauserBindingParams (18 / 100) hauserBindingState 0) =
        v'.1 - (1 + lam) * hauserBindingParams.ψ *
          tiltingWedge hauserBindingParams hauserBindingState ∧
      (stepHauser hauserBindingParams (18 / 100) hauserBindingState 0).b -
          hauserBindingParams.b₀ =
        v'.2 + tiltingWedge hauserBindingParams hauserBindingState := by
  have hατ : alphaTau hauserBindingParams hauserBindingState = -1 / 5 := by
    unfold alphaTau hauserBindingParams; split_ifs <;> rfl
  have hzt : preAdjError hauserBindingParams hauserBindingState = -11 / 200 := by
    unfold preAdjError cointError targetRev fiscalDiseq
      hauserBindingParams hauserSpendingWitness hauserBindingState
    norm_num
  have hstrict : (18 / 100 : ℝ) < hauserBindingState.τ +
      alphaTau hauserBindingParams hauserBindingState *
      preAdjError hauserBindingParams hauserBindingState := by
    rw [hατ, hzt]; unfold hauserBindingState; norm_num
  refine ⟨hstrict, theorem_v2_2_hauser_binding_dynamics hauserBindingParams (18 / 100)
    hauserBindingState
    (by unfold AccountingInvariant hauserBindingParams hauserSpendingWitness hauserBindingState; norm_num)
    (by unfold hauserBindingParams hauserSpendingWitness; norm_num)
    rfl
    (le_of_lt hstrict)⟩

/-- End-to-end non-vacuity of KKT microfoundation (`φ_τ = φ_g = θ = 1`). -/
lemma hauserKKT_end_to_end :
    optAlphaG 1 1 1 < optAlphaGCap 1 1 ∧
    -1 < optLambda 1 1 1 ∧ optLambda 1 1 1 < optLambdaCap 1 1 ∧ optLambdaCap 1 1 < 0 := by
  have h := prop_v2_2_hauser_kkt_microfoundation 1 1 1 (by norm_num) (by norm_num) (by norm_num)
  exact ⟨h.2.2.1, h.2.2.2⟩

/-- Locally stable equilibrium (`R₀ = 1.02`, `b₀ = 0.6`, `ψ = 0.06`, `γ_b = 0.04`,
`R_eff = 1.044 < 1 + ψ`) with finite tipping point `b_crit = 1.0` (100% of GDP). -/
def riskPremiumWitness : FiscalParams :=
  { corridorWitness with
    τ₀ := 192 / 1000, g₀ := 18 / 100, b₀ := 6 / 10
    R := 102 / 100, ψ := 6 / 100, θ_pos := 1, θ_neg := 1
    α_τ_pos := -1 / 10, α_τ_neg := -1 / 10, α_g_pos := 1 / 10, α_g_neg := 1 / 10 }

/-- Concrete initial state inside the 2D divergence cone (`b_init = 1.1 > b_crit = 1.0 > b₀ = 0.6`,
`z₀ = 0`), where a Hauser ceiling at `22.2%` of GDP also binds strictly. -/
def riskPremiumConeState : FiscalState where
  τ := 222 / 1000
  g := 18 / 100
  g_pos := 0
  g_neg := 0
  b := 11 / 10
  d_prev := 0

lemma riskPremiumWitness_local_stable_and_tipping :
    (effectiveLocalParams riskPremiumWitness (1 / 25)).R - 1 < riskPremiumWitness.ψ ∧
    debtTippingPoint riskPremiumWitness (1 / 25) = 1 := by
  unfold effectiveLocalParams debtTippingPoint riskPremiumWitness
  norm_num

/-- End-to-end non-vacuity of `theorem_v2_4_global_divergence_cone`,
`theorem_v2_5_unified_divergence_cone`, and `theorem_v2_5_hauser_crisis_acceleration`. -/
lemma riskPremiumCone_end_to_end :
    (∀ B_max : ℝ, ∃ N : ℕ, B_max < (runAutonomousRP riskPremiumWitness (1 / 25) riskPremiumConeState N).b) ∧
    (∀ B_max : ℝ, ∃ N : ℕ, B_max < (runAutonomousV2 riskPremiumWitness (some (222 / 1000)) (1 / 25) riskPremiumConeState N).b) ∧
    (stepV2 riskPremiumWitness none (1 / 25)
        (stepV2 riskPremiumWitness none (1 / 25) riskPremiumConeState 0) 0).b <
      (stepV2 riskPremiumWitness (some (222 / 1000)) (1 / 25)
        (stepV2 riskPremiumWitness (some (222 / 1000)) (1 / 25) riskPremiumConeState 0) 0).b := by
  have hlam : ∀ r σ : Bool, -1 ≤ effLambda riskPremiumWitness r σ := fun r σ => by
    cases r <;> cases σ <;> (unfold effLambda riskPremiumWitness; norm_num)
  have hacc : AccountingInvariant riskPremiumWitness riskPremiumConeState := by
    unfold AccountingInvariant riskPremiumWitness riskPremiumConeState; norm_num
  have heq0 : riskPremiumWitness.τ₀ - riskPremiumWitness.g₀ =
      (riskPremiumWitness.R - 1) * riskPremiumWitness.b₀ := by
    unfold riskPremiumWitness; norm_num
  have hz0 : cointError riskPremiumWitness riskPremiumConeState ≤ 0 := by
    unfold cointError targetRev riskPremiumWitness riskPremiumConeState; norm_num
  have hx0 : 0 < riskPremiumConeState.b - riskPremiumWitness.b₀ := by
    unfold riskPremiumWitness riskPremiumConeState; norm_num
  have hcrit : debtTippingPoint riskPremiumWitness (1 / 25) < riskPremiumConeState.b := by
    unfold debtTippingPoint riskPremiumWitness riskPremiumConeState; norm_num
  have hconeRP := theorem_v2_4_global_divergence_cone riskPremiumWitness (1 / 25)
    riskPremiumConeState (by norm_num) (by unfold riskPremiumWitness; norm_num)
    rfl rfl hlam hacc heq0 hz0 hx0 hcrit
  have hconeV2 := theorem_v2_5_unified_divergence_cone riskPremiumWitness (some (222 / 1000))
    (1 / 25) riskPremiumConeState (by norm_num) (by unfold riskPremiumWitness; norm_num)
    rfl rfl hlam hacc heq0 hz0 hx0 hcrit
  have hατ : alphaTauRP riskPremiumWitness (1 / 25) riskPremiumConeState = -1 / 10 := by
    unfold alphaTauRP riskPremiumWitness; split_ifs <;> rfl
  have hzt : preAdjErrorRP riskPremiumWitness (1 / 25) riskPremiumConeState = -3 / 25000 := by
    unfold preAdjErrorRP cointError targetRev fiscalDiseqRP endogR
      riskPremiumWitness riskPremiumConeState
    norm_num
  have hbind : (222 / 1000 : ℝ) < riskPremiumConeState.τ +
      alphaTauRP riskPremiumWitness (1 / 25) riskPremiumConeState *
      preAdjErrorRP riskPremiumWitness (1 / 25) riskPremiumConeState := by
    rw [hατ, hzt]; unfold riskPremiumConeState; norm_num
  have hacc_strict := theorem_v2_5_hauser_crisis_acceleration riskPremiumWitness (1 / 25)
    (222 / 1000) riskPremiumConeState (some (222 / 1000)) none hbind
  exact ⟨hconeRP.2.2, hconeV2.2.2, hacc_strict.2.2⟩

end

-- Axiom audit for frozen v0.1-phase0 (26 theorems; expected: {propext, Classical.choice, Quot.sound})
#print axioms TSHTT.FiscalModel.prop0_cpo_gradualism
#print axioms TSHTT.FiscalModel.prop0_cpo_political_asymmetry
#print axioms TSHTT.FiscalModel.theorem1a_accounting_invariant
#print axioms TSHTT.FiscalModel.theorem1b_bridge_identity
#print axioms TSHTT.FiscalModel.theorem1c_matrix_dynamics
#print axioms TSHTT.FiscalModel.theorem2a_unanchored_lyapunov
#print axioms TSHTT.FiscalModel.theorem2b_schur_cohn_corridor
#print axioms TSHTT.FiscalModel.theorem2c_cqlf_switched_convergence
#print axioms TSHTT.FiscalModel.theorem3a_no_tax_overshooting
#print axioms TSHTT.FiscalModel.theorem3b_volatility_damping
#print axioms TSHTT.FiscalModel.theorem3c_error_monotonicity
#print axioms TSHTT.FiscalModel.theorem4a_nardl_ratchet
#print axioms TSHTT.FiscalModel.theorem4b_mtar_impact_bias
#print axioms TSHTT.FiscalModel.theorem4b_tar_multihorizon_bias
#print axioms TSHTT.FiscalModel.theorem4b_mtar_flip_threshold
#print axioms TSHTT.FiscalModel.theorem4c_hidden_deficit_capture
#print axioms TSHTT.FiscalModel.corollary_pure_tsh_sufficiency
#print axioms TSHTT.FiscalModel.corollary_pure_tsh_necessity
#print axioms TSHTT.FiscalModel.theorem5a_transversality_failure
#print axioms TSHTT.FiscalModel.theorem5b_weak_sustainability_spectral
#print axioms TSHTT.FiscalModel.theorem5c_permanent_plateau
#print axioms TSHTT.FiscalModel.theorem5c_recurrent_ceiling_breach
#print axioms TSHTT.FiscalModel.theorem6a_jensen_intertemporal_strict
#print axioms TSHTT.FiscalModel.theorem6b_odd_even_decomposition
#print axioms TSHTT.FiscalModel.theorem6b_ex_ante_symmetry_dominance
#print axioms TSHTT.FiscalModel.theorem6c_recurrent_welfare_divergence

-- Axiom audit for v2.0 extensions (14 theorems; expected: {propext, Classical.choice, Quot.sound})
#print axioms TSHTT.ExtensionsV2.theorem_v2_1_unified_schur_cohn
#print axioms TSHTT.ExtensionsV2.corollary_v2_1_blanchard_trap
#print axioms TSHTT.ExtensionsV2.corollary_v2_1_repricing_collapse
#print axioms TSHTT.ExtensionsV2.theorem_v2_2_hauser_slack_eq
#print axioms TSHTT.ExtensionsV2.theorem_v2_2_hauser_binding_dynamics
#print axioms TSHTT.ExtensionsV2.theorem_v2_2_hauser_spectral_collapse
#print axioms TSHTT.ExtensionsV2.corollary_v2_2_spending_necessity
#print axioms TSHTT.ExtensionsV2.prop_v2_2_hauser_kkt_microfoundation
#print axioms TSHTT.ExtensionsV2.theorem_v2_3_barro_domain_iff
#print axioms TSHTT.ExtensionsV2.theorem_v2_4_local_jacobian_eq
#print axioms TSHTT.ExtensionsV2.theorem_v2_4_global_divergence_cone
#print axioms TSHTT.ExtensionsV2.corollary_v2_4_safe_asset_limit
#print axioms TSHTT.ExtensionsV2.theorem_v2_5_operator_unification
#print axioms TSHTT.ExtensionsV2.theorem_v2_5_unified_divergence_cone
#print axioms TSHTT.ExtensionsV2.theorem_v2_5_hauser_crisis_acceleration

end TSHTT.Audit
