import TSHTT.FiscalModel

/-!
# Auditoria de Não-Vacuidade e Axiomas (`TSHTT.Audit`)

1. Instancia testemunhas numéricas racionais dentro do Corredor Assimétrico Sustentável
   (incluindo certificado CQLF diagonal explícito `P = diag(6, 1)` sob velocidades assimétricas
   `λ⁺ = -3/5` e `λ⁻ = -1/2`), com prova por decomposição exata em soma de quadrados
   (sem `nlinarith`, execução imediata).
2. Emite `#print axioms` para todos os 26 teoremas centrais do modelo.
-/

namespace TSHTT.Audit

open TSHTT.FiscalModel

noncomputable section

/-- Testemunha numérica assimétrica dentro do Corredor (`R = 1.1`, `ψ = 0.5`, `α_τ⁺ = -0.6`, `α_τ⁻ = -0.5`). -/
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

/-- Certificado CQLF explícito e não-vazio `P = diag(6, 1)`, `cmin = 1`, `ρ = 19/20`
para os quatro ramos sob velocidade assimétrica `λ⁺ = -3/5`, `λ⁻ = -1/2`. -/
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

/-- Testemunha numérica com velocidade simétrica `μ = 1/2` dentro do Corredor (Teoremas 5c e 6c). -/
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

end

-- Relatório de axiomas: esperado apenas {propext, Classical.choice, Quot.sound}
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

end TSHTT.Audit
