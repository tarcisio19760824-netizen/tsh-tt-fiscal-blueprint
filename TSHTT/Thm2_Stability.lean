import TSHTT.Thm1_Accounting
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Módulo 4 — Teorema 2 (Pilar 1): Estabilidade, Corredor de Schur-Cohn e CQLF
-/

namespace TSHTT.FiscalModel

open Classical Filter Topology

noncomputable section

def matTrace (p : FiscalParams) (lam : ℝ) : ℝ :=
  (1 + lam) * (1 + p.ψ) + (p.R - p.ψ)

def matDet (p : FiscalParams) (lam : ℝ) : ℝ :=
  (1 + lam) * (1 + p.ψ) * (p.R - p.ψ) + (1 + lam) * p.ψ * (p.ψ - (p.R - 1))

def charPoly (p : FiscalParams) (lam x : ℝ) : ℝ :=
  x ^ 2 - matTrace p lam * x + matDet p lam

/-- **Lema (Polinômio Característico):** identidades fechadas de `det(M)`, `P(1)`, `P(-1)`, `P(R̃)`. -/
lemma lemma_charpoly_identities (p : FiscalParams) (lam : ℝ) :
    matDet p lam = (1 + lam) * p.R ∧
    charPoly p lam 1 = -lam * (p.ψ - (p.R - 1)) ∧
    charPoly p lam (-1) = 4 + 2 * (p.R - 1) + lam * (2 + p.ψ + (p.R - 1)) ∧
    charPoly p lam p.R = -p.R * lam * p.ψ := by
  unfold charPoly matTrace matDet
  refine ⟨by ring, by ring, by ring, by ring⟩

def StabilityCond (p : FiscalParams) : Prop :=
  ∀ r σ : Bool, -2 < effLambda p r σ ∧ effLambda p r σ < 0

def contractionFactor (p : FiscalParams) : ℝ :=
  max |1 + effLambda p true true|
    (max |1 + effLambda p true false|
      (max |1 + effLambda p false true|
           |1 + effLambda p false false|))

lemma contractionFactor_nonneg (p : FiscalParams) : 0 ≤ contractionFactor p :=
  le_trans (abs_nonneg _) (le_max_left _ _)

lemma contractionFactor_lt_one (p : FiscalParams) (hstab : StabilityCond p) :
    contractionFactor p < 1 := by
  have hb : ∀ r σ, |1 + effLambda p r σ| < 1 := fun r σ =>
    abs_lt.mpr ⟨by linarith [(hstab r σ).1], by linarith [(hstab r σ).2]⟩
  unfold contractionFactor
  exact max_lt (hb true true) (max_lt (hb true false) (max_lt (hb false true) (hb false false)))

lemma abs_branch_le_contraction (p : FiscalParams) (r σ : Bool) :
    |1 + effLambda p r σ| ≤ contractionFactor p := by
  unfold contractionFactor
  cases r <;> cases σ
  · exact le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_max_left _ _

/-- **Teorema 2a:** Com `ψ = 0`, `z²` é função de Lyapunov estrita e `z_n → 0` sob comutação arbitrária. -/
theorem theorem2a_unanchored_lyapunov (p : FiscalParams) (s₀ : FiscalState)
    (hψ : p.ψ = 0) (hacc : AccountingInvariant p s₀)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hstab : StabilityCond p) :
    (∀ s, AccountingInvariant p s → cointError p s ≠ 0 →
      (cointError p (step p s 0)) ^ 2 < (cointError p s) ^ 2) ∧
    Tendsto (fun n => cointError p (runAutonomous p s₀ n)) atTop (𝓝 0) := by
  have hstep_z : ∀ s, AccountingInvariant p s →
      ∃ r σ, cointError p (step p s 0) = (1 + effLambda p r σ) * cointError p s := by
    intro s hs
    rcases theorem1c_matrix_dynamics p s hs heq0 with ⟨r, σ, hz, _⟩
    refine ⟨r, σ, ?_⟩
    simp only [transMatrix, hψ] at hz
    linarith
  constructor
  · intro s hs hne
    rcases hstep_z s hs with ⟨r, σ, hupd⟩
    rw [hupd]
    rcases hstab r σ with ⟨hlo, hhi⟩
    have hsq : (1 + effLambda p r σ) ^ 2 < 1 := by nlinarith
    have hz2 : 0 < (cointError p s) ^ 2 := sq_pos_of_ne_zero hne
    nlinarith [mul_pow (1 + effLambda p r σ) (cointError p s) 2]
  · have hbound : ∀ n, |cointError p (runAutonomous p s₀ n)| ≤
        (contractionFactor p) ^ n * |cointError p s₀| := by
      intro n
      induction n with
      | zero => simp [runAutonomous, run]
      | succ k ih =>
        have hk_acc : AccountingInvariant p (runAutonomous p s₀ k) :=
          theorem1a_accounting_invariant p s₀ (fun _ => 0) hacc k
        rcases hstep_z _ hk_acc with ⟨r, σ, hupd⟩
        change |cointError p (step p (runAutonomous p s₀ k) 0)| ≤ _
        rw [hupd, abs_mul]
        calc |1 + effLambda p r σ| * |cointError p (runAutonomous p s₀ k)|
            ≤ contractionFactor p * |cointError p (runAutonomous p s₀ k)| :=
              mul_le_mul_of_nonneg_right (abs_branch_le_contraction p r σ) (abs_nonneg _)
          _ ≤ contractionFactor p * ((contractionFactor p) ^ k * |cointError p s₀|) :=
              mul_le_mul_of_nonneg_left ih (contractionFactor_nonneg p)
          _ = (contractionFactor p) ^ (k + 1) * |cointError p s₀| := by ring
    have hlim : Tendsto (fun n => (contractionFactor p) ^ n * |cointError p s₀|) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
        (contractionFactor_nonneg p) (contractionFactor_lt_one p hstab)).mul_const |cointError p s₀|
    refine squeeze_zero_norm (fun n => ?_) hlim
    rw [Real.norm_eq_abs]
    exact hbound n

/-- Critério algébrico de Schur-Cohn para `M(λ)`. -/
def SchurCohnStable (p : FiscalParams) (lam : ℝ) : Prop :=
  |matDet p lam| < 1 ∧ 0 < charPoly p lam 1 ∧ 0 < charPoly p lam (-1)

/-- Piso de solvência do Corredor Assimétrico Sustentável. -/
def CorridorCond (p : FiscalParams) (lam : ℝ) : Prop :=
  p.R - 1 < p.ψ ∧ (p.R - 1) / p.R < -lam

/-- **Teorema 2b:** Equivalência exata entre Schur-Cohn e o piso do Corredor. -/
theorem theorem2b_schur_cohn_corridor (p : FiscalParams) (lam : ℝ)
    (hR : 1 < p.R) (hlo : -1 < lam) (hhi : lam < 0) (hψ_ub : p.ψ ≤ 2 + (p.R - 1)) :
    (SchurCohnStable p lam ↔ CorridorCond p lam) ∧
    (-lam ≤ (p.R - 1) / p.R → 1 ≤ matDet p lam) := by
  have hR_pos : 0 < p.R := by linarith
  rcases lemma_charpoly_identities p lam with ⟨hdet, hp1, hpm1, _⟩
  have hdet_pos : 0 < matDet p lam := by rw [hdet]; nlinarith
  constructor
  · constructor
    · rintro ⟨habs, h1, _⟩
      rw [abs_of_pos hdet_pos, hdet] at habs
      rw [hp1] at h1
      constructor
      · nlinarith
      · rw [div_lt_iff₀ hR_pos]; linarith
    · rintro ⟨hψ_gt, hlam_gt⟩
      rw [div_lt_iff₀ hR_pos] at hlam_gt
      refine ⟨?_, ?_, ?_⟩
      · rw [abs_of_pos hdet_pos, hdet]; linarith
      · rw [hp1]; nlinarith
      · rw [hpm1]; nlinarith
  · intro hslow
    rw [le_div_iff₀ hR_pos] at hslow
    rw [hdet]; linarith

/-- Forma quadrática em `ℝ²` associada a uma matriz simétrica `(p11, p12, p22)`. -/
def quadForm2 (p11 p12 p22 : ℝ) (v : ℝ × ℝ) : ℝ :=
  p11 * v.1 ^ 2 + 2 * p12 * v.1 * v.2 + p22 * v.2 ^ 2

/-- Certificado de Função de Lyapunov Quadrática Comum (CQLF) nos quatro ramos. -/
structure CQLFCertificate (p : FiscalParams) where
  p11  : ℝ
  p12  : ℝ
  p22  : ℝ
  cmin : ℝ
  ρ    : ℝ
  hcmin : 0 < cmin
  hρ0  : 0 ≤ ρ
  hρ1  : ρ < 1
  hpd  : ∀ v : ℝ × ℝ, cmin * (v.1 ^ 2 + v.2 ^ 2) ≤ quadForm2 p11 p12 p22 v
  hdec : ∀ (r σ : Bool) (v : ℝ × ℝ),
    quadForm2 p11 p12 p22 (transMatrix p (effLambda p r σ) v) ≤ ρ * quadForm2 p11 p12 p22 v

/-- **Teorema 2c (CQLF):** convergência global `(z_n, b_n - b₀) → (0,0)` sob comutação arbitrária. -/
theorem theorem2c_cqlf_switched_convergence (p : FiscalParams) (s₀ : FiscalState)
    (cert : CQLFCertificate p)
    (hacc : AccountingInvariant p s₀)
    (heq0 : p.τ₀ - p.g₀ = (p.R - 1) * p.b₀)
    (hT0 : ∀ n, tiltingWedge p (runAutonomous p s₀ n) = 0) :
    Tendsto (fun n => cointError p (runAutonomous p s₀ n)) atTop (𝓝 0) ∧
    Tendsto (fun n => (runAutonomous p s₀ n).b - p.b₀) atTop (𝓝 0) := by
  let v : ℕ → ℝ × ℝ := fun n => (cointError p (runAutonomous p s₀ n), (runAutonomous p s₀ n).b - p.b₀)
  let V : ℕ → ℝ := fun n => quadForm2 cert.p11 cert.p12 cert.p22 (v n)
  have hV_le : ∀ n, V n ≤ cert.ρ ^ n * V 0 := by
    intro n
    induction n with
    | zero => simp [V]
    | succ k ih =>
      have hk_acc : AccountingInvariant p (runAutonomous p s₀ k) :=
        theorem1a_accounting_invariant p s₀ (fun _ => 0) hacc k
      rcases theorem1c_matrix_dynamics p (runAutonomous p s₀ k) hk_acc heq0 with ⟨r, σ, hz, hb⟩
      have hTk := hT0 k
      have hv_eq : v (k + 1) = transMatrix p (effLambda p r σ) (v k) := by
        apply Prod.ext
        · change cointError p (step p (runAutonomous p s₀ k) 0) = _
          rw [hz, hTk]; simp [v]
        · change (step p (runAutonomous p s₀ k) 0).b - p.b₀ = _
          rw [hb, hTk]; simp [v]
      calc V (k + 1)
          = quadForm2 cert.p11 cert.p12 cert.p22 (transMatrix p (effLambda p r σ) (v k)) := by
            simp only [V, hv_eq]
        _ ≤ cert.ρ * V k := cert.hdec r σ (v k)
        _ ≤ cert.ρ * (cert.ρ ^ k * V 0) := mul_le_mul_of_nonneg_left ih cert.hρ0
        _ = cert.ρ ^ (k + 1) * V 0 := by ring
  have hV_nonneg : ∀ n, 0 ≤ V n := fun n =>
    le_trans (mul_nonneg (le_of_lt cert.hcmin) (by positivity)) (cert.hpd (v n))
  have hV_lim : Tendsto V atTop (𝓝 0) := by
    have htop : Tendsto (fun n => cert.ρ ^ n * V 0) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one cert.hρ0 cert.hρ1).mul_const (V 0)
    exact squeeze_zero hV_nonneg hV_le htop
  have hsq_lim : Tendsto (fun n => (v n).1 ^ 2 + (v n).2 ^ 2) atTop (𝓝 0) := by
    have hdiv : Tendsto (fun n => V n / cert.cmin) atTop (𝓝 0) := by
      simpa using hV_lim.div_const cert.cmin
    refine squeeze_zero (fun n => by positivity) (fun n => ?_) hdiv
    rw [le_div_iff₀ cert.hcmin, mul_comm]
    exact cert.hpd (v n)
  have h1_sq : Tendsto (fun n => (v n).1 ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => le_add_of_nonneg_right (sq_nonneg _)) hsq_lim
  have h2_sq : Tendsto (fun n => (v n).2 ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun n => sq_nonneg _) (fun n => le_add_of_nonneg_left (sq_nonneg _)) hsq_lim
  have hsqrt : ∀ f : ℕ → ℝ, Tendsto (fun n => (f n) ^ 2) atTop (𝓝 0) → Tendsto f atTop (𝓝 0) := by
    intro f hf
    have hfa : Tendsto (fun n => Real.sqrt ((f n) ^ 2)) atTop (𝓝 0) := by
      have h0 : Tendsto (fun n => Real.sqrt ((f n) ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
        (Real.continuous_sqrt.tendsto 0).comp hf
      rwa [Real.sqrt_zero] at h0
    refine squeeze_zero_norm (fun n => ?_) hfa
    rw [Real.norm_eq_abs, Real.sqrt_sq_eq_abs]
  exact ⟨hsqrt (fun n => (v n).1) h1_sq, hsqrt (fun n => (v n).2) h2_sq⟩

end

end TSHTT.FiscalModel
