import Mathlib.Basic.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Tactic

/-!
# Módulo 9 — Teorema 6a: Lema de Jensen Intertemporal Estrito de Barro
(Módulo autônomo: não depende de `Defs` nem de `Thm5`.)
-/

namespace TSHTT.FiscalModel

open Filter Topology

noncomputable section

/-- Pesos intertemporais normalizados de Barro: `w_k = (R̃ - 1) R̃^{-(k+1)}`. -/
def barroWeight (R : ℝ) (k : ℕ) : ℝ :=
  (R - 1) * R⁻¹ ^ (k + 1)

/-- Custo intertemporal descontado de peso morto. -/
def welfareLoss (R : ℝ) (f : ℝ → ℝ) (τ : ℕ → ℝ) : ℝ :=
  ∑' k : ℕ, barroWeight R k * f (τ (k + 1))

/-- Função quadrática canônica de peso morto de Barro (1979) e Ghosh (1995). -/
def quadLoss (τ : ℝ) : ℝ := (1 / 2) * τ ^ 2

lemma barroWeight_pos {R : ℝ} (hR : 1 < R) (k : ℕ) : 0 < barroWeight R k := by
  unfold barroWeight
  exact mul_pos (by linarith) (pow_pos (inv_pos.mpr (by linarith)) (k + 1))

lemma barroWeight_tsum_one {R : ℝ} (hR : 1 < R) :
    HasSum (barroWeight R) 1 := by
  have hR_pos : 0 < R := by linarith
  have hinv_nn : 0 ≤ R⁻¹ := le_of_lt (inv_pos.mpr hR_pos)
  have hinv_lt : R⁻¹ < 1 := inv_lt_one_of_one_lt₀ hR
  have hgeom := hasSum_geometric_of_lt_one hinv_nn hinv_lt
  have hmul := hgeom.mul_left ((R - 1) * R⁻¹)
  have heq : (fun k : ℕ => (R - 1) * R⁻¹ * R⁻¹ ^ k) = barroWeight R := by
    ext k; unfold barroWeight; rw [pow_succ']; ring
  rw [heq] at hmul
  have hval : (R - 1) * R⁻¹ * (1 - R⁻¹)⁻¹ = 1 := by
    have h1 : 1 - R⁻¹ = (R - 1) * R⁻¹ := by field_simp [ne_of_gt hR_pos]
    rw [h1]; exact mul_inv_cancel₀ (ne_of_gt (mul_pos (by linarith) (inv_pos.mpr hR_pos)))
  simpa [hval] using hmul

/-- **Teorema 6a (Lema de Jensen Intertemporal Estrito via Hiperplano Suporte):**
Para qualquer `f` com suporte estrito em `τ_Barro`, toda trajetória solvente paga
peso morto `≥ f(τ_Barro)`, estritamente maior se `∃ k₀, τ(k₀ + 1) ≠ τ_Barro`. -/
theorem theorem6a_jensen_intertemporal_strict (R : ℝ) (f : ℝ → ℝ) (τ : ℕ → ℝ)
    (τ_barro m : ℝ) (hR : 1 < R)
    (hsupport : ∀ x : ℝ, f τ_barro + m * (x - τ_barro) ≤ f x)
    (hstrict : ∀ x : ℝ, x ≠ τ_barro → f τ_barro + m * (x - τ_barro) < f x)
    (hsum_τ : HasSum (fun k => barroWeight R k * τ (k + 1)) τ_barro)
    (hsum_f : Summable (fun k => barroWeight R k * f (τ (k + 1)))) :
    f τ_barro ≤ welfareLoss R f τ ∧
    ((∃ k₀ : ℕ, τ (k₀ + 1) ≠ τ_barro) → f τ_barro < welfareLoss R f τ) := by
  have hw := barroWeight_tsum_one hR
  have hlin_sum : HasSum (fun k => barroWeight R k * (f τ_barro + m * (τ (k + 1) - τ_barro))) (f τ_barro) := by
    have h1 : HasSum (fun k => barroWeight R k * f τ_barro) (f τ_barro) := by
      simpa using hw.mul_right (f τ_barro)
    have h2 : HasSum (fun k => m * (barroWeight R k * τ (k + 1) - barroWeight R k * τ_barro)) 0 := by
      have hdiff := hsum_τ.sub (by simpa using hw.mul_right τ_barro)
      simpa using hdiff.mul_left m
    have hadd := h1.add h2
    have heq : (fun k => barroWeight R k * f τ_barro +
        m * (barroWeight R k * τ (k + 1) - barroWeight R k * τ_barro)) =
        (fun k => barroWeight R k * (f τ_barro + m * (τ (k + 1) - τ_barro))) := by
      ext k; ring
    simpa [heq] using hadd
  have hle_pt : ∀ k, barroWeight R k * (f τ_barro + m * (τ (k + 1) - τ_barro)) ≤
                     barroWeight R k * f (τ (k + 1)) := fun k =>
    mul_le_mul_of_nonneg_left (hsupport (τ (k + 1))) (le_of_lt (barroWeight_pos hR k))
  constructor
  · rw [← hlin_sum.tsum_eq]
    exact hlin_sum.summable.tsum_le_tsum hle_pt hsum_f
  · rintro ⟨k₀, hne⟩
    rw [← hlin_sum.tsum_eq]
    exact hlin_sum.summable.tsum_lt_tsum (i := k₀) hle_pt
      (mul_lt_mul_of_pos_left (hstrict _ hne) (barroWeight_pos hR k₀)) hsum_f

end

end TSHTT.FiscalModel
