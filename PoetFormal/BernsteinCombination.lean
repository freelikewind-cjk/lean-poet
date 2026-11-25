import PoetFormal.WeightedLaplace

/-! # Bernstein-shaped combination for arbitrary dependent centered blocks

The variance amplitudes add before squaring; scale constants add linearly.
Time-dependent positive weights prove this without independence and without
replacing the variance amplitude sum by the number of blocks.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {ι : Type*} [Fintype ι] [Nonempty ι]

def bernsteinCombinationWeight (σ c : ι → ℝ) (t : ℝ) (i : ι) : ℝ :=
  (σ i / ∑ j, σ j) * (1 - |t| * ∑ j, c j) + |t| * c i

theorem bernstein_amplitude_sum_pos {σ : ι → ℝ} (hσ : ∀ i, 0 < σ i) :
    0 < ∑ i, σ i := Finset.sum_pos (fun i _ => hσ i) Finset.univ_nonempty

theorem bernsteinCombinationWeight_pos {σ c : ι → ℝ} (hσ : ∀ i, 0 < σ i)
    (hc : ∀ i, 0 ≤ c i) {t : ℝ} (ht : |t| * ∑ i, c i < 1) (i : ι) :
    0 < bernsteinCombinationWeight σ c t i := by
  unfold bernsteinCombinationWeight
  exact add_pos_of_pos_of_nonneg
    (mul_pos (div_pos (hσ i) (bernstein_amplitude_sum_pos hσ)) (by linarith))
    (mul_nonneg (abs_nonneg t) (hc i))

theorem bernsteinCombinationWeight_sum {σ c : ι → ℝ} (hσ : ∀ i, 0 < σ i) (t : ℝ) :
    ∑ i, bernsteinCombinationWeight σ c t i = 1 := by
  have hS := bernstein_amplitude_sum_pos hσ
  unfold bernsteinCombinationWeight
  simp_rw [div_eq_mul_inv]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum,
    mul_inv_cancel₀ hS.ne', one_mul]
  ring

theorem bernsteinCombinationWeight_scaled_window {σ c : ι → ℝ}
    (hσ : ∀ i, 0 < σ i) (hc : ∀ i, 0 ≤ c i) {t : ℝ}
    (ht : |t| * ∑ i, c i < 1) (i : ι) :
    |t / bernsteinCombinationWeight σ c t i| * c i < 1 := by
  have hw := bernsteinCombinationWeight_pos hσ hc ht i
  rw [abs_div, abs_of_pos hw, div_mul_eq_mul_div, div_lt_one hw]
  unfold bernsteinCombinationWeight
  have h := mul_pos (div_pos (hσ i) (bernstein_amplitude_sum_pos hσ)) (by linarith : 0 < 1 - |t| * ∑ j, c j)
  linarith

theorem bernsteinCombinationWeight_term {σ c : ι → ℝ}
    (hσ : ∀ i, 0 < σ i) (hc : ∀ i, 0 ≤ c i) {t : ℝ}
    (ht : |t| * ∑ i, c i < 1) (i : ι) :
    bernsteinCombinationWeight σ c t i *
        (σ i ^ 2 * (t / bernsteinCombinationWeight σ c t i) ^ 2 /
          (1 - |t / bernsteinCombinationWeight σ c t i| * c i)) =
      σ i * (∑ j, σ j) * t ^ 2 / (1 - |t| * ∑ j, c j) := by
  let S := ∑ j, σ j
  let D := 1 - |t| * ∑ j, c j
  let w := bernsteinCombinationWeight σ c t i
  have hS : 0 < S := bernstein_amplitude_sum_pos hσ
  have hD : 0 < D := by dsimp [D]; linarith
  have hw : 0 < w := bernsteinCombinationWeight_pos hσ hc ht i
  have he : 1 - |t / w| * c i = (σ i / S * D) / w := by
    rw [abs_div, abs_of_pos hw]
    apply (eq_div_iff hw.ne').mpr
    have hcancel : (|t| / w * c i) * w = |t| * c i := by field_simp [hw.ne']
    rw [sub_mul, one_mul, hcancel]
    dsimp only [w, bernsteinCombinationWeight, S, D]
    ring
  change w * (σ i ^ 2 * (t / w) ^ 2 / (1 - |t / w| * c i)) = σ i * S * t ^ 2 / D
  rw [he]
  field_simp [hw.ne', hS.ne', hD.ne', (hσ i).ne']

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem dependent_bernstein_combination {X : ι → Ω → ℝ} {M σ c : ι → ℝ}
    (hX : ∀ i, Measurable (X i)) (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M i)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hσ : ∀ i, 0 < σ i) (hc : ∀ i, 0 ≤ c i)
    (hB : ∀ i u, |u| * c i < 1 → blockLogLaplace μ (X i) u ≤
      σ i ^ 2 * u ^ 2 / (1 - |u| * c i)) {t : ℝ} (ht : |t| * ∑ i, c i < 1) :
    blockLogLaplace μ (fun ω => ∑ i, X i ω) t ≤
      (∑ i, σ i) ^ 2 * t ^ 2 / (1 - |t| * ∑ i, c i) := by
  have h := weighted_block_logLaplace_bound μ hX hM hzero
    (bernsteinCombinationWeight_pos hσ hc ht) (bernsteinCombinationWeight_sum hσ t) t
    (fun i => hB i _ (bernsteinCombinationWeight_scaled_window hσ hc ht i))
  simp_rw [bernsteinCombinationWeight_term hσ hc ht] at h
  convert h using 1
  simp only [div_eq_mul_inv]
  rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul]
  ring

end
end PoetFormal
