import PoetFormal.EndogenousSpotBreadth
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! Kernel averaging with a rotating common loading. The measure may be a
continuous kernel or the piecewise constant measure on the paper's grid.
The direction bounds concern the actual whitened Frobenius norm. -/

open Finset MeasureTheory
open scoped BigOperators Matrix

namespace PoetFormal.EndogenousSpotKernelRotation

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {a : Ω → ℝ} {p : ℕ}

theorem integral_quadratic (ha : Integrable a μ)
    (ha₂ : Integrable (fun t => a t ^ 2) μ) (c₀ c₁ c₂ : ℝ) :
    (∫ t, (c₀ + c₁ * a t + c₂ * a t ^ 2) ∂μ) =
      c₀ + c₁ * (∫ t, a t ∂μ) + c₂ * (∫ t, a t ^ 2 ∂μ) := by
  have h₁ : Integrable (fun t => c₀ + c₁ * a t) μ :=
    (integrable_const c₀).add (ha.const_mul c₁)
  rw [integral_add h₁ (ha₂.const_mul c₂),
      integral_add (integrable_const c₀) (ha.const_mul c₁)]
  simp [integral_const_mul]

/-- The weight on the secondary outer product is the variance under the kernel. -/
theorem kernel_variance (ha : Integrable a μ) (ha₂ : Integrable (fun t => a t ^ 2) μ) :
    (∫ t, (a t - (∫ x, a x ∂μ)) ^ 2 ∂μ) =
      (∫ t, a t ^ 2 ∂μ) - (∫ t, a t ∂μ) ^ 2 := by
  let m := ∫ t, a t ∂μ
  calc
    _ = ∫ t, (m^2 + (-2*m) * a t + 1 * a t^2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      dsimp only [m]
      ring
    _ = _ := by rw [integral_quadratic ha ha₂]; dsimp [m]; ring

theorem kernel_variance_nonneg (ha : Integrable a μ)
    (ha₂ : Integrable (fun t => a t ^ 2) μ) :
    0 ≤ (∫ t, a t ^ 2 ∂μ) - (∫ t, a t ∂μ) ^ 2 := by
  rw [← kernel_variance ha ha₂]
  exact integral_nonneg (fun _ => sq_nonneg _)

/-- d is the identity matrix entry. The identity holds entry by entry for
arbitrary loading coefficients, including the balanced signs in the model. -/
theorem kernel_covariance_entry (ha : Integrable a μ)
    (ha₂ : Integrable (fun t => a t ^ 2) μ) (sᵢ sⱼ d : ℝ) :
    (∫ t, ((1 + a t * sᵢ) * (1 + a t * sⱼ) + (1 + a t) * d) ∂μ) =
      (1 + (∫ t, a t ∂μ) * sᵢ) * (1 + (∫ t, a t ∂μ) * sⱼ) +
      (1 + (∫ t, a t ∂μ)) * d +
      ((∫ t, a t ^ 2 ∂μ) - (∫ t, a t ∂μ) ^ 2) * sᵢ * sⱼ := by
  calc
    _ = ∫ t, ((1+d) + (sᵢ+sⱼ+d)*a t + (sᵢ*sⱼ)*a t^2) ∂μ := by
      apply integral_congr_ae
      filter_upwards with t
      ring
    _ = _ := by rw [integral_quadratic ha ha₂]; ring

open PoetFormal.EndogenousSpotBreadth

theorem balanced_shift_mean (s : Fin p → ℝ) (hs : ∑ i, s i = 0) (m : ℝ) :
    subsetMean univ (fun i => m * s i) = 0 := by
  simp [subsetMean, ← Finset.mul_sum, hs]

theorem balanced_shift_energy (s : Fin p → ℝ) (hs : ∑ i, s i = 0)
    (hs₂ : ∀ i, s i ^ 2 = 1) (m : ℝ) :
    withinSquares univ (fun i => m * s i) = (p : ℝ) * m ^ 2 := by
  simp [withinSquares, balanced_shift_mean s hs m, mul_pow, hs₂]

/-- A signed rotation visible in the top loading yields a quadratic
relative-error lower bound for every positive-semidefinite residual. -/
theorem balanced_relative_lower (hp : 0 < p) (s u : Fin p → ℝ)
    (hs : ∑ i, s i = 0) (hs₂ : ∀ i, s i ^ 2 = 1) (m : ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (hR : R.PosSemidef) :
    ((max 0 (Real.sqrt ((p : ℝ) * m^2) - ‖WithLp.toLp 2 u‖))^2 - 1) /
        Real.sqrt p ≤
      relativeError (Matrix.vecMulVec (fun i => 1 + m*s i + u i)
        (fun i => 1 + m*s i + u i) + R) := by
  simpa only [balanced_shift_energy s hs hs₂ m] using
    affected_breadth_relative_lower_of_psd hp univ (fun i => m*s i) u 1 R hR

/-- Exact first-order change in a positive-sign diagonal after PCA and shrinkage. -/
theorem positive_diagonal_error (m loadingError residualError : ℝ) :
    (1 + m + loadingError)^2 + (1 + m + residualError) - 2 =
      3*m + m^2 + 2*(1+m)*loadingError + loadingError^2 + residualError := by ring

end
end PoetFormal.EndogenousSpotKernelRotation
