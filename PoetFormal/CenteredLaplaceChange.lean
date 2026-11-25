import PoetFormal.MixingLaplace
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # Quadratic change bound for centered Laplace transforms

Subtract the linear part before comparing exponentials. Its expectation
vanishes for centered variables, so the resulting error retains a t² factor
even for arbitrarily small t. No lower bound on |t| is needed.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

theorem abs_exp_remainder_sub_le {x y B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) :
    |Real.exp x - Real.exp y - (x - y)| ≤ B * Real.exp B * |x - y| := by
  have hd (z : ℝ) (_hz : z ∈ Set.Icc (-B) B) :
      HasDerivWithinAt (fun u => Real.exp u - u) (Real.exp z - 1) (Set.Icc (-B) B) z :=
    ((Real.hasDerivAt_exp z).sub (hasDerivAt_id z)).hasDerivWithinAt
  have hb (z : ℝ) (hz : z ∈ Set.Icc (-B) B) : ‖Real.exp z - 1‖ ≤ B * Real.exp B := by
    have ha : |z| ≤ B := abs_le.mpr hz
    rw [Real.norm_eq_abs]
    exact (abs_exp_sub_one_le_global z).trans
      (mul_le_mul ha (Real.exp_le_exp.mpr ha) (Real.exp_nonneg _) ((abs_nonneg z).trans ha))
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc (-B) B)
    (abs_le.mp hy) (abs_le.mp hx)
  simp only [Real.norm_eq_abs] at h
  convert h using 1
  congr 1
  ring

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem centered_block_laplace_change_bound {X Y : Ω → ℝ} {M : ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hN : ∀ᵐ ω ∂μ, |Y ω| ≤ M)
    (hX0 : (∫ ω, X ω ∂μ) = 0) (hY0 : (∫ ω, Y ω ∂μ) = 0) (t : ℝ) :
    |blockLaplace μ X t - blockLaplace μ Y t| ≤
      t ^ 2 * M * Real.exp (|t| * M) * ∫ ω, |X ω - Y ω| ∂μ := by
  have hx := (bounded_exp_memLp μ hX hM t 1).integrable le_rfl
  have hy := (bounded_exp_memLp μ hY hN t 1).integrable le_rfl
  have hXi := (bounded_memLp μ hX hM 1).integrable le_rfl
  have hYi := (bounded_memLp μ hY hN 1).integrable le_rfl
  have hdiff : Integrable (fun ω => X ω - Y ω) μ := hXi.sub hYi
  have hlin := hdiff.const_mul t
  have hExpDiff : Integrable (fun ω => Real.exp (t * X ω) - Real.exp (t * Y ω)) μ := hx.sub hy
  have hrem : Integrable (fun ω =>
      Real.exp (t * X ω) - Real.exp (t * Y ω) - t * (X ω - Y ω)) μ :=
    (hx.sub hy).sub hlin
  have he : (∫ ω, Real.exp (t * X ω) - Real.exp (t * Y ω) - t * (X ω - Y ω) ∂μ) =
      blockLaplace μ X t - blockLaplace μ Y t := by
    rw [integral_sub hExpDiff hlin, integral_sub hx hy, integral_const_mul,
      integral_sub hXi hYi, hX0, hY0]
    simp only [sub_self, mul_zero, sub_zero, blockLaplace]
  have hp : ∀ᵐ ω ∂μ,
      |Real.exp (t * X ω) - Real.exp (t * Y ω) - t * (X ω - Y ω)| ≤
        (t ^ 2 * M * Real.exp (|t| * M)) * |X ω - Y ω| := by
    filter_upwards [hM, hN] with ω hm hn
    have hx' : |t * X ω| ≤ |t| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hm (abs_nonneg t)
    have hy' : |t * Y ω| ≤ |t| * M := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hn (abs_nonneg t)
    have h := abs_exp_remainder_sub_le hx' hy'
    rw [← mul_sub, abs_mul] at h
    convert h using 1
    rw [← sq_abs t]
    ring
  rw [← he]
  apply abs_integral_le_integral_abs.trans
  have h := integral_mono_ae hrem.abs (hdiff.abs.const_mul _) hp
  simpa only [integral_const_mul] using h

theorem centered_block_logLaplace_change_bound {X Y : Ω → ℝ} {M : ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hN : ∀ᵐ ω ∂μ, |Y ω| ≤ M)
    (hX0 : (∫ ω, X ω ∂μ) = 0) (hY0 : (∫ ω, Y ω ∂μ) = 0) (t : ℝ) :
    |blockLogLaplace μ X t - blockLogLaplace μ Y t| ≤
      t ^ 2 * M * Real.exp (|t| * M) * ∫ ω, |X ω - Y ω| ∂μ := by
  exact (abs_log_sub_log_le_above_one (one_le_blockLaplace μ hX hM hX0 t)
    (one_le_blockLaplace μ hY hN hY0 t)).trans
    (centered_block_laplace_change_bound μ hX hY hM hN hX0 hY0 t)

end
end PoetFormal
