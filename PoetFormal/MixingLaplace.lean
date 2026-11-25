import PoetFormal.LaplaceBounds

/-! # Two-block Laplace comparison under strong mixing

This is the alpha-mixing analogue of the decorrelation step in MPR (2009),
Proposition 1, Step 2. Its error retains the exponential envelope and the
t-squared factor. It is not by itself a Bernstein inequality: the recursive
gap construction and truncation schedule must still absorb this error.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
namespace PoetFormal
noncomputable section

variable {Ω : Type*}

theorem exp_sub_one_bound {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {X : Ω → ℝ} {M : ℝ} (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (t : ℝ) :
    ∀ᵐ ω ∂μ, |Real.exp (t * X ω) - 1| ≤ |t| * M * Real.exp (|t| * M) := by
  filter_upwards [hM] with ω hω
  have hx : |t * X ω| ≤ |t| * M := by
    simpa only [abs_mul] using mul_le_mul_of_nonneg_left hω (abs_nonneg t)
  exact (abs_exp_sub_one_le_global _).trans
    (mul_le_mul hx (Real.exp_le_exp.mpr hx) (Real.exp_nonneg _)
      ((abs_nonneg _).trans hx))

theorem block_laplace_mixing_error {m₁ m₂ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {X Y : Ω → ℝ} (hX : Measurable[m₁] X) (hY : Measurable[m₂] Y)
    {M N : ℝ} (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hN : ∀ᵐ ω ∂μ, |Y ω| ≤ N) (t : ℝ) :
    |blockLaplace μ (fun ω => X ω + Y ω) t - blockLaplace μ X t * blockLaplace μ Y t| ≤
      4 * Mixing.alphaMixCoeff μ m₁ m₂ * t ^ 2 * M * N * Real.exp (|t| * (M + N)) := by
  have hXΩ : @Measurable Ω ℝ mΩ _ X := hX.mono h₁ le_rfl
  have hYΩ : @Measurable Ω ℝ mΩ _ Y := hY.mono h₂ le_rfl
  have hx2 := bounded_exp_memLp μ hXΩ hM t 2
  have hy2 := bounded_exp_memLp μ hYΩ hN t 2
  have hc := Mixing.abs_covariance_le_of_bounded h₁ h₂
    (((hX.const_mul t).exp).sub_const 1) (((hY.const_mul t).exp).sub_const 1)
    (exp_sub_one_bound hM t) (exp_sub_one_bound hN t)
  rw [covariance_sub_const_left (hx2.integrable one_le_two),
    covariance_sub_const_right (hy2.integrable one_le_two), covariance_eq_sub hx2 hy2] at hc
  have he : (∫ ω, Real.exp (t * X ω) * Real.exp (t * Y ω) ∂μ) =
      blockLaplace μ (fun ω => X ω + Y ω) t := by
    simp only [blockLaplace, mul_add, Real.exp_add]
  simp only [Pi.mul_apply] at hc
  rw [he] at hc
  change |blockLaplace μ (fun ω => X ω + Y ω) t - blockLaplace μ X t * blockLaplace μ Y t| ≤ _ at hc
  convert hc using 1
  rw [mul_add, Real.exp_add, ← sq_abs t]
  ring

theorem block_logLaplace_mixing_error {m₁ m₂ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {X Y : Ω → ℝ} (hX : Measurable[m₁] X) (hY : Measurable[m₂] Y)
    {M N : ℝ} (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hN : ∀ᵐ ω ∂μ, |Y ω| ≤ N)
    (hX0 : (∫ ω, X ω ∂μ) = 0) (hY0 : (∫ ω, Y ω ∂μ) = 0) (t : ℝ) :
    |blockLogLaplace μ (fun ω => X ω + Y ω) t -
      (blockLogLaplace μ X t + blockLogLaplace μ Y t)| ≤
      4 * Mixing.alphaMixCoeff μ m₁ m₂ * t ^ 2 * M * N * Real.exp (|t| * (M + N)) := by
  have hXΩ : @Measurable Ω ℝ mΩ _ X := hX.mono h₁ le_rfl
  have hYΩ : @Measurable Ω ℝ mΩ _ Y := hY.mono h₂ le_rfl
  have hx := one_le_blockLaplace μ hXΩ hM hX0 t
  have hy := one_le_blockLaplace μ hYΩ hN hY0 t
  have hMN : ∀ᵐ ω ∂μ, |X ω + Y ω| ≤ M + N := by
    filter_upwards [hM, hN] with ω hm hn
    exact (abs_add_le _ _).trans (add_le_add hm hn)
  have hxy0 : (∫ ω, X ω + Y ω ∂μ) = 0 := by
    rw [integral_add ((bounded_memLp μ hXΩ hM 1).integrable le_rfl)
      ((bounded_memLp μ hYΩ hN 1).integrable le_rfl), hX0, hY0, add_zero]
  have hxy := one_le_blockLaplace μ (hXΩ.add hYΩ) hMN hxy0 t
  have hp : 1 ≤ blockLaplace μ X t * blockLaplace μ Y t := one_le_mul_of_one_le_of_one_le hx hy
  have hl := abs_log_sub_log_le_above_one hxy hp
  rw [Real.log_mul (by linarith : blockLaplace μ X t ≠ 0)
    (by linarith : blockLaplace μ Y t ≠ 0)] at hl
  exact hl.trans (block_laplace_mixing_error h₁ h₂ hX hY hM hN t)

section TruncationComparison
variable [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem block_laplace_change_bound {X Y : Ω → ℝ} {M : ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hN : ∀ᵐ ω ∂μ, |Y ω| ≤ M) (t : ℝ) :
    |blockLaplace μ X t - blockLaplace μ Y t| ≤
      |t| * Real.exp (|t| * M) * ∫ ω, |X ω - Y ω| ∂μ := by
  have hx := (bounded_exp_memLp μ hX hM t 1).integrable le_rfl
  have hy := (bounded_exp_memLp μ hY hN t 1).integrable le_rfl
  have hd := (((bounded_memLp μ hX hM 1).integrable le_rfl).sub
    ((bounded_memLp μ hY hN 1).integrable le_rfl)).abs
  have hp : ∀ᵐ ω ∂μ, |Real.exp (t * X ω) - Real.exp (t * Y ω)| ≤
      (|t| * Real.exp (|t| * M)) * |X ω - Y ω| := by
    filter_upwards [hM, hN] with ω hm hn
    have hx' : t * X ω ≤ |t| * M := (le_abs_self _).trans
      (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hm (abs_nonneg t))
    have hy' : t * Y ω ≤ |t| * M := (le_abs_self _).trans
      (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hn (abs_nonneg t))
    have h := abs_exp_sub_exp_le_on hx' hy'
    rw [← mul_sub, abs_mul] at h
    convert h using 1
    ring
  unfold blockLaplace
  rw [← integral_sub hx hy]
  apply abs_integral_le_integral_abs.trans
  have h := integral_mono_ae (hx.sub hy).abs (hd.const_mul _) hp
  simpa only [integral_const_mul, Pi.sub_apply] using h

theorem block_logLaplace_change_bound {X Y : Ω → ℝ} {M : ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hN : ∀ᵐ ω ∂μ, |Y ω| ≤ M)
    (hX0 : (∫ ω, X ω ∂μ) = 0) (hY0 : (∫ ω, Y ω ∂μ) = 0) (t : ℝ) :
    |blockLogLaplace μ X t - blockLogLaplace μ Y t| ≤
      |t| * Real.exp (|t| * M) * ∫ ω, |X ω - Y ω| ∂μ := by
  exact (abs_log_sub_log_le_above_one (one_le_blockLaplace μ hX hM hX0 t)
    (one_le_blockLaplace μ hY hN hY0 t)).trans (block_laplace_change_bound μ hX hY hM hN t)

end TruncationComparison
end
end PoetFormal
