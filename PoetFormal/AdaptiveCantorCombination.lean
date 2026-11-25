import PoetFormal.AdaptiveCantorDecomposition
import PoetFormal.BernsteinCombination

/-! # Combining the actual adaptive decomposition

The source-to-component numerical budgets are deliberately explicit here;
their final geometric schedule and totals have not yet been closed.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [Nonempty ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem dependent_quadratic_window_combination {X : ι → Ω → ℝ} {M σ c : ι → ℝ}
    (hX : ∀ i, Measurable (X i)) (hM : ∀ i, ∀ᵐ ω ∂μ, |X i ω| ≤ M i)
    (hzero : ∀ i, (∫ ω, X i ω ∂μ) = 0)
    (hσ : ∀ i, 0 < σ i) (hc : ∀ i, 0 ≤ c i)
    (hB : ∀ i u, |u| * c i < 1 → blockLogLaplace μ (X i) u ≤ σ i ^ 2 * u ^ 2)
    {t : ℝ} (ht : |t| * ∑ i, c i < 1) :
    blockLogLaplace μ (fun ω => ∑ i, X i ω) t ≤
      (∑ i, σ i) ^ 2 * t ^ 2 / (1 - |t| * ∑ i, c i) := by
  apply dependent_bernstein_combination μ hX hM hzero hσ hc _ ht
  intro i u hu
  apply (hB i u hu).trans
  apply (le_div_iff₀ (by linarith : 0 < 1 - |u| * c i)).mpr
  apply mul_le_of_le_one_right (by positivity)
  linarith [mul_nonneg (abs_nonneg u) (hc i)]

theorem adaptiveCantor_bernstein_combination {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depths : ℕ → ℕ) {M : ℕ → ℝ}
    (hM : ∀ j, 0 ≤ M j) (hmono : Antitone M) (k : ℕ)
    {σ c : AdaptiveCantorIndex k → ℝ} (hσ : ∀ i, 0 < σ i) (hc : ∀ i, 0 ≤ c i)
    (hB : ∀ i u, |u| * c i < 1 →
      blockLogLaplace μ (adaptiveCantorComponent μ X s q depths M k i) u ≤ σ i ^ 2 * u ^ 2)
    {t : ℝ} (ht : |t| * ∑ i, c i < 1) :
    blockLogLaplace μ (clippedFiniteSum μ X (M 0) s) t ≤
      (∑ i, σ i) ^ 2 * t ^ 2 / (1 - |t| * ∑ i, c i) := by
  have h := dependent_quadratic_window_combination μ
    (adaptiveCantorComponent_measurable μ hX s q depths M k)
    (fun i => .of_forall (adaptiveCantorComponent_abs_le μ X s q depths hM hmono k i))
    (adaptiveCantorComponent_integral_zero μ hX s q depths hM hmono k) hσ hc hB ht
  rwa [adaptiveCantorComponent_sum μ hq0 hq1] at h

end
end PoetFormal
