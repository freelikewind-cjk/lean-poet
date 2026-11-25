import PoetFormal.Concentration
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

noncomputable section
namespace PoetFormal

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
/-- A Gaussian law supplies the mean assumption, including variance zero. -/
theorem gaussian_mean_zero {X : Ω → ℝ} {v : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) : ∫ ω, X ω ∂μ = 0 := by
  rw [hX.integral_eq, integral_id_gaussianReal]

omit [IsProbabilityMeasure μ] in
/-- A variance upper bound gives a common Gaussian MGF bound. -/
theorem gaussian_subGaussian {X : Ω → ℝ} {v V : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (hv : v ≤ V) :
    HasSubgaussianMGF X V μ where
  integrable_exp_mul t := by
    simpa [Function.comp_def] using
      hX.integrable_comp (integrable_exp_mul_gaussianReal t)
  mgf_le t := by
    rw [mgf_gaussianReal hX]
    simp only [zero_mul, zero_add]
    apply exp_le_exp.mpr
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hv) (sq_nonneg t)) (by norm_num)

/-- Uniform variance bounds imply the exponential-square condition used by the
covariance proof. Positive V avoids division by zero; individual v may be zero. -/
theorem gaussian_psi2 {X : Ω → ℝ} {v V : ℝ≥0}
    (hX : HasLaw X (gaussianReal 0 v) μ) (hV : 0 < V) (hv : v ≤ V) :
    HasOrliczPsi2Bound X μ (2 * sqrt (2 * (V : ℝ))) := by
  have hVr : (0 : ℝ) < V := by exact_mod_cast hV
  have hsg := gaussian_subGaussian hX hv
  apply hasOrliczPsi2Bound_of_measure_abs_ge_le hX.aemeasurable
    (sqrt_pos.mpr (by positivity))
  intro t ht
  have he : {ω | t ≤ |X ω|} = {ω | t ≤ X ω} ∪ {ω | t ≤ -X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [he]
  calc
    _ ≤ μ.real {ω | t ≤ X ω} + μ.real {ω | t ≤ -X ω} := measureReal_union_le _ _
    _ ≤ exp (-t ^ 2 / (2 * (V : ℝ))) + exp (-t ^ 2 / (2 * (V : ℝ))) :=
      add_le_add (hsg.measure_ge_le ht) (hsg.neg.measure_ge_le ht)
    _ = 2 * exp (-t ^ 2 / sqrt (2 * (V : ℝ)) ^ 2) := by
      rw [sq_sqrt (by positivity)]
      ring

/-- A genuine jointly Gaussian vector supplies all coordinate exponential
moments. This step does not assume its coordinates are independent. -/
theorem gaussian_vector_psi2 {p : ℕ} {Y : Ω → Fin p → ℝ} {V : ℝ≥0}
    (hY : HasGaussianLaw Y μ) (hV : 0 < V)
    (hmean : ∀ i, ∫ ω, Y ω i ∂μ = 0)
    (hvar : ∀ i, variance (fun ω => Y ω i) μ ≤ (V : ℝ)) (i : Fin p) :
    HasOrliczPsi2Bound (fun ω => Y ω i) μ (2 * sqrt (2 * (V : ℝ))) := by
  have hg : HasGaussianLaw (fun ω => Y ω i) μ := hY.eval i
  have hlaw : HasLaw (fun ω => Y ω i)
      (gaussianReal 0 (variance (fun ω => Y ω i) μ).toNNReal) μ := by
    refine ⟨hg.aemeasurable, ?_⟩
    simpa [hmean i] using hg.map_eq_gaussianReal
  apply gaussian_psi2 hlaw hV
  apply NNReal.coe_le_coe.mp
  simpa only [Real.coe_toNNReal _ (variance_nonneg _ _)] using hvar i

end PoetFormal
