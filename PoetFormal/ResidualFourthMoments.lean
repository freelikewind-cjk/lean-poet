import PoetFormal.SelectedResidualCovariance
import Mathlib.Probability.Moments.Variance

/-! # Fourth residual moments and product variances from source tails

Squaring each coordinate halves its tail exponent. The existing conservative
product exponent has enough margin to retain the original POET growth.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology BigOperators Matrix
namespace PoetFormal
noncomputable section

def FactorSourceParameters.residualFourth (S : FactorSourceParameters) : ℝ :=
  tailFourthBudget (S.bu ^ S.ru)⁻¹ S.ru

theorem FactorSourceParameters.residualFourth_nonneg (S : FactorSourceParameters) :
    0 ≤ S.residualFourth := tailFourthBudget_nonneg _ _

namespace FixedFactorSource
section Definition
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

def residualFourthError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : Matrix (Fin p) (Fin p) ℝ :=
  sampleProductError μ G.Z (fun i x => G.u i x ^ 2) (fun i x => G.u i x ^ 2) T ω

def residualProductVariance (G : FixedFactorSource Ω E μ p T K S) (i j : Fin p) : ℝ :=
  ProbabilityTheory.variance (fun ω => G.u i (G.Z 0 ω) * G.u j (G.Z 0 ω)) μ

omit [IsProbabilityMeasure μ] in
theorem residual_fourth_moment (G : FixedFactorSource Ω E μ p T K S) (i : Fin p) (t : ℤ) :
    Integrable (fun ω => G.u i (G.Z t ω) ^ 4) μ ∧
      (∫ ω, G.u i (G.Z t ω) ^ 4 ∂μ) ≤ S.residualFourth :=
  fourth_moment_of_source_tail ((G.measurable_u i).comp (G.measurable_Z t)) S.hbu S.hru (G.residual_tail i t)

omit [IsProbabilityMeasure μ] in
theorem residual_product_memLp_two (G : FixedFactorSource Ω E μ p T K S) (i j : Fin p) (t : ℤ) :
    MemLp (fun ω => G.u i (G.Z t ω) * G.u j (G.Z t ω)) 2 μ := by
  have hi := (memLp_four_of_source_tail ((G.measurable_u i).comp (G.measurable_Z t))
    S.hbu S.hru (G.residual_tail i t)).1
  have hj := (memLp_four_of_source_tail ((G.measurable_u j).comp (G.measurable_Z t))
    S.hbu S.hru (G.residual_tail j t)).1
  have : ENNReal.HolderTriple 4 4 2 :=
    ENNReal.HolderTriple.of_toReal ⟨by norm_num, by norm_num, by norm_num⟩
  exact hi.mul hj

theorem residual_product_variance_eq (G : FixedFactorSource Ω E μ p T K S) (i j : Fin p) :
    G.residualProductVariance i j =
      (∫ ω, G.u i (G.Z 0 ω) ^ 2 * G.u j (G.Z 0 ω) ^ 2 ∂μ) -
        processPopulationSecondMoment μ G.Z G.u i j ^ 2 := by
  rw [residualProductVariance,ProbabilityTheory.variance_eq_sub (G.residual_product_memLp_two i j 0)]
  simp only [Pi.pow_apply,mul_pow,processPopulationSecondMoment,Matrix.of_apply]

theorem residual_product_variance_bounds (G : FixedFactorSource Ω E μ p T K S) (i j : Fin p) :
    0 ≤ G.residualProductVariance i j ∧ G.residualProductVariance i j ≤ 2 * S.residualFourth := by
  refine ⟨ProbabilityTheory.variance_nonneg _ _, ?_⟩
  have hi := G.residual_fourth_moment i 0
  have hj := G.residual_fourth_moment j 0
  have hprod := (G.residual_product_memLp_two i j 0).integrable_sq
  have hbound : (∫ ω, G.u i (G.Z 0 ω) ^ 2 * G.u j (G.Z 0 ω) ^ 2 ∂μ) ≤ 2 * S.residualFourth := by
    have h := integral_mono hprod (hi.1.add hj.1) (fun ω =>
      show (G.u i (G.Z 0 ω) * G.u j (G.Z 0 ω)) ^ 2 ≤
        G.u i (G.Z 0 ω) ^ 4 + G.u j (G.Z 0 ω) ^ 4 by
          nlinarith [sq_nonneg (G.u i (G.Z 0 ω) ^ 2 - G.u j (G.Z 0 ω) ^ 2),
            sq_nonneg (G.u i (G.Z 0 ω) ^ 2),sq_nonneg (G.u j (G.Z 0 ω) ^ 2)])
    simp only [Pi.add_apply] at h
    rw [integral_add hi.1 hj.1] at h
    simp only [mul_pow] at h
    linarith [hi.2,hj.2]
  rw [G.residual_product_variance_eq]
  linarith [sq_nonneg (processPopulationSecondMoment μ G.Z G.u i j)]

theorem residualFourthError_eq (G : FixedFactorSource Ω E μ p T K S)
    (ω : Ω) (i j : Fin p) : G.residualFourthError ω i j =
    (∑ t : Fin T, G.residuals ω i t ^ 2 * G.residuals ω j t ^ 2) / (T : ℝ) -
      ∫ w, G.u i (G.Z 0 w) ^ 2 * G.u j (G.Z 0 w) ^ 2 ∂μ := by
  exact sampleProductError_eq μ G.Z _ _ G.stationary G.measurable_Z
    (fun i => (G.measurable_u i).pow_const 2) (fun i => (G.measurable_u i).pow_const 2) G.hT ω i j

theorem residual_sample_fourth_bound (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    (h : ∀ i j, |G.residualFourthError ω i j| ≤ 1) (i : Fin p) :
    (∑ t : Fin T, G.residuals ω i t ^ 4) / (T : ℝ) ≤ S.residualFourth + 1 := by
  have hi := h i i
  rw [G.residualFourthError_eq] at hi
  have he (x : ℝ) : x ^ 2 * x ^ 2 = x ^ 4 := by ring
  simp only [he] at hi
  linarith [(abs_le.mp hi).2,(G.residual_fourth_moment i 0).2]

end Definition

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem residual_fourth_products_uniform_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryBigO μ (fun n => (G n).residualFourthError)
      (fun n => Real.sqrt (Real.log (p n) / T n)) := by
  let ct := (S.bu ^ S.ru)⁻¹
  let rt := poetProductTailExponent S.ru S.rf
  have hct : 0 < ct := inv_pos.mpr (Real.rpow_pos_of_pos S.hbu _)
  have hex : 2 * rt ≤ S.ru / 2 := by
    have h := (poet_product_exponent_four_le S.hru S.hrf).1
    change 4 * rt ≤ S.ru at h
    linarith
  have ht := sampleProductError_log_confidence_eventually μ (fun n => (G n).Z)
    (fun n i x => (G n).u i x ^ 2) (fun n i x => (G n).u i x ^ 2)
    (fun n => (G n).stationary) (fun n => (G n).measurable_Z)
    (fun n i => ((G n).measurable_u i).pow_const 2) (fun n i => ((G n).measurable_u i).pow_const 2)
    hct hct S.hru S.hrf S.hr S.hc hex hex
    (fun n i z => square_exp_tail (source_tail_to_exp_tail S.hbu ((G n).residual_tail i z)))
    (fun n i z => square_exp_tail (source_tail_to_exp_tail S.hbu ((G n).residual_tail i z)))
    (fun n => (G n).mixing) hT hp (Eventually.of_forall fun _ => le_rfl)
    (Eventually.of_forall fun _ => le_rfl) hgrowth
  have hB : 0 < productLogMultiplier ct ct rt S.c S.r :=
    lt_of_lt_of_le (by norm_num) (productLogMultiplier_one_le _ _ _ _ _)
  have hC := productConfidenceScale_pos ct ct rt
  have hK := productTailPrefactor_pos ct ct rt
  exact uniformEntryBigO_of_log_confidence μ _ hp (mul_pos hC (by positivity))
    (by linarith : 0 ≤ 44 + productTailPrefactor ct ct rt) ht

theorem residual_fourth_error_tendsto_zero
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | ∃ i j, ε < |(G n).residualFourthError ω i j|}) atTop (𝓝 0) :=
  uniformEntryBigO_tendsto_zero μ _ _ (residual_fourth_products_uniform_isBigO μ G hp hT hgrowth)
    (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth) hε

end FixedFactorSource
end
end PoetFormal
