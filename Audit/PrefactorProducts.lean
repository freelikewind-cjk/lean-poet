import PoetFormal.SourceProductRates

open PoetFormal MeasureTheory
open scoped ENNReal

namespace PrefactorProductExample
noncomputable section

theorem unit_prefactor (c r : ℝ) : prefactorTailL4 1 c r = tailL4Budget c r := by
  simp [prefactorTailL4, tailL4Budget]

theorem original_growth_margin :
    poetProductTailExponent 1 1 = 1 / 9 ∧ poetDimensionExponent 1 1 1 = 2 / 13 ∧
    2 * (1 + 1 / poetProductTailExponent 1 1 + 1) * (poetDimensionExponent 1 1 1 / 6) = 22 / 39 := by
  norm_num [poetProductTailExponent, poetDimensionExponent]

theorem direct_multiplier : outerBlockMultiplier 1 1 = 4 := by norm_num [outerBlockMultiplier]

theorem all_positive_source_exponents {ru rf rm : ℝ} (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) :
    (4 * poetProductTailExponent ru rf ≤ ru ∧ 4 * poetProductTailExponent ru rf ≤ rf) ∧
    2 * (1 + rm / poetProductTailExponent ru rf + rm) * (poetDimensionExponent ru rf rm / 6) < rm :=
  ⟨poet_product_exponent_four_le hu hf, prefactor_poet_growth_margin hu hf hm⟩

def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac 1)
instance : IsProbabilityMeasure law := ⟨by norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

theorem integral_law (f : ℝ → ℝ) : ∫ ω, f ω ∂law = (f 0 + f 1) / 2 := by
  rw [law, integral_smul_measure, integral_add_measure
    (integrable_dirac (by finiteness)) (integrable_dirac (by finiteness))]
  simp only [integral_dirac, smul_eq_mul]
  norm_num
  ring

def coin (ω : ℝ) : ℝ := if ω ≤ 0 then 0 else 1
theorem coin_measurable : Measurable coin :=
  Measurable.ite measurableSet_Iic measurable_const measurable_const

theorem coin_marginal_tail (s : ℝ) (hs : 0 < s) :
    law {ω | s < |coin ω|} ≤ ENNReal.ofReal (Real.exp (-Real.log 2 * s ^ (2 : ℝ))) := by
  by_cases hsmall : s < 1
  · have hevent : law {ω | s < |coin ω|} = 1 / 2 := by
      norm_num [law, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply, Set.indicator_apply,
        coin, hsmall, hs.not_gt]
    rw [hevent]
    have hp : s ^ (2 : ℝ) ≤ 1 := by
      rw [Real.rpow_two]
      nlinarith
    have he : (1 / 2 : ℝ) = Real.exp (-Real.log 2) := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have hlog : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
    have ht : (1 / 2 : ℝ) ≤ Real.exp (-Real.log 2 * s ^ (2 : ℝ)) := by
      rw [he]
      apply Real.exp_le_exp.mpr
      nlinarith only [mul_nonneg hlog (sub_nonneg.mpr hp)]
    simpa using ENNReal.ofReal_le_ofReal ht
  · have hempty : {ω | s < |coin ω|} = ∅ := by
      ext ω
      by_cases hω : ω ≤ 0 <;> simp [coin, hω, hsmall, hs.not_gt]
    rw [hempty, measure_empty]
    exact bot_le

-- Both factors are exactly the same random variable: no coordinate independence.
theorem dependent_centered_product_tail (s : ℝ) (hs : 0 < s) :
    law {ω | s < |coin ω * coin ω - ∫ w, coin w * coin w ∂law|} ≤
      ENNReal.ofReal (productTailPrefactor (Real.log 2) (Real.log 2) 1 *
        Real.exp (-productTailCoefficient (Real.log 2) (Real.log 2) 1 * s)) := by
  have h := centered_product_from_marginal_tails coin_measurable coin_measurable
    (Real.log_pos (by norm_num : (1 : ℝ) < 2)) (Real.log_pos (by norm_num : (1 : ℝ) < 2))
    (p := 1) (by norm_num) (by norm_num) (by norm_num) coin_marginal_tail coin_marginal_tail s hs
  simpa only [productTailPrefactor, productTailCoefficient, Real.rpow_one] using h

theorem centered_coin_small_threshold :
    law {ω | (1 / 4 : ℝ) < |coin ω * coin ω - ∫ w, coin w * coin w ∂law|} = 1 := by
  rw [integral_law]
  norm_num [law, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply,
    Set.indicator_apply, coin, ← two_mul, ENNReal.mul_inv_cancel]

theorem prefactor_one_is_impossible {c r : ℝ} (hc : 0 < c) :
    ¬ law {ω | (1 / 4 : ℝ) < |coin ω * coin ω - ∫ w, coin w * coin w ∂law|} ≤
      ENNReal.ofReal (Real.exp (-c * (1 / 4 : ℝ) ^ r)) := by
  rw [centered_coin_small_threshold, not_le]
  apply ENNReal.ofReal_lt_one.mpr
  apply Real.exp_lt_one_iff.mpr
  have hp : 0 < (1 / 4 : ℝ) ^ r := Real.rpow_pos_of_pos (by norm_num) _
  nlinarith only [mul_pos hc hp]

theorem empty_coordinate_loss (cx cy p c r : ℝ) (b : ℕ) :
    (0 : ℝ≥0∞) * b * ENNReal.ofReal (productConfidenceFailure cx cy p c r 1) = 0 := by simp

theorem square_and_rectangular_counts (cx cy p c r : ℝ) :
    (3 : ℝ≥0∞) * 5 * ENNReal.ofReal
      (productConfidenceFailure cx cy p c r (4 * productLogMultiplier cx cy p c r * Real.log 5)) ≤
      ENNReal.ofReal ((44 + productTailPrefactor cx cy p) / 25) := by
  convert product_log_union_loss cx cy p c r (a := 3) (b := 5) (d := 5)
    (by norm_num) (by norm_num) (by norm_num)
  norm_num

theorem all_three_source_rates {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (E n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Filter.Tendsto p Filter.atTop Filter.atTop) (hT : Filter.Tendsto T Filter.atTop Filter.atTop)
    (hgrowth : Asymptotics.IsLittleO Filter.atTop (fun n => Real.log (p n))
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryBigO μ (fun n => sampleProductError (μ n) (G n).Z (G n).f (G n).f (T n))
        (fun n => 1 / Real.sqrt (T n : ℝ)) ∧
    UniformEntryBigO μ (fun n => sampleProductError (μ n) (G n).Z (G n).u (G n).u (T n))
        (fun n => Real.sqrt (Real.log (p n) / T n)) ∧
    UniformEntryBigO μ (fun n ω => Matrix.of fun i j =>
      (∑ t : Fin (T n), (G n).f i ((G n).Z (t : ℤ) ω) * (G n).u j ((G n).Z (t : ℤ) ω)) / T n)
        (fun n => Real.sqrt (Real.log (p n) / T n)) :=
  ⟨FixedFactorSource.factor_products_uniform_isBigO μ G,
    FixedFactorSource.residual_products_uniform_isBigO μ G hp hT hgrowth,
    FixedFactorSource.raw_cross_products_uniform_isBigO μ G hp hT hgrowth⟩

end
end PrefactorProductExample

#print axioms PrefactorProductExample.unit_prefactor
#print axioms PrefactorProductExample.original_growth_margin
#print axioms PrefactorProductExample.direct_multiplier
#print axioms PrefactorProductExample.all_positive_source_exponents
#print axioms PrefactorProductExample.integral_law
#print axioms PrefactorProductExample.coin_measurable
#print axioms PrefactorProductExample.coin_marginal_tail
#print axioms PrefactorProductExample.dependent_centered_product_tail
#print axioms PrefactorProductExample.centered_coin_small_threshold
#print axioms PrefactorProductExample.prefactor_one_is_impossible
#print axioms PrefactorProductExample.empty_coordinate_loss
#print axioms PrefactorProductExample.square_and_rectangular_counts
#print axioms PrefactorProductExample.all_three_source_rates
#print axioms PoetFormal.prefactorTailL4_nonneg
#print axioms PoetFormal.fourth_moment_of_prefactor_tail
#print axioms PoetFormal.memLp_four_of_prefactor_tail
#print axioms PoetFormal.tail_abs_integral_of_prefactor_tail
#print axioms PoetFormal.clip_original_L1_of_prefactor_tail
#print axioms PoetFormal.clip_mean_bias_of_prefactor_tail
#print axioms PoetFormal.original_block_tail_of_prefactor_clipped
#print axioms PoetFormal.prefactorVarianceBudget_pos
#print axioms PoetFormal.prefactor_clipped_block_logLaplace
#print axioms PoetFormal.prefactor_clipped_outer_tail
#print axioms PoetFormal.prefactor_original_outer_tail
#print axioms PoetFormal.prefactor_outer_envelope
#print axioms PoetFormal.prefactor_confidence_at_block
#print axioms PoetFormal.prefactor_confidence_tail
#print axioms PoetFormal.poet_product_exponent_four_le
#print axioms PoetFormal.prefactor_poet_growth_margin
#print axioms PoetFormal.prefactor_poet_block_gate
#print axioms PoetFormal.prefactor_poet_confidence_eventually
#print axioms PoetFormal.prefactor_tail_weaken
#print axioms PoetFormal.product_prefactor_tail
#print axioms PoetFormal.prefactor_tail_mean_bound
#print axioms PoetFormal.centered_prefactor_tail
#print axioms PoetFormal.centered_product_from_marginal_tails
#print axioms PoetFormal.productTailCoefficient_pos
#print axioms PoetFormal.productTailPrefactor_pos
#print axioms PoetFormal.product_process_mean_shift
#print axioms PoetFormal.centered_product_process_tail
#print axioms PoetFormal.centered_product_sum_confidence
#print axioms PoetFormal.productConfidenceScale_pos
#print axioms PoetFormal.productConfidenceFailure_pos
#print axioms PoetFormal.centeredProductProcess_sum_eq
#print axioms PoetFormal.sampleProductError_uniform_confidence
#print axioms PoetFormal.sampleProductError_poet_confidence_eventually
#print axioms PoetFormal.productLogMultiplier_one_le
#print axioms PoetFormal.productConfidenceFailure_log
#print axioms PoetFormal.product_log_union_loss
#print axioms PoetFormal.product_log_radius
#print axioms PoetFormal.sampleProductError_log_confidence_eventually
#print axioms PoetFormal.uniformEntryBigO_of_log_confidence
#print axioms PoetFormal.matrix_entry_abs_le_frobenius
#print axioms PoetFormal.FixedFactorSource.cross_sample_product_error_eq
#print axioms PoetFormal.FixedFactorSource.factor_products_uniform_isBigO
#print axioms PoetFormal.FixedFactorSource.residual_products_uniform_isBigO
#print axioms PoetFormal.FixedFactorSource.cross_products_uniform_isBigO
#print axioms PoetFormal.FixedFactorSource.raw_cross_products_uniform_isBigO
