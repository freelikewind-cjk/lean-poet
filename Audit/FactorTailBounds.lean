import PoetFormal.FactorTailBounds

open MeasureTheory PoetFormal
open scoped BigOperators ENNReal

#print axioms tailFourthBudget_integrable
#print axioms fourth_moment_of_exp_tail
#print axioms memLp_four_of_exp_tail
#print axioms source_tail_to_exp_tail
#print axioms fourth_moment_of_source_tail
#print axioms memLp_four_of_source_tail
#print axioms temporal_covariance_sum_of_source
#print axioms pca_temporal_bound_of_source
#print axioms euclidean_norm_four_le
#print axioms factor_fourth_moment_of_source
#print axioms pca_factor_cross_tails_of_source

-- An exact numerical check of the integration constant, independent of the
-- layer-cake proof: 4 integral x^3 exp(-x) = 4 Gamma(4) = 24.
theorem tailFourthBudget_one_one : tailFourthBudget 1 1 = 24 := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi
    (a := 4) (r := 1) (by norm_num) (by norm_num)
  norm_num only [show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_ofNat, neg_mul,
    one_mul, one_div, inv_one, Real.one_rpow, mul_one] at h
  have hg : Real.Gamma (4 : ℝ) = 6 := by
    convert Real.Gamma_nat_eq_factorial 3 using 1 <;> norm_num
  unfold tailFourthBudget
  simp only [Real.rpow_one, neg_mul, one_mul, mul_assoc]
  rw [integral_const_mul, h, hg]
  norm_num

-- The original tail assumption permits exponents below one.
example : IntegrableOn (fun s : ℝ => 4 * s ^ 3 * Real.exp (-2 * s ^ (1 / 3 : ℝ)))
    (Set.Ioi 0) := tailFourthBudget_integrable (by norm_num) (by norm_num)

namespace TailAtomExample
noncomputable section

-- A nonzero random variable with an atom at zero. This example validates
-- the marginal-tail interface only, not the full temporal mixing model.
def law : Measure ℝ := (1 / 2 : ℝ≥0∞) • (Measure.dirac 0 + Measure.dirac (Real.log 2))

instance : IsProbabilityMeasure law := ⟨by
  norm_num [law, ← two_mul, ENNReal.mul_inv_cancel]⟩

theorem tail : ∀ x : ℝ, 0 < x → law {ω | x < |ω|} ≤
    ENNReal.ofReal (Real.exp (-(x / 1) ^ (1 : ℝ))) := by
  intro x hx
  have hl : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  by_cases hxl : x < Real.log 2
  · have hm : law {ω | x < |ω|} = (1 / 2 : ℝ≥0∞) := by
      simp [law, Measure.smul_apply, Measure.add_apply,
        not_lt.mpr hx.le, abs_of_pos hl, hxl]
    rw [hm]
    have he : (1 / 2 : ℝ) ≤ Real.exp (-x) := by
      calc
        _ = Real.exp (-Real.log 2) := by rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
        _ ≤ _ := Real.exp_le_exp.mpr (neg_le_neg hxl.le)
    simpa using ENNReal.ofReal_le_ofReal he
  · simp [law, Measure.smul_apply, Measure.add_apply,
      not_lt.mpr hx.le, abs_of_pos hl, hxl]

theorem fourth_moment : Integrable (fun ω : ℝ => ω ^ 4) law ∧
    (∫ ω : ℝ, ω ^ 4 ∂law) ≤ 24 := by
  simpa [tailFourthBudget_one_one] using
    fourth_moment_of_source_tail (μ := law) measurable_id (by norm_num) (by norm_num) tail

#print axioms fourth_moment

-- Both coordinates are the very same random variable. The vector-moment
-- theorem must therefore work with perfect coordinate dependence.
def correlatedFactors (ω : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun _ => ω)

theorem correlated_factor_moment :
    Integrable (fun ω => ‖correlatedFactors ω‖ ^ 4) law ∧
      (∫ ω, ‖correlatedFactors ω‖ ^ 4 ∂law) ≤ 96 := by
  have hm : Measurable correlatedFactors :=
    (PiLp.continuous_toLp 2 (fun _ : Fin 2 => ℝ)).measurable.comp
      (Measurable.of_eval fun _ => measurable_id)
  have ht : ∀ i : Fin 2, ∀ x : ℝ, 0 < x → law {ω | x < |correlatedFactors ω i|} ≤
      ENNReal.ofReal (Real.exp (-(x / 1) ^ (1 : ℝ))) := by
    intro i
    exact tail
  have h := factor_fourth_moment_of_source law correlatedFactors hm (by norm_num) (by norm_num) ht
  norm_num [tailFourthBudget_one_one] at h
  exact h

#print axioms correlated_factor_moment

end
end TailAtomExample
