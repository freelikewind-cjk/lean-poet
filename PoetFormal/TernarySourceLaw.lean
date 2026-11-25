import PoetFormal.MixingProcess
import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-! A bounded, centered, variance-one scalar law with nonconstant square.
The atom at zero permits the original prefactor-one marginal tail condition.
This is one building block of a source instance, not a complete POET model. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PoetFormal.TernarySourceLaw
noncomputable section

def law : Measure (Fin 8) := Measure.uniformOfFinset Finset.univ

instance : IsProbabilityMeasure law := ⟨by
  simp [law, Measure.uniformOfFinset_apply, ENNReal.div_self]⟩

def value (i : Fin 8) : ℝ := if i = 0 then -2 else if i = 1 then 2 else 0

theorem value_measurable : Measurable value := measurable_of_countable value

theorem value_bound (i : Fin 8) : |value i| ≤ 2 := by
  fin_cases i <;> norm_num [value]

theorem integral_formula (g : Fin 8 → ℝ) : ∫ i, g i ∂law = (∑ i, g i) / 8 := by
  rw [integral_fintype Integrable.of_finite]
  simp only [law, Measure.real, Measure.uniformOfFinset_apply_singleton,
    Finset.mem_univ, ite_true, Finset.card_univ, Fintype.card_fin]
  norm_num [ENNReal.toReal_inv, smul_eq_mul]
  rw [← Finset.mul_sum]
  ring

theorem mean_zero : ∫ i, value i ∂law = 0 := by
  rw [integral_formula]
  norm_num [Fin.sum_univ_succ, value]

theorem second_moment : ∫ i, value i ^ 2 ∂law = 1 := by
  rw [integral_formula]
  norm_num [Fin.sum_univ_succ, value]

theorem fourth_moment : ∫ i, value i ^ 4 ∂law = 4 := by
  rw [integral_formula]
  norm_num [Fin.sum_univ_succ, value]

theorem centered_square_second : ∫ i, (value i ^ 2 - 1) ^ 2 ∂law = 3 := by
  rw [integral_formula]
  norm_num [Fin.sum_univ_succ, value]

theorem centered_square_fourth : ∫ i, (value i ^ 2 - 1) ^ 4 ∂law = 21 := by
  rw [integral_formula]
  norm_num [Fin.sum_univ_succ, value]

theorem tail_bound (x : ℝ) (hx : 0 < x) :
    law {i | x < |value i|} ≤ ENNReal.ofReal (Real.exp (-(x / 4) ^ (1 : ℝ))) := by
  by_cases h2 : 2 ≤ x
  · have he : {i | x < |value i|} = ∅ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (value_bound i).trans h2
    rw [he, measure_empty]
    exact zero_le
  · have he : {i | x < |value i|} = ({0, 1} : Set (Fin 8)) := by
      ext i
      fin_cases i <;> simp [value] <;> linarith
    rw [he]
    have hp : law ({0, 1} : Set (Fin 8)) = ENNReal.ofReal (1 / 4 : ℝ) := by
      have hc : (Finset.univ.filter fun i : Fin 8 => i = 0 ∨ i = 1).card = 2 := by decide
      norm_num [law, Measure.uniformOfFinset_apply, hc, ENNReal.ofReal_div_of_pos]
      apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
      norm_num [ENNReal.toReal_div]
    rw [hp]
    apply ENNReal.ofReal_le_ofReal
    rw [Real.rpow_one]
    have ht := Real.add_one_le_exp (-(x / 4))
    linarith

end
end PoetFormal.TernarySourceLaw
