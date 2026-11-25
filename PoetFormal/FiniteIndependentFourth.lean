import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import PoetFormal.MixingProcess

/-! Exact second/fourth moments for finite independent centered variables.
Used after finite-dimensional marginalization of the infinite path model. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] [Finite Ω] [MeasurableSingletonClass Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem finite_independent_power_product {X Y : Ω → ℝ} (hXY : IndepFun X Y μ) (a b : ℕ) :
    (∫ ω, X ω ^ a * Y ω ^ b ∂μ) = (∫ ω, X ω ^ a ∂μ) * ∫ ω, Y ω ^ b ∂μ := by
  have hi := hXY.comp (φ := fun x : ℝ => x ^ a) (ψ := fun x : ℝ => x ^ b)
    (by fun_prop) (by fun_prop)
  exact hi.integral_fun_mul_eq_mul_integral
    (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable

theorem finite_independent_add_second {X Y : Ω → ℝ} (hXY : IndepFun X Y μ)
    (hX : ∫ ω, X ω ∂μ = 0) (hY : ∫ ω, Y ω ∂μ = 0) :
    (∫ ω, (X ω + Y ω) ^ 2 ∂μ) = (∫ ω, X ω ^ 2 ∂μ) + ∫ ω, Y ω ^ 2 ∂μ := by
  have hc := finite_independent_power_product hXY 1 1
  simp only [pow_one, hX, hY, zero_mul] at hc
  have he : (fun ω => (X ω + Y ω) ^ 2) =
      fun ω => X ω ^ 2 + 2 * (X ω * Y ω) + Y ω ^ 2 := by funext ω; ring
  rw [he]
  simp [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul, hc]

theorem finite_independent_add_fourth {X Y : Ω → ℝ} (hXY : IndepFun X Y μ)
    (hX : ∫ ω, X ω ∂μ = 0) (hY : ∫ ω, Y ω ∂μ = 0) :
    (∫ ω, (X ω + Y ω) ^ 4 ∂μ) = (∫ ω, X ω ^ 4 ∂μ) +
      6 * (∫ ω, X ω ^ 2 ∂μ) * (∫ ω, Y ω ^ 2 ∂μ) + ∫ ω, Y ω ^ 4 ∂μ := by
  have h31 := finite_independent_power_product hXY 3 1
  have h13 := finite_independent_power_product hXY 1 3
  have h22 := finite_independent_power_product hXY 2 2
  simp only [pow_one, hX, hY, zero_mul, mul_zero] at h31 h13
  have he : (fun ω => (X ω + Y ω) ^ 4) = fun ω =>
      X ω ^ 4 + 4 * (X ω ^ 3 * Y ω) + 6 * (X ω ^ 2 * Y ω ^ 2) +
      4 * (X ω * Y ω ^ 3) + Y ω ^ 4 := by funext ω; ring
  rw [he]
  simp only [integral_add Integrable.of_finite Integrable.of_finite, integral_const_mul,
    h31, h13, h22, mul_zero, add_zero]
  ring

theorem finite_independent_sum_moments {ι : Type*} {X : ι → Ω → ℝ}
    (hI : iIndepFun X μ) (h0 : ∀ i, ∫ ω, X i ω ∂μ = 0)
    {v w : ℝ} (h2 : ∀ i, ∫ ω, X i ω ^ 2 ∂μ = v)
    (h4 : ∀ i, ∫ ω, X i ω ^ 4 ∂μ = w) (s : Finset ι) :
    (∫ ω, (∑ i ∈ s, X i ω) ∂μ) = 0 ∧
    (∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ) = (s.card : ℝ) * v ∧
    (∫ ω, (∑ i ∈ s, X i ω) ^ 4 ∂μ) =
      (s.card : ℝ) * w + 3 * s.card * ((s.card : ℝ) - 1) * v ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have hI' : IndepFun (fun ω => ∑ j ∈ s, X j ω) (X i) μ := by
      have h := hI.indepFun_finsetSum_of_notMem (fun j => measurable_of_countable (X j)) hi
      have he : (∑ j ∈ s, X j) = (fun ω => ∑ j ∈ s, X j ω) := by ext ω; simp
      rw [he] at h
      exact h
    have hS2 := finite_independent_add_second hI'.symm (h0 i) ih.1
    have hS4 := finite_independent_add_fourth hI'.symm (h0 i) ih.1
    simp only [Finset.sum_insert hi, Finset.card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    refine ⟨?_, ?_, ?_⟩
    · rw [integral_add Integrable.of_finite Integrable.of_finite, h0, ih.1, zero_add]
    · rw [hS2, h2, ih.2.1]
      ring
    · rw [hS4, h4, h2, ih.2.1, ih.2.2]
      ring

end
end PoetFormal
