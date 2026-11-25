import PoetFormal.TernarySourceLaw
import PoetFormal.FiniteIndependentFourth

/-! Finite spatial marginals for a concrete one-factor source model. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PoetFormal.TernaryVectorLaw
noncomputable section

abbrev Vector (p : ℕ) := Fin p → Fin 8
def law (p : ℕ) : Measure (Vector p) := Measure.pi fun _ => TernarySourceLaw.law
instance (p : ℕ) : IsProbabilityMeasure (law p) := by unfold law; infer_instance

def value {p : ℕ} (i : Fin p) (x : Vector p) : ℝ := TernarySourceLaw.value (x i)

theorem integral_eval (p : ℕ) (i : Fin p) (g : Fin 8 → ℝ) :
    (∫ x, g (x i) ∂law p) = ∫ a, g a ∂TernarySourceLaw.law := by
  have he := (measurePreserving_eval (fun _ : Fin p => TernarySourceLaw.law) i).map_eq
  rw [← he]
  exact (integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable).symm

theorem independent (p : ℕ) : iIndepFun (fun i : Fin p => value i) (law p) :=
  iIndepFun_pi (fun _ => TernarySourceLaw.value_measurable.aemeasurable)

theorem mean_zero (p : ℕ) (i : Fin p) : ∫ x, value i x ∂law p = 0 := by
  change (∫ x, TernarySourceLaw.value (x i) ∂law p) = 0
  rw [integral_eval p i TernarySourceLaw.value, TernarySourceLaw.mean_zero]

theorem coordinate_second (p : ℕ) (i : Fin p) : ∫ x, value i x ^ 2 ∂law p = 1 := by
  change (∫ x, TernarySourceLaw.value (x i) ^ 2 ∂law p) = 1
  rw [integral_eval p i (fun a => TernarySourceLaw.value a ^ 2), TernarySourceLaw.second_moment]

theorem covariance (p : ℕ) (i j : Fin p) :
    (∫ x, value i x * value j x ∂law p) = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simpa only [ite_true, ← pow_two] using coordinate_second p i
  · rw [ite_eq_right h, ((independent p).indepFun h).integral_fun_mul_eq_mul_integral
      (measurable_of_countable _).aestronglyMeasurable (measurable_of_countable _).aestronglyMeasurable,
      mean_zero, zero_mul]

theorem sum_fourth (p : ℕ) :
    (∫ x, (∑ i, value i x) ^ 4 ∂law p) = 3 * (p : ℝ) ^ 2 + p := by
  have h := finite_independent_sum_moments (independent p) (mean_zero p)
    (coordinate_second p) (w := 4) (fun i => by
      change (∫ x, TernarySourceLaw.value (x i) ^ 4 ∂law p) = 4
      rw [integral_eval p i (fun a => TernarySourceLaw.value a ^ 4),
        TernarySourceLaw.fourth_moment]) Finset.univ
  simpa only [Finset.card_univ, Fintype.card_fin, one_pow, mul_one,
    show (p : ℝ) * 4 + 3 * p * (p - 1) = 3 * (p : ℝ) ^ 2 + p by ring] using h.2.2

theorem square_fluctuation_fourth (p : ℕ) :
    (∫ x, (∑ i, (value i x ^ 2 - 1)) ^ 4 ∂law p) = 27 * (p : ℝ) ^ 2 - 6 * p := by
  have hI : iIndepFun (fun i : Fin p => fun x : Vector p => value i x ^ 2 - 1) (law p) :=
    (independent p).comp (fun _ => fun y : ℝ => y ^ 2 - 1) (by fun_prop)
  have h0 : ∀ i : Fin p, (∫ x, (value i x ^ 2 - 1) ∂law p) = 0 := by
    intro i
    rw [integral_sub Integrable.of_finite (integrable_const _), coordinate_second, integral_const]
    simp
  have h2 : ∀ i : Fin p, (∫ x, (value i x ^ 2 - 1) ^ 2 ∂law p) = 3 := by
    intro i
    change (∫ x, (TernarySourceLaw.value (x i) ^ 2 - 1) ^ 2 ∂law p) = 3
    rw [integral_eval p i (fun a => (TernarySourceLaw.value a ^ 2 - 1) ^ 2),
      TernarySourceLaw.centered_square_second]
  have h4 : ∀ i : Fin p, (∫ x, (value i x ^ 2 - 1) ^ 4 ∂law p) = 21 := by
    intro i
    change (∫ x, (TernarySourceLaw.value (x i) ^ 2 - 1) ^ 4 ∂law p) = 21
    rw [integral_eval p i (fun a => (TernarySourceLaw.value a ^ 2 - 1) ^ 4),
      TernarySourceLaw.centered_square_fourth]
  have h := (finite_independent_sum_moments hI h0 h2 h4 Finset.univ).2.2
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  ring

theorem coordinate_tail (p : ℕ) (i : Fin p) (z : ℝ) (hz : 0 < z) :
    (law p) {x | z < |value i x|} ≤ ENNReal.ofReal (Real.exp (-(z / 4) ^ (1 : ℝ))) := by
  have he := (measurePreserving_eval (fun _ : Fin p => TernarySourceLaw.law) i).map_eq
  have hs : MeasurableSet {a : Fin 8 | z < |TernarySourceLaw.value a|} := Set.to_countable _ |>.measurableSet
  have hm := congrArg (fun ν : Measure (Fin 8) => ν {a | z < |TernarySourceLaw.value a|}) he
  rw [Measure.map_apply (measurable_pi_apply i) hs] at hm
  change (law p) {x | z < |TernarySourceLaw.value (x i)|} ≤ _
  rw [show (law p) {x | z < |TernarySourceLaw.value (x i)|} =
      TernarySourceLaw.law {a | z < |TernarySourceLaw.value a|} from hm]
  exact TernarySourceLaw.tail_bound z hz

theorem product_variance (p : ℕ) (i j : Fin p) :
    variance (fun x => value i x * value j x) (law p) = if i = j then 3 else 1 := by
  rw [variance_eq_integral (measurable_of_countable _).aemeasurable, covariance]
  by_cases h : i = j
  · subst j
    simp only [ite_true, ← pow_two]
    exact (integral_eval p i (fun a => (TernarySourceLaw.value a ^ 2 - 1) ^ 2)).trans
      TernarySourceLaw.centered_square_second
  · simp only [ite_eq_right h, sub_zero, mul_pow]
    rw [finite_independent_power_product ((independent p).indepFun h) 2 2,
      coordinate_second, coordinate_second, mul_one]

end
end PoetFormal.TernaryVectorLaw
