import PoetFormal.TernaryVectorLaw

/-! The two-time spatial fourth moment for independent source rows. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PoetFormal.TernaryPairLaw
noncomputable section

def law : Measure (Fin 8 × Fin 8) := TernarySourceLaw.law.prod TernarySourceLaw.law
instance : IsProbabilityMeasure law := by unfold law; infer_instance
def value (a : Fin 8 × Fin 8) : ℝ := TernarySourceLaw.value a.1 * TernarySourceLaw.value a.2

theorem moment (k : ℕ) :
    (∫ a, value a ^ k ∂law) = (∫ a, TernarySourceLaw.value a ^ k ∂TernarySourceLaw.law) ^ 2 := by
  simp only [law, value, mul_pow]
  rw [integral_prod_mul (fun a => TernarySourceLaw.value a ^ k)
    (fun a => TernarySourceLaw.value a ^ k)]
  ring

theorem mean_zero : ∫ a, value a ∂law = 0 := by
  simpa [TernarySourceLaw.mean_zero] using moment 1

theorem second_moment : ∫ a, value a ^ 2 ∂law = 1 := by
  rw [moment, TernarySourceLaw.second_moment]
  norm_num

theorem fourth_moment : ∫ a, value a ^ 4 ∂law = 16 := by
  rw [moment, TernarySourceLaw.fourth_moment]
  norm_num

def vectorLaw (p : ℕ) : Measure (Fin p → Fin 8 × Fin 8) := Measure.pi fun _ => law
instance (p : ℕ) : IsProbabilityMeasure (vectorLaw p) := by unfold vectorLaw; infer_instance

theorem integral_eval (p : ℕ) (i : Fin p) (g : Fin 8 × Fin 8 → ℝ) :
    (∫ x, g (x i) ∂vectorLaw p) = ∫ a, g a ∂law := by
  have he := (measurePreserving_eval (fun _ : Fin p => law) i).map_eq
  rw [← he]
  exact (integral_map (measurable_pi_apply i).aemeasurable
    (measurable_of_countable g).aestronglyMeasurable).symm

theorem vector_sum_fourth (p : ℕ) :
    (∫ x, (∑ i, value (x i)) ^ 4 ∂vectorLaw p) = 3 * (p : ℝ) ^ 2 + 13 * p := by
  have hI : iIndepFun (fun i : Fin p => fun x : Fin p → Fin 8 × Fin 8 => value (x i))
      (vectorLaw p) := iIndepFun_pi (fun _ => (measurable_of_countable value).aemeasurable)
  have h0 : ∀ i : Fin p, (∫ x, value (x i) ∂vectorLaw p) = 0 := fun i =>
    (integral_eval p i value).trans mean_zero
  have h2 : ∀ i : Fin p, (∫ x, value (x i) ^ 2 ∂vectorLaw p) = 1 := fun i =>
    (integral_eval p i (fun a => value a ^ 2)).trans second_moment
  have h4 : ∀ i : Fin p, (∫ x, value (x i) ^ 4 ∂vectorLaw p) = 16 := fun i =>
    (integral_eval p i (fun a => value a ^ 4)).trans fourth_moment
  have h := (finite_independent_sum_moments hI h0 h2 h4 Finset.univ).2.2
  simp only [Finset.card_univ, Fintype.card_fin] at h
  rw [h]
  ring

theorem cross_sum_fourth (p : ℕ) :
    (∫ z : TernaryVectorLaw.Vector p × TernaryVectorLaw.Vector p,
      (∑ i, TernaryVectorLaw.value i z.1 * TernaryVectorLaw.value i z.2) ^ 4
      ∂(TernaryVectorLaw.law p).prod (TernaryVectorLaw.law p)) = 3 * (p : ℝ) ^ 2 + 13 * p := by
  have hm := measurePreserving_arrowProdEquivProdArrow (Fin 8) (Fin 8) (Fin p)
    (fun _ => TernarySourceLaw.law) (fun _ => TernarySourceLaw.law)
  have he := hm.integral_comp' (fun z =>
    (∑ i, TernaryVectorLaw.value i z.1 * TernaryVectorLaw.value i z.2) ^ 4)
  exact he.symm.trans (vector_sum_fourth p)

end
end PoetFormal.TernaryPairLaw
