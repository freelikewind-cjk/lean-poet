import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric

/-!
# Measurable finite Gram--Schmidt, including dependent inputs

The zero-vector branch uses the total inverse in the usual normalized
Gram--Schmidt definition. No independence or constant-rank premise is needed.
This is a building block for a measurable eigenbasis at repeated eigenvalues.
-/

open MeasureTheory InnerProductSpace
open scoped BigOperators

namespace PoetFormal

variable {Ω E : Type*} [MeasurableSpace Ω]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {m : ℕ}

attribute [local instance] IsWellOrder.toHasWellFounded

theorem gramSchmidt_measurable (f : Ω → Fin m → E)
    (hf : ∀ i, Measurable fun ω => f ω i) (i : Fin m) :
    Measurable fun ω => gramSchmidt ℝ (f ω) i := by
  induction i using (wellFounded_lt : WellFounded ((· < ·) : Fin m → Fin m → Prop)).induction with
  | h i ih =>
    have heq : (fun ω => gramSchmidt ℝ (f ω) i) =
        fun ω => f ω i - ∑ j ∈ Finset.Iio i,
          (inner ℝ (gramSchmidt ℝ (f ω) j) (f ω i) /
            ‖gramSchmidt ℝ (f ω) j‖ ^ 2) • gramSchmidt ℝ (f ω) j := by
      funext ω
      exact eq_sub_of_add_eq (gramSchmidt_def'' ℝ (f ω) i).symm
    rw [heq]
    apply (hf i).sub
    apply Finset.measurable_sum
    intro j hj
    have hgj := ih j (Finset.mem_Iio.mp hj)
    exact ((hgj.inner (hf i)).div (hgj.norm.pow_const 2)).smul hgj

theorem gramSchmidtNormed_measurable (f : Ω → Fin m → E)
    (hf : ∀ i, Measurable fun ω => f ω i) (i : Fin m) :
    Measurable fun ω => gramSchmidtNormed ℝ (f ω) i := by
  have hg := gramSchmidt_measurable f hf i
  exact hg.norm.inv.smul hg

end PoetFormal
