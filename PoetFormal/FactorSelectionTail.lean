import PoetFormal.FactorSelectionBounds
import Mathlib.MeasureTheory.Measure.Real

/-! # Outer-probability decomposition for the actual selected factor count

The four loss events below still need bounds from the original process model.
This theorem neither assumes nor proves the desired asymptotic consistency.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

theorem pcaSelectedCount_error_tail {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] {p T M : ℕ}
    (Y : Ω → Matrix (Fin p) (Fin T) ℝ) (hM : M ≤ T) (k : Fin (M + 1))
    {v V d b g : ℝ} (hv : 0 < v) (hd : 0 ≤ d) (hb : 0 ≤ b) (hg : 0 ≤ g)
    (hsmall : (M : ℝ) * g < d / V) (hlarge : b / v < g) :
    let L := fun ω (j : Fin (M + 1)) =>
      pcaResidualLoss (Y ω) ((Nat.le_of_lt_succ j.isLt).trans hM)
    μ.real {ω | pcaSelectedCount (Y ω) hM g ≠ k} ≤
      (μ.real {ω | ∃ j, L ω j < v} + μ.real {ω | ∃ j, V < L ω j}) +
      (μ.real {ω | ∃ j, j < k ∧ L ω j - L ω k < d} +
        μ.real {ω | ∃ j, k < j ∧ ((j : ℝ) - k) * b < L ω k - L ω j}) := by
  intro L
  let A := {ω | ∃ j, L ω j < v}
  let B := {ω | ∃ j, V < L ω j}
  let C := {ω | ∃ j, j < k ∧ L ω j - L ω k < d}
  let D := {ω | ∃ j, k < j ∧ ((j : ℝ) - k) * b < L ω k - L ω j}
  apply (measureReal_mono (μ := μ) (s₂ := (A ∪ B) ∪ (C ∪ D)) ?_).trans
    ((measureReal_union_le _ _).trans
      (add_le_add (measureReal_union_le _ _) (measureReal_union_le _ _)))
  intro ω hω
  by_contra hbad
  simp only [A, B, C, D, Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists,
    not_and, not_lt] at hbad
  exact hω (pcaSelectedCount_eq_of_loss_gaps (Y ω) hM k hv hd hb hg
    hbad.1.1 hbad.1.2 hbad.2.1 hbad.2.2 hsmall hlarge)

end
end PoetFormal
