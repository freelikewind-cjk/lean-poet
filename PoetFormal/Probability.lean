import PoetFormal.MatrixNorm
import Mathlib.MeasureTheory.Measure.Basic

open scoped BigOperators Matrix.Norms.L2Operator
open MeasureTheory

namespace PoetFormal

/-- A conditional event transfer, not a concentration theorem. No independence is assumed.
The failure of the operator-norm bound is contained in an entrywise failure event. -/
theorem threshold_margin_failure_measure_le
    {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] [DecidableEq ι]
    (μ : Measure Ω) {s : ℝ → ℝ → ℝ} {q Λ m : ℝ} (hs : ThresholdRule s)
    (A : Matrix ι ι ℝ) (Z L : Ω → Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i)
    (hZ : ∀ ω i j, Z ω i j = Z ω j i) (hLs : ∀ ω i j, L ω i j = L ω j i)
    (hΛ : 0 ≤ Λ) (hm0 : 0 ≤ m)
    (hL : ∀ ω i j, 0 ≤ L ω i j) (hLU : ∀ ω i j, L ω i j ≤ Λ)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ i, ∑ j, |A i j| ^ q ≤ m) :
    μ {ω | 3 * (Λ ^ (1 - q) * m) < ‖thresholdMatrix s (L ω) (Z ω) - A‖} ≤
      μ {ω | ∃ i j, L ω i j / 2 < |Z ω i j - A i j|} := by
  apply measure_mono
  intro ω hω
  by_contra hbad
  have he : ∀ i j, |Z ω i j - A i j| ≤ L ω i j / 2 := by
    intro i j
    exact le_of_not_gt fun h => hbad ⟨i, j, h⟩
  exact (not_lt_of_ge (threshold_margin_opNorm_bound hs A (Z ω) (L ω) hA
    (hZ ω) (hLs ω) hΛ hm0 (hL ω) (hLU ω) he hq0 hq1 hm)) hω

end PoetFormal
