import PoetFormal.CantorStoppingSchedule
import PoetFormal.AdaptiveCantorDecomposition

/-! # Actual clipping levels through the automatically chosen stopping time

Freeze the clipping level after stopping, so the sequence supplied to the
finite adaptive decomposition is globally positive and antitone.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def stoppedCantorClipLevel {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (r rt : ℝ) (j : ℕ) : ℝ :=
  let k := min j (scaledCantorStop hq0 hq1 s hB)
  geometricCantorClipLevel q r rt (scaledCantorRemainder s q B (by omega) k).card
    (scaledCantorDepths s q B (by omega) k) 0

theorem stoppedCantorClipLevel_eq {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (r rt : ℝ)
    {j : ℕ} (hj : j ≤ scaledCantorStop hq0 hq1 s hB) :
    stoppedCantorClipLevel hq0 hq1 s hB r rt j =
      geometricCantorClipLevel q r rt (scaledCantorRemainder s q B (by omega) j).card
        (scaledCantorDepths s q B (by omega) j) 0 := by
  simp only [stoppedCantorClipLevel, min_eq_left hj]

theorem stoppedCantorClipLevel_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (r rt : ℝ) (j : ℕ) :
    0 < stoppedCantorClipLevel hq0 hq1 s hB r rt j :=
  geometricCantorClipLevel_pos hq0 hq1 r rt _ _ 0

theorem stoppedCantorClipLevel_antitone {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hr : 0 < r) (hrt : 0 < rt) :
    Antitone (stoppedCantorClipLevel hq0 hq1 s hB r rt) := by
  apply antitone_nat_of_succ_le
  intro j
  by_cases hj : j < scaledCantorStop hq0 hq1 s hB
  · rw [stoppedCantorClipLevel_eq hq0 hq1 s hB r rt (by omega),
      stoppedCantorClipLevel_eq hq0 hq1 s hB r rt hj.le,
      scaledCantorRemainder_eq, scaledCantorRemainder_eq]
    exact cantorRemainder_root_clip_step hq0 hq1 hr hrt s _ j
      (scaledCantorStop_budget hq0 hq1 s hB hj)
  · simp only [stoppedCantorClipLevel, min_eq_right (show scaledCantorStop hq0 hq1 s hB ≤ j by omega),
      min_eq_right (show scaledCantorStop hq0 hq1 s hB ≤ j + 1 by omega), le_refl]

theorem stoppedCantorClipLevel_previous_bound {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hr : 0 < r) (hrt : 0 < rt)
    (hscale : 4 ≤ cantorGapScale q * B) {j : ℕ} (hj : j < scaledCantorStop hq0 hq1 s hB) :
    stoppedCantorClipLevel hq0 hq1 s hB r rt j ≤
      (1 + 4 * ((scaledCantorRemainder s q B (by omega) (j + 1)).card : ℝ)) ^ (r / rt) := by
  rw [stoppedCantorClipLevel_eq hq0 hq1 s hB r rt hj.le]
  exact geometricCantorClipLevel_previous_bound hq0 hq1 hr hrt _
    (cantorDepthAtScale_pos (by omega) (scaledCantorStop_before hq0 hq1 s hB hj))
    (scaledCantorStop_baseline hq0 hq1 s hB hscale hj)

theorem stoppedCantorClipLevel_tail_lower {q rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) {r : ℝ} (hr : 0 < r) (hrt : 0 < rt)
    {j : ℕ} (hj : j ≤ scaledCantorStop hq0 hq1 s hB) :
    (1 + cantorGapScale q * (scaledCantorRemainder s q B (by omega) j).card) ^ r ≤
      (stoppedCantorClipLevel hq0 hq1 s hB r rt j) ^ rt := by
  rw [stoppedCantorClipLevel_eq hq0 hq1 s hB r rt hj,
    geometricCantorClipLevel_tail_power hq0 hq1 hrt]
  apply Real.rpow_le_rpow
  · have hs := (cantorGapScale_pos hq1).le
    positivity
  · exact add_le_add (le_refl _) (cantorGapTarget_root_bounds hq1 _ _).1
  · exact hr.le

theorem stoppedCantorClipLevel_terminal_bound {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hr : 0 < r) (hrt : 0 < rt) :
    stoppedCantorClipLevel hq0 hq1 s hB r rt (scaledCantorStop hq0 hq1 s hB) ≤
      (1 + 2 * cantorGapScale q * B) ^ (r / rt) := by
  rw [stoppedCantorClipLevel_eq hq0 hq1 s hB r rt le_rfl]
  apply Real.rpow_le_rpow
  · linarith [cantorGapTarget_nonneg hq0 hq1
      (scaledCantorRemainder s q B (by omega) (scaledCantorStop hq0 hq1 s hB)).card
      (scaledCantorDepths s q B (by omega) (scaledCantorStop hq0 hq1 s hB)) 0]
  · have hu := (cantorGapTarget_root_bounds hq1
      (scaledCantorRemainder s q B (by omega) (scaledCantorStop hq0 hq1 s hB)).card
      (scaledCantorDepths s q B (by omega) (scaledCantorStop hq0 hq1 s hB))).2
    have hn : ((scaledCantorRemainder s q B (by omega) (scaledCantorStop hq0 hq1 s hB)).card : ℝ) ≤ B := by
      exact_mod_cast scaledCantorStop_spec hq0 hq1 s hB
    have hm := mul_le_mul_of_nonneg_left hn (show 0 ≤ 2 * cantorGapScale q by
      have := (cantorGapScale_pos hq1).le; positivity)
    linarith
  · exact (div_pos hr hrt).le

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)

theorem stoppedCantor_sum {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (X : ℤ → Ω → ℝ) (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (r rt : ℝ) (ω : Ω) :
    let depths := scaledCantorDepths s q B (by omega)
    let M := stoppedCantorClipLevel hq0 hq1 s hB r rt
    let k := scaledCantorStop hq0 hq1 s hB
    clippedFiniteSum μ X (M 0) s ω =
      (∑ j ∈ Finset.range k, adaptiveCantorPiece μ X s q depths M j ω) +
      (∑ j ∈ Finset.range k, adaptiveCantorChange μ X s q depths M j ω) +
      adaptiveCantorTerminal μ X s q depths M k ω :=
  adaptiveCantor_sum μ hq0 hq1 X s _ _ _ ω

end
end PoetFormal
