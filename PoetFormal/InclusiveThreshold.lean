import PoetFormal.MatrixNorm

open scoped BigOperators Matrix.Norms.L2Operator

noncomputable section
namespace PoetFormal

/-- Bickel–Levina's printed convention retains entries equal to the threshold. -/
def inclusiveHardThreshold (l z : ℝ) : ℝ := if l ≤ |z| then z else 0

theorem inclusiveHardThreshold_deviation {l z : ℝ} (hl : 0 ≤ l) :
    |inclusiveHardThreshold l z - z| ≤ l := by
  unfold inclusiveHardThreshold
  split_ifs with h
  · simpa using hl
  · simpa using (le_of_lt (lt_of_not_ge h))

theorem inclusive_threshold_entry_bound {l z a q : ℝ} (hl : 0 ≤ l)
    (he : |z - a| ≤ l / 2) (hq0 : 0 < q) (hq1 : q < 1) :
    |inclusiveHardThreshold l z - a| ≤ 3 * (l ^ (1 - q) * |a| ^ q) := by
  have herr : |inclusiveHardThreshold l z - a| ≤ l + l / 2 :=
    (abs_sub_le _ _ _).trans (add_le_add (inclusiveHardThreshold_deviation hl) he)
  have ha : |inclusiveHardThreshold l z - a| ≤ 3 * |a| := by
    unfold inclusiveHardThreshold
    split_ifs with hz
    · have hza : |z| ≤ |z - a| + |a| := by
        simpa only [sub_zero] using abs_sub_le z a 0
      nlinarith [abs_nonneg a]
    · simpa using (show |a| ≤ 3 * |a| by nlinarith [abs_nonneg a])
  by_cases hsmall : |a| ≤ l
  · exact ha.trans (mul_le_mul_of_nonneg_left
      (small_entry_bound (abs_nonneg a) hsmall hq1.le) (by norm_num))
  · have h3 : |inclusiveHardThreshold l z - a| ≤ 3 * l := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_left
      (large_entry_bound hl (le_of_not_ge hsmall) hq0.le) (by norm_num))

theorem inclusive_threshold_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Z : Matrix ι ι ℝ) {l q m : ℝ} (hl : 0 ≤ l)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (he : ∀ i j, |Z i j - A i j| ≤ l / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hm0 : 0 ≤ m)
    (hm : ∀ i, ∑ j, |A i j| ^ q ≤ m) :
    ‖thresholdMatrix inclusiveHardThreshold (fun _ _ => l) Z - A‖ ≤
      3 * (l ^ (1 - q) * m) := by
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    simp only [Matrix.sub_apply, thresholdMatrix_symmetric inclusiveHardThreshold
      (fun _ _ => l) Z (fun _ _ => rfl) hZ i j, hA i j]
  · intro i
    calc
      _ ≤ ∑ j, 3 * (l ^ (1 - q) * |A i j| ^ q) :=
        Finset.sum_le_sum fun j _ => inclusive_threshold_entry_bound hl (he i j) hq0 hq1
      _ = 3 * (l ^ (1 - q) * ∑ j, |A i j| ^ q) := by simp only [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hm i) (Real.rpow_nonneg hl _)) (by norm_num)

theorem inclusive_threshold_exact_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A Z : Matrix ι ι ℝ) {l : ℝ} {k : ℕ} (hl : 0 ≤ l)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (he : ∀ i j, |Z i j - A i j| ≤ l / 2)
    (hk : ∀ i, (Finset.univ.filter fun j => A i j ≠ 0).card ≤ k) :
    ‖thresholdMatrix inclusiveHardThreshold (fun _ _ => l) Z - A‖ ≤ 2 * k * l := by
  classical
  have hentry (i j : ι) : |inclusiveHardThreshold l (Z i j) - A i j| ≤
      if A i j ≠ 0 then 2 * l else 0 := by
    have herr := (abs_sub_le (inclusiveHardThreshold l (Z i j)) (Z i j) (A i j)).trans
      (add_le_add (inclusiveHardThreshold_deviation hl) (he i j))
    by_cases ha : A i j = 0
    · have hz : |Z i j| ≤ l / 2 := by simpa [ha] using he i j
      by_cases hkeep : l ≤ |Z i j|
      · have hz0 : Z i j = 0 := abs_eq_zero.mp (by linarith [abs_nonneg (Z i j)])
        simp [inclusiveHardThreshold, ha, hz0]
      · simp [inclusiveHardThreshold, ha, hkeep]
    · simp only [ha, ne_eq, not_false_eq_true, ite_true]
      linarith
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    simp only [Matrix.sub_apply, thresholdMatrix_symmetric inclusiveHardThreshold
      (fun _ _ => l) Z (fun _ _ => rfl) hZ i j, hA i j]
  · intro i
    calc
      _ ≤ ∑ j, if A i j ≠ 0 then 2 * l else 0 := Finset.sum_le_sum fun j _ => hentry i j
      _ = (Finset.univ.filter fun j => A i j ≠ 0).card * (2 * l) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ (k : ℝ) * (2 * l) := by gcongr; exact_mod_cast hk i
      _ = _ := by ring

end PoetFormal
