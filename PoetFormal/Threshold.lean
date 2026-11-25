import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace PoetFormal

/-- Threshold rules used by the deterministic core. These are hypotheses,
not new logical axioms. -/
structure ThresholdRule (s : ℝ → ℝ → ℝ) : Prop where
  zero_of_le : ∀ {l z : ℝ}, 0 ≤ l → |z| ≤ l → s l z = 0
  deviation : ∀ {l z : ℝ}, 0 ≤ l → |s l z - z| ≤ l

/-- Cai--Liu's extra stability condition, needed without a strict error margin. -/
structure StableThresholdRule (s : ℝ → ℝ → ℝ) (c : ℝ) : Prop
    extends ThresholdRule s where
  c_nonneg : 0 ≤ c
  stable : ∀ {l z a : ℝ}, 0 ≤ l → |z - a| ≤ l → |s l z| ≤ c * |a|

noncomputable def thresholdMatrix {ι : Type*}
    (s : ℝ → ℝ → ℝ) (L Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => s (L i j) (Z i j)

lemma threshold_error_le {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s)
    {l z a : ℝ} (hl : 0 ≤ l) (he : |z - a| ≤ l) :
    |s l z - a| ≤ 2 * l := by
  calc
    |s l z - a| ≤ |s l z - z| + |z - a| := abs_sub_le _ _ _
    _ ≤ l + l := add_le_add (hs.deviation hl) he
    _ = 2 * l := by ring

lemma threshold_zero_of_true_zero {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s)
    {l z : ℝ} (hl : 0 ≤ l) (he : |z - 0| ≤ l) : s l z = 0 :=
  hs.zero_of_le hl (by simpa using he)

/-- Exact row sparsity is a support cardinality, never an expression involving 0^0. -/
theorem threshold_exact_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s)
    (A Z L : Matrix ι ι ℝ) (i : ι) {Λ : ℝ} {k : ℕ}
    (hΛ : 0 ≤ Λ) (hL : ∀ j, 0 ≤ L i j) (hLU : ∀ j, L i j ≤ Λ)
    (he : ∀ j, |Z i j - A i j| ≤ L i j)
    (hk : (Finset.univ.filter fun j => A i j ≠ 0).card ≤ k) :
    ∑ j, |thresholdMatrix s L Z i j - A i j| ≤ 2 * (k : ℝ) * Λ := by
  classical
  let S := Finset.univ.filter fun j => A i j ≠ 0
  have hz : ∀ j ∈ Finset.univ, j ∉ S →
      |thresholdMatrix s L Z i j - A i j| = 0 := by
    intro j hj hjS
    have ha : A i j = 0 := by
      by_contra hn
      exact hjS (Finset.mem_filter.mpr ⟨hj, hn⟩)
    have hs0 := threshold_zero_of_true_zero hs (hL j) (by simpa [ha] using he j)
    simp [thresholdMatrix, ha, hs0]
  calc
    ∑ j, |thresholdMatrix s L Z i j - A i j| =
        ∑ j ∈ S, |thresholdMatrix s L Z i j - A i j| :=
      (Finset.sum_subset (Finset.filter_subset _ _) hz).symm
    _ ≤ ∑ _j ∈ S, 2 * Λ := by
      apply Finset.sum_le_sum
      intro j _
      exact (threshold_error_le hs (hL j) (he j)).trans (by linarith [hLU j])
    _ = (S.card : ℝ) * (2 * Λ) := by simp
    _ ≤ (k : ℝ) * (2 * Λ) := by
      apply mul_le_mul_of_nonneg_right
      · exact_mod_cast hk
      · positivity
    _ = 2 * (k : ℝ) * Λ := by ring

lemma rpow_split {x : ℝ} (hx : 0 ≤ x) (q : ℝ) :
    x ^ q * x ^ (1 - q) = x := by
  rw [← Real.rpow_add' hx (by ring_nf; norm_num), show q + (1 - q) = 1 by ring,
    Real.rpow_one]

lemma small_entry_bound {x l q : ℝ} (hx : 0 ≤ x) (hxl : x ≤ l)
    (hq : q ≤ 1) : x ≤ l ^ (1 - q) * x ^ q := by
  calc
    x = x ^ q * x ^ (1 - q) := (rpow_split hx q).symm
    _ ≤ x ^ q * l ^ (1 - q) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hxl (sub_nonneg.mpr hq)) (Real.rpow_nonneg hx q)
    _ = l ^ (1 - q) * x ^ q := mul_comm _ _

lemma large_entry_bound {x l q : ℝ} (hl : 0 ≤ l) (hlx : l ≤ x)
    (hq : 0 ≤ q) : l ≤ l ^ (1 - q) * x ^ q := by
  calc
    l = l ^ (1 - q) * l ^ q := by rw [mul_comm]; exact (rpow_split hl q).symm
    _ ≤ l ^ (1 - q) * x ^ q := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hl hlx hq) (Real.rpow_nonneg hl (1 - q))

/-- Weighted scalar core, with the explicit constant max(c+1,2). -/
theorem threshold_weighted_entry_bound {s : ℝ → ℝ → ℝ} {c : ℝ}
    (hs : StableThresholdRule s c) {l z a q : ℝ}
    (hl : 0 ≤ l) (he : |z - a| ≤ l) (hq0 : 0 < q) (hq1 : q < 1) :
    |s l z - a| ≤ max (c + 1) 2 * (l ^ (1 - q) * |a| ^ q) := by
  have hp : 0 ≤ l ^ (1 - q) * |a| ^ q := mul_nonneg
    (Real.rpow_nonneg hl _) (Real.rpow_nonneg (abs_nonneg a) _)
  by_cases hsmall : |a| ≤ l
  · have herr : |s l z - a| ≤ (c + 1) * |a| := by
      calc
        |s l z - a| ≤ |s l z| + |a| := abs_sub _ _
        _ ≤ c * |a| + |a| := add_le_add (hs.stable hl he) le_rfl
        _ = (c + 1) * |a| := by ring
    exact herr.trans ((mul_le_mul_of_nonneg_left
      (small_entry_bound (abs_nonneg a) hsmall hq1.le) (by linarith [hs.c_nonneg])).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))
  · exact (threshold_error_le hs.toThresholdRule hl he).trans
      ((mul_le_mul_of_nonneg_left (large_entry_bound hl (le_of_not_ge hsmall) hq0.le)
        (by norm_num)).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hp))

/-- The weighted row bound keeps entry-dependent thresholds visible. -/
theorem threshold_weighted_row_bound {ι : Type*} [Fintype ι]
    {s : ℝ → ℝ → ℝ} {c q : ℝ} (hs : StableThresholdRule s c)
    (A Z L : Matrix ι ι ℝ) (i : ι)
    (hL : ∀ j, 0 ≤ L i j) (he : ∀ j, |Z i j - A i j| ≤ L i j)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ j, |thresholdMatrix s L Z i j - A i j| ≤
      max (c + 1) 2 * ∑ j, (L i j) ^ (1 - q) * |A i j| ^ q := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => threshold_weighted_entry_bound hs (hL j) (he j) hq0 hq1

theorem threshold_uniform_row_bound {ι : Type*} [Fintype ι]
    {s : ℝ → ℝ → ℝ} {c q Λ m : ℝ} (hs : StableThresholdRule s c)
    (A Z L : Matrix ι ι ℝ) (i : ι)
    (hΛ : 0 ≤ Λ) (hL : ∀ j, 0 ≤ L i j) (hLU : ∀ j, L i j ≤ Λ)
    (he : ∀ j, |Z i j - A i j| ≤ L i j)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : ∑ j, |A i j| ^ q ≤ m) :
    ∑ j, |thresholdMatrix s L Z i j - A i j| ≤
      max (c + 1) 2 * (Λ ^ (1 - q) * m) := by
  have hK : 0 ≤ max (c + 1) 2 := le_trans (by norm_num) (le_max_right _ _)
  refine (threshold_weighted_row_bound hs A Z L i hL he hq0 hq1).trans ?_
  apply mul_le_mul_of_nonneg_left _ hK
  calc
    ∑ j, (L i j) ^ (1 - q) * |A i j| ^ q ≤
        ∑ j, Λ ^ (1 - q) * |A i j| ^ q := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hL j) (hLU j) (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)
    _ = Λ ^ (1 - q) * ∑ j, |A i j| ^ q := (Finset.mul_sum ..).symm
    _ ≤ Λ ^ (1 - q) * m := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hΛ _)

/-- A half-threshold error margin replaces the Cai--Liu stability condition.
This includes hard thresholding and matches the margin in the POET proof. -/
theorem threshold_margin_entry_bound {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s)
    {l z a q : ℝ} (hl : 0 ≤ l) (he : |z - a| ≤ l / 2)
    (hq0 : 0 < q) (hq1 : q < 1) :
    |s l z - a| ≤ 3 * (l ^ (1 - q) * |a| ^ q) := by
  have herr : |s l z - a| ≤ l + l / 2 :=
    (abs_sub_le _ _ _).trans (add_le_add (hs.deviation hl) he)
  have ha : |s l z - a| ≤ 3 * |a| := by
    by_cases hz : |z| ≤ l
    · rw [hs.zero_of_le hl hz, zero_sub, abs_neg]
      nlinarith [abs_nonneg a]
    · have hza : |z| ≤ |z - a| + |a| := by
        simpa only [sub_zero] using abs_sub_le z a 0
      have hzl : l < |z| := lt_of_not_ge hz
      nlinarith
  by_cases hsmall : |a| ≤ l
  · exact ha.trans (mul_le_mul_of_nonneg_left
      (small_entry_bound (abs_nonneg a) hsmall hq1.le) (by norm_num))
  · have h3 : |s l z - a| ≤ 3 * l := by linarith
    exact h3.trans (mul_le_mul_of_nonneg_left
      (large_entry_bound hl (le_of_not_ge hsmall) hq0.le) (by norm_num))

theorem threshold_margin_row_bound {ι : Type*} [Fintype ι]
    {s : ℝ → ℝ → ℝ} {q : ℝ} (hs : ThresholdRule s)
    (A Z L : Matrix ι ι ℝ) (i : ι)
    (hL : ∀ j, 0 ≤ L i j) (he : ∀ j, |Z i j - A i j| ≤ L i j / 2)
    (hq0 : 0 < q) (hq1 : q < 1) :
    ∑ j, |thresholdMatrix s L Z i j - A i j| ≤
      3 * ∑ j, (L i j) ^ (1 - q) * |A i j| ^ q := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => threshold_margin_entry_bound hs (hL j) (he j) hq0 hq1

noncomputable def hardThreshold (l z : ℝ) : ℝ := if |z| ≤ l then 0 else z

theorem hardThreshold_rule : ThresholdRule hardThreshold where
  zero_of_le := by intro l z _ hz; simp [hardThreshold, hz]
  deviation := by
    intro l z hl
    by_cases hz : |z| ≤ l
    · simp [hardThreshold, hz]
    · simp [hardThreshold, hz, hl]

/-- Soft thresholding, written piecewise to make both boundary values explicit. -/
noncomputable def softThreshold (l z : ℝ) : ℝ :=
  if z < -l then z + l else if l < z then z - l else 0

theorem softThreshold_rule : StableThresholdRule softThreshold 1 where
  zero_of_le := by
    intro l z _ hz
    rcases abs_le.mp hz with ⟨hzl, hzu⟩
    simp [softThreshold, not_lt.mpr hzl, not_lt.mpr hzu]
  deviation := by
    intro l z hl
    unfold softThreshold
    split_ifs with hneg hpos
    · rw [show z + l - z = l by ring, abs_of_nonneg hl]
    · rw [show z - l - z = -l by ring, abs_neg, abs_of_nonneg hl]
    · simpa only [zero_sub, abs_neg] using
        (abs_le.mpr ⟨by linarith, by linarith⟩ : |z| ≤ l)
  c_nonneg := by norm_num
  stable := by
    intro l z a hl he
    rcases abs_le.mp he with ⟨hel, heu⟩
    rw [one_mul]
    unfold softThreshold
    split_ifs with hneg hpos
    · rw [abs_of_neg (by linarith : z + l < 0)]
      linarith [neg_le_abs a]
    · rw [abs_of_pos (by linarith : 0 < z - l)]
      linarith [le_abs_self a]
    · simp

theorem threshold_margin_uniform_row_bound {ι : Type*} [Fintype ι]
    {s : ℝ → ℝ → ℝ} {q Λ m : ℝ} (hs : ThresholdRule s)
    (A Z L : Matrix ι ι ℝ) (i : ι)
    (hΛ : 0 ≤ Λ) (hL : ∀ j, 0 ≤ L i j) (hLU : ∀ j, L i j ≤ Λ)
    (he : ∀ j, |Z i j - A i j| ≤ L i j / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : ∑ j, |A i j| ^ q ≤ m) :
    ∑ j, |thresholdMatrix s L Z i j - A i j| ≤ 3 * (Λ ^ (1 - q) * m) := by
  refine (threshold_margin_row_bound hs A Z L i hL he hq0 hq1).trans ?_
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 3)
  calc
    ∑ j, (L i j) ^ (1 - q) * |A i j| ^ q ≤
        ∑ j, Λ ^ (1 - q) * |A i j| ^ q := by
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow (hL j) (hLU j) (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)
    _ = Λ ^ (1 - q) * ∑ j, |A i j| ^ q := (Finset.mul_sum ..).symm
    _ ≤ Λ ^ (1 - q) * m := mul_le_mul_of_nonneg_left hm (Real.rpow_nonneg hΛ _)

theorem thresholdMatrix_symmetric {ι : Type*}
    (s : ℝ → ℝ → ℝ) (L Z : Matrix ι ι ℝ)
    (hL : ∀ i j, L i j = L j i) (hZ : ∀ i j, Z i j = Z j i) :
    ∀ i j, thresholdMatrix s L Z i j = thresholdMatrix s L Z j i := by
  intro i j
  simp only [thresholdMatrix, hL i j, hZ i j]

end PoetFormal
