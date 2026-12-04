import PoetFormal.Threshold

/-! # A finite-sample threshold bound for heterogeneous residual errors

The clean residual estimate has half the threshold as a margin on the true
zeros. The perturbed residual need not have a uniform entrywise error. Its
squared errors are summed over all ordered matrix entries.
-/

namespace PoetFormal.EndogenousSpotHeterogeneousTransfer

open scoped BigOperators

/-- LLZ also require magnitude contraction, in addition to the two conditions
in the shared ThresholdRule. No continuity of the shrinkage rule is needed. -/
theorem shrink_small_reference {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s)
    {ρ raw clean : ℝ} (hρ : 0 ≤ ρ) (hc : |clean| ≤ ρ / 2)
    (hshrink : |s ρ raw| ≤ |raw|) :
    |s ρ raw| ≤ 2 * |raw - clean| := by
  by_cases hsmall : |raw| ≤ ρ
  · rw [hs.zero_of_le hρ hsmall, abs_zero]
    positivity
  · have hraw : |raw| ≤ |raw-clean| + |clean| := by
      simpa only [sub_zero] using abs_sub_le raw clean 0
    linarith [lt_of_not_ge hsmall]

/-- Squared Frobenius error on any finite set of entries. With entries all
ordered index pairs, the last cardinality is the exact support size, including
the diagonal. Thresholds can differ across entries. -/
theorem sparse_frobenius_sq_transfer {J : Type*} (entries : Finset J)
    (raw clean target level : J → ℝ) {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s)
    (hshrink : ∀ j ∈ entries, |s (level j) (raw j)| ≤ |raw j|)
    {R ε : ℝ} (hε : 0 ≤ ε)
    (hlevel : ∀ j ∈ entries, 0 ≤ level j ∧ level j ≤ R)
    (hzero : ∀ j ∈ entries, target j = 0 → |clean j| ≤ level j / 2)
    (hsupp : ∀ j ∈ entries, target j ≠ 0 → |clean j - target j| ≤ ε) :
    ∑ j ∈ entries, (s (level j) (raw j) - target j)^2 ≤
      4 * ∑ j ∈ entries, (raw j - clean j)^2 +
      ((entries.filter (fun j => target j ≠ 0)).card : ℝ) * (2 * (R + ε)^2) := by
  classical
  have hentry (j : J) (hj : j ∈ entries) :
      (s (level j) (raw j) - target j)^2 ≤
        4 * (raw j - clean j)^2 + (if target j ≠ 0 then 2*(R+ε)^2 else 0) := by
    obtain ⟨hl, hR⟩ := hlevel j hj
    by_cases ht : target j = 0
    · have h := shrink_small_reference hs hl (hzero j hj ht) (hshrink j hj)
      have hsq := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr h
      simp only [ht, sub_zero, ne_eq, not_true_eq_false, ite_false, add_zero]
      norm_num [mul_pow, sq_abs] at hsq
      exact hsq
    · have hd := hs.deviation (z := raw j) hl
      have h₁ := abs_sub_le (s (level j) (raw j)) (raw j) (target j)
      have h₂ := abs_sub_le (raw j) (clean j) (target j)
      have hsum : |s (level j) (raw j) - target j| ≤ |raw j-clean j| + (R+ε) := by
        linarith [hsupp j hj ht]
      have hnonneg : 0 ≤ |raw j-clean j| + (R+ε) := by
        linarith [abs_nonneg (raw j-clean j)]
      have hsq := (sq_le_sq₀ (abs_nonneg _) hnonneg).mpr hsum
      rw [sq_abs] at hsq
      have hdiff := sq_nonneg (|raw j-clean j| - (R+ε))
      have habs := sq_abs (raw j-clean j)
      rw [ite_eq_left ht]
      nlinarith [sq_nonneg (raw j-clean j)]
  calc
    _ ≤ ∑ j ∈ entries,
        (4 * (raw j - clean j)^2 + (if target j ≠ 0 then 2*(R+ε)^2 else 0)) :=
      Finset.sum_le_sum hentry
    _ = _ := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]

/-- Only the displacement bound is needed to test a fixed portfolio against
entrywise shrinkage. The price is the square of its gross exposure. -/
theorem portfolio_displacement {I : Type*} (assets : Finset I)
    (x : I → ℝ) (difference : I → I → ℝ) {ρ : ℝ}
    (h : ∀ i ∈ assets, ∀ j ∈ assets, |difference i j| ≤ ρ) :
    |∑ i ∈ assets, ∑ j ∈ assets, x i * difference i j * x j| ≤
      ρ * (∑ i ∈ assets, |x i|)^2 := by
  calc
    _ ≤ ∑ i ∈ assets, |∑ j ∈ assets, x i * difference i j * x j| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ assets, ∑ j ∈ assets, (ρ * |x i|) * |x j| := by
      apply Finset.sum_le_sum
      intro i hi
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro j hj
      rw [abs_mul, abs_mul, mul_comm ρ]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (h i hi j hj) (abs_nonneg _)) (abs_nonneg _)
    _ = _ := by
      simp only [← Finset.mul_sum, ← Finset.sum_mul, sq]
      ring

/-- If a raw error is within one threshold of a nominal value, any surviving
shrunk entry has that nominal sign. This includes discontinuous thresholds. -/
theorem shrink_preserves_nominal_sign {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s)
    {ρ raw nominal : ℝ} (hρ : 0 ≤ ρ) (he : |raw-nominal| ≤ ρ) :
    0 ≤ nominal * s ρ raw := by
  by_cases hsmall : |raw| ≤ ρ
  · rw [hs.zero_of_le hρ hsmall, mul_zero]
  · obtain ⟨h₁,h₂⟩ := abs_le.mp he
    obtain ⟨h₃,h₄⟩ := abs_le.mp (hs.deviation (z := raw) hρ)
    by_cases hraw : 0 ≤ raw
    · rw [abs_of_nonneg hraw] at hsmall
      exact mul_nonneg (by linarith) (by linarith)
    · rw [abs_of_neg (lt_of_not_ge hraw)] at hsmall
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)

/-- Large individual amplitudes contribute at most twice their squared mass
to the weighted sum used by the heterogeneous portfolio argument. -/
theorem large_amplitude_mass {I : Type*} (assets : Finset I) (d : I → ℝ) :
    ∑ i ∈ assets.filter (fun j => 1 < |d j|), |d i| * (1 + |d i|) ≤
      2 * ∑ i ∈ assets, (d i)^2 := by
  classical
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ i ∈ assets.filter (fun j => 1 < |d j|), 2*(d i)^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have ha := (Finset.mem_filter.mp hi).2
      have hh := mul_nonneg (abs_nonneg (d i)) (sub_nonneg.mpr ha.le)
      nlinarith [sq_abs (d i)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      (fun i _ _ => by positivity)

end PoetFormal.EndogenousSpotHeterogeneousTransfer
