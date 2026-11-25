import PoetFormal.MatrixNorm

open scoped BigOperators Matrix.Norms.L2Operator

namespace PoetFormal

/-- The covariance convention which preserves the estimated diagonal. -/
noncomputable def thresholdKeepDiagonal {ι : Type*} [DecidableEq ι]
    (s : ℝ → ℝ → ℝ) (L Z : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  fun i j => if i = j then Z i j else thresholdMatrix s L Z i j

theorem keepDiagonal_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : ℝ → ℝ → ℝ) (A Z L : Matrix ι ι ℝ) (i : ι) {C d : ℝ}
    (hrow : ∑ j, |thresholdMatrix s L Z i j - A i j| ≤ C)
    (hd : |Z i i - A i i| ≤ d) :
    ∑ j, |thresholdKeepDiagonal s L Z i j - A i j| ≤ C + d := by
  calc
    _ ≤ ∑ j, (|thresholdMatrix s L Z i j - A i j| + if j = i then d else 0) := by
      apply Finset.sum_le_sum
      intro j _
      by_cases hij : i = j
      · subst j
        simp only [thresholdKeepDiagonal, ↓reduceIte]
        linarith [abs_nonneg (thresholdMatrix s L Z i i - A i i)]
      · simp [thresholdKeepDiagonal, hij, Ne.symm hij]
    _ = (∑ j, |thresholdMatrix s L Z i j - A i j|) + d := by
      rw [Finset.sum_add_distrib]
      simp
    _ ≤ C + d := add_le_add hrow le_rfl

theorem keepDiagonal_margin_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} {q Λ m d : ℝ} (hs : ThresholdRule s)
    (A Z L : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (hLs : ∀ i j, L i j = L j i)
    (hΛ : 0 ≤ Λ) (hm0 : 0 ≤ m) (hd0 : 0 ≤ d)
    (hL : ∀ i j, 0 ≤ L i j) (hLU : ∀ i j, L i j ≤ Λ)
    (he : ∀ i j, |Z i j - A i j| ≤ L i j / 2)
    (hd : ∀ i, |Z i i - A i i| ≤ d)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ i, ∑ j, |A i j| ^ q ≤ m) :
    ‖thresholdKeepDiagonal s L Z - A‖ ≤ 3 * (Λ ^ (1 - q) * m) + d := by
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    by_cases hij : i = j
    · subst j; rfl
    · simp only [Matrix.sub_apply, thresholdKeepDiagonal, ite_eq_right hij, ite_eq_right (Ne.symm hij),
        thresholdMatrix_symmetric s L Z hLs hZ i j, hA i j]
  · intro i
    exact keepDiagonal_row_bound s A Z L i
      (threshold_margin_uniform_row_bound hs A Z L i hΛ (hL i) (hLU i) (he i)
        hq0 hq1 (hm i)) (hd i)

end PoetFormal
