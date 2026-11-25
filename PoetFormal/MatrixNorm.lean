import PoetFormal.Threshold
import Mathlib.Analysis.CStarAlgebra.Matrix

open scoped BigOperators Matrix.Norms.L2Operator

namespace PoetFormal

/-- A finite Schur bound proved using weighted Cauchy--Schwarz. -/
theorem matrix_mulVec_sq_bound {ι : Type*} [Fintype ι]
    (A : Matrix ι ι ℝ) (x : ι → ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ i, ∑ j, |A i j| ≤ C) (hc : ∀ j, ∑ i, |A i j| ≤ C) :
    ∑ i, (∑ j, A i j * x j) ^ 2 ≤ C ^ 2 * ∑ j, x j ^ 2 := by
  have hrow (i : ι) : (∑ j, A i j * x j) ^ 2 ≤
      C * ∑ j, |A i j| * x j ^ 2 := by
    calc
      _ ≤ (∑ j, |A i j|) * ∑ j, |A i j| * x j ^ 2 := by
        apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        · intro j _; exact abs_nonneg _
        · intro j _; positivity
        · intro j _
          nlinarith [sq_abs (A i j), sq_nonneg (x j)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (hr i)
        (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  calc
    _ ≤ ∑ i, C * ∑ j, |A i j| * x j ^ 2 := Finset.sum_le_sum fun i _ => hrow i
    _ = C * ∑ j, (∑ i, |A i j|) * x j ^ 2 := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp_rw [Finset.sum_mul]
    _ ≤ C * ∑ j, C * x j ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
    _ = C ^ 2 * ∑ j, x j ^ 2 := by rw [← Finset.mul_sum]; ring

/-- The norm here is explicitly the Euclidean (L2) operator norm. -/
theorem matrix_opNorm_le_of_row_col_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hr : ∀ i, ∑ j, |A i j| ≤ C) (hc : ∀ j, ∑ i, |A i j| ≤ C) : ‖A‖ ≤ C := by
  rw [Matrix.cstar_norm_def]
  refine (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).opNorm_le_bound hC ?_
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  have h := matrix_mulVec_sq_bound A (WithLp.ofLp x) hC hr hc
  simpa only [mul_pow, EuclideanSpace.real_norm_sq_eq, Matrix.ofLp_toEuclideanCLM,
    Matrix.mulVec, dotProduct] using h

theorem symmetric_opNorm_le_of_row_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hsym : ∀ i j, A i j = A j i) (hr : ∀ i, ∑ j, |A i j| ≤ C) : ‖A‖ ≤ C := by
  apply matrix_opNorm_le_of_row_col_bounds A hC hr
  intro j
  simpa only [hsym] using hr j

/-- Full deterministic L2 operator-norm bound, not a row-norm placeholder. -/
theorem threshold_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} {c q Λ m : ℝ} (hs : StableThresholdRule s c)
    (A Z L : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (hLs : ∀ i j, L i j = L j i)
    (hΛ : 0 ≤ Λ) (hm0 : 0 ≤ m)
    (hL : ∀ i j, 0 ≤ L i j) (hLU : ∀ i j, L i j ≤ Λ)
    (he : ∀ i j, |Z i j - A i j| ≤ L i j)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ i, ∑ j, |A i j| ^ q ≤ m) :
    ‖thresholdMatrix s L Z - A‖ ≤ max (c + 1) 2 * (Λ ^ (1 - q) * m) := by
  apply symmetric_opNorm_le_of_row_bound
  · exact mul_nonneg (le_trans (by norm_num) (le_max_right _ _))
      (mul_nonneg (Real.rpow_nonneg hΛ _) hm0)
  · intro i j
    simp only [Matrix.sub_apply, thresholdMatrix_symmetric s L Z hLs hZ i j, hA i j]
  · intro i
    exact threshold_uniform_row_bound hs A Z L i hΛ (hL i) (hLU i) (he i) hq0 hq1 (hm i)

/-- Operator-norm estimate including hard thresholding, under a half-threshold margin. -/
theorem threshold_margin_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} {q Λ m : ℝ} (hs : ThresholdRule s)
    (A Z L : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (hLs : ∀ i j, L i j = L j i)
    (hΛ : 0 ≤ Λ) (hm0 : 0 ≤ m)
    (hL : ∀ i j, 0 ≤ L i j) (hLU : ∀ i j, L i j ≤ Λ)
    (he : ∀ i j, |Z i j - A i j| ≤ L i j / 2)
    (hq0 : 0 < q) (hq1 : q < 1) (hm : ∀ i, ∑ j, |A i j| ^ q ≤ m) :
    ‖thresholdMatrix s L Z - A‖ ≤ 3 * (Λ ^ (1 - q) * m) := by
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    simp only [Matrix.sub_apply, thresholdMatrix_symmetric s L Z hLs hZ i j, hA i j]
  · intro i
    exact threshold_margin_uniform_row_bound hs A Z L i hΛ (hL i) (hLU i) (he i)
      hq0 hq1 (hm i)

theorem threshold_exact_opNorm_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    {s : ℝ → ℝ → ℝ} {Λ : ℝ} {k : ℕ} (hs : ThresholdRule s)
    (A Z L : Matrix ι ι ℝ)
    (hA : ∀ i j, A i j = A j i) (hZ : ∀ i j, Z i j = Z j i)
    (hLs : ∀ i j, L i j = L j i)
    (hΛ : 0 ≤ Λ) (hL : ∀ i j, 0 ≤ L i j) (hLU : ∀ i j, L i j ≤ Λ)
    (he : ∀ i j, |Z i j - A i j| ≤ L i j)
    (hk : ∀ i, (Finset.univ.filter fun j => A i j ≠ 0).card ≤ k) :
    ‖thresholdMatrix s L Z - A‖ ≤ 2 * (k : ℝ) * Λ := by
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    simp only [Matrix.sub_apply, thresholdMatrix_symmetric s L Z hLs hZ i j, hA i j]
  · intro i
    exact threshold_exact_row_bound hs A Z L i hΛ (hL i) (hLU i) (he i) (hk i)

end PoetFormal
