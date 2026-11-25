import PoetFormal.FrobeniusEnergy
import PoetFormal.Inverse

/-! # Mixed Frobenius and Euclidean operator estimates

All operator norms use the L2 convention, also for rectangular matrices.
The explicit Frobenius name prevents a scoped norm from changing a statement.
-/
open scoped Matrix BigOperators Matrix.Norms.L2Operator
namespace PoetFormal
noncomputable section
variable {m n k : ℕ}

theorem real_opNorm_transpose (A : Matrix (Fin m) (Fin n) ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using Matrix.l2_opNorm_conjTranspose A

theorem matrixFrobenius_mul_opNorm_left (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    matrixFrobenius (A * B) ≤ ‖A‖ * matrixFrobenius B := by
  have hc j : (∑ i, (A * B) i j ^ 2) ≤ ‖A‖ ^ 2 * ∑ l, B l j ^ 2 := by
    have h := Matrix.l2_opNorm_mulVec A (WithLp.toLp 2 (fun l => B l j))
    change ‖WithLp.toLp 2 (A *ᵥ (fun l => B l j))‖ ≤ ‖A‖ * ‖WithLp.toLp 2 (fun l => B l j)‖ at h
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa only [mul_pow,EuclideanSpace.real_norm_sq_eq,Matrix.mulVec,Matrix.mul_apply,
      dotProduct,WithLp.ofLp_toLp] using hh
  apply (sq_le_sq₀ (matrixFrobenius_nonneg _) (mul_nonneg (norm_nonneg _) (matrixFrobenius_nonneg _))).mp
  rw [mul_pow,matrixFrobenius_sq,matrixFrobenius_sq]
  unfold matrixEntrySquareSum
  rw [Finset.sum_comm,Finset.mul_sum]
  calc
    _ ≤ ∑ j, ‖A‖ ^ 2 * ∑ l, B l j ^ 2 := Finset.sum_le_sum fun j _ => hc j
    _ = _ := by simp only [Finset.mul_sum]; rw [Finset.sum_comm]

theorem matrixFrobenius_mul_opNorm_right (A : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin k) ℝ) :
    matrixFrobenius (A * B) ≤ matrixFrobenius A * ‖B‖ := by
  have h := matrixFrobenius_mul_opNorm_left Bᵀ Aᵀ
  rw [← Matrix.transpose_mul,matrixFrobenius_transpose,real_opNorm_transpose,matrixFrobenius_transpose] at h
  simpa only [mul_comm] using h

theorem matrixFrobenius_le_sqrt_columns_opNorm (A : Matrix (Fin m) (Fin n) ℝ) :
    matrixFrobenius A ≤ Real.sqrt n * ‖A‖ := by
  have hc j : (∑ i, A i j ^ 2) ≤ ‖A‖ ^ 2 := by
    have h := Matrix.l2_opNorm_mulVec A (EuclideanSpace.single j 1)
    have hh := pow_le_pow_left₀ (norm_nonneg _) h 2
    simpa [EuclideanSpace.real_norm_sq_eq,Matrix.mulVec_single] using hh
  apply (sq_le_sq₀ (matrixFrobenius_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg n),matrixFrobenius_sq]
  unfold matrixEntrySquareSum
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum fun j _ => hc j).trans_eq (by simp)

theorem matrix_opNorm_le_frobenius (A : Matrix (Fin m) (Fin n) ℝ) : ‖A‖ ≤ matrixFrobenius A := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ (matrixFrobenius_nonneg A)
  intro x
  change ‖WithLp.toLp 2 (A *ᵥ WithLp.ofLp x)‖ ≤ matrixFrobenius A * ‖x‖
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (matrixFrobenius_nonneg _) (norm_nonneg _))).mp
  simp only [mul_pow,matrixFrobenius_sq,EuclideanSpace.real_norm_sq_eq,
    Matrix.mulVec,dotProduct]
  calc
    _ ≤ ∑ i, (∑ j, A i j ^ 2) * (∑ j, x j ^ 2) :=
      Finset.sum_le_sum fun i _ => Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (A i) (fun j => x j)
    _ = _ := by rw [← Finset.sum_mul]; rfl

theorem matrixFrobenius_sandwich_opNorm (W : Matrix (Fin m) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) :
    matrixFrobenius (W * A * Wᵀ) ≤ ‖W‖ ^ 2 * matrixFrobenius A := by
  have h := (matrixFrobenius_mul_opNorm_right (W * A) Wᵀ).trans
    (mul_le_mul_of_nonneg_right (matrixFrobenius_mul_opNorm_left W A) (norm_nonneg _))
  rw [real_opNorm_transpose] at h
  convert h using 1
  ring

end
end PoetFormal
