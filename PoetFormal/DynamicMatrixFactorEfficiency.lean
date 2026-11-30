import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Population sandwich matrices for the diagonal MAR counterexample to Yu et al.,
Remark 8. The seven coordinates impose the Frobenius normalization on the left
coefficient. In this module the inputs are population second moments. -/

open scoped Matrix BigOperators

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

/-- Equation (12) as an equality of squared Frobenius objectives. The input
    W is the paper's weight square root and C is the inverse lag-zero moment. -/
theorem lagTwoObjective_eq {n : ℕ} (G Y C W B : Matrix (Fin n) (Fin n) ℝ)
    (hG : IsUnit G.det) (hW : W * Wᵀ = G * C * Gᵀ) :
    let M := (B - Y * G⁻¹) * W
    Matrix.trace (M * Mᵀ) = Matrix.trace ((B * G - Y) * C * (B * G - Y)ᵀ) := by
  let A := B - Y * G⁻¹
  change Matrix.trace ((A * W) * (A * W)ᵀ) = _
  congr 1
  have hA : A * G = B * G - Y := by
    simp only [A, sub_mul, Matrix.nonsing_inv_mul_cancel_right G Y hG]
  calc
    (A * W) * (A * W)ᵀ = A * (W * Wᵀ) * Aᵀ := by simp only [Matrix.transpose_mul, mul_assoc]
    _ = A * (G * C * Gᵀ) * Aᵀ := by rw [hW]
    _ = (A * G) * C * (A * G)ᵀ := by simp only [Matrix.transpose_mul, mul_assoc]
    _ = _ := by rw [hA]

/-- Sample lag-moment residual, before dividing all terms by the common sample
    size. The lag used on the left is lag + 1. -/
theorem lagMoment_residual {n : ℕ} (x : ℕ → Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (lag m : ℕ) :
    (∑ t ∈ Finset.range m, Matrix.vecMulVec (x (t + lag + 2)) (x (t + 1))) -
      B * (∑ t ∈ Finset.range (m + 1), Matrix.vecMulVec (x (t + lag + 1)) (x (t + 1))) =
    (∑ t ∈ Finset.range m,
      Matrix.vecMulVec (x (t + lag + 2) - B *ᵥ x (t + lag + 1)) (x (t + 1))) -
      B * Matrix.vecMulVec (x (m + lag + 1)) (x (m + 1)) := by
  rw [Finset.sum_range_succ, mul_add, sub_add_eq_sub_sub, Finset.mul_sum, ← Finset.sum_sub_distrib]
  simp only [Matrix.mul_vecMulVec, Matrix.sub_vecMulVec]

def innovationVariance : Fin 4 → ℝ := ![1, 9/25, 10, 384/25]

def autoregression : Fin 4 → ℝ := ![3/5, 4/5, 3/20, 1/5]

def stationaryVariance (i : Fin 4) : ℝ :=
  innovationVariance i / (1 - autoregression i ^ 2)

def lagTwoPredictorVariance (i : Fin 4) : ℝ :=
  autoregression i ^ 2 * stationaryVariance i

/-- Derivatives of the column-vectorized Kronecker transition in coordinates
    (A₁₁₂, A₁₂₁, diagonal tangent of A₁, A₂₁₁, A₂₁₂, A₂₂₁, A₂₂₂). -/
def transitionDerivative : Fin 7 → Matrix (Fin 4) (Fin 4) ℝ :=
  ![!![0,1,0,0; 0,0,0,0; 0,0,0,1/4; 0,0,0,0],
    !![0,0,0,0; 1,0,0,0; 0,0,0,0; 0,0,1/4,0],
    !![-4/5,0,0,0; 0,3/5,0,0; 0,0,-1/5,0; 0,0,0,3/20],
    !![3/5,0,0,0; 0,4/5,0,0; 0,0,0,0; 0,0,0,0],
    !![0,0,3/5,0; 0,0,0,4/5; 0,0,0,0; 0,0,0,0],
    !![0,0,0,0; 0,0,0,0; 3/5,0,0,0; 0,4/5,0,0],
    !![0,0,0,0; 0,0,0,0; 0,0,3/5,0; 0,0,0,4/5]]

def gram (predictor response : Fin 4 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  fun i j => ∑ r, ∑ s,
    (predictor s * response r) * (transitionDerivative i r s * transitionDerivative j r s)

def hessian (predictor : Fin 4 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  gram predictor (fun _ => 1)

def transitionJacobian : Matrix (Fin 4 × Fin 4) (Fin 7) ℝ :=
  fun p j => transitionDerivative j p.1 p.2

theorem transitionJacobian_injective : Function.Injective transitionJacobian.mulVec := by
  intro x y h
  have h01 := congrFun h ((0, 1) : Fin 4 × Fin 4)
  have h10 := congrFun h ((1, 0) : Fin 4 × Fin 4)
  have h02 := congrFun h ((0, 2) : Fin 4 × Fin 4)
  have h20 := congrFun h ((2, 0) : Fin 4 × Fin 4)
  have h00 := congrFun h ((0, 0) : Fin 4 × Fin 4)
  have h11 := congrFun h ((1, 1) : Fin 4 × Fin 4)
  have h22 := congrFun h ((2, 2) : Fin 4 × Fin 4)
  norm_num [Matrix.mulVec, dotProduct, transitionJacobian, transitionDerivative,
    Fin.sum_univ_succ] at h01 h10 h02 h20 h00 h11 h22
  have h2 : x 2 = y 2 := by linarith
  have h3 : x 3 = y 3 := by linarith
  have h6 : x 6 = y 6 := by linarith
  funext j
  fin_cases j
  · exact h01
  · exact h10
  · exact h2
  · exact h3
  · exact h02
  · exact h20
  · exact h6

theorem hessian_isUnit_det (c : Fin 4 → ℝ) (hc : ∀ j, 0 < c j) :
    IsUnit (hessian c).det := by
  let W : Matrix (Fin 4 × Fin 4) (Fin 4 × Fin 4) ℝ := Matrix.diagonal fun p => c p.2
  have hW : W.PosDef := Matrix.posDef_diagonal_iff.mpr fun p => hc p.2
  have hfactor : hessian c = transitionJacobianᴴ * W * transitionJacobian := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [W, Matrix.mul_diagonal, hessian, gram, mul_one, Matrix.conjTranspose_apply,
      star_trivial, Fintype.sum_prod_type, transitionJacobian]
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  rw [hfactor]
  have pos := hW.conjTranspose_mul_mul_same transitionJacobian_injective
  exact (Matrix.isUnit_iff_isUnit_det _).mp pos.isUnit

theorem stationaryVariance_pos (i : Fin 4) : 0 < stationaryVariance i := by
  fin_cases i <;> norm_num [stationaryVariance, innovationVariance, autoregression]

theorem lagTwoPredictorVariance_pos (i : Fin 4) : 0 < lagTwoPredictorVariance i := by
  fin_cases i <;> norm_num [lagTwoPredictorVariance, stationaryVariance, innovationVariance,
    autoregression]

def sandwich (predictor : Fin 4 → ℝ) : Matrix (Fin 7) (Fin 7) ℝ :=
  (hessian predictor)⁻¹ * gram predictor innovationVariance * (hessian predictor)⁻¹

theorem gram_symmetric (c s : Fin 4 → ℝ) (i j : Fin 7) : gram c s j i = gram c s i j := by
  unfold gram
  simp only [mul_comm (transitionDerivative j _ _) (transitionDerivative i _ _)]

theorem hessian_left_offDiagonal (c : Fin 4 → ℝ) (j : Fin 7) :
    hessian c 0 j = if j = 0 then c 1 + c 3 / 16 else 0 := by
  fin_cases j <;>
    norm_num [hessian, gram, transitionDerivative, Fin.sum_univ_succ]
  ring

theorem hessian_right_offDiagonal (c : Fin 4 → ℝ) (j : Fin 7) :
    hessian c 4 j = if j = 4 then 9/25 * c 2 + 16/25 * c 3 else 0 := by
  fin_cases j <;>
    norm_num [hessian, gram, transitionDerivative, Fin.sum_univ_succ]
  ring

theorem score_left_offDiagonal (c : Fin 4 → ℝ) :
    gram c innovationVariance 0 0 = c 1 + 10 * c 3 / 16 := by
  norm_num [gram, transitionDerivative, innovationVariance, Fin.sum_univ_succ]
  ring

theorem score_right_offDiagonal (c : Fin 4 → ℝ) :
    gram c innovationVariance 4 4 = 9/25 * c 2 + (9/25) * (16/25) * c 3 := by
  norm_num [gram, transitionDerivative, innovationVariance, Fin.sum_univ_succ]
  ring

theorem inverse_row_of_isolated {n : ℕ} (H : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (c : ℝ) (hc : c ≠ 0) (hH : IsUnit H.det)
    (hrow : ∀ j, H i j = if j = i then c else 0) (j : Fin n) :
    H⁻¹ i j = if j = i then c⁻¹ else 0 := by
  have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M i j)
    (Matrix.mul_nonsing_inv H hH)
  simp only [Matrix.mul_apply, hrow, Matrix.one_apply] at eq
  have eq' : c * H⁻¹ i j = if i = j then 1 else 0 := by
    simpa only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using eq
  calc
    H⁻¹ i j = (c * H⁻¹ i j) / c := by field_simp
    _ = _ := by
      rw [eq']
      by_cases hj : j = i
      · subst j
        simp [one_div]
      · simp [hj, Ne.symm hj]

/-- An isolated coordinate contributes its score variance divided by the
squared Hessian entry, even when the other coordinates are coupled. -/
theorem sandwich_diagonal_of_isolated {n : ℕ} (H V : Matrix (Fin n) (Fin n) ℝ) (i : Fin n)
    (c : ℝ) (hc : c ≠ 0) (hH : IsUnit H.det)
    (hrow : ∀ j, H i j = if j = i then c else 0)
    (hcol : ∀ j, H j i = if j = i then c else 0) :
    (H⁻¹ * V * H⁻¹) i i = V i i / c ^ 2 := by
  have hleft := inverse_row_of_isolated H i c hc hH hrow
  have hright j : H⁻¹ j i = if j = i then c⁻¹ else 0 := by
    have eq := congrArg (fun M : Matrix (Fin n) (Fin n) ℝ => M j i)
      (Matrix.nonsing_inv_mul H hH)
    simp only [Matrix.mul_apply, hcol, Matrix.one_apply] at eq
    have eq' : H⁻¹ j i * c = if j = i then 1 else 0 := by
      simpa only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using eq
    calc
      H⁻¹ j i = (H⁻¹ j i * c) / c := by field_simp
      _ = _ := by rw [eq']; split_ifs <;> simp [one_div]
  simp only [Matrix.mul_apply, hleft, hright, mul_ite, ite_mul, mul_zero, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  field_simp

theorem ineq_of_diagonal_of_posSemidef {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (h : A.PosSemidef) (i : Fin n) : 0 ≤ A i i := h.diag_nonneg

theorem left_variance (c : Fin 4 → ℝ) (hH : IsUnit (hessian c).det)
    (hc : c 1 + c 3 / 16 ≠ 0) :
    sandwich c 0 0 = (c 1 + 10 * c 3 / 16) / (c 1 + c 3 / 16)^2 := by
  rw [sandwich, sandwich_diagonal_of_isolated _ _ _ _ hc hH
    (hessian_left_offDiagonal c), score_left_offDiagonal]
  intro j
  exact (gram_symmetric c (fun _ => 1) 0 j).trans (hessian_left_offDiagonal c j)

theorem right_variance (c : Fin 4 → ℝ) (hH : IsUnit (hessian c).det)
    (hc : 9/25 * c 2 + 16/25 * c 3 ≠ 0) :
    sandwich c 4 4 = (9/25 * c 2 + (9/25) * (16/25) * c 3) /
      (9/25 * c 2 + 16/25 * c 3)^2 := by
  rw [sandwich, sandwich_diagonal_of_isolated _ _ _ _ hc hH
    (hessian_right_offDiagonal c), score_right_offDiagonal]
  intro j
  exact (gram_symmetric c (fun _ => 1) 4 j).trans (hessian_right_offDiagonal c j)

theorem left_population_variances :
    sandwich stationaryVariance 0 0 = 11/4 ∧ sandwich lagTwoPredictorVariance 0 0 = 650/289 := by
  constructor
  · rw [left_variance _ (hessian_isUnit_det _ stationaryVariance_pos)] <;>
      norm_num [stationaryVariance, innovationVariance, autoregression]
  · rw [left_variance _ (hessian_isUnit_det _ lagTwoPredictorVariance_pos)] <;>
      norm_num [lagTwoPredictorVariance, stationaryVariance, innovationVariance, autoregression]

theorem population_covariances_incomparable :
    ¬ (sandwich lagTwoPredictorVariance - sandwich stationaryVariance).PosSemidef ∧
    ¬ (sandwich stationaryVariance - sandwich lagTwoPredictorVariance).PosSemidef := by
  constructor
  · intro h
    have hd := h.diag_nonneg (i := (0 : Fin 7))
    change 0 ≤ sandwich lagTwoPredictorVariance 0 0 - sandwich stationaryVariance 0 0 at hd
    obtain ⟨e₁, e₂⟩ := left_population_variances
    rw [e₁, e₂] at hd
    norm_num at hd
  · intro h
    have hd := h.diag_nonneg (i := (4 : Fin 7))
    change 0 ≤ sandwich stationaryVariance 4 4 - sandwich lagTwoPredictorVariance 4 4 at hd
    rw [right_variance _ (hessian_isUnit_det _ stationaryVariance_pos),
      right_variance _ (hessian_isUnit_det _ lagTwoPredictorVariance_pos)] at hd <;>
      norm_num [lagTwoPredictorVariance, stationaryVariance, innovationVariance, autoregression] at *

end

end PoetFormal.DynamicMatrixFactor
