import PoetFormal.DynamicMatrixFactorEfficiency

/-! The eight ambient coordinates of the covariance formula in Yu et al.,
Theorems 2 and 4. In arXiv v1 the second block of Q uses F in the theorem
and the lagged predictor G in appendix equation (65). The negative direction
used against Remark 8 is the same for both readings. -/

open scoped Matrix BigOperators

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

def leftTransition : Matrix (Fin 2) (Fin 2) ℝ := !![3/5,0; 0,4/5]
def rightTransition : Matrix (Fin 2) (Fin 2) ℝ := !![1,0; 0,1/4]

def rowIndex : Fin 4 → Fin 2 := ![0,1,0,1]
def colIndex : Fin 4 → Fin 2 := ![0,0,1,1]

private def vectorIndex (i j : Fin 2) : Fin 4 :=
  ⟨i.val + 2 * j.val, by omega⟩

/-- The coefficient order is (columnwise vec A₁, columnwise vec A₂ᵀ). -/
private def parameterIndex (k : Fin 8) : Fin 4 :=
  ⟨k.val % 4, by omega⟩

def factorMatrix (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  fun i j => x (vectorIndex i j)

def predictorMatrix (x : Fin 4 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  leftTransition * factorMatrix x * rightTransitionᵀ

theorem predictorMatrix_eq (x : Fin 4 → ℝ) :
    predictorMatrix x = factorMatrix (fun i => autoregression i * x i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [predictorMatrix, leftTransition, rightTransition, factorMatrix, vectorIndex,
      autoregression, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_succ]
  all_goals ring

theorem leftTransition_normalized :
    (∑ i, ∑ j, (leftTransition i j)^2) = 1 := by
  norm_num [leftTransition, Fin.sum_univ_succ]

/-- One coefficient of the first or second score block, as a linear function
of the columnwise vectorized factor. A true flag substitutes the predictor
G for F in that block. -/
def paperScoreCoefficient (leftLag rightLag : Bool) (k : Fin 8) (r s : Fin 4) : ℝ :=
  let p := parameterIndex k
  if k.val < 4 then
    if rowIndex r = rowIndex p ∧ rowIndex s = colIndex p then
      rightTransition (colIndex r) (colIndex s) *
        (if leftLag then autoregression s else 1)
    else 0
  else
    if colIndex r = colIndex p ∧ colIndex s = rowIndex p then
      leftTransition (rowIndex r) (rowIndex s) *
        (if rightLag then autoregression s else 1)
    else 0

/-- Entrywise form of the two Kronecker blocks in Theorems 2 and 4. -/
def paperRegressor (leftLag rightLag : Bool) (x : Fin 4 → ℝ)
    (k : Fin 8) (r : Fin 4) : ℝ :=
  let p := parameterIndex k
  if k.val < 4 then
    if rowIndex r = rowIndex p then
      (rightTransition * (if leftLag then predictorMatrix x else factorMatrix x)ᵀ)
        (colIndex r) (colIndex p)
    else 0
  else
    if colIndex r = colIndex p then
      (leftTransition * (if rightLag then predictorMatrix x else factorMatrix x))
        (rowIndex r) (rowIndex p)
    else 0

set_option maxHeartbeats 1000000 in
theorem paperRegressor_eq_sum (leftLag rightLag : Bool) (x : Fin 4 → ℝ)
    (k : Fin 8) (r : Fin 4) :
    paperRegressor leftLag rightLag x k r =
      ∑ s, paperScoreCoefficient leftLag rightLag k r s * x s := by
  cases leftLag <;> cases rightLag <;> fin_cases k <;> fin_cases r <;>
    norm_num [paperRegressor, paperScoreCoefficient, parameterIndex, rowIndex, colIndex,
      leftTransition, rightTransition, predictorMatrix, factorMatrix, vectorIndex,
      autoregression, Matrix.mul_apply, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      Fin.sum_univ_succ]
  all_goals ring

/-- The first off-diagonal parameter of A₁ receives only the responses
in row one and the predictors in row two of the matrix factor. -/
theorem paperOffDiagonal_regressor (lag rightLag : Bool) (x ε : Fin 4 → ℝ) :
    (∑ r, ε r * paperRegressor lag rightLag x 2 r) =
      ((if lag then 4/5 else 1) * x 1 * ε 0 +
        (if lag then 1/20 else 1/4) * x 3 * ε 2) := by
  cases lag <;>
    norm_num [paperRegressor, parameterIndex, predictorMatrix_eq, factorMatrix, vectorIndex,
      rowIndex, colIndex, rightTransition, autoregression, Matrix.mul_apply,
      Matrix.transpose_apply, Fin.sum_univ_succ]
  all_goals ring

def normalizationGradient : Fin 8 → ℝ := ![3/5,0,0,4/5,0,0,0,0]

def paperGram (leftLag rightLag : Bool) (response : Fin 4 → ℝ) :
    Matrix (Fin 8) (Fin 8) ℝ := fun i j =>
  ∑ r, ∑ s, (stationaryVariance s * response r) *
    (paperScoreCoefficient leftLag rightLag i r s * paperScoreCoefficient leftLag rightLag j r s)

def paperHessian (leftLag rightLag : Bool) : Matrix (Fin 8) (Fin 8) ℝ :=
  paperGram leftLag rightLag (fun _ => 1) +
    Matrix.vecMulVec normalizationGradient normalizationGradient

def paperSandwich (leftLag rightLag : Bool) : Matrix (Fin 8) (Fin 8) ℝ :=
  (paperHessian leftLag rightLag)⁻¹ *
    paperGram leftLag rightLag innovationVariance * (paperHessian leftLag rightLag)⁻¹

private def paperJacobian (leftLag rightLag : Bool) :
    Matrix (Option (Fin 4 × Fin 4)) (Fin 8) ℝ :=
  fun rs j => match rs with
    | none => normalizationGradient j
    | some (r,s) => paperScoreCoefficient leftLag rightLag j r s

set_option maxHeartbeats 1000000 in
private theorem paperJacobian_injective (leftLag rightLag : Bool) :
    Function.Injective (paperJacobian leftLag rightLag).mulVec := by
  intro u v h
  have hn := congrFun h none
  have h01 := congrFun h (some (0, 1))
  have h10 := congrFun h (some (1, 0))
  have h02 := congrFun h (some (0, 2))
  have h20 := congrFun h (some (2, 0))
  have h00 := congrFun h (some (0, 0))
  have h11 := congrFun h (some (1, 1))
  have h22 := congrFun h (some (2, 2))
  cases leftLag <;> cases rightLag <;>
    norm_num [Matrix.mulVec, dotProduct, paperJacobian, normalizationGradient,
      paperScoreCoefficient, parameterIndex, rowIndex, colIndex, leftTransition,
      rightTransition, autoregression, Fin.sum_univ_succ]
      at hn h01 h10 h02 h20 h00 h11 h22
  all_goals
    have h0 : u 0 = v 0 := by linarith
    have h3 : u 3 = v 3 := by linarith
    have h4 : u 4 = v 4 := by linarith
    have h7 : u 7 = v 7 := by linarith
    funext j
    fin_cases j
    · exact h0
    · exact h10
    · exact h01
    · exact h3
    · exact h4
    · exact h02
    · exact h20
    · exact h7

theorem paperHessian_isUnit_det (leftLag rightLag : Bool) :
    IsUnit (paperHessian leftLag rightLag).det := by
  let J := paperJacobian leftLag rightLag
  let C : Option (Fin 4 × Fin 4) → ℝ := fun rs => match rs with
    | none => 1
    | some (_,s) => stationaryVariance s
  have hC : (Matrix.diagonal C).PosDef := by
    apply Matrix.posDef_diagonal_iff.mpr
    intro rs
    cases rs with
    | none => exact zero_lt_one
    | some rs => exact stationaryVariance_pos rs.2
  have hJ : paperHessian leftLag rightLag = Jᴴ * Matrix.diagonal C * J := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [paperHessian, paperGram, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Matrix.vecMulVec_apply, Matrix.add_apply, star_trivial, Fintype.sum_option,
      Fintype.sum_prod_type, C, J, paperJacobian, mul_one]
    rw [add_comm]
    congr 1
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [hJ]
  have h := hC.conjTranspose_mul_mul_same (paperJacobian_injective leftLag rightLag)
  exact (Matrix.isUnit_iff_isUnit_det _).mp h.isUnit

private theorem paperGram_symm (l r : Bool) (s : Fin 4 → ℝ) (i j : Fin 8) :
    paperGram l r s j i = paperGram l r s i j := by
  unfold paperGram
  simp only [mul_comm (paperScoreCoefficient l r j _ _) (paperScoreCoefficient l r i _ _)]

private theorem paperHessian_symm (l r : Bool) (i j : Fin 8) :
    paperHessian l r j i = paperHessian l r i j := by
  simp only [paperHessian, Matrix.add_apply, paperGram_symm l r (fun _ => 1) i j,
    Matrix.vecMulVec_apply, mul_comm (normalizationGradient j) (normalizationGradient i)]

private theorem paperHessian_row (l r : Bool) (j : Fin 8) :
    paperHessian l r 2 j = if j = 2 then (if l then 17/25 else 2) else 0 := by
  cases l <;> cases r <;> fin_cases j <;>
    norm_num [paperHessian, paperGram, paperScoreCoefficient, normalizationGradient,
      parameterIndex, rowIndex, colIndex, leftTransition, rightTransition, autoregression,
      stationaryVariance, innovationVariance, Matrix.vecMulVec_apply, Fin.sum_univ_succ]

private theorem paperGram_entry (l r : Bool) :
    paperGram l r innovationVariance 2 2 = if l then 26/25 else 11 := by
  cases l <;> cases r <;>
    norm_num [paperGram, paperScoreCoefficient, parameterIndex, rowIndex, colIndex, rightTransition,
      autoregression, stationaryVariance, innovationVariance, Fin.sum_univ_succ]

theorem paperInverseHessian_mulVec_offDiagonal (l r : Bool) (z : Fin 8 → ℝ) :
    ((paperHessian l r)⁻¹).mulVec z 2 = (if l then 25/17 else 1/2) * z 2 := by
  let c : ℝ := if l then 17/25 else 2
  have hc : c ≠ 0 := by cases l <;> norm_num [c]
  have hrow := inverse_row_of_isolated (paperHessian l r) 2 c hc
    (paperHessian_isUnit_det l r) (paperHessian_row l r)
  simp only [Matrix.mulVec, dotProduct, hrow, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  cases l <;> norm_num [c]

theorem paperSandwich_left_variance (l r : Bool) :
    paperSandwich l r 2 2 = if l then 650/289 else 11/4 := by
  have hc : (if l then (17/25 : ℝ) else 2) ≠ 0 := by cases l <;> norm_num
  have hcol (j : Fin 8) : paperHessian l r j 2 =
      if j = 2 then (if l then 17/25 else 2) else 0 :=
    (paperHessian_symm l r 2 j).trans (paperHessian_row l r j)
  rw [paperSandwich, sandwich_diagonal_of_isolated _ _ 2 _ hc
    (paperHessian_isUnit_det l r) (paperHessian_row l r) hcol, paperGram_entry]
  cases l <;> norm_num

/-- Counterexample to the PSD ordering in Remark 8 for the paper's ambient
covariance formula. False selects the theorem as printed and true selects
the second-block convention in appendix equation (65). -/
theorem paperRemark8_covariance_order_false (appendixConvention : Bool) :
    ¬ (paperSandwich true appendixConvention - paperSandwich false false).PosSemidef := by
  intro h
  have hd := h.diag_nonneg (i := (2 : Fin 8))
  change 0 ≤ paperSandwich true appendixConvention 2 2 - paperSandwich false false 2 2 at hd
  rw [paperSandwich_left_variance, paperSandwich_left_variance] at hd
  norm_num at hd

end

end PoetFormal.DynamicMatrixFactor
