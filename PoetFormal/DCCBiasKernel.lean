import PoetFormal.DCCEpoetPerturbation

/-! An exact bivariate original-DCC example. The squared amplitudes are
1/25 and 49/25, in either order. Their unequal diagonal normalization
produces a rational and strictly positive targeting bias. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def biasSign (b : Bool) : ℝ := if b then 1 else -1

theorem biasSign_sq (b : Bool) : (biasSign b)^2 = 1 := by cases b <;> norm_num [biasSign]

theorem biasSign_abs (b : Bool) : |biasSign b| = 1 := by cases b <;> norm_num [biasSign]

def biasAmplitude (swap : Bool) : Fin 2 → ℝ :=
  if swap then ![7/5,1/5] else ![1/5,7/5]

def biasInnovation (h u swap : Bool) : Fin 2 → ℝ :=
  ![biasSign u * biasAmplitude swap 0, biasSign u * biasSign h * biasAmplitude swap 1]

theorem biasInnovation_square (h u swap : Bool) (i : Fin 2) :
    (biasInnovation h u swap i)^2 = (biasAmplitude swap i)^2 := by
  fin_cases i <;> cases h <;> cases u <;> cases swap <;> norm_num [biasInnovation,biasSign,biasAmplitude]

theorem biasInnovation_cross (h u swap : Bool) :
    biasInnovation h u swap 0 * biasInnovation h u swap 1 = (7/25)*biasSign h := by
  cases h <;> cases u <;> cases swap <;> norm_num [biasInnovation,biasSign,biasAmplitude]

theorem biasInnovation_abs_le (h u swap : Bool) (i : Fin 2) :
    |biasInnovation h u swap i| ≤ 7/5 := by
  fin_cases i <;> cases h <;> cases u <;> cases swap <;> norm_num [biasInnovation,biasSign,biasAmplitude]

def biasDccTarget (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![1,s; s,1]

def biasDccRaw (s : ℝ) (h u swap : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  (17/24 : ℝ) • biasDccTarget s + (7/24 : ℝ) •
    Matrix.vecMulVec (biasInnovation h u swap) (biasInnovation h u swap)

def biasDccCorrelation (s : ℝ) (h u swap : Bool) : Matrix (Fin 2) (Fin 2) ℝ :=
  conditionalCovariance (fun _ => 1) (biasDccRaw s h u swap)

private theorem biasDccRaw_diag (s : ℝ) (h u swap : Bool) :
    biasDccRaw s h u swap 0 0 = (if swap then 32/25 else 18/25) ∧
      biasDccRaw s h u swap 1 1 = (if swap then 18/25 else 32/25) := by
  cases h <;> cases u <;> cases swap <;> norm_num [biasDccRaw,biasDccTarget,
    biasInnovation,biasSign,biasAmplitude,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]

private theorem biasDccRaw_offDiag (s : ℝ) (h u swap : Bool) :
    biasDccRaw s h u swap 0 1 = (17/24)*s + (7/24)*((7/25)*biasSign h) ∧
      biasDccRaw s h u swap 1 0 = (17/24)*s + (7/24)*((7/25)*biasSign h) := by
  have he := biasInnovation_cross h u swap
  constructor
  · simpa [biasDccRaw,biasDccTarget,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply] using
      congrArg (fun x : ℝ => (17/24)*s + (7/24)*x) he
  · simpa [biasDccRaw,biasDccTarget,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply,
      mul_comm (biasInnovation h u swap 1)] using
      congrArg (fun x : ℝ => (17/24)*s + (7/24)*x) he

theorem biasDccRaw_diagonal_pos (s : ℝ) (h u swap : Bool) (i : Fin 2) :
    0 < biasDccRaw s h u swap i i := by
  obtain ⟨h0,h1⟩ := biasDccRaw_diag s h u swap
  fin_cases i <;> cases swap <;> norm_num at h0 h1 ⊢ <;> linarith

private theorem normalize_bias_apply (s : ℝ) (h u swap : Bool) (i j : Fin 2) :
    biasDccCorrelation s h u swap i j = biasDccRaw s h u swap i j /
      (Real.sqrt (biasDccRaw s h u swap i i)*Real.sqrt (biasDccRaw s h u swap j j)) := by
  simp only [biasDccCorrelation,conditionalCovariance,diagonalScale,Matrix.mul_diagonal,
    Matrix.diagonal_mul,div_eq_mul_inv,mul_inv]
  ring

theorem biasDccCorrelation_diagonal (s : ℝ) (h u swap : Bool) (i : Fin 2) :
    biasDccCorrelation s h u swap i i = 1 := by
  have hp := biasDccRaw_diagonal_pos s h u swap i
  rw [normalize_bias_apply,← sq,Real.sq_sqrt hp.le,div_self hp.ne']

private theorem biasDccRootProduct (s : ℝ) (h u swap : Bool) :
    Real.sqrt (biasDccRaw s h u swap 0 0)*Real.sqrt (biasDccRaw s h u swap 1 1) = 24/25 := by
  obtain ⟨h0,h1⟩ := biasDccRaw_diag s h u swap
  rw [← Real.sqrt_mul (biasDccRaw_diagonal_pos s h u swap 0).le,h0,h1]
  have hp : (if swap then 32/25 else 18/25) * (if swap then 18/25 else 32/25) =
      (24/25 : ℝ)^2 := by cases swap <;> norm_num
  rw [hp,Real.sqrt_sq (by norm_num)]

theorem biasDccCorrelation_cross (s : ℝ) (h u swap : Bool) :
    biasDccCorrelation s h u swap 0 1 = ((17/24)*s + (7/24)*((7/25)*biasSign h))/(24/25) ∧
      biasDccCorrelation s h u swap 1 0 = ((17/24)*s + (7/24)*((7/25)*biasSign h))/(24/25) := by
  obtain ⟨h01,h10⟩ := biasDccRaw_offDiag s h u swap
  constructor
  · rw [normalize_bias_apply,h01,biasDccRootProduct]
  · rw [normalize_bias_apply,h10,
      mul_comm (Real.sqrt (biasDccRaw s h u swap 1 1)),biasDccRootProduct]

theorem biasDccOracleTarget_error (h u swap : Bool) :
    biasDccCorrelation (425/3208) h u swap 0 1-
      biasDccCorrelation (1/8) h u swap 0 1 = 425/76992 := by
  rw [(biasDccCorrelation_cross (425/3208) h u swap).1,
    (biasDccCorrelation_cross (1/8) h u swap).1]
  ring

theorem biasDccOracleForecast_opNorm_lower (h u swap : Bool) :
    (425/76992 : ℝ) ≤ ‖biasDccCorrelation (425/3208) h u swap-biasDccCorrelation (1/8) h u swap‖ := by
  have he := matrix_entry_abs_le_operator_norm
    (biasDccCorrelation (425/3208) h u swap-biasDccCorrelation (1/8) h u swap) 0 1
  rw [Matrix.sub_apply,biasDccOracleTarget_error,abs_of_nonneg (by norm_num)] at he
  exact he

end
end PoetFormal.DCC
