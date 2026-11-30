import PoetFormal.DynamicMatrixFactorPaperFormula
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-! Exact finite-sample identities for the weighted Yule--Walker objectives
in Yu et al., equations (9) and (12). All lag moments use the denominator T
specified in Section 3.3.1. -/

open scoped BigOperators Matrix

namespace PoetFormal.DynamicMatrixFactor

noncomputable section

def paperLagMoment {n : ℕ} (x : ℕ → Fin n → ℝ) (T lag : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  (T : ℝ)⁻¹ • ∑ t ∈ Finset.range (T-lag), Matrix.vecMulVec (x (t+lag+1)) (x (t+1))

/-- With the paper's common denominator, the estimating residual includes the last observation. -/
theorem paperLagMoment_residual {n : ℕ} (x : ℕ → Fin n → ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) (lag m : ℕ) :
    let T := m+lag+2
    paperLagMoment x T (lag+1) - B * paperLagMoment x T lag =
      (T : ℝ)⁻¹ • ((∑ t ∈ Finset.range (m+1),
        Matrix.vecMulVec (x (t+lag+2) - B *ᵥ x (t+lag+1)) (x (t+1))) -
        B * Matrix.vecMulVec (x T) (x (m+2))) := by
  dsimp only
  have h₁ : m+lag+2-(lag+1) = m+1 := by omega
  have h₀ : m+lag+2-lag = (m+1)+1 := by omega
  simp only [paperLagMoment, h₁, h₀, Matrix.mul_smul, ← smul_sub]
  congr 1
  have h := lagMoment_residual x B lag (m+1)
  simpa only [show ∀ t : ℕ, t+(lag+1)+1 = t+lag+2 by intro t; omega,
    show m+1+lag+1 = m+lag+2 by omega, show m+1+1 = m+2 by omega] using h

private def weightedCross {n : ℕ} (C A B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  Matrix.trace (A * C * Bᵀ)

private theorem weightedCross_comm {n : ℕ} {C : Matrix (Fin n) (Fin n) ℝ}
    (hC : Cᵀ = C) (A B : Matrix (Fin n) (Fin n) ℝ) :
    weightedCross C A B = weightedCross C B A := by
  unfold weightedCross
  rw [← Matrix.trace_transpose (A * C * Bᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
    Matrix.transpose_mul, hC, Matrix.mul_assoc]

def sampleProjectionLoss {n : ℕ} (G Y C B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  weightedCross C (B * G - Y) (B * G - Y)

/-- Both weighted projection criteria use the same residual objective with
G = Γ̂₀ in (9) or G = Γ̂₁ in (12). -/
theorem sampleProjectionLoss_eq_paper {n : ℕ} (G Y C W B : Matrix (Fin n) (Fin n) ℝ)
    (hG : IsUnit G.det) (hW : W * Wᵀ = G * C * Gᵀ) :
    let M := (B - Y * G⁻¹) * W
    Matrix.trace (M * Mᵀ) = sampleProjectionLoss G Y C B :=
  lagTwoObjective_eq G Y C W B hG hW

theorem sampleProjectionLoss_quadratic {n : ℕ} (G Y C B D : Matrix (Fin n) (Fin n) ℝ)
    (hC : Cᵀ = C) (s : ℝ) :
    sampleProjectionLoss G Y C (B + s • D) = sampleProjectionLoss G Y C B +
      2*s*weightedCross C (B*G-Y) (D*G) + s^2*weightedCross C (D*G) (D*G) := by
  let R := B * G - Y
  let V := D * G
  have hre : (B+s • D)*G-Y = R+s • V := by
    simp only [R, V, Matrix.add_mul, Matrix.smul_mul, add_sub_right_comm]
  simp only [sampleProjectionLoss, hre, ← show R = B * G - Y from rfl, ← show V = D * G from rfl]
  conv_lhs => unfold weightedCross
  simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.smul_mul,
    Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  change weightedCross C R R + s*weightedCross C V R +
    s * (weightedCross C R V + s * weightedCross C V V) = _
  rw [weightedCross_comm hC V R]
  ring

theorem sampleProjectionLoss_hasDerivAt {n : ℕ} (G Y C B D : Matrix (Fin n) (Fin n) ℝ)
    (hC : Cᵀ = C) :
    HasDerivAt (fun s : ℝ => sampleProjectionLoss G Y C (B + s • D))
      (2 * weightedCross C (B*G-Y) (D*G)) 0 := by
  let a := weightedCross C (B*G-Y) (D*G)
  let b := weightedCross C (D*G) (D*G)
  let c := sampleProjectionLoss G Y C B
  have h := (((hasDerivAt_id (0 : ℝ)).mul_const (2*a)).const_add c).add
    (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const b)
  have he : (fun s : ℝ => sampleProjectionLoss G Y C (B + s • D)) =
      fun s : ℝ => c + s*(2*a) + s^2*b := by
    funext s
    rw [sampleProjectionLoss_quadratic G Y C B D hC]
    dsimp only [a,b,c]
    ring
  rw [he]
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero, one_mul, zero_mul,
    add_zero] at h
  convert h using 1

private theorem weightedCross_outer {n : ℕ} (C D G : Matrix (Fin n) (Fin n) ℝ)
    (e x : Fin n → ℝ) :
    weightedCross C (Matrix.vecMulVec e x) (D*G) = e ⬝ᵥ (D *ᵥ ((G*Cᵀ) *ᵥ x)) := by
  have h : C*(D*G)ᵀ = ((D*G)*Cᵀ)ᵀ := by simp only [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [weightedCross, Matrix.vecMulVec_mul, Matrix.vecMulVec_mul, Matrix.trace_vecMulVec,
    Matrix.vecMul_vecMul, h, Matrix.vecMul_transpose, Matrix.mul_assoc, Matrix.mulVec_mulVec]

/-- Projection of the estimating residual onto a tangent direction. The
finite-sample regressor is D Γ̂_(ℓ−1) Γ̂₀⁻ᵀ x and retains an endpoint term. -/
theorem paperLagMoment_score {n : ℕ} (x : ℕ → Fin n → ℝ)
    (B C D : Matrix (Fin n) (Fin n) ℝ) (lag m : ℕ) :
    let T := m+lag+2
    let G := paperLagMoment x T lag
    let Z := G*Cᵀ
    weightedCross C (paperLagMoment x T (lag+1) - B*G) (D*G) =
      (T : ℝ)⁻¹ * ((∑ t ∈ Finset.range (m+1),
        (x (t+lag+2) - B *ᵥ x (t+lag+1)) ⬝ᵥ (D *ᵥ (Z *ᵥ x (t+1)))) -
        (B *ᵥ x T) ⬝ᵥ (D *ᵥ (Z *ᵥ x (m+2)))) := by
  dsimp only
  rw [paperLagMoment_residual]
  simp only [weightedCross, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Matrix.sub_mul,
    Matrix.trace_sub, Matrix.mul_vecMulVec, Matrix.sum_mul, Matrix.trace_sum]
  change _ * ((∑ t ∈ Finset.range (m+1), weightedCross C
      (Matrix.vecMulVec (x (t+lag+2) - B *ᵥ x (t+lag+1)) (x (t+1)))
      (D * paperLagMoment x (m+lag+2) lag)) - weightedCross C
      (Matrix.vecMulVec (B *ᵥ x (m+lag+2)) (x (m+2)))
      (D * paperLagMoment x (m+lag+2) lag)) = _
  simp_rw [weightedCross_outer]

def transitionOfPair (L R : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun r s => R (colIndex r) (colIndex s) * L (rowIndex r) (rowIndex s)

theorem transitionOfPair_true : transitionOfPair leftTransition rightTransition = Matrix.diagonal autoregression := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionOfPair, leftTransition, rightTransition, autoregression, colIndex, rowIndex]

private def offDiagonalLeftDirection : Matrix (Fin 2) (Fin 2) ℝ := !![0,1;0,0]

private theorem transitionOfPair_direction :
    transitionOfPair offDiagonalLeftDirection rightTransition = transitionDerivative 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [transitionOfPair, offDiagonalLeftDirection, rightTransition, colIndex, rowIndex, transitionDerivative]

private def normalizedLeft (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (1+s^2))⁻¹ • (leftTransition + s • offDiagonalLeftDirection)

private def rescaledRight (s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.sqrt (1+s^2) • rightTransition

theorem normalizedLeft_unit (s : ℝ) : (∑ i, ∑ j, (normalizedLeft s i j)^2) = 1 := by
  have h0 : 0 < (1 : ℝ)+s^2 := by positivity
  have hc : Real.sqrt (1+s^2) ≠ 0 := (Real.sqrt_pos.2 h0).ne'
  have hsq := Real.sq_sqrt h0.le
  simp only [normalizedLeft, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, Fin.sum_univ_succ]
  norm_num [leftTransition, offDiagonalLeftDirection]
  field_simp [hc]
  nlinarith

theorem normalizedOffDiagonal_transition (s : ℝ) :
    transitionOfPair (normalizedLeft s) (rescaledRight s) =
      Matrix.diagonal autoregression + s • transitionDerivative 0 := by
  rw [← transitionOfPair_true, ← transitionOfPair_direction]
  have h0 : Real.sqrt (1+s^2) ≠ 0 := (Real.sqrt_pos.2 (by positivity)).ne'
  ext i j
  simp only [transitionOfPair, normalizedLeft, rescaledRight, Matrix.of_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  rw [← mul_assoc, mul_right_comm (Real.sqrt (1+s^2)) _ ((Real.sqrt (1+s^2))⁻¹),
    mul_inv_cancel₀ h0, one_mul, mul_add, mul_left_comm _ s]

/-- The verified directional derivative lies on the normalized Kronecker
parameter space in both sample objectives. -/
theorem normalizedOffDiagonal_projection_hasDerivAt (G Y C : Matrix (Fin 4) (Fin 4) ℝ)
    (hC : Cᵀ = C) :
    HasDerivAt (fun s : ℝ => sampleProjectionLoss G Y C
      (transitionOfPair (normalizedLeft s) (rescaledRight s)))
      (2 * weightedCross C (Matrix.diagonal autoregression*G-Y) (transitionDerivative 0 * G)) 0 := by
  simp_rw [normalizedOffDiagonal_transition]
  exact sampleProjectionLoss_hasDerivAt G Y C _ _ hC

private theorem paperLagMoment_zero_transpose {n : ℕ} (x : ℕ → Fin n → ℝ) (T : ℕ) :
    (paperLagMoment x T 0)ᵀ = paperLagMoment x T 0 := by
  simp [paperLagMoment, Matrix.transpose_sum, Matrix.transpose_vecMulVec]

private theorem sampleProjectionLoss_change {n : ℕ} (B G Y : Matrix (Fin n) (Fin n) ℝ)
    (hG : Gᵀ = G) (hi : IsUnit G.det) :
    sampleProjectionLoss G Y G⁻¹ B - sampleProjectionLoss G Y G⁻¹ 0 =
      Matrix.trace (B*G*Bᵀ) - 2*Matrix.trace (Y*Bᵀ) := by
  have hC : (G⁻¹)ᵀ = G⁻¹ := by rw [Matrix.transpose_nonsing_inv, hG]
  have h := sampleProjectionLoss_quadratic G Y G⁻¹ 0 B hC 1
  simp only [one_smul, zero_add, Matrix.zero_mul, zero_sub, mul_one, one_pow, one_mul] at h
  have h₁ : weightedCross G⁻¹ (-Y) (B*G) = -Matrix.trace (Y*Bᵀ) := by
    simp only [weightedCross, Matrix.transpose_mul, hG, Matrix.mul_assoc, Matrix.neg_mul, Matrix.trace_neg]
    rw [← Matrix.mul_assoc G⁻¹ G Bᵀ, Matrix.nonsing_inv_mul _ hi, Matrix.one_mul]
  have h₂ : weightedCross G⁻¹ (B*G) (B*G) = Matrix.trace (B*G*Bᵀ) := by
    simp only [weightedCross, Matrix.transpose_mul, hG]
    rw [← Matrix.mul_assoc, Matrix.mul_assoc B G G⁻¹, Matrix.mul_nonsing_inv _ hi, Matrix.mul_one]
  rw [h, h₁, h₂]
  ring

def scaledLeastSquares {n : ℕ} (x : ℕ → Fin n → ℝ) (T : ℕ)
    (B : Matrix (Fin n) (Fin n) ℝ) : ℝ :=
  (T : ℝ)⁻¹ * ∑ t ∈ Finset.range (T-1),
    (x (t+2) - B *ᵥ x (t+1)) ⬝ᵥ (x (t+2) - B *ᵥ x (t+1))

/-- With the lag moments printed in §3.3.1, (9) differs from the normalized
least-squares loss (11) by a constant and the last predictor energy. -/
theorem lagOne_projection_leastSquares_endpoint {n : ℕ} (x : ℕ → Fin n → ℝ) (m : ℕ)
    (B : Matrix (Fin n) (Fin n) ℝ) (h : IsUnit (paperLagMoment x (m+1) 0).det) :
    let T := m+1
    let G := paperLagMoment x T 0
    let Y := paperLagMoment x T 1
    sampleProjectionLoss G Y G⁻¹ B - sampleProjectionLoss G Y G⁻¹ 0 =
      scaledLeastSquares x T B - scaledLeastSquares x T 0 +
        (T : ℝ)⁻¹ * ((B *ᵥ x T) ⬝ᵥ (B *ᵥ x T)) := by
  dsimp only
  rw [sampleProjectionLoss_change B _ _ (paperLagMoment_zero_transpose x _) h]
  simp only [paperLagMoment, Nat.sub_zero, Nat.add_sub_cancel, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum,
    Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, Matrix.vecMul_transpose, Matrix.trace_vecMulVec,
    scaledLeastSquares, Matrix.zero_mulVec, sub_zero]
  rw [Finset.sum_range_succ]
  have he (t : ℕ) : (x (t+2) - B *ᵥ x (t+1)) ⬝ᵥ (x (t+2) - B *ᵥ x (t+1)) =
      x (t+2) ⬝ᵥ x (t+2) + (B *ᵥ x (t+1)) ⬝ᵥ (B *ᵥ x (t+1)) -
        2*(x (t+2) ⬝ᵥ (B *ᵥ x (t+1))) := by
    simp only [sub_dotProduct, dotProduct_sub, dotProduct_comm (B *ᵥ x (t+1)) (x (t+2))]
    ring
  simp_rw [he, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  ring

private theorem transitionOfPair_smul_right (L R : Matrix (Fin 2) (Fin 2) ℝ) (r : ℝ) :
    transitionOfPair L (r • R) = r • transitionOfPair L R := by
  ext i j
  simp [transitionOfPair, Matrix.smul_apply, mul_assoc]

private theorem sampleProjectionLoss_rescale {n : ℕ} (G Y C B : Matrix (Fin n) (Fin n) ℝ)
    (a b : ℝ) (ha : a ≠ 0) :
    sampleProjectionLoss (a • G) (b • Y) C ((b/a) • B) = b^2 * sampleProjectionLoss G Y C B := by
  have h : ((b/a) • B)*(a • G) - b • Y = b • (B*G-Y) := by
    have hscale : a * (b/a) = b := by rw [mul_comm, div_mul_cancel₀ _ ha]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hscale, smul_sub]
  unfold sampleProjectionLoss
  rw [h]
  simp only [weightedCross, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul]
  ring

def normalizedProjectionMinimizer (G Y C : Matrix (Fin 4) (Fin 4) ℝ)
    (L R : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  (∑ i, ∑ j, (L i j)^2) = 1 ∧
    ∀ L' R' : Matrix (Fin 2) (Fin 2) ℝ, (∑ i, ∑ j, (L' i j)^2) = 1 →
      sampleProjectionLoss G Y C (transitionOfPair L R) ≤
        sampleProjectionLoss G Y C (transitionOfPair L' R')

/-- Changing the two lag denominators rescales only the right coefficient.
This covers the difference between the body and appendix conventions. -/
theorem normalizedProjectionMinimizer_rescale (G Y C : Matrix (Fin 4) (Fin 4) ℝ)
    (L R : Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    normalizedProjectionMinimizer (a • G) (b • Y) C L ((b/a) • R) ↔
      normalizedProjectionMinimizer G Y C L R := by
  have hb2 : 0 < b^2 := sq_pos_of_ne_zero hb
  have hc : b/a ≠ 0 := div_ne_zero hb ha
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun L' R' hn' => ?_⟩
    have he := h L' ((b/a) • R') hn'
    simp only [transitionOfPair_smul_right, sampleProjectionLoss_rescale G Y C _ a b ha] at he
    exact (mul_le_mul_iff_of_pos_left hb2).mp he
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun L' R' hn' => ?_⟩
    have he := h L' ((b/a)⁻¹ • R') hn'
    have he' := mul_le_mul_of_nonneg_left he hb2.le
    simp only [← sampleProjectionLoss_rescale G Y C _ a b ha, ← transitionOfPair_smul_right,
      smul_smul, mul_inv_cancel₀ hc, one_smul] at he'
    exact he'

end

end PoetFormal.DynamicMatrixFactor
