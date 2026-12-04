import PoetFormal.CovarianceWhitening
import Mathlib.LinearAlgebra.Matrix.Trace

/-! The cross-sectional dispersion of the state-dependent loading. The baseline
covariance is the identity plus the rank-one matrix of ones. The subset may be
empty, and the projection and inverse formulas also cover dimension zero. -/

open Finset
open scoped BigOperators Matrix Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal.EndogenousSpotBreadth

noncomputable section
variable {p : ℕ}

def subsetMean (S : Finset (Fin p)) (s : Fin p → ℝ) : ℝ :=
  (∑ i ∈ S, s i) / S.card

def withinSquares (S : Finset (Fin p)) (s : Fin p → ℝ) : ℝ :=
  ∑ i ∈ S, (s i - subsetMean S s) ^ 2

private theorem card_mul_mean (S : Finset (Fin p)) (s : Fin p → ℝ) :
    (S.card : ℝ) * subsetMean S s = ∑ i ∈ S, s i := by
  by_cases hS : S = ∅
  · simp [hS, subsetMean]
  have h : (S.card : ℝ) ≠ 0 := by
    exact_mod_cast (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS)).ne'
  unfold subsetMean
  field_simp

theorem sum_centered_eq_zero (S : Finset (Fin p)) (s : Fin p → ℝ) :
    (∑ i ∈ S, (s i - subsetMean S s)) = 0 := by
  rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_mul_mean, sub_self]

/-- Exact change of origin for the sum of squares on any group of assets. -/
theorem squares_about (S : Finset (Fin p)) (s : Fin p → ℝ) (t : ℝ) :
    (∑ i ∈ S, (s i - t) ^ 2) =
      withinSquares S s + S.card * (subsetMean S s - t) ^ 2 := by
  calc
    _ = ∑ i ∈ S, (((s i - subsetMean S s) ^ 2 +
          (2 * (subsetMean S s - t)) * (s i - subsetMean S s)) +
          (subsetMean S s - t) ^ 2) := by
      apply sum_congr rfl
      intro i _
      ring
    _ = _ := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_centered_eq_zero,
        mul_zero, add_zero, sum_const, nsmul_eq_mul]
      rfl

/-- Full dispersion equals within-group dispersion, the squared displacement
of the group mean, and the remaining assets' deviations from the full mean. -/
theorem total_squares_decomposition (S : Finset (Fin p)) (s : Fin p → ℝ) :
    withinSquares univ s =
      withinSquares S s + S.card * (subsetMean S s - subsetMean univ s) ^ 2 +
      ∑ i ∈ Sᶜ, (s i - subsetMean univ s) ^ 2 := by
  change (∑ i, (s i - subsetMean univ s) ^ 2) = _
  rw [← S.sum_add_sum_compl (fun i => (s i - subsetMean univ s) ^ 2),
    squares_about S s]

theorem within_squares_le_total (S : Finset (Fin p)) (s : Fin p → ℝ) :
    withinSquares S s ≤ withinSquares univ s := by
  rw [total_squares_decomposition S]
  exact (le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans
    (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _))

/-- When the loading shift is zero off S, this separates heterogeneity within S
from the difference between affected and unaffected assets. -/
theorem total_squares_supported (hp : 0 < p) (S : Finset (Fin p)) (s : Fin p → ℝ)
    (hs : ∀ i ∉ S, s i = 0) :
    withinSquares univ s = withinSquares S s +
      (S.card : ℝ) * (1 - S.card / (p : ℝ)) * (subsetMean S s) ^ 2 := by
  have hsum : (∑ i, s i) = ∑ i ∈ S, s i :=
    (sum_subset S.subset_univ (fun i _ hi => hs i hi)).symm
  have hsqsum : (∑ i, s i ^ 2) = ∑ i ∈ S, s i ^ 2 :=
    (sum_subset S.subset_univ (fun i _ hi => by simp [hs i hi])).symm
  have hmean : subsetMean univ s = (S.card : ℝ) * subsetMean S s / p := by
    rw [card_mul_mean]
    simp only [subsetMean, card_univ, Fintype.card_fin, hsum]
  have hS := squares_about S s 0
  have hpS := squares_about univ s 0
  simp only [sub_zero, card_univ, Fintype.card_fin] at hS hpS
  have hd : withinSquares univ s = withinSquares S s + S.card * (subsetMean S s) ^ 2 -
      p * (subsetMean univ s) ^ 2 := by linarith
  rw [hd, hmean]
  have hn : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  field_simp
  ring

/-- Coordinate form of orthogonal projection off the common loading vector of ones. -/
def centered (s : Fin p → ℝ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun i => s i - subsetMean univ s)

def commonDirection (p : ℕ) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun _ => 1)

theorem centered_is_orthogonal_projection (s : Fin p → ℝ) :
    ((Submodule.span ℝ {commonDirection p})ᗮ).starProjection (WithLp.toLp 2 s) = centered s := by
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [Submodule.mem_orthogonal_singleton_iff_inner_right, EuclideanSpace.inner_eq_star_dotProduct]
    simpa [centered, commonDirection, dotProduct] using sum_centered_eq_zero univ s
  · intro w hw
    have hew : ⟪commonDirection p, w⟫ = 0 :=
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp hw
    have hsub : WithLp.toLp 2 s - centered s = subsetMean univ s • commonDirection p := by
      ext i
      change s i - (s i - subsetMean univ s) = subsetMean univ s * 1
      ring
    rw [hsub, real_inner_smul_left, hew, mul_zero]

theorem centered_norm_sq (s : Fin p → ℝ) : ‖centered s‖ ^ 2 = withinSquares univ s := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem centered_norm_le (s : Fin p → ℝ) : ‖centered s‖ ≤ ‖WithLp.toLp 2 s‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [centered_norm_sq, EuclideanSpace.real_norm_sq_eq]
  have h := squares_about univ s 0
  simp only [sub_zero] at h
  exact h.symm ▸ le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

private theorem centered_add (s u : Fin p → ℝ) :
    centered (fun i => s i + u i) = centered s + centered u := by
  ext i
  change s i + u i - subsetMean univ (fun j => s j + u j) =
    (s i - subsetMean univ s) + (u i - subsetMean univ u)
  simp only [subsetMean, sum_add_distrib, add_div]
  ring

private theorem centered_shift (hp : 0 < p) (c : ℝ) (s : Fin p → ℝ) :
    centered (fun i => c + s i) = centered s := by
  ext i
  change c + s i - subsetMean univ (fun j => c + s j) = s i - subsetMean univ s
  have h : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [subsetMean, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, add_div]
  field_simp
  ring

/-- A common shift disappears and a calibration error can shrink the centered
loading by at most its Euclidean norm. -/
theorem centered_perturbation_lower (hp : 0 < p) (c : ℝ) (s u : Fin p → ℝ) :
    ‖centered s‖ - ‖WithLp.toLp 2 u‖ ≤ ‖centered (fun i => c + s i + u i)‖ := by
  have hn : ‖centered s‖ ≤ ‖centered s + centered u‖ + ‖centered u‖ := by
    simpa using norm_sub_le (centered s + centered u) (centered u)
  simp_rw [add_assoc c, centered_shift hp, centered_add]
  linarith [centered_norm_le u]

def allOnes (p : ℕ) : Matrix (Fin p) (Fin p) ℝ := fun _ _ => 1

def baseline (p : ℕ) : Matrix (Fin p) (Fin p) ℝ := 1 + allOnes p

theorem baseline_inverse (p : ℕ) :
    (baseline p)⁻¹ = 1 - (1 / ((p : ℝ) + 1)) • allOnes p := by
  have hs : allOnes p * allOnes p = (p : ℝ) • allOnes p := by
    ext i j
    simp [allOnes, Matrix.mul_apply]
  apply Matrix.inv_eq_right_inv
  rw [baseline, Matrix.add_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one,
    Matrix.mul_smul, hs, smul_smul]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, allOnes, mul_one]
  have h : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

private theorem inverse_mulVec_apply (v : Fin p → ℝ) (i : Fin p) :
    ((baseline p)⁻¹ *ᵥ v) i = v i - (∑ j, v j) / ((p : ℝ) + 1) := by
  have h : (allOnes p *ᵥ v) i = ∑ j, v j := by simp [allOnes, Matrix.mulVec, dotProduct]
  rw [baseline_inverse, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h]
  ring

/-- Exact effective factor energy in the true covariance's inverse metric. -/
theorem inverse_factor_trace (v : Fin p → ℝ) :
    ((baseline p)⁻¹ * Matrix.vecMulVec v v).trace =
      ‖centered v‖ ^ 2 + (p : ℝ) / (p + 1) * (subsetMean univ v) ^ 2 := by
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, centered_norm_sq]
  unfold dotProduct
  simp_rw [inverse_mulVec_apply, sub_mul]
  rw [sum_sub_distrib, ← mul_sum]
  have hv := squares_about univ v 0
  simp only [sub_zero, card_univ, Fintype.card_fin] at hv
  have hmean := card_mul_mean univ v
  simp only [card_univ, Fintype.card_fin] at hmean
  simp_rw [← sq]
  rw [hv, ← hmean]
  have h : (p : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  ring

/-- The trace criterion inherits the entire affected group's within-group
dispersion even after an arbitrary calibration perturbation. -/
theorem affected_breadth_trace_lower (hp : 0 < p) (S : Finset (Fin p))
    (s u : Fin p → ℝ) (c : ℝ) :
    (max 0 (Real.sqrt (withinSquares S s) - ‖WithLp.toLp 2 u‖)) ^ 2 ≤
    ((baseline p)⁻¹ * Matrix.vecMulVec (fun i => c + s i + u i)
      (fun i => c + s i + u i)).trace := by
  have hwithin : Real.sqrt (withinSquares S s) ≤ ‖centered s‖ :=
    Real.sqrt_le_iff.mpr ⟨norm_nonneg _, (within_squares_le_total S s).trans_eq
      (centered_norm_sq s).symm⟩
  have hnorm : max 0 (Real.sqrt (withinSquares S s) - ‖WithLp.toLp 2 u‖) ≤
      ‖centered (fun i => c + s i + u i)‖ := max_le (norm_nonneg _)
        ((sub_le_sub_right hwithin _).trans (centered_perturbation_lower hp c s u))
  rw [inverse_factor_trace]
  exact (pow_le_pow_left₀ (le_max_left _ _) hnorm 2).trans
    (le_add_of_nonneg_right (mul_nonneg (by positivity) (sq_nonneg _)))

private theorem outer_frobenius (x : Fin p → ℝ) :
    matrixFrobenius (Matrix.vecMulVec x x) = ∑ i, x i ^ 2 := by
  apply (sq_eq_sq₀ (matrixFrobenius_nonneg _) (sum_nonneg (fun _ _ => sq_nonneg _))).mp
  rw [matrixFrobenius_sq]
  simp only [matrixEntrySquareSum, Matrix.vecMulVec_apply, mul_pow, ← mul_sum, ← sum_mul]
  ring

private theorem inverse_factor_trace_of_whitening (v : Fin p → ℝ) :
    ((baseline p)⁻¹ * Matrix.vecMulVec v v).trace =
      ∑ i, ((covarianceWhitener (baseline p) *ᵥ v) i) ^ 2 := by
  let W := covarianceWhitener (baseline p)
  have h1 : (allOnes p).PosSemidef := by
    let e := fun _ : Fin p => (1 : ℝ)
    have he : allOnes p = Matrix.vecMulVec e (star e) := by
      ext i j
      simp [allOnes, Matrix.vecMulVec_apply, e]
    rw [he]
    exact Matrix.posSemidef_vecMulVec_self_star e
  have hW : Wᵀ * W = (baseline p)⁻¹ := by
    rw [show Wᵀ = W from covarianceWhitener_symmetric _]
    exact covarianceWhitener_square _ (Matrix.PosSemidef.one.add h1)
  rw [← hW, Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, ← Matrix.mulVec_mulVec,
    dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [dotProduct, pow_two, W]

private theorem rank_one_relative_direction (x : Fin p → ℝ) (D : Matrix (Fin p) (Fin p) ℝ)
    (hD : D.PosSemidef) :
    (∑ i, x i ^ 2) - 1 ≤ matrixFrobenius (Matrix.vecMulVec x x + D - 1) := by
  let X := Matrix.vecMulVec x x
  let t := ∑ i, x i ^ 2
  have ht : 0 ≤ t := sum_nonneg (fun _ _ => sq_nonneg _)
  have hs : Xᵀ = X := by ext i j; simp [X, Matrix.vecMulVec_apply, mul_comm]
  have hxx : (X * X).trace = t ^ 2 := by
    simpa only [hs, X, outer_frobenius] using trace_transpose_mul_eq_energy X
  have hxt : X.trace = t := by simp [X, t, Matrix.trace_vecMulVec, dotProduct, pow_two]
  have hd : 0 ≤ (D * X).trace := by
    rw [show X = Matrix.vecMulVec x x from rfl, Matrix.mul_vecMulVec,
      Matrix.trace_vecMulVec, dotProduct_comm]
    simpa only [star_trivial] using hD.dotProduct_mulVec_nonneg x
  let M := X + D - 1
  have hpair := frobenius_inner_bound Mᵀ X
  rw [Matrix.transpose_transpose, matrixFrobenius_transpose,
    show matrixFrobenius X = t from outer_frobenius x] at hpair
  have hbound := (le_abs_self _).trans hpair
  change ((X + D - 1) * X).trace ≤ matrixFrobenius M * t at hbound
  rw [Matrix.sub_mul, Matrix.add_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_add,
    hxx, hxt] at hbound
  change t - 1 ≤ matrixFrobenius M
  rcases ht.eq_or_lt with he | hp
  · linarith [matrixFrobenius_nonneg M]
  · have hle : (t - 1) * t ≤ matrixFrobenius M * t := by nlinarith
    exact le_of_mul_le_mul_right hle hp

/-- LLZ's relative Frobenius error at the true baseline. -/
def relativeError (A : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  let W := covarianceWhitener (baseline p)
  matrixFrobenius (W * A * Wᵀ - 1) / Real.sqrt p

/-- For any positive-semidefinite residual, affected dispersion forces relative
error. The subtracted one is the variance of a unit direction after whitening. -/
theorem affected_breadth_relative_lower_of_psd (hp : 0 < p) (S : Finset (Fin p))
    (s u : Fin p → ℝ) (c : ℝ) (R : Matrix (Fin p) (Fin p) ℝ) (hR : R.PosSemidef) :
    ((max 0 (Real.sqrt (withinSquares S s) - ‖WithLp.toLp 2 u‖)) ^ 2 - 1) / Real.sqrt p ≤
    relativeError (Matrix.vecMulVec (fun i => c + s i + u i) (fun i => c + s i + u i) + R) := by
  let v := fun i => c + s i + u i
  let W := covarianceWhitener (baseline p)
  let D := W * R * Wᵀ
  have hD : D.PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      hR.mul_mul_conjTranspose_same W
  have htrace := affected_breadth_trace_lower hp S s u c
  rw [inverse_factor_trace_of_whitening] at htrace
  have hdir := (sub_le_sub_right htrace 1).trans (rank_one_relative_direction (W *ᵥ v) D hD)
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  unfold W v D at hdir
  simpa only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_vecMulVec,
    Matrix.vecMulVec_mul, Matrix.vecMul_transpose] using hdir

theorem affected_breadth_relative_lower (hp : 0 < p) (S : Finset (Fin p))
    (s u d : Fin p → ℝ) (c : ℝ) (hd : ∀ i, 0 ≤ d i) :
    ((max 0 (Real.sqrt (withinSquares S s) - ‖WithLp.toLp 2 u‖)) ^ 2 - 1) / Real.sqrt p ≤
    relativeError (Matrix.vecMulVec (fun i => c + s i + u i) (fun i => c + s i + u i) +
      Matrix.diagonal d) :=
  affected_breadth_relative_lower_of_psd hp S s u c _ (Matrix.PosSemidef.diagonal hd)

end

end PoetFormal.EndogenousSpotBreadth
