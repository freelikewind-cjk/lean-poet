import PoetFormal.DCCRankSelection
import Mathlib.Analysis.MeanInequalitiesPow

/-! # Stability of the two rank-one windows in the Onatski iteration -/

open Function
open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def dccEdgeCalibrationCovariate (j : ℕ) (i : Fin 5) : ℝ :=
  ((j - 1 + i.val : ℕ) : ℝ) ^ (2/3 : ℝ)

private def windowMean (x : Fin 5 → ℝ) : ℝ := (∑ i, x i) / 5

private def edgeWeight (j : ℕ) (i : Fin 5) : ℝ :=
  dccEdgeCalibrationCovariate j i - windowMean (dccEdgeCalibrationCovariate j)

private def edgeDenominator (j : ℕ) : ℝ := ∑ i, edgeWeight j i ^ 2

private theorem sum_edgeWeight (j : ℕ) : ∑ i, edgeWeight j i = 0 := by
  simp [edgeWeight, windowMean, Finset.sum_sub_distrib, nsmul_eq_mul]
  ring

private theorem edgeDenominator_pos (j : ℕ) : 0 < edgeDenominator j := by
  by_contra! h
  have hz : ∀ i, edgeWeight j i = 0 := by
    intro i
    have hi := (Finset.single_le_sum
      (f := fun k => edgeWeight j k ^ 2) (fun k _ => sq_nonneg _) (Finset.mem_univ i)).trans h
    nlinarith
  have hCov : dccEdgeCalibrationCovariate j 0 < dccEdgeCalibrationCovariate j 1 := by
    unfold dccEdgeCalibrationCovariate
    apply Real.rpow_lt_rpow (Nat.cast_nonneg _)
    · exact_mod_cast (show j - 1 + 0 < j - 1 + 1 by omega)
    · norm_num
  have h0 := hz 0
  have h1 := hz 1
  unfold edgeWeight at h0 h1
  linarith

private theorem dccEdgeCalibrationThreshold_eq_load (j : ℕ) (y : Fin 5 → ℝ) :
    dccEdgeCalibrationThreshold j y = 2 * |(∑ i, edgeWeight j i * y i) / edgeDenominator j| := by
  change 2 * |(∑ i, edgeWeight j i * (y i - windowMean y)) / edgeDenominator j| = _
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, sum_edgeWeight, zero_mul, sub_zero]

/-- An affine spectral edge produces its exact slope calibration. -/
theorem dccEdgeCalibrationThreshold_affine (j : ℕ) (a b : ℝ) :
    dccEdgeCalibrationThreshold j (fun i => a + b * dccEdgeCalibrationCovariate j i) =
      2 * |b| := by
  rw [dccEdgeCalibrationThreshold_eq_load]
  have hSum : (∑ i, edgeWeight j i * (a + b * dccEdgeCalibrationCovariate j i)) =
      b * edgeDenominator j := by
    calc
      _ = ∑ i, (edgeWeight j i * (a + b * windowMean (dccEdgeCalibrationCovariate j)) +
          b * edgeWeight j i ^ 2) := by
        apply Finset.sum_congr rfl
        intro i _
        unfold edgeWeight
        ring
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, sum_edgeWeight,
          zero_mul, zero_add, edgeDenominator]
  rw [hSum, mul_div_cancel_right₀ _ (edgeDenominator_pos j).ne']

def dccEdgeCalibrationSensitivity (j : ℕ) : ℝ :=
  2 * ((∑ i, |edgeWeight j i|) / edgeDenominator j)

theorem dccEdgeCalibrationSensitivity_nonneg (j : ℕ) : 0 ≤ dccEdgeCalibrationSensitivity j := by
  unfold dccEdgeCalibrationSensitivity
  exact mul_nonneg (by norm_num) (div_nonneg (Finset.sum_nonneg fun _ _ => abs_nonneg _) (edgeDenominator_pos j).le)

/-- Windowwise spectral errors propagate with the displayed OLS sensitivity. -/
theorem dccEdgeCalibrationThreshold_sub_abs_le (j : ℕ) (y z : Fin 5 → ℝ) {ε : ℝ}
    (hε : ∀ i, |y i - z i| ≤ ε) :
    |dccEdgeCalibrationThreshold j y - dccEdgeCalibrationThreshold j z| ≤
      dccEdgeCalibrationSensitivity j * ε := by
  rw [dccEdgeCalibrationThreshold_eq_load, dccEdgeCalibrationThreshold_eq_load, ← mul_sub, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  unfold dccEdgeCalibrationSensitivity
  rw [mul_assoc, div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos (edgeDenominator_pos j)]
  apply div_le_div_of_nonneg_right _ (edgeDenominator_pos j).le
  rw [← Finset.sum_sub_distrib, Finset.sum_mul]
  simp only [← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (hε i) (abs_nonneg _)

def dccEdgeWindow {T : ℕ} (A : Matrix (Fin T) (Fin T) ℝ)
    (hA : A.IsHermitian) (r : ℕ) (hr : r + 5 ≤ T) (i : Fin 5) : ℝ :=
  orderedMatrixEigenvalues A hA ⟨r + i.val, by omega⟩

/-- The previous rank `r` starts the next five-point window at index
`r + 1`. A window outside the available spectrum has no result. -/
def dccEdgeCalibratedStep {N T : ℕ} (U : Matrix (Fin T) (Fin N) ℝ) (kmax r : ℕ) :
    Option ℕ :=
  if hr : r + 5 ≤ T then
    some (dccEdgeRank U kmax (dccEdgeCalibrationThreshold (r + 1)
      (dccEdgeWindow (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian r hr)))
  else none

/-- The initial calibration uses the window immediately after the
largest allowed candidate rank. -/
def dccEdgeIterations {N T : ℕ} (U : Matrix (Fin T) (Fin N) ℝ) (kmax n : ℕ) :
    Option ℕ :=
  (fun q : Option ℕ => q.bind (dccEdgeCalibratedStep U kmax))^[n] (some (kmax - 1))

/-- When both relevant windows have separated calibration thresholds,
the first update selects rank one and every subsequent update keeps it. -/
theorem dccEdgeIterations_eq_one_of_affine_edge {N T : ℕ}
    (U : Matrix (Fin T) (Fin N) ℝ) (A : Matrix (Fin T) (Fin T) ℝ)
    (hA : A.IsHermitian) {kmax : ℕ} (hkmax : 1 < kmax) (hT : kmax + 4 ≤ T)
    {ε b : ℝ} (a : ℕ → ℝ)
    (hε : ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (A - dccEdgeGram U)‖ ≤ ε)
    (hAffine : ∀ (r : ℕ) (hr : r + 5 ≤ T), r = kmax - 1 ∨ r = 1 →
      ∀ i, dccEdgeWindow A hA r hr i = a r + b * dccEdgeCalibrationCovariate (r + 1) i)
    (hFirst : ∀ r, r = kmax - 1 ∨ r = 1 →
      2 * |b| + dccEdgeCalibrationSensitivity (r + 1) * ε + 2 * ε ≤
        dccEdgeGap A hA ⟨0, by omega⟩)
    (hRest : ∀ r, r = kmax - 1 ∨ r = 1 → ∀ i : Fin (T - 1), 0 < i.val →
      i.val + 1 < kmax → dccEdgeGap A hA i + 2 * ε <
        2 * |b| - dccEdgeCalibrationSensitivity (r + 1) * ε) :
    ∀ n, dccEdgeIterations U kmax (n + 1) = some 1 := by
  let S := dccEdgeGram U
  let hS := (dccEdgeGram_posSemidef U).isHermitian
  have hRev : ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (S - A)‖ ≤ ε := by
    change ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (dccEdgeGram U - A)‖ ≤ ε
    rwa [map_sub, norm_sub_rev, ← map_sub]
  have hStep (r : ℕ) (hr : r = kmax - 1 ∨ r = 1) :
      dccEdgeCalibratedStep U kmax r = some 1 := by
    have hWin : r + 5 ≤ T := by rcases hr with h | h <;> omega
    rw [dccEdgeCalibratedStep, dite_eq_left hWin]
    congr 1
    let δ := dccEdgeCalibrationThreshold (r + 1) (dccEdgeWindow S hS r hWin)
    have hClose (i : Fin 5) :
        |dccEdgeWindow S hS r hWin i - dccEdgeWindow A hA r hWin i| ≤ ε := by
      apply abs_le.mpr
      have hl := (orderedMatrixEigenvalues_sub_le_norm A S hA hS ⟨r + i.val, by omega⟩).trans hε
      have hu := (orderedMatrixEigenvalues_sub_le_norm S A hS hA ⟨r + i.val, by omega⟩).trans hRev
      change -(ε) ≤ orderedMatrixEigenvalues S hS ⟨r + i.val, by omega⟩ -
        orderedMatrixEigenvalues A hA ⟨r + i.val, by omega⟩ ∧
        orderedMatrixEigenvalues S hS ⟨r + i.val, by omega⟩ -
          orderedMatrixEigenvalues A hA ⟨r + i.val, by omega⟩ ≤ ε
      exact ⟨by linarith, hu⟩
    have hCal := dccEdgeCalibrationThreshold_sub_abs_le (r + 1) _ _ hClose
    rw [show dccEdgeWindow A hA r hWin =
      (fun i => a r + b * dccEdgeCalibrationCovariate (r + 1) i) from funext (hAffine r hWin hr),
      dccEdgeCalibrationThreshold_affine] at hCal
    have hCal' : abs (δ - 2 * |b|) ≤ dccEdgeCalibrationSensitivity (r + 1) * ε := hCal
    have hδ := abs_le.mp hCal'
    exact (dccEdgeRank_eq_one_of_separated_gaps U A hA (by omega) hkmax hε
      (by linarith [hFirst r hr]) (fun i hi hiMax => by linarith [hRest r hr i hi hiMax])).2
  intro n
  induction n with
  | zero =>
    simpa [dccEdgeIterations] using hStep (kmax - 1) (Or.inl rfl)
  | succ n ih =>
    rw [dccEdgeIterations, iterate_succ_apply']
    change (dccEdgeIterations U kmax (n + 1)).bind (dccEdgeCalibratedStep U kmax) = some 1
    rw [ih]
    exact hStep 1 (Or.inr rfl)

private theorem orderedEigenvalues_diagonal_of_antitone {T : ℕ} (d : Fin T → ℝ)
    (hd : Antitone d) :
    orderedMatrixEigenvalues (Matrix.diagonal d) (Matrix.isHermitian_diagonal d) = d := by
  have hRoots : (Matrix.diagonal d).charpoly.roots = (List.ofFn d : Multiset ℝ) := by
    rw [Matrix.charpoly_diagonal, Polynomial.roots_prod _ _ (by
      simp [Finset.prod_ne_zero_iff, Polynomial.X_sub_C_ne_zero])]
    simp [Fin.univ_val_map]
  rw [orderedMatrixEigenvalues_roots _ (Matrix.isHermitian_diagonal d)] at hRoots
  have hSorted : Antitone
      (orderedMatrixEigenvalues (Matrix.diagonal d) (Matrix.isHermitian_diagonal d)) :=
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_diagonal d)).eigenvalues_antitone
      (by simp)
  have hl := List.Perm.eq_of_sortedGE hSorted.sortedGE_ofFn hd.sortedGE_ofFn
    (Multiset.coe_eq_coe.mp hRoots)
  exact List.ofFn_injective hl

private def edgeProfileScale (T : ℕ) : ℝ := (1 + (T : ℝ) ^ (2/3 : ℝ))⁻¹

private def edgeProfile {T : ℕ} (i : Fin T) : ℝ :=
  if i.val = 0 then 4 + Real.sqrt T
  else 2 - edgeProfileScale T * (i.val : ℝ) ^ (2/3 : ℝ)

private theorem edgeProfileScale_pos (T : ℕ) : 0 < edgeProfileScale T := by
  unfold edgeProfileScale
  positivity

private theorem edgeProfileScale_le_one (T : ℕ) : edgeProfileScale T ≤ 1 := by
  unfold edgeProfileScale
  apply inv_le_one_of_one_le₀
  exact le_add_of_nonneg_right (Real.rpow_nonneg (Nat.cast_nonneg T) _)

private theorem edgeProfile_nonneg {T : ℕ} (i : Fin T) : 0 ≤ edgeProfile i := by
  unfold edgeProfile
  split
  · positivity
  have hPow : (i.val : ℝ) ^ (2/3 : ℝ) ≤ (T : ℝ) ^ (2/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast i.isLt.le) (by norm_num)
  have hScale : edgeProfileScale T * (T : ℝ) ^ (2/3 : ℝ) ≤ 1 := by
    unfold edgeProfileScale
    rw [inv_mul_eq_div]
    apply (div_le_iff₀ (by positivity)).mpr
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hPow (edgeProfileScale_pos T).le]

private theorem edgeProfile_antitone (T : ℕ) : Antitone (edgeProfile (T := T)) := by
  intro i j hij
  by_cases hJ : j.val = 0
  · have hI : i.val = 0 := by have := Fin.le_iff_val_le_val.mp hij; omega
    simp [edgeProfile, hI, hJ]
  by_cases hI : i.val = 0
  · simp only [edgeProfile, ite_eq_left hI, ite_eq_right hJ]
    have hPower : 0 ≤ edgeProfileScale T * (j.val : ℝ) ^ (2/3 : ℝ) := by
      have := edgeProfileScale_pos T
      positivity
    linarith [Real.sqrt_nonneg (T : ℝ)]
  simp only [edgeProfile, ite_eq_right hI, ite_eq_right hJ]
  have hPower : (i.val : ℝ) ^ (2/3 : ℝ) ≤ (j.val : ℝ) ^ (2/3 : ℝ) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast (Fin.le_iff_val_le_val.mp hij)) (by norm_num)
  linarith [mul_le_mul_of_nonneg_left hPower (edgeProfileScale_pos T).le]

theorem orderedEigenvalues_congr {T : ℕ} {A B : Matrix (Fin T) (Fin T) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) (h : A = B) :
    orderedMatrixEigenvalues A hA = orderedMatrixEigenvalues B hB := by
  subst B
  rfl

set_option maxHeartbeats 600000 in
/-- A concrete square sample with a diverging spike and a bounded,
nonconstant bulk. Both calibration windows are valid and the exact
iteration stabilizes at rank one. -/
theorem dccEdgeIterations_rankOne_example {T kmax : ℕ} (hkmax : 1 < kmax)
    (hT : kmax + 4 ≤ T) :
    ∃ U : Matrix (Fin T) (Fin T) ℝ, (∀ n, dccEdgeIterations U kmax (n + 1) = some 1) ∧
      orderedMatrixEigenvalues (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian =
        edgeProfile := by
  let d := edgeProfile (T := T)
  let U := Matrix.diagonal (fun i => Real.sqrt (T * d i))
  let A := Matrix.diagonal d
  let hA := Matrix.isHermitian_diagonal d
  have hGram : dccEdgeGram U = A := by
    have ht : (T : ℝ) ≠ 0 := by exact_mod_cast (show T ≠ 0 by omega)
    change ((max T T : ℕ) : ℝ)⁻¹ • (U * Uᵀ) = A
    simp only [max_self, U, A, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_smul]
    congr 1
    funext i
    change (T : ℝ)⁻¹ * (Real.sqrt (T * d i) * Real.sqrt (T * d i)) = d i
    rw [Real.mul_self_sqrt (mul_nonneg (by positivity) (edgeProfile_nonneg i))]
    field_simp
    rfl
  have hd := orderedEigenvalues_diagonal_of_antitone d (edgeProfile_antitone T)
  refine ⟨U, ?_, ?_⟩
  · apply dccEdgeIterations_eq_one_of_affine_edge U A hA hkmax hT
      (ε := 0) (b := -edgeProfileScale T) (fun _ => 2)
    · rw [hGram, sub_self, map_zero, norm_zero]
    · intro r hr hGood i
      have hPos : r ≠ 0 := by rcases hGood with h | h <;> omega
      unfold dccEdgeWindow
      rw [hd]
      change (if r + i.val = 0 then 4 + Real.sqrt T else _) = _
      rw [ite_eq_right (by omega)]
      simp [dccEdgeCalibrationCovariate, sub_eq_add_neg, neg_mul]
    · intro r _
      unfold dccEdgeGap
      rw [hd]
      change _ ≤ d ⟨0, by omega⟩ - d ⟨1, by omega⟩
      simp [d, edgeProfile, abs_of_pos (edgeProfileScale_pos T), Real.one_rpow]
      linarith [edgeProfileScale_le_one T, Real.sqrt_nonneg (T : ℝ)]
    · intro r _ i hi _
      unfold dccEdgeGap
      rw [hd]
      have hPow := Real.rpow_add_le_add_rpow (a := (i.val : ℝ)) (b := 1)
        (p := (2/3 : ℝ)) (by positivity) (by norm_num) (by norm_num) (by norm_num)
      rw [Real.one_rpow] at hPow
      have hMul := mul_le_mul_of_nonneg_left hPow (edgeProfileScale_pos T).le
      simp [d, edgeProfile, hi.ne', Nat.cast_add, abs_of_pos (edgeProfileScale_pos T)]
      linarith [edgeProfileScale_pos T]
  · exact (orderedEigenvalues_congr (dccEdgeGram_posSemidef U).isHermitian hA hGram).trans hd

end
end PoetFormal.DCC
