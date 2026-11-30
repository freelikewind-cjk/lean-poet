import PoetFormal.DCCFixedTerminalFittedRaw
import PoetFormal.DCCAuxQmlBounds

/-! Adaptive residual target and finite-sample raw forecast for the selected
three rows of the estimator in equations (3.13)–(3.15). -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

/-- A simultaneous bound on all estimated shocks and an accuracy test
after a fixed number of initialization dates. -/
def fullBiasTerminalShockFailure {d : ℕ} (i : Fin d) (w : ℕ → FullBiasCompactState d)
    (g : MarginalGarchInputs 3 1 1) (n k : ℕ) (C δ : ℝ) : Prop :=
  (∃ (t : Fin n) (j : Fin 3), C < |standardizedShockSample g n t j|) ∨
    ∃ t, k ≤ t ∧ t < n ∧ ∃ j, δ ≤ |standardizedMarginalShock g ((t : ℤ)+1) j-
      fullBiasCompactShock (w (t+1)) (biasTerminalThreeIndex i j)|

private theorem boundedProductMean {n : ℕ} (hn : 0 < n) (z : Fin n → ℝ) {C : ℝ}
    (hb : ∀ j, |z j| ≤ C) :
    |(n : ℝ)⁻¹ * ∑ j, z j| ≤ C := by
  have h : |∑ j, z j| ≤ (n : ℝ)*C :=
    (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun j _ => hb j).trans_eq (by simp))
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [abs_mul,abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  exact (mul_le_mul_of_nonneg_left h (inv_nonneg.mpr (Nat.cast_nonneg n))).trans_eq (by field_simp)

private theorem three_threshold_displacement (g : MarginalGarchInputs 3 1 1) {n : ℕ} (hn : 0 < n)
    {C c rate : ℝ} (hC : 0 ≤ C) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (hFit : ∀ (t : Fin n) j, |standardizedShockSample g n t j| ≤ C) :
    ‖standardizedResidualTarget g n c rate-standardizedShockTarget g n‖ ≤ 6*C^2*c*rate := by
  let X := standardizedShockSample g n
  let S := standardizedShockTarget g n
  have hp (t : Fin n) (i j : Fin 3) : |X t i*X t j| ≤ C^2 := by
    rw [abs_mul,pow_two]
    exact mul_le_mul (hFit t i) (hFit t j) (abs_nonneg _) hC
  have hm (i j : Fin 3) : |S i j| ≤ C^2 := by
    rw [show S i j = _ from standardizedShockTarget_entry g n i j]
    exact boundedProductMean hn _ (fun t => hp t i j)
  have hV (i j : Fin 3) : (n : ℝ)⁻¹*∑ t, (X t i*X t j-S i j)^2 ≤ (2*C^2)^2 := by
    apply le_trans (le_abs_self _) (boundedProductMean hn _ _)
    intro t
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (X t i*X t j-S i j)]
    apply pow_le_pow_left₀ (abs_nonneg _) _ 2
    exact (abs_sub _ _).trans ((add_le_add (hp t i j) (hm i j)).trans_eq (by ring))
  refine (matrixThree_opNorm_le _ (show 0 ≤ c*rate*(2*C^2) by positivity) ?_).trans_eq (by ring)
  intro i j
  rw [Matrix.sub_apply]
  by_cases hij : i = j
  · subst j
    rw [standardizedResidualTarget_diagonal,sub_self,abs_zero]
    positivity
  · let L := residualThresholdLevels X S c rate
    change |offDiagonalThreshold softThreshold L S i j-S i j| ≤ _
    simp only [offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij]
    have hL : 0 ≤ L i j := by change 0 ≤ c*rate*Real.sqrt _; positivity
    refine (softThreshold_rule.deviation hL).trans ?_
    change c*rate*Real.sqrt _ ≤ c*rate*(2*C^2)
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt (hV i j)).trans_eq (Real.sqrt_sq (by positivity)))
      (mul_nonneg hc hr)

private theorem average_abs_prefix {n k : ℕ} (hn : 0 < n) (hk : k ≤ n)
    (z : ℕ → ℝ) {B ε : ℝ} (he : 0 ≤ ε)
    (hEarly : ∀ t < k, |z t| ≤ B) (hLate : ∀ t, k ≤ t → t < n → |z t| ≤ ε) :
    |(∑ t ∈ Finset.range n, z t)/(n : ℝ)| ≤ B*(k : ℝ)/(n : ℝ)+ε := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have h₁ : (∑ t ∈ Finset.range k, |z t|) ≤ (k : ℝ)*B :=
    (Finset.sum_le_sum (fun t ht => hEarly t (Finset.mem_range.mp ht))).trans_eq (by simp)
  have h₂ : (∑ t ∈ Finset.range (n-k), |z (k+t)|) ≤ ((n-k : ℕ) : ℝ)*ε :=
    (Finset.sum_le_sum (fun t ht => hLate (k+t) (by omega) (by have := Finset.mem_range.mp ht; omega))).trans_eq (by simp)
  have hAll := Finset.abs_sum_le_sum_abs z (Finset.range n)
  have hSplit : (∑ t ∈ Finset.range n, |z t|) =
      (∑ t ∈ Finset.range k, |z t|)+(∑ t ∈ Finset.range (n-k), |z (k+t)|) := by
    conv_lhs => rw [← Nat.add_sub_of_le hk,Finset.sum_range_add]
  rw [hSplit] at hAll
  rw [abs_div,abs_of_pos hn']
  apply (div_le_iff₀ hn').2
  have h := hAll.trans (add_le_add h₁ h₂)
  rw [Nat.cast_sub hk] at h
  have hDiv : B*(k : ℝ)/(n : ℝ)*(n : ℝ) = B*k := div_mul_cancel₀ _ hn'.ne'
  rw [add_mul,hDiv]
  nlinarith only [h,mul_nonneg (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) he]

def fullBiasTerminalSampleGram {d : ℕ} (i : Fin d) (w : ℕ → FullBiasCompactState d) (n : ℕ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  (dccColumnGram (fullBiasStandardizedPanel n w)).submatrix (terminalRows i) (terminalRows i)

theorem fullBiasTerminalSampleGram_entry {d : ℕ} (i : Fin d) (w : ℕ → FullBiasCompactState d)
    (n : ℕ) (j l : Fin 3) :
    fullBiasTerminalSampleGram i w n j l =
      (∑ t ∈ Finset.range n, fullBiasCompactShock (w (t+1)) (biasTerminalThreeIndex i j)*
        fullBiasCompactShock (w (t+1)) (biasTerminalThreeIndex i l))/(n : ℝ) := by
  rw [fullBiasTerminalSampleGram,Matrix.submatrix_apply,dccColumnGram_entry]
  simp only [fullBiasStandardizedPanel,Matrix.of_apply,terminalRows,Function.comp_apply,Equiv.symm_apply_apply]
  rw [Fin.sum_univ_eq_sum_range (fun t : ℕ => fullBiasCompactShock (w (t+1)) (biasTerminalThreeIndex i j)*
    fullBiasCompactShock (w (t+1)) (biasTerminalThreeIndex i l))]

/-- The target is computed from the actual standardized sample, including the
finite burn-in, using off-diagonal entry-specific soft thresholds. -/
theorem fullBiasTerminalFittedTarget_error {d n k : ℕ} (i : Fin d) (w : ℕ → FullBiasCompactState d)
    (g : MarginalGarchInputs 3 1 1) (hn : 0 < n) (hk : k ≤ n)
    {B ε C c rate : ℝ} (hε : 0 ≤ ε) (hC : 0 ≤ C) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (hFit : ∀ (t : Fin n) j, |standardizedShockSample g n t j| ≤ C)
    (hEarly : ∀ t < k, ‖Matrix.vecMulVec (standardizedMarginalShock g ((t : ℤ)+1))
      (standardizedMarginalShock g ((t : ℤ)+1)) -
      Matrix.vecMulVec ((fullBiasTerminalReferenceInputs i w 0 0).shock t)
        ((fullBiasTerminalReferenceInputs i w 0 0).shock t)‖ ≤ B)
    (hLate : ∀ t, k ≤ t → t < n → ‖Matrix.vecMulVec (standardizedMarginalShock g ((t : ℤ)+1))
      (standardizedMarginalShock g ((t : ℤ)+1)) -
      Matrix.vecMulVec ((fullBiasTerminalReferenceInputs i w 0 0).shock t)
        ((fullBiasTerminalReferenceInputs i w 0 0).shock t)‖ ≤ ε) :
    ‖standardizedResidualTarget g n c rate-terminalTarget‖ ≤
      6*C^2*c*rate+3*(B*(k : ℝ)/(n : ℝ)+ε)+‖fullBiasTerminalSampleGram i w n-terminalTarget‖ := by
  let Z (t : ℕ) := standardizedMarginalShock g ((t : ℤ)+1)
  let u := (fullBiasTerminalReferenceInputs i w 0 0).shock
  let diff (t : ℕ) := Matrix.vecMulVec (Z t) (Z t) - Matrix.vecMulVec (u t) (u t)
  let S := standardizedShockTarget g n
  let G := fullBiasTerminalSampleGram i w n
  have hB : 0 ≤ B*(k : ℝ) := by
    by_cases hk0 : k = 0
    · simp [hk0]
    · have h := (norm_nonneg _).trans (hEarly 0 (Nat.pos_of_ne_zero hk0))
      positivity
  have hSG : ‖S-G‖ ≤ 3*(B*(k : ℝ)/(n : ℝ)+ε) := by
    apply matrixThree_opNorm_le _ (add_nonneg (div_nonneg hB (Nat.cast_nonneg n)) hε)
    intro j l
    have hS : S j l = (∑ t ∈ Finset.range n, Z t j*Z t l)/(n : ℝ) := by
      rw [show S j l = _ from standardizedShockTarget_entry g n j l,div_eq_inv_mul]
      congr 1
      exact Fin.sum_univ_eq_sum_range (fun t : ℕ => Z t j*Z t l) n
    have hG : G j l = (∑ t ∈ Finset.range n, u t j*u t l)/(n : ℝ) :=
      fullBiasTerminalSampleGram_entry i w n j l
    rw [Matrix.sub_apply,hS,hG,← sub_div,← Finset.sum_sub_distrib]
    exact average_abs_prefix hn hk (fun t => diff t j l) hε
      (fun t ht => (matrix_entry_abs_le_operator_norm _ j l).trans (hEarly t ht))
      (fun t ht ht' => (matrix_entry_abs_le_operator_norm _ j l).trans (hLate t ht ht'))
  have hThr := three_threshold_displacement g hn hC hc hr hFit
  have hTri := norm_sub_le_norm_sub_add_norm_sub (standardizedResidualTarget g n c rate) S terminalTarget
  exact hTri.trans ((add_le_add hThr ((norm_sub_le_norm_sub_add_norm_sub S G terminalTarget).trans
    (add_le_add hSG le_rfl))).trans_eq (by ring))

end

end PoetFormal.DCC
