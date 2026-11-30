import PoetFormal.DCCGarchInputs

/-! Soft thresholding in (3.13) leaves the diagonal intact. The diagonal
error is therefore controlled separately, even when its empirical product
variance is zero. Sparsity is imposed on the DCC target as in (2.8). -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

variable {d p q : ℕ}

/-- For positive exponents this is the usual absolute power. At exponent
zero it counts nonzero entries. -/
def sparsityWeight (power x : ℝ) : ℝ :=
  if x = 0 then 0 else |x| ^ power

theorem sparsityWeight_nonneg (power x : ℝ) : 0 ≤ sparsityWeight power x := by
  unfold sparsityWeight
  split <;> positivity

theorem sparsityWeight_eq_abs_rpow {power : ℝ} (hp : 0 < power) (x : ℝ) :
    sparsityWeight power x = |x| ^ power := by
  by_cases hx : x = 0
  · subst x
    simp [sparsityWeight,Real.zero_rpow hp.ne']
  · simp [sparsityWeight,hx]

theorem sparsityWeight_zero (x : ℝ) :
    sparsityWeight 0 x = if x = 0 then 0 else 1 := by simp [sparsityWeight]

private theorem softThreshold_sparsity_bound {a z l Λ power : ℝ}
    (hl : 0 ≤ l) (hΛ : l ≤ Λ) (hpower : 0 ≤ power) (hpower₁ : power < 1)
    (he : |z-a| ≤ l/2) :
    |softThreshold l z-a| ≤ 3*(Λ^(1-power)*sparsityWeight power a) := by
  have hrule := softThreshold_rule.toThresholdRule
  by_cases h0 : power = 0
  · subst power
    by_cases ha : a = 0
    · subst a
      have hz := threshold_zero_of_true_zero hrule hl (he.trans (by linarith))
      simp [hz,sparsityWeight]
    · have h := threshold_error_le hrule hl (he.trans (by linarith))
      simp only [sparsityWeight,ite_eq_right ha,Real.rpow_zero,sub_zero,Real.rpow_one,mul_one]
      linarith
  · rw [sparsityWeight_eq_abs_rpow (lt_of_le_of_ne hpower (Ne.symm h0))]
    refine (threshold_margin_entry_bound hrule hl he (lt_of_le_of_ne hpower (Ne.symm h0)) hpower₁).trans ?_
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hl hΛ (by linarith))
        (Real.rpow_nonneg (abs_nonneg _) _)) (by norm_num)

/-- Separate the unchanged diagonal from the sparse off-diagonal rows. -/
theorem softTarget_error_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S Z L : Matrix ι ι ℝ) {power Λ δ s : ℝ}
    (hpower : 0 ≤ power) (hpower₁ : power < 1) (hΛ : 0 ≤ Λ) (hδ : 0 ≤ δ) (hs : 0 ≤ s)
    (hS : ∀ i j, S i j = S j i) (hZ : ∀ i j, Z i j = Z j i) (hL : ∀ i j, L i j = L j i)
    (hDiag : ∀ i, |Z i i-S i i| ≤ δ)
    (hBand : ∀ i j, i ≠ j → 0 ≤ L i j ∧ L i j ≤ Λ ∧ |Z i j-S i j| ≤ L i j/2)
    (hSparse : ∀ i, ∑ j ∈ Finset.univ.erase i, sparsityWeight power (S i j) ≤ s) :
    ‖offDiagonalThreshold softThreshold L Z-S‖ ≤ δ+3*(Λ^(1-power)*s) := by
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    simp only [Matrix.sub_apply,offDiagonalThreshold_symmetric softThreshold L Z hL hZ i j,hS i j]
  · intro i
    have hentry (j : ι) :
        |(offDiagonalThreshold softThreshold L Z-S) i j| ≤
          if j = i then δ else 3*(Λ^(1-power)*sparsityWeight power (S i j)) := by
      by_cases hij : j = i
      · subst j
        simpa only [ite_eq_left rfl,ite_true,Matrix.sub_apply,offDiagonalThreshold_diagonal] using hDiag i
      · have h := hBand i j (Ne.symm hij)
        simpa only [ite_eq_right hij,Matrix.sub_apply,offDiagonalThreshold,Matrix.of_apply,ite_eq_right (Ne.symm hij)]
          using softThreshold_sparsity_bound h.1 h.2.1 hpower hpower₁ h.2.2
    calc
      _ ≤ ∑ j, if j = i then δ else 3*(Λ^(1-power)*sparsityWeight power (S i j)) :=
        Finset.sum_le_sum fun j _ => hentry j
      _ = δ + 3*(Λ^(1-power)*∑ j ∈ Finset.univ.erase i, sparsityWeight power (S i j)) := by
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
        simp only [ite_true]
        rw [Finset.sum_congr rfl (fun j hj => ite_eq_right (Finset.ne_of_mem_erase hj))]
        simp only [Finset.mul_sum]
        ring
      _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hSparse i) (Real.rpow_nonneg hΛ _)) (by norm_num))

/-- Actual empirical product variance in (3.14). -/
def standardizedShockVariance (g : MarginalGarchInputs d p q) (T : ℕ) (i j : Fin d) : ℝ :=
  empiricalProductVariance (Matrix.of fun a t => standardizedShockSample g T t a) i j

theorem standardizedShockVariance_nonneg (g : MarginalGarchInputs d p q) (T : ℕ) (i j : Fin d) :
    0 ≤ standardizedShockVariance g T i j :=
  empiricalProductVariance_nonneg _ _ _

theorem standardizedResidualThreshold_eq (g : MarginalGarchInputs d p q) (T : ℕ) (c rate : ℝ)
    (i j : Fin d) :
    residualThresholdLevels (standardizedShockSample g T) (standardizedShockTarget g T) c rate i j =
      c*rate*Real.sqrt (standardizedShockVariance g T i j) := by
  simp only [residualThresholdLevels,Matrix.of_apply,standardizedShockVariance,
    standardizedShockTarget,empiricalProductVariance,div_eq_mul_inv,mul_comm]

/-- Only off-diagonal empirical variances need a positive lower bound.
The fitted threshold multiplier may be chosen on the same data. -/
theorem standardizedResidualTarget_error_on_band (g : MarginalGarchInputs d p q) (T : ℕ)
    (S : Matrix (Fin d) (Fin d) ℝ) {power c c₀ c₁ rate L U δ s : ℝ}
    (hpower : 0 ≤ power) (hpower₁ : power < 1) (hs : 0 ≤ s)
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ c) (hc₁ : c ≤ c₁) (hrate : 0 ≤ rate)
    (hδ : 0 ≤ δ) (hMargin : δ ≤ c₀*rate*Real.sqrt L/2)
    (hSym : ∀ i j, S i j = S j i)
    (hSparse : ∀ i, ∑ j ∈ Finset.univ.erase i, sparsityWeight power (S i j) ≤ s)
    (hMoment : ∀ i j, |standardizedShockTarget g T i j-S i j| ≤ δ)
    (hBand : ∀ i j, i ≠ j → L ≤ standardizedShockVariance g T i j ∧
      standardizedShockVariance g T i j ≤ U) :
    ‖standardizedResidualTarget g T c rate-S‖ ≤ δ+3*((c₁*rate*Real.sqrt U)^(1-power)*s) := by
  have hc' := hc₀.trans hc
  have hc₁' := hc'.trans hc₁
  unfold standardizedResidualTarget thresholdedResidualTarget
  apply softTarget_error_le _ _ _ hpower hpower₁ (by positivity) hδ hs hSym
    (residualSampleCovariance_symmetric _) _ (fun i => hMoment i i) _ hSparse
  · intro i j
    rw [standardizedResidualThreshold_eq,standardizedResidualThreshold_eq]
    rw [standardizedShockVariance,standardizedShockVariance,empiricalProductVariance_symmetric _ i j]
  · intro i j hij
    rw [standardizedResidualThreshold_eq]
    obtain ⟨hlo,hhi⟩ := hBand i j hij
    refine ⟨by positivity, ?_, ?_⟩
    · gcongr
    · exact (hMoment i j).trans (hMargin.trans (by gcongr))

end
end PoetFormal.DCC
