import PoetFormal.DCCMartingaleScore

/-! Estimation of the DCC copy probability from a finite observed sample. -/

open MeasureTheory
open scoped ENNReal MeasureTheory BigOperators

namespace PoetFormal.DCC

noncomputable section

/-- The clipped estimating-equation solution uses observations at times 1 through n+1. -/
def sampleCopyEstimate {N : ℕ} (i j : Fin N) (n : ℕ) (ω : SeedPath N) : ℝ :=
  max (1/8) (min (1/4)
    ((∑ k ∈ Finset.range n, pairAgreement i j ((k : ℤ)+2) ω) /
      ∑ k ∈ Finset.range n, observedAgreementWeight i j ((k : ℤ)+2) k ω))

theorem sampleCopyEstimate_mem_Icc {N : ℕ} (i j : Fin N) (n : ℕ) (ω : SeedPath N) :
    sampleCopyEstimate i j n ω ∈ Set.Icc (1/8 : ℝ) (1/4 : ℝ) :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem sampleCopyEstimate_depends_on_sample {N : ℕ} (i j : Fin N) (n : ℕ)
    {ω ξ : SeedPath N} (h : ∀ t : ℤ, 1 ≤ t → t ≤ (n : ℤ)+1 → copyPath t ω = copyPath t ξ) :
    sampleCopyEstimate i j n ω = sampleCopyEstimate i j n ξ := by
  have hp (t : ℤ) (h₁ : 1 ≤ t) (h₂ : t ≤ (n : ℤ)+1) :
      pairSign i j t ω = pairSign i j t ξ := by
    simp only [pairSign, copyCoordinate, h t h₁ h₂]
  unfold sampleCopyEstimate
  apply congrArg (fun x : ℝ => max (1/8) (min (1/4) x))
  congr 1
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    unfold pairAgreement
    rw [hp ((k : ℤ)+2) (by omega) (by omega), hp ((k : ℤ)+2-1) (by omega) (by omega)]
  · apply Finset.sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    unfold observedAgreementWeight
    apply Finset.sum_congr rfl
    intro l hl
    have hl' := Finset.mem_range.mp hl
    unfold agreementTerm
    rw [hp ((k : ℤ)+2-1) (by omega) (by omega),
      hp ((k : ℤ)+2-(l+1 : ℕ)) (by omega) (by omega)]

theorem sampleCopyEstimate_measurable {N : ℕ} (i j : Fin N) (n : ℕ) :
    Measurable (sampleCopyEstimate i j n) := by
  refine measurable_const.max (measurable_const.min (?_ : Measurable (fun ω => _ / _)))
  apply Measurable.div
  · apply Finset.measurable_fun_sum
    intro k _
    exact (pairSign_measurable i j ((k : ℤ)+2)).mul (pairSign_measurable i j ((k : ℤ)+2-1))
  · apply Finset.measurable_fun_sum
    intro k _
    apply Finset.measurable_fun_sum
    intro l _
    exact measurable_const.mul ((pairSign_measurable i j ((k : ℤ)+2-1)).mul
      (pairSign_measurable i j ((k : ℤ)+2-(l+1 : ℕ))))

private theorem clipCopy_error_le (a : CopyParameter) (x : ℝ) :
    |max (1/8 : ℝ) (min (1/4) x) - (a : ℝ)| ≤ |x - (a : ℝ)| := by
  have ha₁ : (1/8 : ℝ) ≤ (a : ℝ) := a.property.1
  have ha₂ : (a : ℝ) ≤ (1/4 : ℝ) := a.property.2
  by_cases hx₁ : x < 1/8
  · rw [min_eq_right (by linarith), max_eq_left hx₁.le,
      abs_of_nonpos (by linarith), abs_of_nonpos (by linarith : x - (a : ℝ) ≤ 0)]
    linarith
  by_cases hx₂ : x ≤ 1/4
  · rw [min_eq_right hx₂, max_eq_right (le_of_not_gt hx₁)]
  · rw [min_eq_left (le_of_not_ge hx₂), max_eq_right (by norm_num),
      abs_of_nonneg (by linarith), abs_of_nonneg (by linarith : 0 ≤ x - (a : ℝ))]
    linarith

private theorem truncationSum_abs_le {N : ℕ} (i j : Fin N) (n : ℕ) (ω : SeedPath N) :
    |∑ k ∈ Finset.range n, (agreementWeight i j ((k : ℤ)+2) ω -
      observedAgreementWeight i j ((k : ℤ)+2) k ω)| ≤ 4/9 := by
  let d (k : ℕ) := agreementWeight i j ((k : ℤ)+2) ω -
    observedAgreementWeight i j ((k : ℤ)+2) k ω
  have hg : Summable (fun k : ℕ => (1/4 : ℝ)^k * (1/3)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
  change |∑ k ∈ Finset.range n, d k| ≤ _
  calc
    _ ≤ ∑ k ∈ Finset.range n, |d k| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range n, (1/4 : ℝ)^k * (1/3) := by
      apply Finset.sum_le_sum
      intro k _
      have h := observedAgreementWeight_truncation i j ((k : ℤ)+2) k ω
      rw [← abs_sub_comm] at h
      change |d k| ≤ _ at h
      convert h using 1
      rw [pow_succ]
      ring
    _ ≤ ∑' k : ℕ, (1/4 : ℝ)^k * (1/3) := hg.sum_le_tsum _ (fun _ _ => by positivity)
    _ = 4/9 := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
      norm_num

theorem sampleCopyEstimate_error_le {N : ℕ} (a : CopyParameter) (i j : Fin N)
    {n : ℕ} (hn : 0 < n) (ω : SeedPath N) :
    |sampleCopyEstimate i j n ω - (a : ℝ)| ≤
      (|pairScoreSum a i j n ω| + 1) / ((2/3 : ℝ) * n) := by
  let num := ∑ k ∈ Finset.range n, pairAgreement i j ((k : ℤ)+2) ω
  let den := ∑ k ∈ Finset.range n, observedAgreementWeight i j ((k : ℤ)+2) k ω
  let d (k : ℕ) := agreementWeight i j ((k : ℤ)+2) ω -
    observedAgreementWeight i j ((k : ℤ)+2) k ω
  have hden : (2/3 : ℝ) * n ≤ den := by
    calc
      _ = ∑ _ ∈ Finset.range n, (2/3 : ℝ) := by simp [mul_comm]
      _ ≤ den := Finset.sum_le_sum fun k _ => observedAgreementWeight_lower i j ((k : ℤ)+2) k ω
  have hn' : (0 : ℝ) < (2/3 : ℝ) * n := mul_pos (by norm_num) (Nat.cast_pos.mpr hn)
  have hden' := hn'.trans_le hden
  have he : num - (a : ℝ)*den = pairScoreSum a i j n ω + (a : ℝ)*∑ k ∈ Finset.range n, d k := by
    simp only [num, den, d, pairScoreSum, pairResidual, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    ring
  have ha0 : 0 ≤ (a : ℝ) := le_trans (by norm_num) a.property.1
  have ha1 : (a : ℝ) ≤ 1/4 := a.property.2
  have hb : |(a : ℝ)*∑ k ∈ Finset.range n, d k| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg ha0]
    exact (mul_le_mul ha1 (truncationSum_abs_le i j n ω) (abs_nonneg _) (by norm_num)).trans
      (by norm_num)
  calc
    _ ≤ |num / den - (a : ℝ)| := clipCopy_error_le a _
    _ = |num - (a : ℝ)*den| / den := by
      have hdiv : num / den - (a : ℝ) = (num - (a : ℝ)*den) / den := by
        field_simp [hden'.ne']
      rw [hdiv, abs_div, abs_of_pos hden']
    _ ≤ (|pairScoreSum a i j n ω| + 1) / den := by
      rw [he]
      exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add_right hb _)) hden'.le
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) hn' hden

theorem sampleCopyEstimate_abs_error_integrable {N : ℕ} (a : CopyParameter) (i j : Fin N)
    (n : ℕ) : Integrable (fun ω => |sampleCopyEstimate i j n ω - (a : ℝ)|)
      (stationaryCopyLaw N a) :=
  (integrable_const (1 : ℝ)).mono'
      (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using
        ((sampleCopyEstimate_measurable i j n).sub
          (measurable_const (a := (a : ℝ)))).norm.aestronglyMeasurable)
      (.of_forall fun ω => by
        have h := sampleCopyEstimate_mem_Icc i j n ω
        have ha := a.property
        simp only [Real.norm_eq_abs, abs_abs, abs_le]
        exact ⟨by linarith [h.1, ha.2], by linarith [h.2, ha.1]⟩)

theorem sampleCopyEstimate_meanAbs_error_le {N : ℕ} (a : CopyParameter) {i j : Fin N}
    (hij : i ≠ j) {n : ℕ} (hn : 0 < n) :
    (∫ ω, |sampleCopyEstimate i j n ω - (a : ℝ)| ∂stationaryCopyLaw N a) ≤
      5 / Real.sqrt n := by
  have herr := sampleCopyEstimate_abs_error_integrable a i j n
  have hscore : Integrable (fun ω => |pairScoreSum a i j n ω|) (stationaryCopyLaw N a) :=
    (integrable_finsetSum (Finset.range n) fun k _ =>
      pairResidual_integrable a i j ((k : ℤ)+2)).abs
  have hden : (0 : ℝ) < (2/3 : ℝ) * n := mul_pos (by norm_num) (Nat.cast_pos.mpr hn)
  have hs : (1 : ℝ) ≤ Real.sqrt n := by
    simpa using Real.sqrt_le_sqrt (show (1 : ℝ) ≤ n by exact_mod_cast hn)
  calc
    _ ≤ ∫ ω, (|pairScoreSum a i j n ω| + 1) / ((2/3 : ℝ)*n) ∂stationaryCopyLaw N a :=
      integral_mono herr ((hscore.add (integrable_const _)).div_const _)
        (sampleCopyEstimate_error_le a i j hn)
    _ = ((∫ ω, |pairScoreSum a i j n ω| ∂stationaryCopyLaw N a) + 1) / ((2/3 : ℝ)*n) := by
      rw [integral_div, integral_add hscore (integrable_const _)]
      simp
    _ ≤ (2 * Real.sqrt n + 1) / ((2/3 : ℝ)*n) :=
      div_le_div_of_nonneg_right (add_le_add_left (pairScoreSum_meanAbs_le a hij n) 1) hden.le
    _ ≤ 5 / Real.sqrt n := by
      have hs' : 0 < Real.sqrt n := by linarith
      have hsq : (Real.sqrt n)^2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
      apply (div_le_div_iff₀ hden hs').2
      calc
        _ ≤ 5 * ((2/3 : ℝ) * (Real.sqrt n)^2) := by
          nlinarith [mul_le_mul_of_nonneg_right hs hs'.le, sq_nonneg (Real.sqrt n)]
        _ = _ := by rw [hsq]

end

end PoetFormal.DCC
