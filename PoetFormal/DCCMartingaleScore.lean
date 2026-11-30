import PoetFormal.DCCPairEstimator
import PoetFormal.ClippingTail

/-! The estimating equation has bounded innovations with zero conditional mean
and orthogonal increments under the stationary DCC sign process. -/

open MeasureTheory
open scoped ENNReal MeasureTheory BigOperators

namespace PoetFormal.DCC

noncomputable section

theorem agreementWeight_measurable_copyPast {N : ℕ} (i j : Fin N) (t : ℤ) :
    Measurable[copyPast N t] (agreementWeight i j t) := by
  let _ : MeasurableSpace (SeedPath N) := copyPast N t
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => ∑ k ∈ Finset.range n, agreementTerm i j t ω k) ?_ ?_
  · intro n
    apply Finset.measurable_fun_sum
    intro k _
    have hk : t-(k+1 : ℕ) < t := by omega
    exact measurable_const.mul ((pairSign_measurable_copyPast i j t (t-1) (by omega)).mul
      (pairSign_measurable_copyPast i j t _ hk))
  · exact tendsto_pi_nhds.mpr fun ω => (agreementTerm_summable i j t ω).hasSum.tendsto_sum_nat

private theorem copyPast_le_ambient (N : ℕ) (t : ℤ) :
    copyPast N t ≤ (inferInstance : MeasurableSpace (SeedPath N)) :=
  (copyPast_le_seedPast N t).trans (seedPast_le N t)

private theorem copyPast_mono {N : ℕ} {s t : ℤ} (hst : s ≤ t) :
    copyPast N s ≤ copyPast N t := by
  apply iSup_le
  intro u
  apply iSup_le
  intro hu
  exact le_iSup_of_le u (le_iSup_of_le (show u ∈ Set.Iic (t-1) by
    exact le_trans (Set.mem_Iic.mp hu) (by omega)) le_rfl)

theorem agreementWeight_abs_le {N : ℕ} (i j : Fin N) (t : ℤ) (ω : SeedPath N) :
    |agreementWeight i j t ω| ≤ 4/3 := by
  have hg : Summable (fun k : ℕ => (1/4 : ℝ)^k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hnorm : (fun k : ℕ => ‖agreementTerm i j t ω k‖) = (fun k => (1/4 : ℝ)^k) := by
    funext k
    rw [Real.norm_eq_abs, agreementTerm_abs]
  have h := norm_tsum_le_tsum_norm (f := agreementTerm i j t ω) (hnorm ▸ hg)
  rw [hnorm, tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)] at h
  norm_num only [one_div, show (1-(1/4 : ℝ))⁻¹ = 4/3 by norm_num] at h
  simpa only [agreementWeight, Real.norm_eq_abs] using h

def pairResidual {N : ℕ} (a : CopyParameter) (i j : Fin N) (t : ℤ) (ω : SeedPath N) : ℝ :=
  pairAgreement i j t ω - (a : ℝ) * agreementWeight i j t ω

theorem pairResidual_abs_le {N : ℕ} (a : CopyParameter) (i j : Fin N) (t : ℤ)
    (ω : SeedPath N) : |pairResidual a i j t ω| ≤ 2 := by
  have ha0 : 0 ≤ (a : ℝ) := le_trans (by norm_num) a.property.1
  have ha1 : (a : ℝ) ≤ 1/4 := a.property.2
  calc
    |pairResidual a i j t ω| ≤ |pairAgreement i j t ω| +
        |(a : ℝ) * agreementWeight i j t ω| := abs_sub _ _
    _ = 1 + (a : ℝ) * |agreementWeight i j t ω| := by
      simp only [pairAgreement, abs_mul, pairSign_abs, one_mul, abs_of_nonneg ha0]
    _ ≤ 1 + (1/4 : ℝ) * (4/3) := add_le_add_right
      (mul_le_mul ha1 (agreementWeight_abs_le i j t ω) (abs_nonneg _) (by norm_num)) 1
    _ ≤ 2 := by norm_num

theorem pairResidual_measurable_copyPast {N : ℕ} (a : CopyParameter) (i j : Fin N)
    {s t : ℤ} (hst : s < t) : Measurable[copyPast N t] (pairResidual a i j s) :=
  ((pairSign_measurable_copyPast i j t s hst).mul
    (pairSign_measurable_copyPast i j t (s-1) (by omega))).sub
    (measurable_const.mul ((agreementWeight_measurable_copyPast i j s).mono
      (copyPast_mono hst.le) le_rfl))

theorem pairResidual_measurable {N : ℕ} (a : CopyParameter) (i j : Fin N) (t : ℤ) :
    Measurable (pairResidual a i j t) :=
  (pairResidual_measurable_copyPast a i j (t := t+1) (by omega)).mono
    (copyPast_le_ambient N (t+1)) le_rfl

theorem pairResidual_integrable {N : ℕ} (a : CopyParameter) (i j : Fin N) (t : ℤ) :
    Integrable (pairResidual a i j t) (stationaryCopyLaw N a) :=
  (integrable_const (2 : ℝ)).mono' (pairResidual_measurable a i j t).aestronglyMeasurable
    (.of_forall fun ω => by simpa only [Real.norm_eq_abs] using pairResidual_abs_le a i j t ω)

theorem pairResidual_condExp_zero {N : ℕ} (a : CopyParameter) {i j : Fin N}
    (hij : i ≠ j) (t : ℤ) :
    (stationaryCopyLaw N a)[pairResidual a i j t | copyPast N t] =ᵐ[stationaryCopyLaw N a]
      fun _ => (0 : ℝ) := by
  have hm : Measurable[copyPast N t] (fun ω => (a : ℝ) * agreementWeight i j t ω) :=
    measurable_const.mul (agreementWeight_measurable_copyPast i j t)
  have hi : Integrable (fun ω => (a : ℝ) * agreementWeight i j t ω) (stationaryCopyLaw N a) :=
    integrable_condExp.congr (pairAgreement_condExp a hij t)
  have h := condExp_sub (pairAgreement_integrable a i j t) hi (copyPast N t)
  rw [condExp_of_stronglyMeasurable (copyPast_le_ambient N t) hm.stronglyMeasurable hi] at h
  filter_upwards [h, pairAgreement_condExp a hij t] with ω hω he
  exact hω.trans (sub_eq_zero.mpr he)

theorem pairResidual_product_integrable {N : ℕ} (a : CopyParameter) (i j : Fin N) (s t : ℤ) :
    Integrable (fun ω => pairResidual a i j s ω * pairResidual a i j t ω)
      (stationaryCopyLaw N a) :=
  (integrable_const (4 : ℝ)).mono'
    ((pairResidual_measurable a i j s).mul (pairResidual_measurable a i j t)).aestronglyMeasurable
    (.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_mul]
      exact (mul_le_mul (pairResidual_abs_le a i j s ω) (pairResidual_abs_le a i j t ω)
        (abs_nonneg _) (by norm_num)).trans (by norm_num))

theorem pairResidual_orthogonal {N : ℕ} (a : CopyParameter) {i j : Fin N}
    (hij : i ≠ j) {s t : ℤ} (hst : s < t) :
    (∫ ω, pairResidual a i j t ω * pairResidual a i j s ω ∂stationaryCopyLaw N a) = 0 := by
  have h := condExp_mul_of_stronglyMeasurable_right (m := copyPast N t)
    (pairResidual_measurable_copyPast a i j hst).stronglyMeasurable
    (pairResidual_product_integrable a i j t s) (pairResidual_integrable a i j t)
  rw [← integral_condExp (copyPast_le_ambient N t)]
  calc
    _ = ∫ ω, (stationaryCopyLaw N a)[pairResidual a i j t | copyPast N t] ω *
          pairResidual a i j s ω ∂stationaryCopyLaw N a := integral_congr_ae h
    _ = 0 := by
      have he : (fun ω => (stationaryCopyLaw N a)[pairResidual a i j t | copyPast N t] ω *
          pairResidual a i j s ω) =ᵐ[stationaryCopyLaw N a] fun _ => (0 : ℝ) := by
        filter_upwards [pairResidual_condExp_zero a hij t] with ω hω
        rw [hω, zero_mul]
      rw [integral_congr_ae he, integral_zero]

def pairScoreSum {N : ℕ} (a : CopyParameter) (i j : Fin N) (n : ℕ) (ω : SeedPath N) : ℝ :=
  ∑ k ∈ Finset.range n, pairResidual a i j ((k : ℤ)+2) ω

theorem pairScoreSum_secondMoment_le {N : ℕ} (a : CopyParameter) {i j : Fin N}
    (hij : i ≠ j) (n : ℕ) :
    (∫ ω, pairScoreSum a i j n ω ^ 2 ∂stationaryCopyLaw N a) ≤ 4 * n := by
  let S := Finset.range n
  let R (k : ℕ) := pairResidual a i j ((k : ℤ)+2)
  have hi (k l : ℕ) : Integrable (fun ω => R k ω * R l ω) (stationaryCopyLaw N a) :=
    pairResidual_product_integrable a i j _ _
  have ho (k l : ℕ) (hkl : k ≠ l) :
      (∫ ω, R k ω * R l ω ∂stationaryCopyLaw N a) = 0 := by
    rcases lt_or_gt_of_ne hkl with h | h
    · simp_rw [mul_comm (R k _)]
      exact pairResidual_orthogonal a hij (by omega : (k : ℤ)+2 < (l : ℤ)+2)
    · exact pairResidual_orthogonal a hij (by omega : (l : ℤ)+2 < (k : ℤ)+2)
  have hd (k : ℕ) : (∫ ω, R k ω * R k ω ∂stationaryCopyLaw N a) ≤ 4 := by
    calc
      _ ≤ ∫ _ : SeedPath N, (4 : ℝ) ∂stationaryCopyLaw N a := by
        apply integral_mono (hi k k) (integrable_const _)
        intro ω
        have h := pairResidual_abs_le a i j ((k : ℤ)+2) ω
        change |R k ω| ≤ 2 at h
        change R k ω * R k ω ≤ 4
        rw [← pow_two, ← sq_abs]
        nlinarith [abs_nonneg (R k ω)]
      _ = 4 := by simp
  change (∫ ω, (∑ k ∈ S, R k ω)^2 ∂stationaryCopyLaw N a) ≤ _
  simp_rw [pow_two, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi k l)]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ l)]
  calc
    _ = ∑ k ∈ S, ∫ ω, R k ω * R k ω ∂stationaryCopyLaw N a := by
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_eq_single_of_mem k hk
      intro l _ hl
      exact ho k l hl.symm
    _ ≤ ∑ _ ∈ S, (4 : ℝ) := Finset.sum_le_sum fun k _ => hd k
    _ = 4 * n := by simp [S, mul_comm]

theorem pairScoreSum_meanAbs_le {N : ℕ} (a : CopyParameter) {i j : Fin N}
    (hij : i ≠ j) (n : ℕ) :
    (∫ ω, |pairScoreSum a i j n ω| ∂stationaryCopyLaw N a) ≤ 2 * Real.sqrt n := by
  have hm : Measurable (pairScoreSum a i j n) := Finset.measurable_fun_sum _
    fun k _ => pairResidual_measurable a i j ((k : ℤ)+2)
  have hb (ω : SeedPath N) : ‖pairScoreSum a i j n ω‖ ≤ 2 * n := by
    rw [pairScoreSum]
    calc
      _ ≤ ∑ k ∈ Finset.range n, ‖pairResidual a i j ((k : ℤ)+2) ω‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range n, (2 : ℝ) := Finset.sum_le_sum fun k _ => by
        simpa only [Real.norm_eq_abs] using pairResidual_abs_le a i j ((k : ℤ)+2) ω
      _ = 2 * n := by simp [mul_comm]
  have hmem : MemLp (pairScoreSum a i j n) 2 (stationaryCopyLaw N a) :=
    MemLp.of_bound hm.aestronglyMeasurable _ (.of_forall hb)
  have h := PoetFormal.integral_abs_indicator_le_sqrt (S := Set.univ) hmem MeasurableSet.univ
  simp at h
  exact h.trans (by
    have h₁ := Real.sqrt_le_sqrt (pairScoreSum_secondMoment_le a hij n)
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num)]] at h₁
    exact h₁)

end

end PoetFormal.DCC
