import PoetFormal.DCCStationaryMoments

/-! A scalar statistic for estimating the DCC copy probability. It uses
only two distinct observed coordinates of the sign vector. -/

open MeasureTheory
open scoped MeasureTheory BigOperators Matrix

namespace PoetFormal.DCC

noncomputable section

def pairSign {N : ℕ} (i j : Fin N) (t : ℤ) (ω : SeedPath N) : ℝ :=
  copyCoordinate t i ω * copyCoordinate t j ω

def pairAgreement {N : ℕ} (i j : Fin N) (t : ℤ) (ω : SeedPath N) : ℝ :=
  pairSign i j t ω * pairSign i j (t-1) ω

def agreementTerm {N : ℕ} (i j : Fin N) (t : ℤ) (ω : SeedPath N) (k : ℕ) : ℝ :=
  (1/4 : ℝ)^k * (pairSign i j (t-1) ω * pairSign i j (t-(k+1 : ℕ)) ω)

def agreementWeight {N : ℕ} (i j : Fin N) (t : ℤ) (ω : SeedPath N) : ℝ :=
  ∑' k, agreementTerm i j t ω k

/-- m+1 observed lags. At t=m+2 this uses observations from times 1 to t-1. -/
def observedAgreementWeight {N : ℕ} (i j : Fin N) (t : ℤ) (m : ℕ) (ω : SeedPath N) : ℝ :=
  ∑ k ∈ Finset.range (m+1), agreementTerm i j t ω k

theorem pairSign_abs {N : ℕ} (i j : Fin N) (t : ℤ) (ω : SeedPath N) :
    |pairSign i j t ω| = 1 := by
  simp [pairSign, copyCoordinate, signVector_abs]

theorem pairSign_measurable {N : ℕ} (i j : Fin N) (t : ℤ) :
    Measurable (pairSign i j t) :=
  (copyCoordinate_measurable t i).mul (copyCoordinate_measurable t j)

theorem pairSign_measurable_copyPast {N : ℕ} (i j : Fin N) (t s : ℤ) (hs : s < t) :
    Measurable[copyPast N t] (pairSign i j s) :=
  (copyCoordinate_measurable_copyPast t s hs i).mul (copyCoordinate_measurable_copyPast t s hs j)

theorem pairAgreement_integrable {N : ℕ} (a : CopyParameter) (i j : Fin N) (t : ℤ) :
    Integrable (pairAgreement i j t) (stationaryCopyLaw N a) :=
  (integrable_const (1 : ℝ)).mono'
    ((pairSign_measurable i j t).mul (pairSign_measurable i j (t-1))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simp [pairAgreement, Real.norm_eq_abs, pairSign_abs])

theorem agreementTerm_abs {N : ℕ} (i j : Fin N) (t : ℤ) (ω : SeedPath N) (k : ℕ) :
    |agreementTerm i j t ω k| = (1/4 : ℝ)^k := by
  simp [agreementTerm, pairSign_abs]

theorem agreementTerm_summable {N : ℕ} (i j : Fin N) (t : ℤ) (ω : SeedPath N) :
    Summable (agreementTerm i j t ω) := by
  refine .of_norm_bounded
    (summable_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)) fun k => ?_
  simp [Real.norm_eq_abs, agreementTerm_abs]

theorem pairAgreement_condExp {N : ℕ} (a : CopyParameter) {i j : Fin N} (hij : i ≠ j) (t : ℤ) :
    (stationaryCopyLaw N a)[pairAgreement i j t | copyPast N t] =ᵐ[stationaryCopyLaw N a]
      fun ω => (a : ℝ) * agreementWeight i j t ω := by
  have h := condExp_mul_of_stronglyMeasurable_right (m := copyPast N t)
    (pairSign_measurable_copyPast i j t (t-1) (by omega)).stronglyMeasurable
    (pairAgreement_integrable a i j t) (copyPair_integrable a t i j)
  filter_upwards [h, stationaryCopy_condSecond a t i j] with ω h₁ h₂
  refine h₁.trans ?_
  change (stationaryCopyLaw N a)[pairSign i j t | copyPast N t] ω *
      pairSign i j (t-1) ω = _
  have he : (stationaryCopyLaw N a)[pairSign i j t | copyPast N t] ω =
      copyMomentEntry a t i j ω := h₂
  rw [he]
  simp only [copyMomentEntry, Matrix.one_apply_ne hij, mul_zero, zero_add, agreementWeight]
  rw [mul_assoc]
  rw [← tsum_mul_right]
  apply congrArg ((a : ℝ) * ·)
  apply tsum_congr
  intro k
  simp only [agreementTerm, pairSign]
  ring

private theorem quarterPower_tail_sum : (∑' k : ℕ, (1/4 : ℝ)^(k+1)) = 1/3 := by
  simp_rw [pow_succ, tsum_mul_right]
  rw [tsum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/4) (by norm_num)]
  norm_num

theorem observedAgreementWeight_lower {N : ℕ} (i j : Fin N) (t : ℤ)
    (m : ℕ) (ω : SeedPath N) : (2/3 : ℝ) ≤ observedAgreementWeight i j t m ω := by
  have hone : agreementTerm i j t ω 0 = 1 := by
    have h : (pairSign i j (t-1) ω)^2=1 := by
      rw [← sq_abs, pairSign_abs]
      norm_num
    simpa [agreementTerm, pow_two] using h
  have hsum : (∑ k ∈ Finset.range m, (1/4 : ℝ)^(k+1)) ≤ 1/3 := by
    have hg : Summable (fun k : ℕ => (1/4 : ℝ)^(k+1)) := by
      simp_rw [pow_succ]
      exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _
    rw [← quarterPower_tail_sum]
    exact hg.sum_le_tsum _ (fun _ _ => by positivity)
  have hlow : -(∑ k ∈ Finset.range m, (1/4 : ℝ)^(k+1)) ≤
      ∑ k ∈ Finset.range m, agreementTerm i j t ω (k+1) := by
    rw [← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k _
    have h := neg_abs_le (agreementTerm i j t ω (k+1))
    rwa [agreementTerm_abs] at h
  unfold observedAgreementWeight
  rw [Finset.sum_range_succ', hone]
  linarith

theorem observedAgreementWeight_truncation {N : ℕ} (i j : Fin N) (t : ℤ)
    (m : ℕ) (ω : SeedPath N) :
    |observedAgreementWeight i j t m ω - agreementWeight i j t ω| ≤
      (1/4 : ℝ)^(m+1)/(1-1/4) := by
  have h := norm_sub_le_of_geometric_bound_of_hasSum (r := (1/4 : ℝ)) (C := 1)
    (by norm_num)
    (show ∀ k, ‖agreementTerm i j t ω k‖ ≤ 1*(1/4 : ℝ)^k from fun k => by
      simp [Real.norm_eq_abs, agreementTerm_abs])
    (agreementTerm_summable i j t ω).hasSum (m+1)
  simpa only [observedAgreementWeight, agreementWeight, Real.norm_eq_abs, one_mul] using h

end

end PoetFormal.DCC
