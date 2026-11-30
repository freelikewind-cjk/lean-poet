import PoetFormal.DCCBiasRefitProbability
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! A stable shared correlation weight yields a positive probability of
nonvanishing error at the single terminal forecast time. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators Topology Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def biasTerminalRefitError (n : ℕ) (ω : SeedPath 3) (a b c rate : ℝ)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) : ℝ :=
  ‖(biasRefittedResidualBlock n ω a b c rate initial).covariance (n+1) -
    biasTrueCovariance ((n+1 : ℕ) : ℤ) ω‖

private theorem biasTerminalRun_measureReal (len start : ℕ) (positive : Bool) :
    biasPathLaw.real (biasResetHistoryHit start (fun _ : Fin len => positive)) =
      (biasSeedLaw.real {biasResetPacket positive})^len := by
  simp [measureReal_def,biasResetHistoryHit_measure,ENNReal.toReal_pow]

set_option maxHeartbeats 600000 in
/-- Finite-sample terminal risk bound. The loss of probability is the sum
of the two concentration tails. Both fits and targets can use every
observation, including those in the terminal run. -/
theorem biasDccRefit_terminal_risk_lower {len n : ℕ} (hlen : 0 < len) (hn : len ≤ n)
    (a b C : SeedPath 3 → ℝ) (initial : SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    {B Cmax rate δ δw reference : ℝ} (hB₁ : B < 1)
    (href₀ : 0 ≤ reference) (href₁ : reference ≤ 1) (hδ : 0 < δ)
    (hSmall : 6*B^len+2*δ+4*δw ≤ 1/160000000) (hr : 0 ≤ rate) (hThreshold : 8*Cmax*rate ≤ δ)
    (hC : ∀ ω, 0 ≤ C ω ∧ C ω ≤ Cmax)
    (hFit : ∀ ω, 0 ≤ a ω ∧ 0 ≤ b ω ∧ a ω+b ω ≤ 1 ∧ b ω ≤ B ∧ ‖initial ω‖ ≤ 3)
    (positive : Bool) (hGap : (1/2000 : ℝ) ≤ |biasRunCorrelation reference (425/3208) positive 0 1 -
      biasDccCorrelation (1/8) positive true false 0 1|) :
    (biasSeedLaw.real {biasResetPacket positive})^len ≤
      biasPathLaw.real {ω | (1/4000 : ℝ) ≤ biasTerminalRefitError n ω (a ω) (b ω) (C ω) rate (initial ω)} +
      1088/((n : ℝ)*δ^2) + biasPathLaw.real {ω | δw ≤ |a ω/(1-b ω)-reference|} := by
  let start := n+1-len
  have hEnd : start+len = n+1 := by dsimp [start]; omega
  let H := biasResetHistoryHit start (fun _ : Fin len => positive)
  let G : Set (SeedPath 3) := {ω | (1/4000 : ℝ) ≤
    biasTerminalRefitError n ω (a ω) (b ω) (C ω) rate (initial ω)}
  let E : Set (SeedPath 3) := {ω | δ <
    ‖standardizedShockTarget (biasGarchInput ω) n-biasDccTarget (425/3208)‖}
  let W : Set (SeedPath 3) := {ω | δw ≤ |a ω/(1-b ω)-reference|}
  have hInc : H ⊆ G ∪ E ∪ W := by
    intro ω hH
    by_cases hW : ω ∈ W
    · exact Or.inr hW
    by_cases hE : ω ∈ E
    · exact Or.inl (Or.inr hE)
    refine Or.inl (Or.inl ?_)
    obtain ⟨ha,hb,hAB,hB,hI⟩ := hFit ω
    let block := biasRefittedResidualBlock n ω (a ω) (b ω) (C ω) rate (initial ω)
    let emp := standardizedShockTarget (biasGarchInput ω) n
    let S := standardizedResidualTarget (biasGarchInput ω) n (C ω) rate
    have hEmp : ‖emp-biasDccTarget (425/3208)‖ ≤ δ := le_of_not_gt hE
    have hS : ‖S-biasDccTarget (425/3208)‖ ≤ 2*δ := by
      rw [← sub_add_sub_cancel S emp (biasDccTarget (425/3208))]
      have hc : 8*C ω*rate ≤ δ :=
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC ω).2 (by norm_num)) hr).trans hThreshold
      exact (norm_add_le _ _).trans ((add_le_add
        ((biasResidualTarget_threshold_error_le n ω (hC ω).1 hr).trans hc) hEmp).trans_eq (by ring))
    have hShock (t : ℕ) : block.inputs.shock t = biasShockPath t ω := biasGarchInput_standardized ω t
    have hRun (i : ℕ) (hi : i < len) : block.inputs.shock (start+i) = biasInnovation positive true false := by
      rw [hShock]
      apply biasShock_at_resetPacket
      exact Set.mem_iInter.mp hH (⟨i,hi⟩ : Fin len)
    have hW' : |a ω/(1-b ω)-reference| ≤ δw := (lt_of_not_ge hW).le
    have hBudget : 6*B^len+2*δ+4*|a ω/(1-b ω)-reference| ≤ 1/160000000 := by
      linarith only [hW',hSmall]
    have h := biasDccRefit_run_gap block.inputs ω ha hb hAB hB hB₁ href₀ href₁ hS hI hShock
      hlen hBudget positive start hRun hGap
    change (1/4000 : ℝ) ≤ ‖block.covariance (n+1)-biasTrueCovariance ((n+1 : ℕ) : ℤ) ω‖
    rw [biasRefittedResidualBlock_covariance]
    simpa only [hEnd] using h
  have hE : biasPathLaw.real E ≤ 1088/((n : ℝ)*δ^2) := biasSampleTarget_opNorm_tail (hlen.trans_le hn) hδ
  calc
    _ = biasPathLaw.real H := (biasTerminalRun_measureReal len start positive).symm
    _ ≤ biasPathLaw.real (G ∪ E ∪ W) := measureReal_mono hInc (measure_ne_top _ _)
    _ ≤ (biasPathLaw.real G + 1088/((n : ℝ)*δ^2)) + biasPathLaw.real W :=
      (measureReal_union_le _ _).trans
        (add_le_add ((measureReal_union_le G E).trans (add_le_add le_rfl hE)) le_rfl)

set_option maxHeartbeats 600000 in
/-- The terminal forecast stays separated with positive probability when
the effective fitted weight converges in probability. The limit can be
pseudo-true and the two fitted coefficients need not converge separately. -/
theorem biasDccRefit_terminal_risk_eventually_positive
    (a b C : ℕ → SeedPath 3 → ℝ) (initial : ℕ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (rate : ℕ → ℝ) {B Cmax reference : ℝ} (hB₀ : 0 ≤ B) (hB₁ : B < 1)
    (href₀ : 0 ≤ reference) (href₁ : reference ≤ 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3)
    (hWeight : TendstoInMeasure biasPathLaw (fun n ω => a n ω/(1-b n ω)) atTop (fun _ => reference)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c ≤ biasPathLaw.real {ω | (1/4000 : ℝ) ≤
        biasTerminalRefitError n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)} := by
  obtain ⟨positive,hGap⟩ := biasRun_refit_uniform_gap href₀ href₁
  let δ : ℝ := 1/1920000000
  have hδ : 0 < δ := by norm_num [δ]
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one hB₀ hB₁
  have hL : ∀ᶠ len : ℕ in atTop, B^len < δ := hPow (Iio_mem_nhds hδ)
  obtain ⟨len,hlen,hLength⟩ := ((eventually_gt_atTop (0 : ℕ)).and hL).exists
  have hSmall : 6*B^len+2*δ+4*δ ≤ 1/160000000 := by dsimp [δ] at hLength ⊢; linarith only [hLength]
  let p := (biasSeedLaw.real {biasResetPacket positive})^len
  have hP : 0 < p := pow_pos (ENNReal.toReal_pos (biasResetPacket_mass_pos positive).ne'
    (measure_ne_top _ _)) _
  refine ⟨p/2,half_pos hP,?_⟩
  have hMul : Tendsto (fun n => 8*Cmax*rate n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := 8*Cmax)).mul hRate
  have hT : Tendsto (fun (n : ℕ) => 1088/((n : ℝ)*δ^2)) atTop (𝓝 0) := by
    simpa only [div_div,zero_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (1088 : ℝ)).div_const (δ^2)
  have hW : Tendsto (fun n => biasPathLaw.real {ω | δ ≤ |a n ω/(1-b n ω)-reference|}) atTop (𝓝 0) := by
    simpa only [Real.norm_eq_abs] using (tendstoInMeasure_iff_measureReal_norm.mp hWeight δ hδ)
  have hTail := hT.add hW
  rw [zero_add] at hTail
  filter_upwards [eventually_ge_atTop len,hMul (Iio_mem_nhds hδ),hTail (Iio_mem_nhds (half_pos hP))]
    with n hn hThresh hBad
  have h := biasDccRefit_terminal_risk_lower hlen hn (a n) (b n) (C n) (initial n)
    hB₁ href₀ href₁ hδ hSmall (hr n) (le_of_lt hThresh) (hC n) (hFit n) positive hGap
  change p ≤ _ at h
  change _ + _ < p/2 at hBad
  linarith only [h,hBad]

end
end PoetFormal.DCC
