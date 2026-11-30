import PoetFormal.DCCCorrelationContrast
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! Conditional second moments turn the sample contrast into a scalar
population prediction loss. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def biasTrueCorrelation (t : ℤ) (ω : SeedPath 3) : ℝ := biasTrueCovariance t ω 0 1

theorem biasTrueCorrelation_abs_le (t : ℤ) (ω : SeedPath 3) : |biasTrueCorrelation t ω| ≤ 1/5 := by
  unfold biasTrueCorrelation
  rw [biasTrueCovariance_apply]
  simp only [Fin.zero_ne_one,ite_false,biasState]
  cases (copyPath (t-1) ω) 0 <;> norm_num [biasSign]

theorem biasTrueCorrelation_det_floor (t : ℤ) (ω : SeedPath 3) :
    (1/256 : ℝ) ≤ 1-(biasTrueCorrelation t ω)^2 := by
  have h := pow_le_pow_left₀ (abs_nonneg _) (biasTrueCorrelation_abs_le t ω) 2
  rw [sq_abs] at h
  linarith only [h]

theorem correlation_abs_lt_one_of_det_floor {r : ℝ} (h : (1/256 : ℝ) ≤ 1-r^2) : |r| < 1 := by
  apply (sq_lt_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs]
  linarith only [h]

private theorem bounded_integrable {f : SeedPath 3 → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ω, |f ω| ≤ C) : Integrable f biasPathLaw :=
  (integrable_const C).mono' hf.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)

theorem biasTrueCorrelation_past (t : ℤ) : Measurable[seedPast 3 t] (biasTrueCorrelation t) :=
  (biasTrueCovariance_measurable_past t 0 1).mono (biasShockPast_le t) le_rfl

theorem biasStationaryCorrelation_past (p : CorrelationQmlParam) (t : ℤ) :
    Measurable[seedPast 3 t] (biasStationaryCorrelation p t) := by
  unfold biasStationaryCorrelation
  simp only [pairDccCorrelation_entry]
  have h i j := biasStationaryCorrelationRaw_entry_past p t t le_rfl i j
  exact (h 0 1).div ((h 0 0).sqrt.mul (h 1 1).sqrt)

private theorem correlationExpectedContrast_abs_le {r s : ℝ} (hr : (1/256 : ℝ) ≤ 1-r^2)
    (hs : |s| ≤ 1) : |correlationExpectedContrast r s| ≤ 1280 := by
  let d := 1-r^2
  have hd : 0 < d := (by norm_num : (0 : ℝ) < 1/256).trans_le hr
  have hD : d ≤ 1 := sub_le_self _ (sq_nonneg _)
  have hir : d⁻¹ ≤ 256 := ((inv_le_inv₀ hd (by norm_num : (0 : ℝ) < 1/256)).2 hr).trans_eq (by norm_num)
  have hl := Real.log_le_sub_one_of_pos (inv_pos.2 hd)
  rw [Real.log_inv] at hl
  have hu := Real.log_le_sub_one_of_pos hd
  have hLog : |Real.log d| ≤ 256 := abs_le.mpr ⟨by linarith only [hl,hir],by linarith only [hu,hD]⟩
  have hR := (correlation_abs_lt_one_of_det_floor hr).le
  have hn : |2*r*s| ≤ 2 := by
    simp only [abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      _ ≤ (2 : ℝ)*1*1 := by gcongr
      _ = _ := by norm_num
  have hNum : |2-2*r*s| ≤ 4 :=
    (abs_sub _ _).trans (by rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith only [hn])
  have hFrac : |(2-2*r*s)/d| ≤ 1024 := by
    rw [abs_div,abs_of_pos hd,div_eq_mul_inv]
    exact (mul_le_mul hNum hir (inv_nonneg.2 hd.le) (by norm_num)).trans_eq (by norm_num)
  change |Real.log d+(2-2*r*s)/d| ≤ _
  exact (abs_add_le _ _).trans (by linarith only [hLog,hFrac])

theorem correlationExpectedContrast_integrable {r s : SeedPath 3 → ℝ} (hr : Measurable r)
    (hs : Measurable s) (hR : ∀ ω, (1/256 : ℝ) ≤ 1-(r ω)^2) (hS : ∀ ω, |s ω| ≤ 1) :
    Integrable (fun ω => correlationExpectedContrast (r ω) (s ω)) biasPathLaw := by
  apply bounded_integrable _ (fun ω => correlationExpectedContrast_abs_le (hR ω) (hS ω))
  have hd := (measurable_const (a := (1 : ℝ))).sub (hr.pow_const 2)
  exact hd.log.add (((measurable_const (a := (2 : ℝ))).sub ((hr.const_mul 2).mul hs)).div hd)

theorem biasShock_squared_sum (t : ℤ) (ω : SeedPath 3) :
    (biasShockPath t ω 0)^2+(biasShockPath t ω 1)^2 = 2 := by
  unfold biasShockPath
  rw [biasInnovation_square,biasInnovation_square]
  cases (ω t).2.2 2 <;> norm_num [biasAmplitude]

set_option maxHeartbeats 650000 in
theorem biasCorrelationExpectedContrast_eq_integral (t : ℤ) {r : SeedPath 3 → ℝ}
    (hR : Measurable[seedPast 3 t] r) (hFloor : ∀ ω, (1/256 : ℝ) ≤ 1-(r ω)^2) :
    (∫ ω, pairGaussianCorrelationLoss (r ω) (biasShockPath t ω 0) (biasShockPath t ω 1) ∂biasPathLaw) =
      ∫ ω, correlationExpectedContrast (r ω) (biasTrueCorrelation t ω) ∂biasPathLaw := by
  let d (ω : SeedPath 3) := 1-(r ω)^2
  let U (ω : SeedPath 3) := Real.log (d ω)+2/(d ω)
  let M (ω : SeedPath 3) := 2*r ω/(d ω)
  let X (ω : SeedPath 3) := biasShockPath t ω 0*biasShockPath t ω 1
  let s := biasTrueCorrelation t
  have hm := seedPast_le 3 t
  have hRm := hR.mono hm le_rfl
  have hU : Integrable U biasPathLaw := by
    simpa only [U,d,correlationExpectedContrast,mul_zero,sub_zero] using
      (correlationExpectedContrast_integrable hRm measurable_const hFloor
        (fun _ => by norm_num : ∀ ω : SeedPath 3, |(0 : ℝ)| ≤ 1))
  have hM : Measurable[seedPast 3 t] M :=
    (hR.const_mul 2).div (measurable_const.sub (hR.pow_const 2))
  have hMB (ω : SeedPath 3) : ‖M ω‖ ≤ 512 := by
    have hd : (0 : ℝ) < d ω := (by norm_num : (0 : ℝ) < 1/256).trans_le (hFloor ω)
    rw [Real.norm_eq_abs]
    dsimp only [M]
    rw [abs_div,abs_of_pos hd,abs_mul,abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hnum : 2*|r ω| ≤ 2 := mul_le_of_le_one_right (by norm_num) (correlation_abs_lt_one_of_det_floor (hFloor ω)).le
    exact ((div_le_div_of_nonneg_right hnum hd.le).trans
      (div_le_div_of_nonneg_left (by norm_num) (by norm_num) (hFloor ω))).trans_eq (by norm_num)
  have hX : Integrable X biasPathLaw := by
    have h0 := (measurable_pi_apply (0 : Fin 2)).comp (biasShockPath_measurable t)
    have h1 := (measurable_pi_apply (1 : Fin 2)).comp (biasShockPath_measurable t)
    apply bounded_integrable (h0.mul h1)
    intro ω
    change |biasShockPath t ω 0*biasShockPath t ω 1| ≤ 16
    rw [abs_mul]
    exact (mul_le_mul (biasCorrelationShock_abs_le_four t ω 0) (biasCorrelationShock_abs_le_four t ω 1)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  have hMX : Integrable (M*X) biasPathLaw := by
    exact hX.bdd_mul (hM.mono hm le_rfl).aestronglyMeasurable
      (Eventually.of_forall hMB)
  have hExp := condExp_mul_of_stronglyMeasurable_left hM.stronglyMeasurable hMX hX
  have hCond : biasPathLaw[X | seedPast 3 t] =ᵐ[biasPathLaw] s :=
    biasShock_condSecond_seedPast t 0 1
  have hPull : biasPathLaw[M*X | seedPast 3 t] =ᵐ[biasPathLaw] M*s :=
    hExp.trans (hCond.mono fun ω hω => by
      change M ω*(biasPathLaw[X | seedPast 3 t]) ω = M ω*s ω
      rw [hω])
  have hMS : Integrable (M*s) biasPathLaw := integrable_condExp.congr hPull
  have hEq := integral_congr_ae hPull
  rw [integral_condExp hm] at hEq
  calc
    _ = ∫ ω, (U-M*X) ω ∂biasPathLaw := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        simp only [pairGaussianCorrelationLoss,biasShock_squared_sum,U,M,d,X,Pi.sub_apply,Pi.mul_apply]
        ring
    _ = (∫ ω, U ω ∂biasPathLaw)-(∫ ω, (M*X) ω ∂biasPathLaw) := integral_sub hU hMX
    _ = ∫ ω, (U-M*s) ω ∂biasPathLaw := by
      rw [hEq,← integral_sub hU hMS]
      rfl
    _ = _ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun ω => by
        simp only [correlationExpectedContrast,U,M,d,s,Pi.sub_apply,Pi.mul_apply]
        ring

def biasCorrelationTrueRisk : ℝ :=
  ∫ ω, correlationExpectedContrast (biasTrueCorrelation 0 ω) (biasTrueCorrelation 0 ω) ∂biasPathLaw

theorem biasCorrelationPopulationRisk_eq_expectedContrast (p : CorrelationQmlParam) :
    biasCorrelationPopulationRisk p =
      ∫ ω, correlationExpectedContrast (biasStationaryCorrelation p 0 ω) (biasTrueCorrelation 0 ω) ∂biasPathLaw :=
  biasCorrelationExpectedContrast_eq_integral 0 (biasStationaryCorrelation_past p 0)
    (biasStationaryCorrelation_det_floor p 0)

theorem biasCorrelationTrueContrast_integrable :
    Integrable (fun ω => correlationExpectedContrast (biasTrueCorrelation 0 ω) (biasTrueCorrelation 0 ω)) biasPathLaw := by
  have h := (biasTrueCorrelation_past 0).mono (seedPast_le 3 0) le_rfl
  exact correlationExpectedContrast_integrable h h (biasTrueCorrelation_det_floor 0)
    (fun ω => (biasTrueCorrelation_abs_le 0 ω).trans (by norm_num))

theorem biasCorrelationRisk_excess_eq (p : CorrelationQmlParam) :
    biasCorrelationPopulationRisk p-biasCorrelationTrueRisk =
      ∫ ω, (correlationExpectedContrast (biasStationaryCorrelation p 0 ω) (biasTrueCorrelation 0 ω) -
        correlationExpectedContrast (biasTrueCorrelation 0 ω) (biasTrueCorrelation 0 ω)) ∂biasPathLaw := by
  rw [biasCorrelationPopulationRisk_eq_expectedContrast,biasCorrelationTrueRisk]
  have hR := (biasStationaryCorrelation_past p 0).mono (seedPast_le 3 0) le_rfl
  have hS := (biasTrueCorrelation_past 0).mono (seedPast_le 3 0) le_rfl
  exact (integral_sub (correlationExpectedContrast_integrable hR hS (biasStationaryCorrelation_det_floor p 0)
    (fun ω => (biasTrueCorrelation_abs_le 0 ω).trans (by norm_num))) biasCorrelationTrueContrast_integrable).symm

end
end PoetFormal.DCC
