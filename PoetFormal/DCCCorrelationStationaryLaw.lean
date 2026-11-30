import PoetFormal.DCCCorrelationStationaryLoss
import PoetFormal.MixingSampleMean

/-! Replacement of the distant seed history makes a later stationary loss
independent of an earlier loss. Both the reset probability and the DCC
persistence enter the covariance bound. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology ProbabilityTheory

namespace PoetFormal.DCC

noncomputable section

private def correlationRestartSeed : CopySeed 3 := (0,false,fun _ => false)

private theorem correlationRestart_measurable (c : ℤ) :
    Measurable[Mixing.futureSigma (fun j (ω : SeedPath 3) => ω j) c]
      (restartBefore c correlationRestartSeed) := by
  letI : MeasurableSpace (SeedPath 3) := Mixing.futureSigma (fun j (ω : SeedPath 3) => ω j) c
  apply Measurable.of_eval
  intro j
  by_cases h : c ≤ j
  · have hm : Measurable (fun ω : SeedPath 3 => ω j) := measurable_iff_comap_le.mpr
      (le_iSup_of_le j (le_iSup_of_le (Set.mem_Ici.mpr h) le_rfl))
    simpa only [restartBefore,ite_eq_left h] using hm
  · simpa only [restartBefore,ite_eq_right h] using
      (measurable_const : Measurable (fun _ : SeedPath 3 => correlationRestartSeed))

private def shockRestartDisagreement (c t : ℤ) : Set (SeedPath 3) :=
  {ω | biasShockPath t (restartBefore c correlationRestartSeed ω) ≠ biasShockPath t ω}

private theorem shockRestartDisagreement_measurable (c t : ℤ) : MeasurableSet (shockRestartDisagreement c t) :=
  (measurableSet_eq_fun ((biasShockPath_measurable t).comp (restartBefore_measurable c correlationRestartSeed))
    (biasShockPath_measurable t)).compl

private theorem shockRestartDisagreement_measure {c t : ℤ} {m : ℕ} (h : c ≤ t-(m : ℤ)) :
    biasPathLaw.real (shockRestartDisagreement c t) ≤ (1/2 : ℝ)^m := by
  have h0 : biasSeedLaw {z | 1 < z.1} = 0 := by
    have hh : ∀ᵐ z ∂biasSeedLaw, z.1 ≤ 1 := biasSeedLaw_valid.mono fun _ h => h.1
    simpa only [not_le] using ae_iff.mp hh
  have hC := restartBefore_disagreement_le biasSeedLaw (n := m) (L := 1)
    (t₀ := c) (t := t) (by simpa only [mul_one] using h) correlationRestartSeed
  simp only [h0,mul_zero,add_zero,biasSeedLaw_continues] at hC
  have hSub : shockRestartDisagreement c t ⊆ {ω | copyPath t (restartBefore c correlationRestartSeed ω) ≠ copyPath t ω} := by
    intro ω hω
    have hc : c ≤ t := by omega
    change biasShockPath t (restartBefore c correlationRestartSeed ω) ≠ biasShockPath t ω at hω
    intro hz
    apply hω
    unfold biasShockPath
    rw [hz]
    simp only [restartBefore,ite_eq_left hc]
  unfold Measure.real
  refine (ENNReal.toReal_mono (by simp) ((measure_mono hSub).trans hC)).trans ?_
  rw [ENNReal.toReal_pow,ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 175/576)]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

private theorem stationaryRaw_restart_error (p : CorrelationQmlParam) (t : ℤ) (ω ξ : SeedPath 3) (m : ℕ)
    (h : ∀ j : ℕ, 1 ≤ j → j ≤ m → biasShockPath (t-(j : ℤ)) ω = biasShockPath (t-(j : ℤ)) ξ) :
    ‖biasStationaryCorrelationRaw p t ω-biasStationaryCorrelationRaw p t ξ‖ ≤ 64*(3/4 : ℝ)^m := by
  obtain ⟨_,hb,_,hbB⟩ := correlationQmlParam_bounds p
  induction m generalizing t with
  | zero =>
    rw [pow_zero,mul_one]
    have h₁ := biasStationaryCorrelationRaw_norm p t ω
    have h₂ := biasStationaryCorrelationRaw_norm p t ξ
    exact (norm_sub_le _ _).trans (by linarith only [h₁,h₂])
  | succ m ih =>
    have hNow : biasShockPath (t-1) ω = biasShockPath (t-1) ξ := by simpa only [Nat.cast_one] using h 1 (by omega) (by omega)
    have hPast : ∀ j : ℕ, 1 ≤ j → j ≤ m →
        biasShockPath (t-1-(j : ℤ)) ω = biasShockPath (t-1-(j : ℤ)) ξ := by
      intro j hj hj'
      simpa only [show t-((j+1 : ℕ) : ℤ)=t-1-(j : ℤ) by omega] using h (j+1) (by omega) (by omega)
    rw [biasStationaryCorrelationRaw_recursion p t ω,biasStationaryCorrelationRaw_recursion p t ξ,
      hNow,add_sub_add_left_eq_sub,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hb,pow_succ]
    exact (mul_le_mul hbB (ih (t-1) hPast) (norm_nonneg _) (by norm_num)).trans_eq (by ring)

private def correlationRestartGoodCost : ℝ := 8397312*correlationNormalizationConstant*64

private theorem stationaryLoss_restart_error (p : CorrelationQmlParam) (t : ℤ) (ω ξ : SeedPath 3) (m : ℕ)
    (h : ∀ j : ℕ, j ≤ m → biasShockPath (t-(j : ℤ)) ω = biasShockPath (t-(j : ℤ)) ξ) :
    |biasStationaryCorrelationLoss p t ω-biasStationaryCorrelationLoss p t ξ| ≤
      correlationRestartGoodCost*(3/4 : ℝ)^m := by
  have hNow : biasShockPath t ω = biasShockPath t ξ := by simpa only [Nat.cast_zero,sub_zero] using h 0 (by omega)
  have hRaw := stationaryRaw_restart_error p t ω ξ m (fun j _ hj => h j hj)
  have hCorr := pairCorrelation_error (biasStationaryCorrelationRaw p t ω) (biasStationaryCorrelationRaw p t ξ)
    (biasStationaryCorrelationRaw_floor p t ω) (biasStationaryCorrelationRaw_floor p t ξ)
    (biasStationaryCorrelationRaw_norm p t ξ)
  have hC : |biasStationaryCorrelation p t ω-biasStationaryCorrelation p t ξ| ≤
      correlationNormalizationConstant*(64*(3/4 : ℝ)^m) :=
    hCorr.trans (mul_le_mul_of_nonneg_left hRaw correlationNormalizationConstant_nonneg)
  unfold biasStationaryCorrelationLoss
  rw [hNow]
  have hL := pairGaussianCorrelationLoss_error_256 (biasStationaryCorrelation_det_floor p t ω)
    (biasStationaryCorrelation_det_floor p t ξ) (biasCorrelationShock_abs_le_four t ξ 0)
    (biasCorrelationShock_abs_le_four t ξ 1) (biasCorrelationShock_abs_le_four t ξ 0)
    (biasCorrelationShock_abs_le_four t ξ 1)
  simp only [sub_self,abs_zero,add_zero] at hL
  exact (hL.trans (mul_le_mul_of_nonneg_left hC (by norm_num))).trans_eq
    (by unfold correlationRestartGoodCost; ring)

private theorem resetWindow_mass {c t : ℤ} {m : ℕ} (h : c ≤ t-((2*m : ℕ) : ℤ)) :
    biasPathLaw.real (⋃ j : Fin (m+1), shockRestartDisagreement c (t-(j.val : ℤ))) ≤
      2*(3/4 : ℝ)^m := by
  have hWin (j : Fin (m+1)) : c ≤ t-(j.val : ℤ)-(m : ℤ) := by have hj := j.isLt; omega
  have hPow (k : ℕ) : ((k : ℝ)+2)*(1/2 : ℝ)^k ≤ 2*(3/4 : ℝ)^k := by
    induction k with
    | zero => norm_num
    | succ k ih =>
      rw [Nat.cast_succ,pow_succ,pow_succ]
      calc
        _ = (((k : ℝ)+1+2)*(1/2))*(1/2 : ℝ)^k := by ring
        _ ≤ ((3/4)*((k : ℝ)+2))*(1/2 : ℝ)^k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          linarith only [Nat.cast_nonneg (α := ℝ) k]
        _ = (3/4)*(((k : ℝ)+2)*(1/2 : ℝ)^k) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left ih (by norm_num)).trans_eq (by ring)
  calc
    _ ≤ ∑ j : Fin (m+1), biasPathLaw.real (shockRestartDisagreement c (t-(j.val : ℤ))) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ _j : Fin (m+1), (1/2 : ℝ)^m := Finset.sum_le_sum fun j _ => shockRestartDisagreement_measure (hWin j)
    _ ≤ ((m : ℝ)+2)*(1/2 : ℝ)^m := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_succ]
      gcongr <;> norm_num
    _ ≤ _ := hPow m

private theorem memLp_bound {f : SeedPath 3 → ℝ} (hf : Measurable f) {C : ℝ}
    (hb : ∀ ω, |f ω| ≤ C) : MemLp f 2 biasPathLaw :=
  (memLp_const C).mono' hf.aestronglyMeasurable (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hb ω)

private theorem abs_covariance_le_integral_abs {F G : SeedPath 3 → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hF : MemLp F 2 biasPathLaw) (hG : MemLp G 2 biasPathLaw) (hB : ∀ ω, |F ω| ≤ C) :
    |cov[F,G; biasPathLaw]| ≤ 2*C*(∫ ω, |G ω| ∂biasPathLaw) := by
  rw [covariance_eq_sub hF hG]
  have hIG : Integrable G biasPathLaw := hG.integrable (by norm_num)
  have hProd : ∫ ω, |(F*G) ω| ∂biasPathLaw ≤ ∫ ω, C*|G ω| ∂biasPathLaw := by
    apply integral_mono (hF.integrable_mul hG).abs (hIG.abs.const_mul C)
    intro ω
    change |F ω*G ω| ≤ C*|G ω|
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hB ω) (abs_nonneg _)
  rw [integral_const_mul] at hProd
  have hA : |∫ ω, (F*G) ω ∂biasPathLaw| ≤ C*(∫ ω, |G ω| ∂biasPathLaw) := by
    have h := norm_integral_le_integral_norm (μ := biasPathLaw) (F*G)
    simp only [Real.norm_eq_abs] at h
    exact h.trans hProd
  have hB' : |∫ ω, F ω ∂biasPathLaw| ≤ C := by
    have hBF : ∀ᵐ ω ∂biasPathLaw, ‖F ω‖ ≤ C :=
      Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using hB ω
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using
      norm_integral_le_of_norm_le_const (μ := biasPathLaw) hBF
  have hG' : |∫ ω, G ω ∂biasPathLaw| ≤ ∫ ω, |G ω| ∂biasPathLaw := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := biasPathLaw) G
  refine (abs_sub _ _).trans ?_
  rw [abs_mul]
  exact (add_le_add hA (mul_le_mul hB' hG' (abs_nonneg _) hC)).trans_eq (by ring)

def correlationCovarianceEnvelopeConstant : ℝ :=
  4*correlationPeriodLossBound*(correlationRestartGoodCost+4*correlationPeriodLossBound)

theorem correlationCovarianceEnvelopeConstant_nonneg : 0 ≤ correlationCovarianceEnvelopeConstant := by
  have h := correlationNormalizationConstant_nonneg
  unfold correlationCovarianceEnvelopeConstant correlationPeriodLossBound correlationRestartGoodCost
  positivity

set_option maxHeartbeats 1050000 in
private theorem abs_covariance_stationary_ordered (p : CorrelationQmlParam) (s t : ℤ) (hst : s ≤ t) :
    |cov[biasStationaryCorrelationLoss p s,biasStationaryCorrelationLoss p t; biasPathLaw]| ≤
      correlationCovarianceEnvelopeConstant*(9/10 : ℝ)^(t-s).natAbs := by
  let F := biasStationaryCorrelationLoss p s
  let G := biasStationaryCorrelationLoss p t
  let C := correlationPeriodLossBound
  let A := correlationRestartGoodCost
  have hC : 0 ≤ C := by norm_num [C,correlationPeriodLossBound]
  have hA : 0 ≤ A := by
    have h := correlationNormalizationConstant_nonneg
    unfold A correlationRestartGoodCost
    positivity
  have hF := biasStationaryCorrelationLoss_memLp p s
  have hG := biasStationaryCorrelationLoss_memLp p t
  have hFB := biasStationaryCorrelationLoss_abs_le p s
  have hGB := biasStationaryCorrelationLoss_abs_le p t
  change |cov[F,G; biasPathLaw]| ≤ _
  by_cases he : s=t
  · have hI : ∫ ω, |G ω| ∂biasPathLaw ≤ C := by
      have h := integral_mono (hG.integrable (by norm_num)).abs (integrable_const C) hGB
      simpa only [integral_const,probReal_univ,smul_eq_mul,one_mul] using h
    rw [he,sub_self,Int.natAbs_zero,pow_zero,mul_one]
    have h := (abs_covariance_le_integral_abs hC hF hG hFB).trans
      (mul_le_mul_of_nonneg_left hI (by positivity : 0 ≤ 2*C))
    refine h.trans ?_
    change 2*C*C ≤ 4*C*(A+4*C)
    nlinarith only [mul_nonneg hC hA,sq_nonneg C]
  let c := s+1
  let m := ((t-c).toNat)/2
  let xi := restartBefore c correlationRestartSeed
  let H := G ∘ xi
  let future := Mixing.futureSigma (fun j (ω : SeedPath 3) => ω j) c
  have hTm : c ≤ t-((2*m : ℕ) : ℤ) := by dsimp only [c,m]; omega
  have hHm : Measurable[future] H := (biasStationaryCorrelationLoss_measurable p t).comp (correlationRestart_measurable c)
  have hH := memLp_bound ((biasStationaryCorrelationLoss_measurable p t).comp
    (restartBefore_measurable c correlationRestartSeed)) (fun ω => hGB (xi ω))
  have hd : Disjoint (Set.Iic s) (Set.Ici c) := by
    rw [Set.disjoint_left]
    intro j hj hj'
    have := Set.mem_Iic.mp hj
    have := Set.mem_Ici.mp hj'
    dsimp only [c] at *; omega
  have hInd : Indep (seedPast 3 c) future biasPathLaw := by
    have hh := indep_iSup_of_disjoint (fun j : ℤ =>
      (measurable_pi_apply (X := fun _ : ℤ => CopySeed 3) j).comap_le)
      (IIDSourceProcess.independent biasSeedLaw) hd
    simpa only [seedPast,c,add_sub_cancel_right,future,biasPathLaw] using hh
  have hFH : IndepFun F H biasPathLaw := indep_of_indep_of_le hInd (biasStationaryCorrelationLoss_past p s).comap_le hHm.comap_le
  have hZero := hFH.covariance_eq_zero hF hH
  let B := ⋃ j : Fin (m+1), shockRestartDisagreement c (t-(j.val : ℤ))
  have hBm : @MeasurableSet _ (MeasurableSpace.pi : MeasurableSpace (SeedPath 3)) B :=
    MeasurableSet.iUnion fun j => shockRestartDisagreement_measurable c (t-(j.val : ℤ))
  have hB : biasPathLaw.real B ≤ 2*(3/4 : ℝ)^m := resetWindow_mass hTm
  have hPoint (ω : SeedPath 3) : |(G-H) ω| ≤ A*(3/4 : ℝ)^m+B.indicator (fun _ => 2*C) ω := by
    change |G ω-G (xi ω)| ≤ _
    by_cases hω : ω ∈ B
    · rw [Set.indicator_of_mem hω]
      have h := (abs_sub _ _).trans (add_le_add (hGB ω) (hGB (xi ω)))
      linarith only [h,show 0 ≤ A*(3/4 : ℝ)^m by positivity]
    · rw [Set.indicator_of_notMem hω,add_zero]
      apply stationaryLoss_restart_error
      intro j hj
      have hJ : ω ∉ shockRestartDisagreement c (t-(j : ℤ)) :=
        fun hz => hω (Set.mem_iUnion.mpr ⟨⟨j,by omega⟩,hz⟩)
      exact (not_ne_iff.mp hJ).symm
  have hInt : ∫ ω, |(G-H) ω| ∂biasPathLaw ≤ (A+4*C)*(3/4 : ℝ)^m := by
    have hi := integral_mono ((hG.sub hH).integrable (by norm_num)).abs
      ((integrable_const (A*(3/4 : ℝ)^m)).add ((integrable_const (2*C)).indicator hBm)) hPoint
    change (∫ ω, |(G-H) ω| ∂biasPathLaw) ≤
      ∫ ω, A*(3/4 : ℝ)^m+B.indicator (fun _ => 2*C) ω ∂biasPathLaw at hi
    rw [integral_add (integrable_const _) ((integrable_const _).indicator hBm)] at hi
    simp only [integral_const,probReal_univ,integral_indicator_const _ hBm,smul_eq_mul,one_mul] at hi
    exact hi.trans ((add_le_add le_rfl (mul_le_mul_of_nonneg_right hB (by positivity : 0 ≤ 2*C))).trans_eq (by ring))
  have hCov : cov[F,G-H; biasPathLaw] = cov[F,G; biasPathLaw] := by
    rw [covariance_sub_right hF hG hH,hZero,sub_zero]
  have hPow : (3/4 : ℝ)^m ≤ 2*(9/10 : ℝ)^(t-s).natAbs := by
    have hm : (t-s).natAbs ≤ 2*m+2 := by dsimp only [c,m]; omega
    have hh := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 9/10) (by norm_num) hm
    rw [pow_add,pow_mul] at hh
    calc
      _ ≤ ((9/10 : ℝ)^2)^m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
      _ ≤ _ := by
        have hP : 0 ≤ (9/10 : ℝ)^(t-s).natAbs := by positivity
        rw [show (9/10 : ℝ)^2 = 81/100 by norm_num] at hh
        have hL : (81/100 : ℝ)*((9/10 : ℝ)^2)^m ≤ (9/10 : ℝ)^(t-s).natAbs := by
          simpa only [show (9/10 : ℝ)^2 = 81/100 by norm_num,mul_comm] using hh
        linarith only [hL,hP]
  rw [← hCov]
  calc
    _ ≤ 2*C*(∫ ω, |(G-H) ω| ∂biasPathLaw) := abs_covariance_le_integral_abs hC hF (hG.sub hH) hFB
    _ ≤ 2*C*((A+4*C)*(3/4 : ℝ)^m) := mul_le_mul_of_nonneg_left hInt (by positivity)
    _ ≤ 2*C*((A+4*C)*(2*(9/10 : ℝ)^(t-s).natAbs)) := by gcongr
    _ = _ := by unfold correlationCovarianceEnvelopeConstant; change _ = 4*C*(A+4*C)*(9/10 : ℝ)^(t-s).natAbs; ring

theorem biasStationaryCorrelationLoss_covariance_decay (p : CorrelationQmlParam) (s t : ℤ) :
    |cov[biasStationaryCorrelationLoss p s,biasStationaryCorrelationLoss p t; biasPathLaw]| ≤
      correlationCovarianceEnvelopeConstant*(9/10 : ℝ)^(s-t).natAbs := by
  rcases le_total s t with h | h
  · simpa only [show (s-t).natAbs = (t-s).natAbs from by rw [← Int.natAbs_neg (t-s)]; ring_nf] using
      abs_covariance_stationary_ordered p s t h
  · rw [covariance_comm]
    exact abs_covariance_stationary_ordered p t s h

end
end PoetFormal.DCC
