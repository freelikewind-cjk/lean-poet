import PoetFormal.DCCCorrelationStationary

/-! Population loss for the stationary reference calculation. Bounds in this
file are simultaneous in the two correlation parameters. -/

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

def biasStationaryCorrelation (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) : ℝ :=
  conditionalCovariance (fun _ => 1) (biasStationaryCorrelationRaw p t ω) 0 1

def biasStationaryCorrelationLoss (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) : ℝ :=
  pairGaussianCorrelationLoss (biasStationaryCorrelation p t ω) (biasShockPath t ω 0) (biasShockPath t ω 1)

def biasStationaryCorrelationAverage (p : CorrelationQmlParam) (n : ℕ) (ω : SeedPath 3) : ℝ :=
  (n : ℝ)⁻¹ * ∑ k : Fin n, biasStationaryCorrelationLoss p ((k.val : ℤ)+1) ω

def biasCorrelationPopulationRisk (p : CorrelationQmlParam) : ℝ :=
  ∫ ω, biasStationaryCorrelationLoss p 0 ω ∂biasPathLaw

theorem biasStationaryCorrelation_det_floor (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    (1/256 : ℝ) ≤ 1-(biasStationaryCorrelation p t ω)^2 := by
  let Q := biasStationaryCorrelationRaw p t ω
  have hM : Q 1 1 ≤ 32 := (le_abs_self _).trans ((matrix_entry_abs_le_operator_norm Q 1 1).trans
    (biasStationaryCorrelationRaw_norm p t ω))
  exact (show (1/256 : ℝ) = (1/8)/32 by norm_num).le.trans
    (pairDccCorrelation_det_floor (by norm_num) (biasStationaryCorrelationRaw_floor p t ω) hM)

theorem pairGaussianCorrelationLoss_error_256 {r s x y u v : ℝ}
    (hr : (1/256 : ℝ) ≤ 1-r^2) (hs : (1/256 : ℝ) ≤ 1-s^2)
    (hx : |x| ≤ 4) (hy : |y| ≤ 4) (hu : |u| ≤ 4) (hv : |v| ≤ 4) :
    |pairGaussianCorrelationLoss r x y-pairGaussianCorrelationLoss s u v| ≤
      8397312*(|r-s|+|x-u|+|y-v|) := by
  have h := pairGaussianCorrelationLoss_error (by norm_num : (0 : ℝ) < 1/256) hr hs hx hy hu hv
  rw [show (34/(1/256 : ℝ)+128/(1/256 : ℝ)^2) = 8397312 by norm_num] at h
  exact h

def correlationPeriodLossBound : ℝ := 9*8397312

theorem biasStationaryCorrelationLoss_abs_le (p : CorrelationQmlParam) (t : ℤ) (ω : SeedPath 3) :
    |biasStationaryCorrelationLoss p t ω| ≤ correlationPeriodLossBound := by
  let r := biasStationaryCorrelation p t ω
  have hdet : (1/256 : ℝ) ≤ 1-r^2 := biasStationaryCorrelation_det_floor p t ω
  have hr : |r| ≤ 1 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    linarith only [hdet]
  have hx := biasCorrelationShock_abs_le_four t ω 0
  have hy := biasCorrelationShock_abs_le_four t ω 1
  have h := pairGaussianCorrelationLoss_error_256 hdet (by norm_num : (1/256 : ℝ) ≤ 1-0^2)
    hx hy (by norm_num : |(0 : ℝ)| ≤ 4) (by norm_num : |(0 : ℝ)| ≤ 4)
  simp only [show pairGaussianCorrelationLoss 0 0 0 = 0 by norm_num [pairGaussianCorrelationLoss],sub_zero] at h
  change |biasStationaryCorrelationLoss p t ω| ≤ _
  exact h.trans (by unfold correlationPeriodLossBound; linarith only [hr,hx,hy])

private theorem biasCorrelationRawWindow_entry_past (p : CorrelationQmlParam) (n : ℕ) (t past : ℤ)
    (ht : t ≤ past) (i j : Fin 2) :
    Measurable[seedPast 3 past] (fun ω => biasCorrelationRawWindow p n t ω i j) := by
  induction n generalizing t with
  | zero => exact measurable_const
  | succ n ih =>
    have hz := biasShock_seedPast_measurable past (t-1) (by omega : t-1 < past)
    have hi := (measurable_pi_apply i).comp hz
    have hj := (measurable_pi_apply j).comp hz
    simp only [biasCorrelationRawWindow,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
    exact (measurable_const.add ((hi.mul hj).const_mul _)).add ((ih (t-1) (by omega)).const_mul _)

theorem biasStationaryCorrelationRaw_entry_past (p : CorrelationQmlParam) (t past : ℤ)
    (ht : t ≤ past) (i j : Fin 2) :
    Measurable[seedPast 3 past] (fun ω => biasStationaryCorrelationRaw p t ω i j) := by
  letI : MeasurableSpace (SeedPath 3) := seedPast 3 past
  refine measurable_of_tendsto_metrizable (fun n => biasCorrelationRawWindow_entry_past p n t past ht i j)
    (tendsto_pi_nhds.mpr fun ω => ?_)
  have hc : Continuous (fun A : Matrix (Fin 2) (Fin 2) ℝ => A i j) := by fun_prop
  exact (hc.tendsto _).comp (biasStationaryCorrelationRaw_tendsto p t ω)

theorem biasStationaryCorrelationLoss_past (p : CorrelationQmlParam) (t : ℤ) :
    Measurable[seedPast 3 (t+1)] (biasStationaryCorrelationLoss p t) := by
  let R := biasStationaryCorrelation p t
  have hR : Measurable[seedPast 3 (t+1)] R := by
    unfold R biasStationaryCorrelation
    simp only [pairDccCorrelation_entry]
    have h i j := biasStationaryCorrelationRaw_entry_past p t (t+1) (by omega) i j
    exact (h 0 1).div ((h 0 0).sqrt.mul (h 1 1).sqrt)
  have hz := biasShock_seedPast_measurable (t+1) t (by omega : t < t+1)
  have hx := (measurable_pi_apply (0 : Fin 2)).comp hz
  have hy := (measurable_pi_apply (1 : Fin 2)).comp hz
  have hd := (measurable_const (a := (1 : ℝ))).sub (hR.pow_const 2)
  exact hd.log.add (((hx.pow_const 2).add (hy.pow_const 2)).sub
    (((hR.const_mul 2).mul hx).mul hy) |>.div hd)

theorem biasStationaryCorrelationLoss_measurable (p : CorrelationQmlParam) (t : ℤ) :
    Measurable (biasStationaryCorrelationLoss p t) :=
  (biasStationaryCorrelationLoss_past p t).mono (seedPast_le 3 (t+1)) le_rfl

private theorem biasCorrelationLoss_shock_shift (t k : ℤ) (ω : SeedPath 3) :
    biasShockPath t (fun j => ω (j+k)) = biasShockPath (t+k) ω := by
  unfold biasShockPath
  rw [copyPath_shift]

private theorem biasCorrelationRawWindow_shift (p : CorrelationQmlParam) (n : ℕ) (t k : ℤ)
    (ω : SeedPath 3) : biasCorrelationRawWindow p n t (fun j => ω (j+k)) =
      biasCorrelationRawWindow p n (t+k) ω := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    simp only [biasCorrelationRawWindow,biasCorrelationLoss_shock_shift,ih,
      show t-1+k=t+k-1 by omega]

theorem biasStationaryCorrelationLoss_shift (p : CorrelationQmlParam) (t k : ℤ) (ω : SeedPath 3) :
    biasStationaryCorrelationLoss p t (fun j => ω (j+k)) = biasStationaryCorrelationLoss p (t+k) ω := by
  have hRaw : biasStationaryCorrelationRaw p t (fun j => ω (j+k)) = biasStationaryCorrelationRaw p (t+k) ω :=
    congrArg (limUnder atTop) (funext fun n => biasCorrelationRawWindow_shift p n t k ω)
  unfold biasStationaryCorrelationLoss biasStationaryCorrelation
  rw [hRaw,biasCorrelationLoss_shock_shift]

theorem biasStationaryCorrelationLoss_memLp (p : CorrelationQmlParam) (t : ℤ) :
    MemLp (biasStationaryCorrelationLoss p t) 2 biasPathLaw :=
  (memLp_const correlationPeriodLossBound).mono' (biasStationaryCorrelationLoss_measurable p t).aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_eq_abs] using biasStationaryCorrelationLoss_abs_le p t ω)

theorem biasCorrelationPopulationRisk_eq_integral (p : CorrelationQmlParam) (t : ℤ) :
    biasCorrelationPopulationRisk p = ∫ ω, biasStationaryCorrelationLoss p t ω ∂biasPathLaw := by
  let S (ω : SeedPath 3) : SeedPath 3 := fun j => ω (j+t)
  have hm : Measurable S := by fun_prop
  have hShift : biasPathLaw.map S = biasPathLaw := IIDSourceProcess.shift_law biasSeedLaw t
  unfold biasCorrelationPopulationRisk
  nth_rw 1 [← hShift]
  rw [integral_map hm.aemeasurable (biasStationaryCorrelationLoss_measurable p 0).aestronglyMeasurable]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω => by simpa only [S,zero_add] using biasStationaryCorrelationLoss_shift p 0 t ω

theorem biasReferenceCorrelationLoss_initialization_error (p : CorrelationQmlParam) (n : ℕ)
    (ω : SeedPath 3) :
    |biasReferenceCorrelationLoss ω n p-biasStationaryCorrelationAverage p n ω| ≤
      (8397312*correlationNormalizationConstant*192)*(n : ℝ)⁻¹ := by
  let g := biasVaryingGarchInput ω
  let S := biasDccTarget (425/3208)
  let d := correlationQmlInputs g S p
  let f (t : ℕ) := pairGaussianCorrelationLoss
    (conditionalCovariance (fun _ => 1) (rawState d t) 0 1) (d.shock t 0) (d.shock t 1)
  let u (t : ℕ) := biasStationaryCorrelationLoss p (t : ℤ) ω
  let K := 8397312*correlationNormalizationConstant*64
  have hK : 0 ≤ K := by
    dsimp only [K]
    have h := correlationNormalizationConstant_nonneg
    positivity
  have hPer (t : ℕ) : |f t-u t| ≤ K*(3/4 : ℝ)^t := by
    have hF : d.shock t = biasShockPath (t : ℤ) ω := biasVaryingGarchInput_standardized ω t
    let Q := rawState d t
    let R := biasStationaryCorrelationRaw p (t : ℤ) ω
    let x := biasShockPath (t : ℤ) ω
    have hdetQ := correlationQmlInputs_correlation_det_floor g S biasCorrelationReferenceTarget_floor
      biasCorrelationReferenceTarget_opNorm_le (biasVaryingGarchInput_shock_abs_le ω) p t
    have hdetR := biasStationaryCorrelation_det_floor p (t : ℤ) ω
    have hC := pairCorrelation_error Q R
      (correlationQmlInputs_raw_floor g S biasCorrelationReferenceTarget_floor p t)
      (biasStationaryCorrelationRaw_floor p (t : ℤ) ω) (biasStationaryCorrelationRaw_norm p (t : ℤ) ω)
    have h := pairGaussianCorrelationLoss_error_256 hdetQ hdetR (biasCorrelationShock_abs_le_four t ω 0)
      (biasCorrelationShock_abs_le_four t ω 1) (biasCorrelationShock_abs_le_four t ω 0)
      (biasCorrelationShock_abs_le_four t ω 1)
    simp only [sub_self,abs_zero,add_zero] at h
    change |pairGaussianCorrelationLoss (conditionalCovariance (fun _ => 1) Q 0 1)
        (d.shock t 0) (d.shock t 1)-u t| ≤ _
    rw [hF]
    have hQR := biasReferenceCorrelationRaw_initialization_error p t ω
    exact (h.trans (mul_le_mul_of_nonneg_left (hC.trans
      (mul_le_mul_of_nonneg_left hQR correlationNormalizationConstant_nonneg)) (by norm_num))).trans_eq
      (by dsimp only [K]; ring)
  have hg : (∑ t : Fin n, (3/4 : ℝ)^(t.val+1)) ≤ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => (3/4 : ℝ)^(j+1))]
    have h (m : ℕ) : (∑ j ∈ Finset.range m, (3/4 : ℝ)^(j+1))+3*(3/4 : ℝ)^m = 3 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ,pow_succ (3/4 : ℝ) m]
        linarith
    linarith only [h n,show 0 ≤ (3/4 : ℝ)^n by positivity]
  change |(n : ℝ)⁻¹*(∑ t : Fin n, f (t.val+1))-
    (n : ℝ)⁻¹*(∑ t : Fin n, biasStationaryCorrelationLoss p ((t.val : ℤ)+1) ω)| ≤ _
  simp_rw [← Nat.cast_succ]
  change |(n : ℝ)⁻¹*(∑ t : Fin n, f (t.val+1))-(n : ℝ)⁻¹*(∑ t : Fin n, u (t.val+1))| ≤ _
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  have hsum : (∑ t : Fin n, |f (t.val+1)-u (t.val+1)|) ≤ K*3 := calc
      _ ≤ ∑ t : Fin n, K*(3/4 : ℝ)^(t.val+1) := Finset.sum_le_sum fun t _ => hPer (t.val+1)
      _ = K*(∑ t : Fin n, (3/4 : ℝ)^(t.val+1)) := by rw [Finset.mul_sum]
      _ ≤ K*3 := mul_le_mul_of_nonneg_left hg hK
  exact (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans hsum)
    (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq (by dsimp only [K]; ring)

end
end PoetFormal.DCC
