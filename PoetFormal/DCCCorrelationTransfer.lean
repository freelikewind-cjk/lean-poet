import PoetFormal.DCCCorrelationSample

/-! Uniform approximation of the sample correlation objective by the
initialized criterion with the population second-moment target and true margins. -/

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

def biasCorrelationInputError (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (T : ℕ) (C rate : ℝ) : ℝ :=
  14336*((T : ℝ)⁻¹+biasFittedMarginalDistance θ+C*rate)+
    ‖standardizedResidualTarget (biasVaryingGarchInput ω) T C rate-biasDccTarget (425/3208)‖

theorem biasFittedCorrelationTarget_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    {T : ℕ} (hT : 0 < T) {C rate : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ rate) :
    ‖standardizedResidualTarget (biasSampleFittedGarchInput θ ω) T C rate-
      biasDccTarget (425/3208)‖ ≤ biasCorrelationInputError θ ω T C rate := by
  let A := standardizedResidualTarget (biasSampleFittedGarchInput θ ω) T C rate
  let B := standardizedResidualTarget (biasVaryingGarchInput ω) T C rate
  let S := biasDccTarget (425/3208)
  change ‖A-S‖ ≤ _
  rw [← sub_add_sub_cancel A B S]
  refine (norm_add_le _ _).trans ?_
  have h := biasSampleFittedGarchInput_target_error θ ω hT hC hr
  unfold biasCorrelationInputError
  change ‖A-B‖ ≤ _ at h
  change ‖A-B‖+‖B-S‖ ≤ _+‖B-S‖
  linarith only [h,inv_nonneg.2 (Nat.cast_nonneg (α := ℝ) T),biasFittedMarginalDistance_nonneg θ,mul_nonneg hC hr]

private theorem rawParameterTarget_error_le (d : DCCInputs 2) (S : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : 0 ≤ d.a) (hb : 0 ≤ d.b) (ht : 0 ≤ 1-d.a-d.b) (hb₁ : d.b < 1) (t : ℕ) :
    ‖rawState d t-rawState {d with target := S} t‖ ≤ ‖d.target-S‖ := by
  rw [norm_sub_rev,rawState_target_shift d S t hb₁.ne,norm_smul,Real.norm_eq_abs,norm_sub_rev S d.target]
  have hDen : 0 < 1-d.b := sub_pos.2 hb₁
  have hPow : d.b^t ≤ 1 := pow_le_one₀ hb hb₁.le
  have hNum : 0 ≤ 1-d.b^t := sub_nonneg.2 hPow
  rw [abs_of_nonneg (mul_nonneg ht (div_nonneg hNum hDen.le))]
  apply mul_le_of_le_one_left (norm_nonneg _)
  calc
    _ ≤ (1-d.b)*((1-d.b^t)/(1-d.b)) :=
      mul_le_mul_of_nonneg_right (by linarith only [ha]) (div_nonneg hNum hDen.le)
    _ = 1-d.b^t := by field_simp [hDen.ne']
    _ ≤ 1 := by linarith only [pow_nonneg hb t]

private theorem fittedDccPersistence_three_quarters : fittedDccPersistence (3/4) = 3/4 := by
  unfold fittedDccPersistence
  norm_num

theorem biasFittedCorrelationRaw_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    {T : ℕ} (hT : 0 < T) {C rate : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ rate)
    (p : CorrelationQmlParam) (t : ℕ) :
    ‖rawState (biasSampleFittedDccBlock T θ ω p.val.1 p.val.2 C rate 1).inputs t -
      rawState (correlationQmlInputs (biasVaryingGarchInput ω) (biasDccTarget (425/3208)) p) t‖ ≤
      biasCorrelationInputError θ ω T C rate+3584*(t : ℝ)*(3/4 : ℝ)^t := by
  let d := (biasSampleFittedDccBlock T θ ω p.val.1 p.val.2 C rate 1).inputs
  let e := (biasVaryingRefittedBlock T ω p.val.1 p.val.2 C rate 1).inputs
  let f := correlationQmlInputs (biasVaryingGarchInput ω) (biasDccTarget (425/3208)) p
  obtain ⟨ha,hb,hab,hbB⟩ := correlationQmlParam_bounds p
  have hAB : p.val.1+p.val.2 ≤ 1 := hab.trans (by norm_num)
  have h : 0 ≤ 1-e.a-e.b := by
    change 0 ≤ 1-p.val.1-p.val.2
    linarith only [hAB]
  have hF : f = {e with target := biasDccTarget (425/3208)} := rfl
  have h1 := biasSampleFittedDccBlock_raw_error θ ω hT ha hb hAB hbB (by norm_num) hC hr 1 t
  rw [fittedDccPersistence_three_quarters] at h1
  have h1' : ‖rawState d t-rawState e t‖ ≤
      14336*((T : ℝ)⁻¹+biasFittedMarginalDistance θ+C*rate)+3584*(t : ℝ)*(3/4 : ℝ)^t := by
    refine h1.trans_eq ?_
    ring
  have h2 : ‖rawState e t-rawState f t‖ ≤ ‖e.target-biasDccTarget (425/3208)‖ := by
    rw [hF]
    exact rawParameterTarget_error_le e _ ha hb h (hbB.trans_lt (by norm_num)) t
  change ‖rawState d t-rawState f t‖ ≤ _
  rw [← sub_add_sub_cancel (rawState d t) (rawState e t) (rawState f t)]
  have hSum := (norm_add_le (rawState d t-rawState e t) (rawState e t-rawState f t)).trans (add_le_add h1' h2)
  refine hSum.trans_eq ?_
  let W := 14336*((T : ℝ)⁻¹+biasFittedMarginalDistance θ+C*rate)
  let A := ‖e.target-biasDccTarget (425/3208)‖
  change (W+3584*(t : ℝ)*(3/4 : ℝ)^t)+A = (W+A)+3584*(t : ℝ)*(3/4 : ℝ)^t
  ring

def correlationNormalizationConstant : ℝ :=
  let s := Real.sqrt (1/8 : ℝ)
  (1/s)^2+(2/s)*32/(2*s^3)

theorem correlationNormalizationConstant_nonneg : 0 ≤ correlationNormalizationConstant := by
  unfold correlationNormalizationConstant
  positivity

theorem pairCorrelation_error (Q R : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : pairQuadraticFloor (1/8) Q) (hR : pairQuadraticFloor (1/8) R) (hN : ‖R‖ ≤ 32) :
    |conditionalCovariance (fun _ => 1) Q 0 1-conditionalCovariance (fun _ => 1) R 0 1| ≤
      correlationNormalizationConstant*‖Q-R‖ := by
  let e : Fin 2 → ℝ := fun _ => 1
  let s := Real.sqrt (1/8 : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hE : ‖e‖ = 1 := by
    have h₁ : ‖e‖ ≤ 1 := (pi_norm_le_iff_of_nonneg (by norm_num)).2 (by intro i; norm_num [e])
    exact le_antisymm h₁ (by simp [e])
  have h := conditionalCovariance_error_le e e Q R (by norm_num : (0 : ℝ) < 1/8)
    (pairQuadraticFloor_diagonal hQ) (pairQuadraticFloor_diagonal hR) (le_rfl : ‖Q-R‖ ≤ ‖Q-R‖)
  rw [hE,sub_self,norm_zero,zero_div,zero_add,show (1 : ℝ)+1=2 by norm_num,one_mul] at h
  refine (matrix_entry_abs_le_operator_norm (conditionalCovariance e Q-conditionalCovariance e R) 0 1).trans
    (h.trans ?_)
  change (1/s)^2*‖Q-R‖+(2/s)*‖R‖*(‖Q-R‖/(2*s^3)) ≤ _
  calc
    _ ≤ (1/s)^2*‖Q-R‖+(2/s)*32*(‖Q-R‖/(2*s^3)) := by gcongr
    _ = _ := by unfold correlationNormalizationConstant; change _ = ((1/s)^2+(2/s)*32/(2*s^3))*‖Q-R‖; ring

private theorem weightedGeometricSample_le (T : ℕ) :
    (∑ t : Fin T, ((t.val+1 : ℕ) : ℝ)*(3/4 : ℝ)^(t.val+1)) ≤ 12 := by
  let f : Fin T ↪ ℕ := ⟨fun t => t.val+1,by
    intro x y h
    exact Fin.ext (Nat.add_right_cancel h)⟩
  let u (t : ℕ) := (t : ℝ)*(3/4 : ℝ)^t
  have h := hasSum_coe_mul_geometric_of_norm_lt_one (r := (3/4 : ℝ)) (by norm_num)
  change (∑ t : Fin T, u (f t)) ≤ 12
  calc
    _ = ∑ t ∈ Finset.univ.map f, u t := by rw [Finset.sum_map]
    _ ≤ ∑' t : ℕ, u t := h.summable.sum_le_tsum _ (fun _ _ => by unfold u; positivity)
    _ = _ := by unfold u; rw [h.tsum_eq]; norm_num

set_option maxHeartbeats 850000 in
/-- Bound for the actual sample criterion, uniform in the two freely fitted
correlation coefficients on the compact admissible triangle. -/
theorem biasFittedCorrelationLoss_reference_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    {T : ℕ} (hT : 0 < T) {C rate : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ rate)
    (hGood : biasCorrelationInputError θ ω T C rate ≤ 1/8) (p : CorrelationQmlParam) :
    |biasFittedCorrelationLoss θ ω T C rate p-biasReferenceCorrelationLoss ω T p| ≤
      8397312*(correlationNormalizationConstant*(biasCorrelationInputError θ ω T C rate+43008*(T : ℝ)⁻¹)+
        224*((T : ℝ)⁻¹+biasFittedMarginalDistance θ)) := by
  let g := biasSampleFittedGarchInput θ ω
  let v := biasVaryingGarchInput ω
  let S := standardizedResidualTarget g T C rate
  let U := biasDccTarget (425/3208)
  let E := biasCorrelationInputError θ ω T C rate
  let R := correlationNormalizationConstant
  let d := correlationQmlInputs g S p
  let e := correlationQmlInputs v U p
  have hS := pairQuadraticFloor_of_target_error S ((biasFittedCorrelationTarget_error θ ω hT hC hr).trans hGood)
  have hU := biasCorrelationReferenceTarget_floor
  have hSN := biasSampleFittedGarchInput_target_norm θ ω T hC hr
  have hUN := biasCorrelationReferenceTarget_opNorm_le
  have hAbs := biasSampleFittedGarchInput_shock_abs_le θ ω
  have hAbs' := biasVaryingGarchInput_shock_abs_le ω
  let r (t : ℕ) := conditionalCovariance (fun _ => 1) (rawState d t) 0 1
  let s (t : ℕ) := conditionalCovariance (fun _ => 1) (rawState e t) 0 1
  have hRaw (t : ℕ) : |r t-s t| ≤ R*(E+3584*(t : ℝ)*(3/4 : ℝ)^t) := by
    have h := pairCorrelation_error (rawState d t) (rawState e t)
      (correlationQmlInputs_raw_floor g S hS p t) (correlationQmlInputs_raw_floor v U hU p t)
      (correlationQmlInputs_raw_norm v U hUN hAbs' p t)
    exact h.trans (mul_le_mul_of_nonneg_left (biasFittedCorrelationRaw_error θ ω hT hC hr p t)
      correlationNormalizationConstant_nonneg)
  let f (k : ℕ) := pairGaussianCorrelationLoss (r k) (d.shock k 0) (d.shock k 1)
  let v' (k : ℕ) := pairGaussianCorrelationLoss (s k) (e.shock k 0) (e.shock k 1)
  have hPer (k : ℕ) : |f k-v' k| ≤ 8397312*(R*(E+3584*(k : ℝ)*(3/4 : ℝ)^k)+
      224*((1/2 : ℝ)^k+biasFittedMarginalDistance θ)) := by
    have h := pairGaussianCorrelationLoss_error (by norm_num : (0 : ℝ) < 1/256)
      (correlationQmlInputs_correlation_det_floor g S hS hSN hAbs p k)
      (correlationQmlInputs_correlation_det_floor v U hU hUN hAbs' p k)
      (hAbs k 0) (hAbs k 1) (hAbs' k 0) (hAbs' k 1)
    have h0 := biasSampleFittedGarchInput_shock_error θ ω k 0
    have h1 := biasSampleFittedGarchInput_shock_error θ ω k 1
    change |f k-v' k| ≤ (34/(1/256 : ℝ)+128/(1/256 : ℝ)^2)*
      (|r k-s k|+|d.shock k 0-e.shock k 0|+|d.shock k 1-e.shock k 1|) at h
    change |d.shock k 0-e.shock k 0| ≤ _ at h0
    change |d.shock k 1-e.shock k 1| ≤ _ at h1
    have hEq : (34/(1/256 : ℝ)+128/(1/256 : ℝ)^2) = 8397312 := by norm_num
    rw [hEq] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [h0,h1,hRaw k]) (by norm_num))
  have hn : (0 : ℝ) < T := by exact_mod_cast hT
  have hSum : |∑ t : Fin T, (f (t.val+1)-v' (t.val+1))| ≤
      8397312*(R*((T : ℝ)*E+43008)+224*(1+(T : ℝ)*biasFittedMarginalDistance θ)) := calc
    _ ≤ ∑ t : Fin T, 8397312*(R*(E+3584*((t.val+1 : ℕ) : ℝ)*(3/4 : ℝ)^(t.val+1))+
          224*((1/2 : ℝ)^(t.val+1)+biasFittedMarginalDistance θ)) :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => hPer (t.val+1))
    _ = 8397312*(R*((T : ℝ)*E+3584*∑ t : Fin T, ((t.val+1 : ℕ) : ℝ)*(3/4 : ℝ)^(t.val+1))+
          224*((∑ t : Fin T, (1/2 : ℝ)^(t.val+1))+(T : ℝ)*biasFittedMarginalDistance θ)) := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_assoc]
    _ ≤ _ := by
      have hA := weightedGeometricSample_le T
      have hB := finite_geom_half_sum_le_one T
      have hR : 0 ≤ R := correlationNormalizationConstant_nonneg
      gcongr
      linarith only [hA]
  change |(T : ℝ)⁻¹*(∑ t : Fin T, f (t.val+1))-(T : ℝ)⁻¹*(∑ t : Fin T, v' (t.val+1))| ≤ _
  rw [← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.2 hn.le)]
  refine (mul_le_mul_of_nonneg_left hSum (inv_nonneg.2 hn.le)).trans_eq ?_
  change _ = 8397312*(R*(E+43008*(T : ℝ)⁻¹)+224*((T : ℝ)⁻¹+biasFittedMarginalDistance θ))
  field_simp

end
end PoetFormal.DCC
