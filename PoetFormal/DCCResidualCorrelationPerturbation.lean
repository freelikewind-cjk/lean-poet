import PoetFormal.DCCExtractedResidualPath
import PoetFormal.DCCCorrelationTransfer

/-! Finite-sample residual error through the original thresholded target,
raw correlation recursion, and normalized covariance forecast. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

private theorem pairProduct_error {x y : Fin 2 → ℝ}
    (hx : ∀ i, |x i| ≤ 4) (hy : ∀ i, |y i| ≤ 4) {ε : ℝ}
    (hxy : ∀ i, |x i-y i| ≤ 18*ε) (i j : Fin 2) :
    |x i*x j-y i*y j| ≤ 144*ε := by
  rw [show x i*x j-y i*y j = x i*(x j-y j)+(x i-y i)*y j by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  have hi := mul_le_mul (hx i) (hxy j) (abs_nonneg _) (by norm_num)
  have hj := mul_le_mul (hxy i) (hy j) (abs_nonneg _) ((abs_nonneg _).trans (hxy i))
  linarith only [hi,hj]

private theorem shockTarget_error (g v : MarginalGarchInputs 2 1 1) (n : ℕ)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ (s : Fin n) i, |standardizedShockSample g n s i| ≤ 4)
    (hv : ∀ (s : Fin n) i, |standardizedShockSample v n s i| ≤ 4)
    (hgv : ∀ (s : Fin n) i,
      |standardizedShockSample g n s i-standardizedShockSample v n s i| ≤ 18*ε) :
    ‖standardizedShockTarget g n-standardizedShockTarget v n‖ ≤ 288*ε := by
  refine (matrixTwo_opNorm_le _ (by positivity : 0 ≤ 144*ε) ?_).trans_eq (by ring)
  intro i j
  rw [Matrix.sub_apply,standardizedShockTarget_entry,standardizedShockTarget_entry,
    ← mul_sub,← Finset.sum_sub_distrib,abs_mul,abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
  have hs := (Finset.abs_sum_le_sum_abs
    (fun s : Fin n => standardizedShockSample g n s i*standardizedShockSample g n s j-
      standardizedShockSample v n s i*standardizedShockSample v n s j) Finset.univ).trans
    (Finset.sum_le_sum (fun s _ => pairProduct_error (hg s) (hv s) (hgv s) i j))
  have h := mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg n))
  change _ ≤ 144*ε
  refine h.trans ?_
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc]
  by_cases hn : n = 0
  · simp [hn, hε]
  · rw [inv_mul_cancel₀ (Nat.cast_ne_zero.2 hn),one_mul]

theorem standardizedResidualTarget_sample_error (g v : MarginalGarchInputs 2 1 1) (n : ℕ)
    {ε c rate : ℝ} (hε : 0 ≤ ε) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (hg : ∀ (s : Fin n) i, |standardizedShockSample g n s i| ≤ 4)
    (hv : ∀ (s : Fin n) i, |standardizedShockSample v n s i| ≤ 4)
    (hgv : ∀ (s : Fin n) i,
      |standardizedShockSample g n s i-standardizedShockSample v n s i| ≤ 18*ε) :
    ‖standardizedResidualTarget g n c rate-standardizedResidualTarget v n c rate‖ ≤
      288*ε+128*c*rate := by
  let S := standardizedShockTarget g n
  let U := standardizedShockTarget v n
  let Shat := standardizedResidualTarget g n c rate
  let Uhat := standardizedResidualTarget v n c rate
  have hx := residualTarget_threshold_displacement g n hg hc hr
  have hy := residualTarget_threshold_displacement v n hv hc hr
  have hE := shockTarget_error g v n hε hg hv hgv
  change ‖Shat-Uhat‖ ≤ _
  have h := (norm_sub_le_norm_sub_add_norm_sub Shat S Uhat).trans
    (add_le_add le_rfl (norm_sub_le_norm_sub_add_norm_sub S U Uhat))
  rw [norm_sub_rev U Uhat] at h
  exact h.trans (by linarith only [hx,hy,hE])

theorem rawState_uniform_sample_error {d : ℕ} (fit truth : DCCInputs d)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hAB : 0 ≤ 1-fit.a-fit.b)
    (haEq : fit.a = truth.a) (hbEq : fit.b = truth.b) (hInit : fit.initial = truth.initial)
    {n : ℕ} {e : ℝ} (he : 0 ≤ e) (hTarget : ‖fit.target-truth.target‖ ≤ e)
    (hShock : ∀ t < n, ‖Matrix.vecMulVec (fit.shock t) (fit.shock t) -
      Matrix.vecMulVec (truth.shock t) (truth.shock t)‖ ≤ e)
    (t : ℕ) (ht : t ≤ n) : ‖rawState fit t-rawState truth t‖ ≤ e := by
  induction t with
  | zero => simpa only [rawState,hInit,sub_self,norm_zero] using he
  | succ t ih =>
    have htn : t < n := by omega
    refine (rawState_one_step_error_le fit truth t ha hb hAB).trans ?_
    simp only [rawStepError,haEq,hbEq,sub_self,abs_zero,zero_mul,add_zero]
    rw [← haEq,← hbEq]
    have h₁ := mul_le_mul_of_nonneg_left (ih (Nat.le_of_lt htn)) hb
    have h₂ := mul_le_mul_of_nonneg_left hTarget hAB
    have h₃ := mul_le_mul_of_nonneg_left (hShock t htn) ha
    linarith only [h₁,h₂,h₃]

theorem dccShockWeight_le_inv_age {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b ≤ 1) (l : ℕ) : a*b^l ≤ 1/((l : ℝ)+1) := by
  have hb₁ : b ≤ 1 := by linarith only [hab,ha]
  have hSum : ∀ n : ℕ, (1-b)*(∑ j ∈ Finset.range n, b^j) = 1-b^n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Finset.sum_range_succ, mul_add, ih, pow_succ]; ring
  have hLow : ((l : ℝ)+1)*b^l ≤ ∑ j ∈ Finset.range (l+1), b^j := by
    calc
      _ = ∑ _j ∈ Finset.range (l+1), b^l := by simp [nsmul_eq_mul]
      _ ≤ _ := Finset.sum_le_sum fun j hj =>
        pow_le_pow_of_le_one hb hb₁ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))
  have hUpper := mul_le_mul_of_nonneg_left hLow (sub_nonneg.mpr hb₁)
  rw [hSum] at hUpper
  have hA := mul_le_mul_of_nonneg_right (show a ≤ 1-b by linarith only [hab]) (pow_nonneg hb l)
  apply (le_div_iff₀ (by positivity : 0 < (l : ℝ)+1)).2
  have hProd := mul_le_mul_of_nonneg_right hA (show 0 ≤ (l : ℝ)+1 by positivity)
  nlinarith only [hProd,hUpper,pow_nonneg hb (l+1)]

/-- A bounded prefix of large estimated-shock errors is forgotten at a
uniform inverse-age rate over the entire DCC stationary simplex. -/
theorem rawState_sample_error_after_prefix {d : ℕ} (fit truth : DCCInputs d)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hab : fit.a+fit.b ≤ 1)
    (haEq : fit.a = truth.a) (hbEq : fit.b = truth.b)
    {ε M : ℝ} (he : 0 ≤ ε) (hM : 0 ≤ M)
    (hInit : ‖fit.initial-truth.initial‖ ≤ ε) (hTarget : ‖fit.target-truth.target‖ ≤ ε)
    (k : ℕ) (hEarly : ∀ t < k, ‖Matrix.vecMulVec (fit.shock t) (fit.shock t) -
      Matrix.vecMulVec (truth.shock t) (truth.shock t)‖ ≤ M)
    (hLate : ∀ t, k ≤ t → ‖Matrix.vecMulVec (fit.shock t) (fit.shock t) -
      Matrix.vecMulVec (truth.shock t) (truth.shock t)‖ ≤ ε) (l : ℕ) :
    ‖rawState fit (k+l)-rawState truth (k+l)‖ ≤ ε+M*(k : ℝ)/((l : ℝ)+1) := by
  let E (t : ℕ) := ‖rawState fit t-rawState truth t‖
  let U (t : ℕ) := ‖Matrix.vecMulVec (fit.shock t) (fit.shock t) -
    Matrix.vecMulVec (truth.shock t) (truth.shock t)‖
  have hb₁ : fit.b ≤ 1 := by linarith only [ha,hab]
  have hW : 0 ≤ 1-fit.a-fit.b := by linarith only [hab]
  have hStep (t : ℕ) : E (t+1) ≤ fit.b*E t+(1-fit.a-fit.b)*ε+fit.a*U t := by
    have hh := rawState_one_step_error_le fit truth t ha hb hW
    simp only [rawStepError, haEq, hbEq, sub_self, abs_zero, zero_mul, add_zero] at hh
    rw [← haEq, ← hbEq] at hh
    exact hh.trans (by
      change _ ≤ _
      linarith only [mul_le_mul_of_nonneg_left hTarget hW])
  have hPrefix (t : ℕ) : t ≤ k → E t ≤ ε+fit.a*M*(t : ℝ) := by
    induction t with
    | zero => simpa [E, rawState] using hInit
    | succ t ih =>
        intro ht
        have h₁ := mul_le_mul_of_nonneg_left (ih (by omega)) hb
        have h₂ := mul_le_mul_of_nonneg_left (hEarly t (by omega)) ha
        have h₃ := mul_le_of_le_one_left (show 0 ≤ fit.a*M*(t : ℝ) by positivity) hb₁
        rw [Nat.cast_succ]
        nlinarith only [hStep t,h₁,h₂,h₃,mul_nonneg ha he]
  have hAfter (s : ℕ) : E (k+s) ≤ ε+fit.b^s*(fit.a*M*(k : ℝ)) := by
    induction s with
    | zero => simpa using hPrefix k le_rfl
    | succ s ih =>
        have h₁ := mul_le_mul_of_nonneg_left ih hb
        have h₂ := mul_le_mul_of_nonneg_left (hLate (k+s) (by omega)) ha
        rw [Nat.add_succ, pow_succ]
        nlinarith only [hStep (k+s),h₁,h₂]
  refine (hAfter l).trans ?_
  refine add_le_add le_rfl ?_
  calc
    _ = (fit.a*fit.b^l)*(M*(k : ℝ)) := by ring
    _ ≤ (1/((l : ℝ)+1))*(M*(k : ℝ)) := mul_le_mul_of_nonneg_right
      (dccShockWeight_le_inv_age ha hb hab l) (by positivity)
    _ = _ := by ring

set_option maxHeartbeats 1400000 in
theorem initializedResidualInputs_sample_error (θ : Fin 2 → MarginalQmlParam)
    {x y : ℤ → Fin 2 → ℝ} {n : ℕ} {ε c rate : ℝ}
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (hx : ∀ (j : ℕ) i, |x ((j : ℤ)+1) i| ≤ 2)
    (hy : ∀ (j : ℕ) i, |y ((j : ℤ)+1) i| ≤ 2)
    (hxy : ∀ (j : ℕ), j < n → ∀ i, |x ((j : ℤ)+1) i-y ((j : ℤ)+1) i| ≤ ε)
    (p : CorrelationQmlParam) :
    let g := initializedResidualGarchInput θ x
    let v := initializedResidualGarchInput θ y
    let S := standardizedResidualTarget g n c rate
    let U := standardizedResidualTarget v n c rate
    ‖S-U‖ ≤ 288*ε+128*c*rate ∧
      ∀ t ≤ n+1, ‖rawState (correlationQmlInputs g S p) t -
        rawState (correlationQmlInputs v U p) t‖ ≤ 288*ε+128*c*rate := by
  dsimp only
  let g := initializedResidualGarchInput θ x
  let v := initializedResidualGarchInput θ y
  let S := standardizedResidualTarget g n c rate
  let U := standardizedResidualTarget v n c rate
  have hg := initializedResidualGarchInput_shock_bound θ x hx
  have hv := initializedResidualGarchInput_shock_bound θ y hy
  have hgv := initializedResidualGarchInput_shock_error θ hε hx hy hxy
  have hS := standardizedResidualTarget_sample_error g v n hε hc hr
    (fun s i => by
      simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using hg (s.val+1) i)
    (fun s i => by
      simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using hv (s.val+1) i)
    (fun s i => by
      simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using
        hgv (s.val+1) (Nat.succ_le_of_lt s.isLt) i)
  refine ⟨hS,fun t ht => ?_⟩
  obtain ⟨ha,hb,hAB,_⟩ := correlationQmlParam_bounds p
  refine rawState_uniform_sample_error (correlationQmlInputs g S p)
    (correlationQmlInputs v U p) ha hb
    (show 0 ≤ 1-p.val.1-p.val.2 by linarith only [hAB]) rfl rfl rfl
    (by positivity) hS (fun k hk => ?_) t ht
  have hk' : k ≤ n := by omega
  have he := matrixTwo_opNorm_le
    (Matrix.vecMulVec (standardizedMarginalShock g (k : ℤ)) (standardizedMarginalShock g (k : ℤ))-
      Matrix.vecMulVec (standardizedMarginalShock v (k : ℤ)) (standardizedMarginalShock v (k : ℤ)))
    (by positivity : 0 ≤ 144*ε) (fun i j => by
      simpa only [Matrix.sub_apply,Matrix.vecMulVec_apply] using
        pairProduct_error (hg k) (hv k) (hgv k hk') i j)
  exact he.trans (by have h := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 128) hc) hr; linarith only [h])

set_option maxHeartbeats 1000000 in
/-- The thresholded, normalized residual block at T+1 is stable under
perturbations of the first T residual observations at fixed parameters. -/
theorem initializedResidualForecast_sample_error (θ : Fin 2 → MarginalQmlParam)
    {x y : ℤ → Fin 2 → ℝ} {n : ℕ} {ε c rate : ℝ}
    (hε : 0 ≤ ε) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (hx : ∀ (j : ℕ) i, |x ((j : ℤ)+1) i| ≤ 2)
    (hy : ∀ (j : ℕ) i, |y ((j : ℤ)+1) i| ≤ 2)
    (hxy : ∀ (j : ℕ), j < n → ∀ i, |x ((j : ℤ)+1) i-y ((j : ℤ)+1) i| ≤ ε)
    (p : CorrelationQmlParam) :
    let g := initializedResidualGarchInput θ x
    let v := initializedResidualGarchInput θ y
    let S := standardizedResidualTarget g n c rate
    let U := standardizedResidualTarget v n c rate
    pairQuadraticFloor (1/2) S → pairQuadraticFloor (1/2) U →
    let f := dccBlockFromGarch g p.val.1 p.val.2 S 1
    let e := dccBlockFromGarch v p.val.1 p.val.2 U 1
    let s := Real.sqrt (1/8 : ℝ)
    let E := 288*ε+128*c*rate
    ‖f.covariance (n+1)-e.covariance (n+1)‖ ≤
      (2/s)^2*E+(4/s)*32*(2*ε/s+2*E/(2*s^3)) := by
  dsimp only
  intro hS hU
  let g := initializedResidualGarchInput θ x
  let v := initializedResidualGarchInput θ y
  let S := standardizedResidualTarget g n c rate
  let U := standardizedResidualTarget v n c rate
  let Q := rawState (correlationQmlInputs g S p) (n+1)
  let R := rawState (correlationQmlInputs v U p) (n+1)
  let a := g.stdev ((n : ℤ)+1)
  let b := v.stdev ((n : ℤ)+1)
  let E := 288*ε+128*c*rate
  let s := Real.sqrt (1/8 : ℝ)
  have hs : 0 < s := Real.sqrt_pos.2 (by norm_num)
  have hAbs := initializedResidualGarchInput_shock_bound θ y hy
  have hN := standardizedResidualTarget_norm_le_of_shocks_abs_le_four v n
    (fun i j => by
      simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using hAbs (i.val+1) j) hc hr
  have hR := correlationQmlInputs_raw_norm v U hN hAbs p (n+1)
  have hRaw : ‖Q-R‖ ≤ E := (initializedResidualInputs_sample_error θ hε hc hr hx hy hxy p).2 (n+1) le_rfl
  have hE : 0 ≤ E := by dsimp [E]; positivity
  have ha : ‖a‖ ≤ 2 := by
    simpa only [Nat.cast_add,Nat.cast_one] using initializedResidualGarchInput_stdev_norm θ x hx (n+1)
  have hb : ‖b‖ ≤ 2 := by
    simpa only [Nat.cast_add,Nat.cast_one] using initializedResidualGarchInput_stdev_norm θ y hy (n+1)
  have hDiff : ‖a-b‖ ≤ 2*ε := initializedResidualGarchInput_stdev_error θ hε hx hy hxy n le_rfl
  have h := conditionalCovariance_error_le a b Q R (by norm_num : (0 : ℝ) < 1/8)
    (pairQuadraticFloor_diagonal (correlationQmlInputs_raw_floor g S hS p (n+1)))
    (pairQuadraticFloor_diagonal (correlationQmlInputs_raw_floor v U hU p (n+1))) hRaw
  have hSum : ‖a‖+‖b‖ ≤ 4 := by linarith only [ha,hb]
  simp only [DCCVolatilityBlock.covariance]
  change ‖conditionalCovariance a Q-conditionalCovariance b R‖ ≤ _
  refine h.trans ?_
  change (‖a‖/s)^2*E+((‖a‖+‖b‖)/s)*‖R‖*(‖a-b‖/s+‖b‖*E/(2*s^3)) ≤ _
  gcongr

end
end PoetFormal.DCC
