import PoetFormal.DCCBiasFittedTarget

/-! Forward propagation of the fitted marginal errors through the residual
block. Both recursions use the same correlation coefficients and initializer. -/

open scoped Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def biasSampleFittedDccBlock (n : ℕ) (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (a b c rate : ℝ) (initial : Matrix (Fin 2) (Fin 2) ℝ) : DCCVolatilityBlock 2 :=
  let g := biasSampleFittedGarchInput θ ω
  dccBlockFromGarch g a b (standardizedResidualTarget g n c rate) initial

theorem rawState_opNorm_le_32 (d : DCCInputs 2)
    (ha : 0 ≤ d.a) (hb : 0 ≤ d.b) (ht : 0 ≤ 1-d.a-d.b)
    (hTarget : ‖d.target‖ ≤ 32) (hInitial : ‖d.initial‖ ≤ 32)
    (hShock : ∀ t, ‖Matrix.vecMulVec (d.shock t) (d.shock t)‖ ≤ 32) (t : ℕ) :
    ‖rawState d t‖ ≤ 32 := by
  induction t with
  | zero => exact hInitial
  | succ t ih =>
    simp only [rawState]
    calc
      _ ≤ ‖(1-d.a-d.b) • d.target‖ + ‖d.a • Matrix.vecMulVec (d.shock t) (d.shock t)‖ +
          ‖d.b • rawState d t‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ (1-d.a-d.b)*32+d.a*32+d.b*32 := by
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ha,abs_of_nonneg hb,abs_of_nonneg ht]
        exact add_le_add (add_le_add (mul_le_mul_of_nonneg_left hTarget ht)
          (mul_le_mul_of_nonneg_left (hShock t) ha)) (mul_le_mul_of_nonneg_left ih hb)
      _ = _ := by ring

private theorem rawState_terminal_diagonal_ge (d : DCCInputs 2) {n : ℕ}
    (hn : 0 < n) {B : ℝ} (ha : 0 ≤ d.a) (hb : 0 ≤ d.b) (ht : 0 ≤ 1-d.a-d.b)
    (hB : d.b ≤ B) (i : Fin 2) (hTarget : (1/200 : ℝ) ≤ d.target i i)
    (hInitial : 0 ≤ d.initial i i) (hShock : (1/200 : ℝ) ≤ (d.shock n i)^2) :
    (1-B)/200 ≤ rawState d (n+1) i i := by
  have hS : 0 ≤ d.target i i := (by norm_num : (0 : ℝ) ≤ 1/200).trans hTarget
  have hQ : 0 ≤ rawState d n i i := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (mul_nonneg ht hS).trans (rawState_diagonal_ge_target d k i ha hb ht hS hInitial)
  simp only [rawState,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply]
  rw [← pow_two]
  linarith only [mul_le_mul_of_nonneg_left hTarget ht,mul_le_mul_of_nonneg_left hShock ha,
    mul_nonneg hb hQ,hB]

/-- Common persistence upper bound for the marginal and correlation filters. -/
def fittedDccPersistence (B : ℝ) : ℝ := max (1/2) B

theorem fittedDccPersistence_pos (B : ℝ) : 0 < fittedDccPersistence B :=
  (by norm_num : (0 : ℝ) < 1/2).trans_le (le_max_left _ _)

theorem fittedDccPersistence_lt_one {B : ℝ} (hB : B < 1) : fittedDccPersistence B < 1 :=
  max_lt (by norm_num) hB

/-- A uniform error envelope in time for the two raw DCC iterates. -/
theorem biasSampleFittedDccBlock_raw_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    {n : ℕ} (hn : 0 < n) {a b c rate B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b ≤ 1) (hBound : b ≤ B) (hB : B < 1) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) (t : ℕ) :
    ‖rawState (biasSampleFittedDccBlock n θ ω a b c rate initial).inputs t-
      rawState (biasVaryingRefittedBlock n ω a b c rate initial).inputs t‖ ≤
        3584*((n : ℝ)⁻¹+biasFittedMarginalDistance θ+c*rate)/(1-fittedDccPersistence B)+
          3584*(t : ℝ)*(fittedDccPersistence B)^t := by
  let d := (biasSampleFittedDccBlock n θ ω a b c rate initial).inputs
  let e := (biasVaryingRefittedBlock n ω a b c rate initial).inputs
  let q := fittedDccPersistence B
  let δ := biasFittedMarginalDistance θ
  let Z := 3584*((n : ℝ)⁻¹+δ+c*rate)
  change ‖rawState d t-rawState e t‖ ≤ Z/(1-q)+3584*(t : ℝ)*q^t
  have hq₀ : 0 < q := fittedDccPersistence_pos B
  have hq₁ : q < 1 := fittedDccPersistence_lt_one hB
  have hhalf : (1/2 : ℝ) ≤ q := le_max_left _ _
  have hbq : b ≤ q := hBound.trans (le_max_right _ _)
  have ht : 0 ≤ 1-a-b := by linarith only [hab]
  have hδ : 0 ≤ δ := biasFittedMarginalDistance_nonneg θ
  have hz : 0 ≤ Z := by dsimp only [Z]; positivity
  have hden : 0 < 1-q := sub_pos.2 hq₁
  have hFix : q*(Z/(1-q))+Z = Z/(1-q) := by
    field_simp [hden.ne']
    ring
  induction t with
  | zero =>
    rw [show rawState d 0 = rawState e 0 from rfl]
    simp only [sub_self,norm_zero,Nat.cast_zero,mul_zero,zero_mul,add_zero]
    exact div_nonneg hz hden.le
  | succ t ih =>
    have hStep := rawState_one_step_error_le d e t ha hb ht
    simp only [rawStepError,show e.a = d.a from rfl,show e.b = d.b from rfl,
      sub_self,abs_zero,zero_mul,add_zero] at hStep
    change ‖rawState d (t+1)-rawState e (t+1)‖ ≤
      b*‖rawState d t-rawState e t‖+((1-a-b)*‖d.target-e.target‖+
        a*‖Matrix.vecMulVec (d.shock t) (d.shock t)-Matrix.vecMulVec (e.shock t) (e.shock t)‖) at hStep
    have hTarget : ‖d.target-e.target‖ ≤ 1792*((n : ℝ)⁻¹+δ)+128*c*rate :=
      biasSampleFittedGarchInput_target_error θ ω hn hc hr
    have hOuter : ‖Matrix.vecMulVec (d.shock t) (d.shock t)-Matrix.vecMulVec (e.shock t) (e.shock t)‖ ≤
        1792*((1/2 : ℝ)^t+δ) := biasSampleFittedGarchInput_outer_error θ ω t
    have hTerm := mul_le_of_le_one_left (norm_nonneg (d.target-e.target)) (show 1-a-b ≤ 1 by linarith)
    have hShock := mul_le_of_le_one_left
      (norm_nonneg (Matrix.vecMulVec (d.shock t) (d.shock t)-Matrix.vecMulVec (e.shock t) (e.shock t)))
      (show a ≤ 1 by linarith)
    have hSum : (1-a-b)*‖d.target-e.target‖+
        a*‖Matrix.vecMulVec (d.shock t) (d.shock t)-Matrix.vecMulVec (e.shock t) (e.shock t)‖ ≤
        Z+1792*q^t := by
      have hp := pow_le_pow_left₀ (by norm_num) hhalf t
      have hinv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
      dsimp only [Z]
      linarith only [hTarget,hOuter,hTerm,hShock,hp,hinv,mul_nonneg hc hr]
    have hp : 1792*q^t ≤ 3584*q^(t+1) := by
      rw [pow_succ]
      linarith only [mul_le_mul_of_nonneg_right hhalf (pow_nonneg hq₀.le t)]
    have hRec : b*‖rawState d t-rawState e t‖ ≤ q*(Z/(1-q)+3584*(t : ℝ)*q^t) :=
      (mul_le_mul_of_nonneg_right hbq (norm_nonneg _)).trans (mul_le_mul_of_nonneg_left ih hq₀.le)
    calc
      _ ≤ b*‖rawState d t-rawState e t‖+(Z+1792*q^t) :=
        hStep.trans (by linarith only [hSum])
      _ ≤ q*(Z/(1-q)+3584*(t : ℝ)*q^t)+(Z+3584*q^(t+1)) :=
        add_le_add hRec (add_le_add le_rfl hp)
      _ = _ := by
        rw [show q*(Z/(1-q)+3584*(t : ℝ)*q^t)+(Z+3584*q^(t+1)) =
          (q*(Z/(1-q))+Z)+3584*(t : ℝ)*q^(t+1)+3584*q^(t+1) by rw [pow_succ]; ring,
          hFix,Nat.cast_succ]
        ring

/-- A scalar bound on the covariance error. Its coefficient is uniform over
the sample and over all fitted admissible correlation parameters. -/
def fittedDccCovarianceConstant (B : ℝ) : ℝ :=
  let s := Real.sqrt ((1-B)/200)
  ((2/s)^2+(3/s)*32/(2*s^3))*(3584/(1-fittedDccPersistence B)+3584)+(3/s)*32*14/s

theorem fittedDccCovarianceConstant_nonneg {B : ℝ} (hB : B < 1) : 0 ≤ fittedDccCovarianceConstant B := by
  have hq := fittedDccPersistence_lt_one hB
  have hden : 0 ≤ 1-fittedDccPersistence B := sub_nonneg.2 hq.le
  unfold fittedDccCovarianceConstant
  positivity

set_option maxHeartbeats 750000 in
theorem biasSampleFittedDccBlock_terminal_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    {n : ℕ} (hn : 0 < n) {a b c rate B : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hab : a+b ≤ 1) (hbB : b ≤ B) (hB : B < 1) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) (hNorm : ‖initial‖ ≤ 3) (hInit : ∀ i, 0 ≤ initial i i) :
    ‖(biasSampleFittedDccBlock n θ ω a b c rate initial).covariance (n+1)-
      (biasVaryingRefittedBlock n ω a b c rate initial).covariance (n+1)‖ ≤
        fittedDccCovarianceConstant B * ((n : ℝ)⁻¹+biasFittedMarginalDistance θ+c*rate+
          (↑(n+1) : ℝ)*(fittedDccPersistence B)^(n+1)+(1/2 : ℝ)^(n+1)) := by
  let d := biasSampleFittedDccBlock n θ ω a b c rate initial
  let e := biasVaryingRefittedBlock n ω a b c rate initial
  let t := n+1
  let m := (1-B)/200
  let s := Real.sqrt m
  let q := fittedDccPersistence B
  let δ := biasFittedMarginalDistance θ
  let U := (n : ℝ)⁻¹+δ+c*rate
  let W := U+(t : ℝ)*q^t+(1/2 : ℝ)^t
  let K := 3584/(1-q)+3584
  change ‖d.covariance t-e.covariance t‖ ≤ fittedDccCovarianceConstant B*W
  have hm : 0 < m := div_pos (sub_pos.2 hB) (by norm_num)
  have hs : 0 < s := Real.sqrt_pos.2 hm
  have hq : 0 < q := fittedDccPersistence_pos B
  have hden : 0 < 1-q := sub_pos.2 (fittedDccPersistence_lt_one hB)
  have hδ : 0 ≤ δ := biasFittedMarginalDistance_nonneg θ
  have hU : 0 ≤ U := by dsimp only [U]; positivity
  have hW : 0 ≤ W := by dsimp only [W]; positivity
  have ht : 0 ≤ 1-a-b := by linarith only [hab]
  have hF (i : Fin 2) : m ≤ rawState d.inputs t i i :=
    rawState_terminal_diagonal_ge d.inputs hn ha hb ht hbB i
      (biasSampleFittedGarchInput_target_floor θ ω hn c rate i) (hInit i)
      (biasSampleFittedGarchInput_shock_sq_floor θ ω n hn i)
  have hE (i : Fin 2) : m ≤ rawState e.inputs t i i :=
    rawState_terminal_diagonal_ge e.inputs hn ha hb ht hbB i
      (biasVaryingGarchInput_target_floor ω hn c rate i) (hInit i)
      (biasVaryingGarchInput_shock_sq_floor ω n i)
  have hQ : ‖rawState e.inputs t‖ ≤ 32 :=
    rawState_opNorm_le_32 e.inputs ha hb ht (biasVaryingGarchInput_target_norm ω n hc hr)
      (hNorm.trans (by norm_num))
      (fun j => shockOuter_norm_le_of_abs_le_four _ (biasVaryingGarchInput_shock_abs_le ω j)) t
  have hFitScale : ‖d.stdev t‖ ≤ 2 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    change |Real.sqrt ((biasSampleFittedGarchInput θ ω).variance (t : ℤ) i)| ≤ 2
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (biasSampleFittedGarchInput_variance_bounds θ ω t i).2).trans_eq
      (by rw [show (4 : ℝ) = 2^2 by norm_num,Real.sqrt_sq (by norm_num)])
  have hOracleScale : ‖e.stdev t‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    change |Real.sqrt (biasVaryingVariance (t : ℤ) ω i)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (Real.sqrt_le_sqrt (biasVaryingVariance_bounds t ω i).2).trans_eq Real.sqrt_one
  have hScale : ‖d.stdev t-e.stdev t‖ ≤ 14*W := by
    refine (biasSampleFittedGarchInput_stdev_error θ ω t).trans ?_
    have hp : 0 ≤ (1/2 : ℝ)^t := by positivity
    have hq' : 0 ≤ (t : ℝ)*q^t := by positivity
    have hInv : 0 ≤ (n : ℝ)⁻¹ := inv_nonneg.2 (Nat.cast_nonneg _)
    dsimp only [W,U,δ]
    linarith only [hp,hq',hInv,mul_nonneg hc hr]
  have hRaw : ‖rawState d.inputs t-rawState e.inputs t‖ ≤ K*W := by
    refine (biasSampleFittedDccBlock_raw_error θ ω hn ha hb hab hbB hB hc hr initial t).trans ?_
    change 3584*U/(1-q)+3584*(t : ℝ)*q^t ≤ K*W
    have hWU : U ≤ W := by
      dsimp only [W]
      linarith only [show 0 ≤ (t : ℝ)*q^t by positivity,show 0 ≤ (1/2 : ℝ)^t by positivity]
    have hWT : (t : ℝ)*q^t ≤ W := by
      dsimp only [W]
      linarith only [hU,show 0 ≤ (1/2 : ℝ)^t by positivity]
    calc
      _ = (3584/(1-q))*U+3584*((t : ℝ)*q^t) := by ring
      _ ≤ (3584/(1-q))*W+3584*W :=
        add_le_add (mul_le_mul_of_nonneg_left hWU (by positivity)) (mul_le_mul_of_nonneg_left hWT (by norm_num))
      _ = _ := by dsimp only [K]; ring
  have h := conditionalCovariance_error_le (d.stdev t) (e.stdev t)
    (rawState d.inputs t) (rawState e.inputs t) hm hF hE hRaw
  change ‖d.covariance t-e.covariance t‖ ≤ _ at h
  refine h.trans ?_
  calc
    _ ≤ (2/s)^2*(K*W) + (3/s)*32*(14*W/s+1*(K*W)/(2*s^3)) := by
      have hSum : ‖d.stdev t‖+‖e.stdev t‖ ≤ 3 := by linarith only [hFitScale,hOracleScale]
      have hKW : 0 ≤ K*W := (norm_nonneg _).trans hRaw
      change (‖d.stdev t‖/s)^2*(K*W) +
        ((‖d.stdev t‖+‖e.stdev t‖)/s)*‖rawState e.inputs t‖*
          (‖d.stdev t-e.stdev t‖/s+‖e.stdev t‖*(K*W)/(2*s^3)) ≤ _
      gcongr
    _ = _ := by unfold fittedDccCovarianceConstant; change _ = (((2/s)^2+(3/s)*32/(2*s^3))*K+(3/s)*32*14/s)*W; ring

end
end PoetFormal.DCC
