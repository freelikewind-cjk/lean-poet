import PoetFormal.DCCExtractedResidualRefit
import PoetFormal.DCCBiasLateDateRisk
import PoetFormal.DCCResidualForecastPrefix

/-! Late forecast errors for the actual extracted residual block, uniform
over the original correlation parameter domain. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

/-- The fitted residual block with real coefficients in the original DCC domain. -/
def extractedResidualBlockWithCoefficients {d n : ℕ} (θ : Fin d → MarginalQmlParam)
    (x : Fin n → Fin d → ℝ) (c rate a b : ℝ) : DCCVolatilityBlock d :=
  let g := initializedResidualGarchInput θ (finiteResidualPairPath x)
  dccBlockFromGarch g a b (standardizedResidualTarget g n c rate) 1

/-- Reference predictor using true margins and the population second moment
of the standardized shocks in place of the DCC target. -/
def biasPopulationTargetResidualBlock (ω : SeedPath 3) (a b : ℝ) : DCCVolatilityBlock 2 :=
  dccBlockFromGarch (biasVaryingGarchInput ω) a b (biasDccTarget (425/3208)) 1

private theorem biasPopulationTargetResidualBlock_diagonal (ω : SeedPath 3) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) (t : ℕ) (i : Fin 2) :
    (1/25 : ℝ) ≤ rawState (biasPopulationTargetResidualBlock ω a b).inputs t i i := by
  have hs : 0 ≤ 1-a-b := by linarith only [hab]
  have hS : biasDccTarget (425/3208) i i = 1 := by fin_cases i <;> rfl
  induction t with
  | zero => norm_num [biasPopulationTargetResidualBlock, dccBlockFromGarch, rawState, Matrix.one_apply]
  | succ t ih =>
      have hz : (1/25 : ℝ) ≤ (standardizedMarginalShock (biasVaryingGarchInput ω) (t : ℤ) i)^2 := by
        rw [biasVaryingGarchInput_standardized]
        unfold biasShockPath
        rw [biasInnovation_square]
        fin_cases i <;> cases (ω (t : ℤ)).2.2 2 <;> norm_num [biasAmplitude]
      simp only [rawState, biasPopulationTargetResidualBlock, dccBlockFromGarch, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul, Matrix.vecMulVec_apply, hS, ← pow_two]
      dsimp only [biasPopulationTargetResidualBlock, dccBlockFromGarch] at ih
      linarith only [mul_le_mul_of_nonneg_left hz ha, mul_le_mul_of_nonneg_left ih hb, hs]

private theorem biasPopulationTargetResidualBlock_norm (ω : SeedPath 3) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) (t : ℕ) :
    ‖rawState (biasPopulationTargetResidualBlock ω a b).inputs t‖ ≤ 32 := by
  refine rawState_opNorm_le_32 _ ha hb (by change 0 ≤ 1-a-b; linarith only [hab]) ?_ (by norm_num [biasPopulationTargetResidualBlock,
    dccBlockFromGarch]) (fun j => shockOuter_norm_le_of_abs_le_four _ (biasVaryingGarchInput_shock_abs_le ω j)) t
  have ht := matrixTwo_opNorm_le (biasDccTarget (425/3208)) (by norm_num : (0 : ℝ) ≤ 1)
    (fun i j => by fin_cases i <;> fin_cases j <;> norm_num [biasDccTarget])
  exact ht.trans (by norm_num)

def biasExtractedOpenInputError (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (n : ℕ) (ε c rate : ℝ) : ℝ :=
  biasCorrelationInputError θ ω n c rate + ε + c*rate + biasFittedMarginalDistance θ

def biasExtractedOpenWindowError (B : ℝ) (k l : ℕ) : ℝ :=
  3000*(B+(1/2 : ℝ)^k+(k : ℝ)/((l : ℝ)+1))

set_option maxHeartbeats 1000000 in
/-- Starting at time `k+l`, the true scale and the population target
approximate the actual extracted-residual predictor over the full DCC
parameter domain. The first `k` forecast inputs enter with inverse-age
decay even when fitted persistence can approach one. -/
theorem biasExtractedOpenResidual_covariance_error (θ : Fin 2 → MarginalQmlParam)
    {n : ℕ} (hn : 0 < n) (x : Fin n → Fin 2 → ℝ) (ω : SeedPath 3)
    {ε c rate a b : ℝ} (hε : 0 ≤ ε) (hε₁ : ε ≤ 1/2) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1)
    (hxy : ∀ (j : Fin n) i, |x j i-biasVaryingReturn ((j.val : ℤ)+1) ω i| ≤ ε)
    (k l : ℕ) (hpos : 0 < k+l) (ht : k+l ≤ n+1)
    (hSmall : biasExtractedOpenWindowError (biasExtractedOpenInputError θ ω n ε c rate) k l ≤ 1/50) :
    ‖(extractedResidualBlockWithCoefficients θ x c rate a b).covariance (k+l) -
      (biasPopulationTargetResidualBlock ω a b).covariance (k+l)‖ ≤
      500000*biasExtractedOpenWindowError (biasExtractedOpenInputError θ ω n ε c rate) k l := by
  let X := finiteResidualPairPath x
  let Y (t : ℤ) := biasVaryingReturn t ω
  let g := initializedResidualGarchInput θ X
  let v := biasSampleFittedGarchInput θ ω
  let w := biasVaryingGarchInput ω
  let f := extractedResidualBlockWithCoefficients θ x c rate a b
  let o := biasPopulationTargetResidualBlock ω a b
  let D := biasFittedMarginalDistance θ
  let B := biasExtractedOpenInputError θ ω n ε c rate
  let e := 3000*(B+(1/2 : ℝ)^k)
  let V := biasExtractedOpenWindowError B k l
  have he₀ : 0 ≤ biasCorrelationInputError θ ω n c rate := by
    unfold biasCorrelationInputError
    exact add_nonneg (mul_nonneg (by norm_num) (add_nonneg
      (add_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (biasFittedMarginalDistance_nonneg θ))
      (mul_nonneg hc hr))) (norm_nonneg _)
  have hD := biasFittedMarginalDistance_nonneg θ
  have hC := mul_nonneg hc hr
  have hB : 0 ≤ B := by dsimp [B, biasExtractedOpenInputError]; positivity
  have he : 0 ≤ e := by dsimp [e]; positivity
  have hV : 0 ≤ V := by dsimp [V, biasExtractedOpenWindowError]; positivity
  have hYsmall (j : ℕ) (i : Fin 2) : |Y ((j : ℤ)+1) i| ≤ 3/2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (biasVaryingReturn_sq_le_two i ω _).trans (by norm_num)
  have hy (j : ℕ) (i : Fin 2) : |Y ((j : ℤ)+1) i| ≤ 2 := (hYsmall j i).trans (by norm_num)
  have hX (j : ℕ) (hj : j < n) : X ((j : ℤ)+1) = x ⟨j,hj⟩ := by
    unfold X finiteResidualPairPath
    rw [dite_eq_left (show (0 : ℤ) < (j : ℤ)+1 ∧ (j : ℤ)+1 ≤ (n : ℤ) by omega)]
    simp [Int.toNat_natCast]
  have hx (j : ℕ) (i : Fin 2) : |X ((j : ℤ)+1) i| ≤ 2 := by
    by_cases hj : j < n
    · rw [hX j hj]
      have h := abs_sub_le (x ⟨j,hj⟩ i) (Y ((j : ℤ)+1) i) 0
      rw [sub_zero,sub_zero] at h
      linarith only [h,hxy ⟨j,hj⟩ i, hYsmall j i, hε₁]
    · have hOut : ¬ ((0 : ℤ) < (j : ℤ)+1 ∧ (j : ℤ)+1 ≤ (n : ℤ)) := by omega
      unfold X finiteResidualPairPath
      rw [dite_eq_right hOut, Pi.zero_apply, abs_zero]
      norm_num
  have hXY (j : ℕ) (hj : j < n) (i : Fin 2) : |X ((j : ℤ)+1) i-Y ((j : ℤ)+1) i| ≤ ε := by
    rw [hX j hj]
    exact hxy ⟨j,hj⟩ i
  have hv : initializedResidualGarchInput θ Y = v := initializedResidualGarchInput_eq_bias θ ω
  have hg := initializedResidualGarchInput_shock_bound θ X hx
  have hvShock (t : ℕ) (i : Fin 2) : |standardizedMarginalShock v (t : ℤ) i| ≤ 4 :=
    biasSampleFittedGarchInput_shock_abs_le θ ω t i
  have hGv (t : ℕ) (ht' : t ≤ n) (i : Fin 2) :
      |standardizedMarginalShock g (t : ℤ) i-standardizedMarginalShock v (t : ℤ) i| ≤ 18*ε := by
    rw [← hv]
    exact initializedResidualGarchInput_shock_error θ hε hx hy hXY t ht' i
  have hTargetError : ‖f.inputs.target-o.inputs.target‖ ≤ e := by
    have hTarget := standardizedResidualTarget_sample_error g v n hε hc hr
      (fun s i => by simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using hg (s.val+1) i)
      (fun s i => by simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using hvShock (s.val+1) i)
      (fun (s : Fin n) i => by
        simpa only [standardizedShockSample,Nat.cast_add,Nat.cast_one] using
          hGv (s.val+1) (Nat.succ_le_of_lt s.isLt) i)
    let S := standardizedResidualTarget v n c rate
    have hRef := biasFittedCorrelationTarget_error θ ω hn hc hr
    exact (norm_sub_le_norm_sub_add_norm_sub f.inputs.target S o.inputs.target).trans
      ((add_le_add hTarget hRef).trans (by
        dsimp only [e, B, biasExtractedOpenInputError]
        linarith only [he₀,hε,hC,hD,pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k]))
  let cap : DCCInputs 2 := { f.inputs with shock := fun t => if t ≤ n then f.inputs.shock t else o.inputs.shock t }
  let H (u : DCCInputs 2) (t : ℕ) := Matrix.vecMulVec (u.shock t) (u.shock t)
  have hEarly (t : ℕ) (_ : t < k) : ‖H cap t-H o.inputs t‖ ≤ 64 := by
    by_cases ht' : t ≤ n
    · have hEq : cap.shock t = f.inputs.shock t := ite_eq_left ht'
      simp only [H,hEq]
      exact (norm_sub_le _ _).trans ((add_le_add (shockOuter_norm_le_of_abs_le_four _ (hg t))
        (shockOuter_norm_le_of_abs_le_four _ (biasVaryingGarchInput_shock_abs_le ω t))).trans_eq (by norm_num))
    · have hEq : cap.shock t = o.inputs.shock t := ite_eq_right ht'
      simp [H,hEq]
  have hLate (t : ℕ) (hkt : k ≤ t) : ‖H cap t-H o.inputs t‖ ≤ e := by
    by_cases ht' : t ≤ n
    · have hEq : cap.shock t = f.inputs.shock t := ite_eq_left ht'
      let p := standardizedMarginalShock v (t : ℤ)
      let z := standardizedMarginalShock g (t : ℤ)
      have hG : ‖Matrix.vecMulVec z z-Matrix.vecMulVec p p‖ ≤ 288*ε := by
        refine (matrixTwo_opNorm_le _ (by positivity : 0 ≤ 144*ε) (fun i j => ?_)).trans_eq (by ring)
        rw [Matrix.sub_apply, Matrix.vecMulVec_apply, Matrix.vecMulVec_apply]
        rw [show z i*z j-p i*p j = z i*(z j-p j)+(z i-p i)*p j by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]
        have hi := mul_le_mul (hg t i) (hGv t ht' j) (abs_nonneg _) (by norm_num)
        have hj := mul_le_mul (hGv t ht' i) (hvShock t j) (abs_nonneg _)
          ((abs_nonneg _).trans (hGv t ht' i))
        change |z i| * |z j-p j| + |z i-p i| * |p j| ≤ _
        linarith only [hi,hj]
      have hO := biasSampleFittedGarchInput_outer_error θ ω t
      have hPow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) hkt
      simp only [H,hEq]
      exact (norm_sub_le_norm_sub_add_norm_sub (H f.inputs t) (Matrix.vecMulVec p p) (H o.inputs t)).trans
        ((add_le_add hG hO).trans (by
          dsimp only [e,B,biasExtractedOpenInputError]
          linarith only [hPow,he₀,hε,hC,hD,pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k]))
    · have hEq : cap.shock t = o.inputs.shock t := ite_eq_right ht'
      simpa only [H,hEq,sub_self,norm_zero] using he
  have hRaw : ‖rawState f.inputs (k+l)-rawState o.inputs (k+l)‖ ≤ V := by
    have hf := rawState_sample_error_after_prefix cap o.inputs ha hb hab rfl rfl he (by norm_num)
      (show ‖cap.initial-o.inputs.initial‖ ≤ e by
        change ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)-1‖ ≤ e
        simpa only [sub_self,norm_zero] using he)
      (show ‖cap.target-o.inputs.target‖ ≤ e from hTargetError) k hEarly hLate l
    have hEq := rawState_eq_of_sample_eq f.inputs cap n rfl rfl rfl rfl
      (fun t ht' => (ite_eq_left ht').symm) (k+l) ht
    rw [hEq]
    refine hf.trans ?_
    dsimp only [V, e, biasExtractedOpenWindowError]
    have hratio : 0 ≤ (k : ℝ)/((l : ℝ)+1) := by positivity
    rw [show 64*(k : ℝ)/((l : ℝ)+1) = 64*((k : ℝ)/((l : ℝ)+1)) by ring]
    linarith only [hratio]
  let t := k+l
  have hdHat : ‖f.stdev t‖ ≤ 2 := initializedResidualGarchInput_stdev_norm θ X hx t
  have hd : ‖o.stdev t‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).2
    intro i
    change |Real.sqrt (biasVaryingVariance (t : ℤ) ω i)| ≤ 1
    rw [abs_of_nonneg (Real.sqrt_nonneg _), ← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (biasVaryingVariance_bounds t ω i).2
  have hdErr : ‖f.stdev t - o.stdev t‖ ≤ V := by
    have hh : 0 < t := hpos
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
    have hj' : j ≤ n := by omega
    have hScale : ‖g.stdev (t : ℤ)-v.stdev (t : ℤ)‖ ≤ 2*ε := by
      rw [hj, Nat.cast_succ, ← hv]
      exact initializedResidualGarchInput_stdev_error θ hε hx hy hXY j hj'
    have hRef := biasSampleFittedGarchInput_stdev_error θ ω t
    have hPow := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num) (show k ≤ t by omega)
    refine (norm_sub_le_norm_sub_add_norm_sub (f.stdev t) (v.stdev (t : ℤ)) (o.stdev t)).trans
      ((add_le_add hScale hRef).trans ?_)
    dsimp only [V,biasExtractedOpenWindowError,B,biasExtractedOpenInputError]
    linarith only [hPow,he₀,hε,hC,hD,pow_nonneg (by norm_num : (0 : ℝ) ≤ 1/2) k,
      show 0 ≤ (k : ℝ)/((l : ℝ)+1) by positivity]
  have hQ := biasPopulationTargetResidualBlock_norm ω ha hb hab t
  have hRefFloor := biasPopulationTargetResidualBlock_diagonal ω ha hb hab t
  have hFitFloor (i : Fin 2) : (1/100 : ℝ) ≤ rawState f.inputs t i i := by
    have hh := (matrix_entry_abs_le_operator_norm (rawState f.inputs t-rawState o.inputs t) i i).trans hRaw
    rw [Matrix.sub_apply] at hh
    linarith only [(abs_le.mp hh).1,hSmall,hRefFloor i]
  have hCorr := conditionalCovariance_error_le (f.stdev t) (o.stdev t) _ _
    (by norm_num : (0 : ℝ) < 1/100) hFitFloor
    (fun i => (by norm_num : (1/100 : ℝ) ≤ 1/25).trans (hRefFloor i)) hRaw
  have hs : Real.sqrt (1/100 : ℝ) = 1/10 := by rw [show (1/100 : ℝ) = (1/10)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hs] at hCorr
  refine hCorr.trans ?_
  calc
    _ ≤ (2/(1/10 : ℝ))^2*V+((2+1)/(1/10 : ℝ))*32*(V/(1/10 : ℝ)+1*V/(2*(1/10 : ℝ)^3)) := by gcongr
    _ ≤ 500000*V := by norm_num; linarith only [hV]

private def biasNormalizeResidual (ω : SeedPath 3) (t : ℤ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  let D := Matrix.diagonal (fun i => (Real.sqrt (biasVaryingVariance t ω i))⁻¹)
  D*Q*D

private theorem biasNormalizeResidual_sub (ω : SeedPath 3) (t : ℤ) (A B : Matrix (Fin 2) (Fin 2) ℝ) :
    biasNormalizeResidual ω t (A-B) = biasNormalizeResidual ω t A-biasNormalizeResidual ω t B := by
  simp only [biasNormalizeResidual, Matrix.mul_sub, Matrix.sub_mul]

private theorem biasNormalizeResidual_norm_le (ω : SeedPath 3) (t : ℤ) (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖biasNormalizeResidual ω t Q‖ ≤ 2*‖Q‖ := by
  let D := Matrix.diagonal (fun i => (Real.sqrt (biasVaryingVariance t ω i))⁻¹)
  have hD : ‖D‖ ≤ Real.sqrt (2 : ℝ) := by
    unfold D
    rw [Matrix.l2_opNorm_diagonal]
    apply (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2
    intro i
    have hV := (biasVaryingVariance_bounds t ω i).1
    change ‖(Real.sqrt (biasVaryingVariance t ω i))⁻¹‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)), ← Real.sqrt_inv]
    apply Real.sqrt_le_sqrt
    exact ((inv_le_inv₀ ((by norm_num : (0 : ℝ) < 1/2).trans_le hV)
      (by norm_num : (0 : ℝ) < 1/2)).2 hV).trans_eq (by norm_num)
  change ‖D*Q*D‖ ≤ _
  calc
    _ ≤ ‖D‖*‖Q‖*‖D‖ := (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    _ ≤ Real.sqrt 2*‖Q‖*Real.sqrt 2 := by gcongr
    _ = _ := by rw [mul_right_comm, ← pow_two, Real.sq_sqrt (by norm_num)]

private theorem biasNormalizeResidual_conditionalCovariance (ω : SeedPath 3) (t : ℤ)
    (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    biasNormalizeResidual ω t (conditionalCovariance (fun i => Real.sqrt (biasVaryingVariance t ω i)) Q) =
      conditionalCovariance (fun _ => 1) Q := by
  let d (i : Fin 2) := Real.sqrt (biasVaryingVariance t ω i)
  have hd (i : Fin 2) : d i ≠ 0 := (Real.sqrt_pos.2
    ((by norm_num : (0 : ℝ) < 1/2).trans_le (biasVaryingVariance_bounds t ω i).1)).ne'
  ext i j
  simp only [biasNormalizeResidual, conditionalCovariance, diagonalScale,
    Matrix.diagonal_mul, Matrix.mul_diagonal, div_eq_mul_inv, one_mul]
  change (d i)⁻¹*(d i*(Real.sqrt (Q i i))⁻¹*Q i j*(d j*(Real.sqrt (Q j j))⁻¹))*(d j)⁻¹ = _
  calc
    _ = ((d i)⁻¹*d i)*((d j)⁻¹*d j)*((Real.sqrt (Q i i))⁻¹*Q i j*(Real.sqrt (Q j j))⁻¹) := by ring
    _ = _ := by simp only [inv_mul_cancel₀ (hd _),one_mul]

set_option maxHeartbeats 850000 in
/-- On the extracted residuals with fitted margins, every shared DCC
fit has an error probability at some deterministic late evaluation date.
The exceptional set is stated in terms of the observed residual and
marginal fit errors and the sample thresholded-target error. -/
theorem biasExtractedOpenResidual_some_date_risk_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    {n : ℕ} (hn : 0 < n) (x : Ω → Fin n → Fin 2 → ℝ)
    (θ : Ω → Fin 2 → MarginalQmlParam) (ε C a b : Ω → ℝ) (rate : ℝ) (bad : Set Ω)
    {len warmup k : ℕ} (hlen : 0 < len) (hk : k ≤ warmup+1)
    (hWindow : warmup+biasPairedRunStart len 1 ≤ n+1)
    (hSmall : 6*(999999/1000000 : ℝ)^len ≤ 1/160000000)
    (hCoeffs : ∀ ω, 0 ≤ a ω ∧ 0 ≤ b ω ∧ a ω+b ω ≤ 1)
    (hε : ∀ ω, 0 ≤ ε ω) (hC : ∀ ω, 0 ≤ C ω) (hr : 0 ≤ rate)
    (hInput : ∀ ω ∉ bad, ε ω ≤ 1/2 ∧
      (∀ (j : Fin n) i, |x ω j i-biasVaryingReturn ((j.val : ℤ)+1) (path ω) i| ≤ ε ω) ∧
      biasExtractedOpenWindowError (biasExtractedOpenInputError (θ ω) (path ω) n (ε ω) (C ω) rate)
        k (warmup+1-k) ≤ 1/8000000000) :
    ∃ t : ℕ, warmup < t ∧ t ≤ warmup+biasPairedRunStart len 1 ∧
      ((biasPairedRunProbability len).toReal-μ.real bad)/(biasPairedRunStart len 1 : ℝ) ≤ μ.real {ω |
        (1/16000 : ℝ) ≤ ‖(extractedResidualBlockWithCoefficients (θ ω) (x ω) (C ω) rate (a ω) (b ω)).covariance t -
          biasVaryingCovariance t (path ω)‖} := by
  let o (ω : Ω) := biasPopulationTargetResidualBlock (path ω) (a ω) (b ω)
  let f (ω : Ω) := extractedResidualBlockWithCoefficients (θ ω) (x ω) (C ω) rate (a ω) (b ω)
  let F (ω : Ω) (t : ℕ) := biasNormalizeResidual (path ω) (t : ℤ) ((f ω).covariance t)
  have hO (ω : Ω) (t : ℕ) : biasNormalizeResidual (path ω) (t : ℤ) ((o ω).covariance t) =
      conditionalCovariance (fun _ => 1) (rawState (o ω).inputs t) :=
    biasNormalizeResidual_conditionalCovariance (path ω) t _
  have hTruth (ω : Ω) (t : ℕ) : biasNormalizeResidual (path ω) (t : ℤ)
      (biasVaryingCovariance t (path ω)) = biasTrueCovariance t (path ω) := by
    unfold biasVaryingCovariance
    rw [biasNormalizeResidual_conditionalCovariance]
    rfl
  have hFit (ω : Ω) (_ : ω ∉ bad) : 0 ≤ (o ω).inputs.a ∧ 0 ≤ (o ω).inputs.b ∧
      (o ω).inputs.a+(o ω).inputs.b ≤ 1 ∧
      ‖(o ω).inputs.target-biasDccTarget (425/3208)‖ ≤ 0 ∧ ‖(o ω).inputs.initial‖ ≤ 3 ∧
      (∀ i, (1/25 : ℝ) ≤ (o ω).inputs.initial i i) ∧
      (∀ t : ℕ, (o ω).inputs.shock t = biasShockPath t (path ω)) := by
    obtain ⟨ha,hb,hab⟩ := hCoeffs ω
    refine ⟨ha,hb,hab,?_,?_,?_,fun t => biasVaryingGarchInput_standardized (path ω) t⟩
    · norm_num [o,biasPopulationTargetResidualBlock,dccBlockFromGarch]
    · norm_num [o,biasPopulationTargetResidualBlock,dccBlockFromGarch]
    · intro i
      norm_num [o,biasPopulationTargetResidualBlock,dccBlockFromGarch, Matrix.one_apply]
  have hClose (ω : Ω) (hw : ω ∉ bad) (t : ℕ) (ht₀ : warmup < t)
      (ht₁ : t ≤ warmup+biasPairedRunStart len 1) :
      ‖F ω t-conditionalCovariance (fun _ => 1) (rawState (o ω).inputs t)‖ ≤ (1/8000 : ℝ) := by
    obtain ⟨hε₁,hxy,hGood⟩ := hInput ω hw
    obtain ⟨ha,hb,hab⟩ := hCoeffs ω
    let l := t-k
    let B := biasExtractedOpenInputError (θ ω) (path ω) n (ε ω) (C ω) rate
    have hTime : k+l = t := by dsimp [l]; omega
    have hL : (warmup+1-k : ℕ) ≤ l := by dsimp [l]; omega
    have hL' : (↑(warmup+1-k : ℕ) : ℝ)+1 ≤ (l : ℝ)+1 :=
      add_le_add (by exact_mod_cast hL) le_rfl
    have hMonotone : biasExtractedOpenWindowError B k l ≤
        biasExtractedOpenWindowError B k (warmup+1-k) := by
      have hh := div_le_div_of_nonneg_left (Nat.cast_nonneg (α := ℝ) k) (by positivity) hL'
      unfold biasExtractedOpenWindowError
      linarith only [hh]
    have hGood' : biasExtractedOpenWindowError B k l ≤ 1/8000000000 := hMonotone.trans hGood
    have hErr := biasExtractedOpenResidual_covariance_error (θ ω) hn (x ω) (path ω) (hε ω) hε₁
      (hC ω) hr ha hb hab hxy k l (by omega) (hTime.trans_le (ht₁.trans hWindow))
      (hGood'.trans (by norm_num))
    rw [hTime] at hErr
    change ‖(f ω).covariance t-(o ω).covariance t‖ ≤ 500000*biasExtractedOpenWindowError B k l at hErr
    change ‖biasNormalizeResidual (path ω) (t : ℤ) ((f ω).covariance t)-_‖ ≤ _
    rw [← hO, ← biasNormalizeResidual_sub]
    exact (biasNormalizeResidual_norm_le _ _ _).trans (by linarith only [hErr,hGood'])
  obtain ⟨t,ht₀,ht₁,hRisk⟩ := biasDccRefit_full_simplex_some_date_risk_under_map μ path hLaw
    (fun ω => (o ω).inputs) F bad hlen (δ := 0) (ε := 1/8000) (gap := 1/8000)
    (by rwa [add_zero]) (by norm_num) hFit hClose
  refine ⟨t,ht₀,ht₁,hRisk.trans (measureReal_mono ?_ (measure_ne_top _ _))⟩
  intro ω hw
  change (1/8000 : ℝ) ≤ ‖F ω t-biasTrueCovariance (t : ℤ) (path ω)‖ at hw
  rw [← hTruth ω t, show F ω t = _ from rfl, ← biasNormalizeResidual_sub] at hw
  have hh := hw.trans (biasNormalizeResidual_norm_le _ _ _)
  change (1/16000 : ℝ) ≤ ‖(f ω).covariance t-biasVaryingCovariance (t : ℤ) (path ω)‖
  linarith only [hh]

end
end PoetFormal.DCC
