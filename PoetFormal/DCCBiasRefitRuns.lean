import PoetFormal.DCCBiasRefit

/-! Finite runs approximate the two constant histories uniformly over
the fitted DCC simplex when its persistence is bounded below one. -/

open scoped Matrix Matrix.Norms.L2Operator BigOperators

namespace PoetFormal.DCC

noncomputable section

private theorem biasInnovation_outer_norm_le (h u swap : Bool) :
    ‖Matrix.vecMulVec (biasInnovation h u swap) (biasInnovation h u swap)‖ ≤ 2 := by
  let x := biasInnovation h u swap
  have htwo : ‖WithLp.toLp 2 x‖^2 = 2 := by
    rw [EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_two]
    dsimp [x]
    rw [biasInnovation_square h u swap 0,biasInnovation_square h u swap 1]
    cases swap <;> norm_num [biasAmplitude]
  have hz : Matrix.vecMulVec (0 : Fin 2 → ℝ) 0 = (0 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    simp [Matrix.vecMulVec_apply]
  have h := shockOuter_error_le x (0 : Fin 2 → ℝ)
  simpa only [hz,sub_zero,WithLp.toLp_zero,norm_zero,add_zero,← sq,htwo] using h

private theorem biasPopulationTarget_norm_le :
    ‖biasDccTarget (425/3208)‖ ≤ 2 := by
  apply symmetric_opNorm_le_of_row_bound
  · norm_num
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [biasDccTarget]
  · intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;> norm_num [biasDccTarget]

private theorem biasRunRaw_norm_le {weight : ℝ} (hw₀ : 0 ≤ weight) (hw₁ : weight ≤ 1)
    (S : Matrix (Fin 2) (Fin 2) ℝ) (hS : ‖S‖ ≤ 3) (positive : Bool) :
    ‖biasRunRaw weight S positive‖ ≤ 3 := by
  unfold biasRunRaw
  have h := norm_add_le
    ((1-weight) • S) (weight • Matrix.vecMulVec (biasInnovation positive true false) (biasInnovation positive true false))
  simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg hw₀,abs_of_nonneg (sub_nonneg.mpr hw₁)] at h
  exact h.trans ((add_le_add (mul_le_mul_of_nonneg_left hS (sub_nonneg.mpr hw₁))
    (mul_le_mul_of_nonneg_left (biasInnovation_outer_norm_le positive true false) hw₀)).trans
      (by linarith only [hw₀]))

private theorem biasRawState_norm_le (fit : DCCInputs 2) (ω : SeedPath 3)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hs : fit.a+fit.b ≤ 1)
    (hS : ‖fit.target‖ ≤ 3) (hI : ‖fit.initial‖ ≤ 3)
    (hShock : ∀ n : ℕ, fit.shock n = biasShockPath n ω) (t : ℕ) :
    ‖rawState fit t‖ ≤ 3 := by
  have ht : 0 ≤ 1-fit.a-fit.b := by linarith only [hs]
  induction t with
  | zero => exact hI
  | succ t ih =>
    rw [rawState,hShock t]
    let v := biasShockPath t ω
    have ho : ‖Matrix.vecMulVec v v‖ ≤ 2 := biasInnovation_outer_norm_le _ _ _
    change ‖(1-fit.a-fit.b) • fit.target+fit.a • Matrix.vecMulVec v v+fit.b • rawState fit t‖ ≤ 3
    calc
      _ ≤ (1-fit.a-fit.b)*‖fit.target‖+fit.a*‖Matrix.vecMulVec v v‖+fit.b*‖rawState fit t‖ := by
        refine (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl) |>.trans_eq ?_
        simp only [norm_smul,Real.norm_eq_abs,abs_of_nonneg ht,abs_of_nonneg ha,abs_of_nonneg hb]
      _ ≤ (1-fit.a-fit.b)*3+fit.a*2+fit.b*3 := add_le_add
        (add_le_add (mul_le_mul_of_nonneg_left hS ht) (mul_le_mul_of_nonneg_left ho ha))
        (mul_le_mul_of_nonneg_left ih hb)
      _ ≤ _ := by linarith only [ha]

private theorem biasRun_fixed (fit : DCCInputs 2) (hB : fit.b < 1) (positive : Bool) :
    (1-fit.a-fit.b) • fit.target + fit.a • Matrix.vecMulVec
      (biasInnovation positive true false) (biasInnovation positive true false) +
      fit.b • biasRunRaw (fit.a/(1-fit.b)) fit.target positive =
    biasRunRaw (fit.a/(1-fit.b)) fit.target positive := by
  let weight := fit.a/(1-fit.b)
  have hfactor : (1-fit.b)*weight = fit.a := by
    dsimp [weight]
    field_simp [sub_ne_zero.mpr (Ne.symm hB.ne)]
  let V := Matrix.vecMulVec (biasInnovation positive true false) (biasInnovation positive true false)
  have hS : 1-fit.a-fit.b+fit.b*(1-weight) = 1-weight := by linarith only [hfactor]
  have hV : fit.a+fit.b*weight = weight := by linarith only [hfactor]
  change (1-fit.a-fit.b) • fit.target+fit.a • V+fit.b • ((1-weight) • fit.target+weight • V) =
    (1-weight) • fit.target+weight • V
  calc
    _ = (1-fit.a-fit.b+fit.b*(1-weight)) • fit.target + (fit.a+fit.b*weight) • V := by
      rw [smul_add,smul_smul,smul_smul,add_smul,add_smul]
      abel
    _ = _ := by rw [hS,hV]

theorem biasRawState_constant_run (fit : DCCInputs 2) (hB : fit.b < 1)
    (positive : Bool) (start len : ℕ)
    (hRun : ∀ k < len, fit.shock (start+k) = biasInnovation positive true false) :
    rawState fit (start+len)-biasRunRaw (fit.a/(1-fit.b)) fit.target positive =
      fit.b^len • (rawState fit start-biasRunRaw (fit.a/(1-fit.b)) fit.target positive) := by
  let W := biasRunRaw (fit.a/(1-fit.b)) fit.target positive
  have hFixed := biasRun_fixed fit hB positive
  change _ = W at hFixed
  change rawState fit (start+len)-W = _
  induction len with
  | zero => simp [W]
  | succ len ih =>
    have hPrev := ih (fun k hk => hRun k (by omega))
    change rawState fit (start+len)-W = fit.b^len • (rawState fit start-W) at hPrev
    have hLast := hRun len (by omega)
    rw [Nat.add_succ,rawState,hLast]
    calc
      _ = fit.b • (rawState fit (start+len)-W) := by
        rw [smul_sub]
        nth_rw 1 [← hFixed]
        abel
      _ = _ := by rw [hPrev,smul_smul,pow_succ,mul_comm (fit.b^len) fit.b]

private theorem biasRefit_normalization_near_run (Q : Matrix (Fin 2) (Fin 2) ℝ)
    {weight δ : ℝ} (hw₀ : 0 ≤ weight) (hw₁ : weight ≤ 1) (positive : Bool) (hδ : δ ≤ 1/50)
    (h : ‖Q-biasRunRaw weight (biasDccTarget (425/3208)) positive‖ ≤ δ) :
    ‖conditionalCovariance (fun _ => 1) Q-biasRunCorrelation weight (425/3208) positive‖ ≤ 40000*δ := by
  let V := biasRunRaw weight (biasDccTarget (425/3208)) positive
  let d : Fin 2 → ℝ := fun _ => 1
  have hv (i : Fin 2) : (1/100 : ℝ) ≤ V i i :=
    (by norm_num : (1/100 : ℝ) ≤ 1/25).trans (biasRunRaw_diagonal_lower hw₀ hw₁ _ _ i)
  have hq (i : Fin 2) : (1/100 : ℝ) ≤ Q i i := by
    have hh := (matrix_entry_abs_le_operator_norm (Q-V) i i).trans h
    simp only [Matrix.sub_apply] at hh
    have hD := biasRunRaw_diagonal_lower hw₀ hw₁ (425/3208) positive i
    change (1/25 : ℝ) ≤ V i i at hD
    linarith only [(abs_le.mp hh).1,hδ,hD]
  have hd : ‖d‖ ≤ 1 := by simp [d]
  have hV : ‖V‖ ≤ 3 := biasRunRaw_norm_le hw₀ hw₁ _ (biasPopulationTarget_norm_le.trans (by norm_num)) _
  have hd' : (0 : ℝ) ≤ δ := (norm_nonneg _).trans h
  have hC := conditionalCovariance_error_le d d Q V (by norm_num : (0 : ℝ) < 1/100) hq hv h
  have hs : Real.sqrt (1/100 : ℝ) = 1/10 := by rw [show (1/100 : ℝ) = (1/10)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hs,sub_self,norm_zero,zero_div,zero_add] at hC
  change ‖conditionalCovariance d Q-conditionalCovariance d V‖ ≤ _
  refine hC.trans ?_
  calc
    _ ≤ (1/(1/10 : ℝ))^2*δ + ((1+1)/(1/10 : ℝ))*3*(1*δ/(2*(1/10 : ℝ)^3)) := by gcongr
    _ ≤ _ := by norm_num; linarith only [hd']

set_option maxHeartbeats 600000 in
/-- A run whose sign separates the population-target predictor at the
reference weight also separates nearby fitted predictors. -/
theorem biasDccRefit_run_gap (fit : DCCInputs 2) (ω : SeedPath 3)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hs : fit.a+fit.b ≤ 1)
    {B δ reference : ℝ} (hB : fit.b ≤ B) (hB₁ : B < 1)
    (href₀ : 0 ≤ reference) (href₁ : reference ≤ 1)
    (hS : ‖fit.target-biasDccTarget (425/3208)‖ ≤ δ) (hI : ‖fit.initial‖ ≤ 3)
    (hShock : ∀ n : ℕ, fit.shock n = biasShockPath n ω)
    {len : ℕ} (hlen : 0 < len) (hsmall : 6*B^len+δ+4*|fit.a/(1-fit.b)-reference| ≤ 1/160000000)
    (positive : Bool) (start : ℕ)
    (hRun : ∀ k < len, fit.shock (start+k) = biasInnovation positive true false)
    (hGap : (1/2000 : ℝ) ≤ |biasRunCorrelation reference (425/3208) positive 0 1 -
      biasDccCorrelation (1/8) positive true false 0 1|) :
    (1/4000 : ℝ) ≤ ‖conditionalCovariance (fun _ => 1) (rawState fit (start+len)) -
      biasTrueCovariance ((start+len : ℕ) : ℤ) ω‖ := by
  let weight := fit.a/(1-fit.b)
  have hb₁ := hB.trans_lt hB₁
  have hden := sub_pos.mpr hb₁
  have hw₀ : 0 ≤ weight := div_nonneg ha hden.le
  have hw₁ : weight ≤ 1 := (div_le_one hden).2 (by linarith only [hs])
  have hδ₁ : δ ≤ 1 := by
    linarith only [hsmall,pow_nonneg (hb.trans hB) len,abs_nonneg (weight-reference)]
  have hFitNorm : ‖fit.target‖ ≤ 3 := by
    rw [← sub_add_cancel fit.target (biasDccTarget (425/3208))]
    exact (norm_add_le _ _).trans ((add_le_add hS biasPopulationTarget_norm_le).trans (by linarith only [hδ₁]))
  let t := start+len
  let S := biasDccTarget (425/3208)
  let V := biasRunRaw reference S positive
  let W := biasRunRaw weight S positive
  let F := biasRunRaw weight fit.target positive
  have hRec : rawState fit t-F = fit.b^len • (rawState fit start-F) :=
    biasRawState_constant_run fit hb₁ positive _ _ hRun
  have hState : ‖rawState fit t-F‖ ≤ 6*B^len := by
    rw [hRec,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hb _)]
    have h₀ := biasRawState_norm_le fit ω ha hb hs hFitNorm hI hShock start
    have h₁ : ‖F‖ ≤ 3 := biasRunRaw_norm_le hw₀ hw₁ _ hFitNorm _
    have hh := (norm_sub_le _ _).trans (add_le_add h₀ h₁)
    exact (mul_le_mul (pow_le_pow_left₀ hb hB len) hh (norm_nonneg _)
      (pow_nonneg (hb.trans hB) _)).trans_eq (by ring)
  have hFW : ‖F-W‖ ≤ δ := by
    have hEq : F-W = (1-weight) • (fit.target-S) := by
      simp only [F,W,biasRunRaw,smul_sub]
      abel
    rw [hEq,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hw₁)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith only [hw₀])).trans hS
  have hWV : ‖W-V‖ ≤ 4*|weight-reference| := by
    let O := Matrix.vecMulVec (biasInnovation positive true false) (biasInnovation positive true false)
    have he : W-V = (weight-reference) • (O-S) := by
      simp only [W,V,biasRunRaw,smul_sub,sub_smul,O,one_smul]
      abel
    rw [he,norm_smul,Real.norm_eq_abs,mul_comm 4]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans
      ((add_le_add (biasInnovation_outer_norm_le _ _ _) biasPopulationTarget_norm_le).trans (by norm_num)))
      (abs_nonneg _)
  have hClose : ‖rawState fit t-V‖ ≤ (1/160000000 : ℝ) := by
    have hR : ‖rawState fit t-W‖ ≤ 6*B^len+δ := by
      rw [← sub_add_sub_cancel (rawState fit t) F W]
      exact (norm_add_le _ _).trans (add_le_add hState hFW)
    rw [← sub_add_sub_cancel (rawState fit t) W V]
    exact (norm_add_le _ _).trans ((add_le_add hR hWV).trans hsmall)
  have hNorm := biasRefit_normalization_near_run (rawState fit t) href₀ href₁ positive
    (by norm_num : (1/160000000 : ℝ) ≤ 1/50) hClose
  have ht : (t : ℤ)-1 = ((start+(len-1) : ℕ) : ℤ) := by dsimp [t]; omega
  have hLast := hRun (len-1) (by omega)
  rw [hShock] at hLast
  have hTrue : biasTrueCovariance (t : ℤ) ω = biasDccCorrelation (1/8) positive true false := by
    simp only [biasTrueCovariance,ht,hLast,biasStepCovariance,biasDccCorrelation,biasDccRaw]
  let A := conditionalCovariance (fun _ => 1) (rawState fit t)
  let C := biasRunCorrelation reference (425/3208) positive
  let D := biasTrueCovariance (t : ℤ) ω
  have hCD : (1/2000 : ℝ) ≤ ‖C-D‖ := by
    have hEntry : (C-D) 0 1 = biasRunCorrelation reference (425/3208) positive 0 1 -
        biasDccCorrelation (1/8) positive true false 0 1 := by
      rw [Matrix.sub_apply,show D = _ from hTrue]
    calc
      (1/2000 : ℝ) ≤ |(C-D) 0 1| := by rw [hEntry]; exact hGap
      _ ≤ ‖C-D‖ := matrix_entry_abs_le_operator_norm (C-D) 0 1
  have hh := norm_add_le (C-A) (A-D)
  rw [sub_add_sub_cancel,norm_sub_rev C A] at hh
  change ‖A-C‖ ≤ _ at hNorm
  change (1/4000 : ℝ) ≤ ‖A-D‖
  linarith only [hCD,hh,hNorm]

/-- No shared parameter pair predicts both runs well, including pairs
chosen from all observations in both runs. -/
theorem biasDccRefit_two_runs_gap (fit : DCCInputs 2) (ω : SeedPath 3)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hs : fit.a+fit.b ≤ 1)
    {B δ : ℝ} (hB : fit.b ≤ B) (hB₁ : B < 1)
    (hS : ‖fit.target-biasDccTarget (425/3208)‖ ≤ δ) (hI : ‖fit.initial‖ ≤ 3)
    (hShock : ∀ n : ℕ, fit.shock n = biasShockPath n ω)
    {len : ℕ} (hlen : 0 < len) (hsmall : 6*B^len+δ ≤ 1/160000000)
    (start : Bool → ℕ)
    (hRuns : ∀ positive : Bool, ∀ k < len, fit.shock (start positive+k) = biasInnovation positive true false) :
    ∃ positive : Bool, (1/4000 : ℝ) ≤
      ‖conditionalCovariance (fun _ => 1) (rawState fit (start positive+len)) -
        biasTrueCovariance ((start positive+len : ℕ) : ℤ) ω‖ := by
  have hden := sub_pos.mpr (hB.trans_lt hB₁)
  have hw₀ : 0 ≤ fit.a/(1-fit.b) := div_nonneg ha hden.le
  have hw₁ : fit.a/(1-fit.b) ≤ 1 := (div_le_one hden).2 (by linarith only [hs])
  obtain ⟨positive,hGap⟩ := biasRun_refit_uniform_gap hw₀ hw₁
  exact ⟨positive,biasDccRefit_run_gap fit ω ha hb hs hB hB₁ hw₀ hw₁ hS hI hShock hlen
    (by simpa only [sub_self,abs_zero,mul_zero,add_zero] using hsmall)
    positive (start positive) (hRuns positive) hGap⟩

private theorem biasRawState_diagonal_floor (fit : DCCInputs 2) (ω : SeedPath 3)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hab : fit.a+fit.b ≤ 1)
    (hS : ∀ i, (1/25 : ℝ) ≤ fit.target i i) (hI : ∀ i, (1/25 : ℝ) ≤ fit.initial i i)
    (hShock : ∀ t, fit.shock t = biasShockPath t ω) (t : ℕ) (i : Fin 2) :
    (1/25 : ℝ) ≤ rawState fit t i i := by
  have hW : 0 ≤ 1-fit.a-fit.b := by linarith only [hab]
  induction t with
  | zero => exact hI i
  | succ t ih =>
      have hz : (1/25 : ℝ) ≤ (biasShockPath t ω i)^2 := by
        unfold biasShockPath
        rw [biasInnovation_square]
        fin_cases i <;> cases (ω (t : ℤ)).2.2 2 <;> norm_num [biasAmplitude]
      simp only [rawState, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.vecMulVec_apply, hShock, ← pow_two]
      linarith only [mul_le_mul_of_nonneg_left (hS i) hW,
        mul_le_mul_of_nonneg_left hz ha, mul_le_mul_of_nonneg_left ih hb]

private theorem biasRawState_succ_sub_norm (fit : DCCInputs 2) (ω : SeedPath 3)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hab : fit.a+fit.b ≤ 1)
    (hS : ‖fit.target‖ ≤ 3) (hI : ‖fit.initial‖ ≤ 3)
    (hShock : ∀ t, fit.shock t = biasShockPath t ω) (t : ℕ) :
    ‖rawState fit (t+1)-rawState fit t‖ ≤ 6*(1-fit.b) := by
  let Q := rawState fit t
  let H := Matrix.vecMulVec (fit.shock t) (fit.shock t)
  have hW : 0 ≤ 1-fit.a-fit.b := by linarith only [hab]
  have hQ : ‖Q‖ ≤ 3 := biasRawState_norm_le fit ω ha hb hab hS hI hShock t
  have hH : ‖H‖ ≤ 2 := by
    unfold H
    rw [hShock]
    exact biasInnovation_outer_norm_le _ _ _
  have hstep : rawState fit (t+1)-rawState fit t =
      (1-fit.a-fit.b) • (fit.target-Q)+fit.a • (H-Q) := by
    ext i j
    simp only [rawState, Q, H, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hstep]
  calc
    _ ≤ (1-fit.a-fit.b)*‖fit.target-Q‖+fit.a*‖H-Q‖ := by
      simpa only [norm_smul, Real.norm_eq_abs, abs_of_nonneg hW, abs_of_nonneg ha]
        using norm_add_le ((1-fit.a-fit.b) • (fit.target-Q)) (fit.a • (H-Q))
    _ ≤ (1-fit.a-fit.b)*6+fit.a*5 := add_le_add
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hS,hQ])) hW)
      (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith only [hH,hQ])) ha)
    _ ≤ _ := by linarith only [ha]

/-- A near-unit fitted persistence cannot follow the true correlation jump
over two adjacent dates with opposite shock signs. -/
theorem biasDccRefit_succ_change_le (fit : DCCInputs 2) (ω : SeedPath 3)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hab : fit.a+fit.b ≤ 1)
    (hS : ‖fit.target‖ ≤ 3) (hI : ‖fit.initial‖ ≤ 3)
    (hSd : ∀ i, (1/25 : ℝ) ≤ fit.target i i) (hId : ∀ i, (1/25 : ℝ) ≤ fit.initial i i)
    (hShock : ∀ t, fit.shock t = biasShockPath t ω) (t : ℕ) :
    ‖conditionalCovariance (fun _ => 1) (rawState fit (t+1))-
      conditionalCovariance (fun _ => 1) (rawState fit t)‖ ≤ 12000*(1-fit.b) := by
  let v : Fin 2 → ℝ := fun _ => 1
  have hD := biasRawState_diagonal_floor fit ω ha hb hab hSd hId hShock
  have hR := biasRawState_succ_sub_norm fit ω ha hb hab hS hI hShock t
  have hQ := biasRawState_norm_le fit ω ha hb hab hS hI hShock t
  have hh := conditionalCovariance_error_le v v _ _ (by norm_num : (0 : ℝ) < 1/25)
    (hD (t+1)) (hD t) hR
  have hv : ‖v‖ = 1 := by simp [v]
  have hs : Real.sqrt (1/25 : ℝ) = 1/5 := by rw [show (1/25 : ℝ) = (1/5)^2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hv, sub_self, norm_zero, hs, zero_div, zero_add] at hh
  have hE : 0 ≤ 6*(1-fit.b) := (norm_nonneg _).trans hR
  refine hh.trans ?_
  calc
    _ ≤ (1/(1/5 : ℝ))^2*(6*(1-fit.b)) + ((1+1)/(1/5 : ℝ))*3*
        (1*(6*(1-fit.b))/(2*(1/5 : ℝ)^3)) := by gcongr
    _ ≤ _ := by norm_num; linarith only [hE]

private theorem biasTrueCovariance_succ_of_shock (ω : SeedPath 3) (t : ℕ) (positive : Bool)
    (h : biasShockPath t ω = biasInnovation positive true false) :
    biasTrueCovariance ((t+1 : ℕ) : ℤ) ω = biasDccCorrelation (1/8) positive true false := by
  have ht : ((t+1 : ℕ) : ℤ)-1 = (t : ℤ) := by omega
  simp only [biasTrueCovariance, ht, h, biasStepCovariance, biasDccCorrelation, biasDccRaw]

set_option maxHeartbeats 800000 in
/-- Over adjacent negative and positive runs, every pair in the full
stationary simplex misses at least one date, even if fitted to both runs. -/
theorem biasDccRefit_paired_runs_gap_full_simplex (fit : DCCInputs 2) (ω : SeedPath 3)
    (ha : 0 ≤ fit.a) (hb : 0 ≤ fit.b) (hab : fit.a+fit.b ≤ 1)
    {δ : ℝ} (hS : ‖fit.target-biasDccTarget (425/3208)‖ ≤ δ)
    (hI : ‖fit.initial‖ ≤ 3) (hId : ∀ i, (1/25 : ℝ) ≤ fit.initial i i)
    (hShock : ∀ t, fit.shock t = biasShockPath t ω)
    {len : ℕ} (hlen : 0 < len) (hSmall : 6*(999999/1000000 : ℝ)^len+δ ≤ 1/160000000)
    (start : ℕ)
    (hRun : ∀ positive : Bool, ∀ k < len,
      fit.shock (start+(if positive then len else 0)+k) = biasInnovation positive true false) :
    ∃ t : ℕ, start+len ≤ t ∧ t ≤ start+2*len ∧
      (1/4000 : ℝ) ≤ ‖conditionalCovariance (fun _ => 1) (rawState fit t)-biasTrueCovariance t ω‖ := by
  by_cases hB : fit.b ≤ (999999/1000000 : ℝ)
  · obtain ⟨positive,hGap⟩ := biasDccRefit_two_runs_gap fit ω ha hb hab hB (by norm_num)
      hS hI hShock hlen hSmall (fun positive => start+(if positive then len else 0)) hRun
    refine ⟨start+(if positive then len else 0)+len, ?_, ?_, hGap⟩ <;>
      cases positive <;> simp <;> omega
  · let t := start+len
    have hδ : δ ≤ 1/50 := by
      linarith only [hSmall, pow_nonneg (by norm_num : (0 : ℝ) ≤ 999999/1000000) len]
    have hS₁ : ‖fit.target‖ ≤ 3 := by
      rw [← sub_add_cancel fit.target (biasDccTarget (425/3208))]
      exact (norm_add_le _ _).trans ((add_le_add hS biasPopulationTarget_norm_le).trans (by linarith only [hδ]))
    have hSd (i : Fin 2) : (1/25 : ℝ) ≤ fit.target i i := by
      have hh := (matrix_entry_abs_le_operator_norm (fit.target-biasDccTarget (425/3208)) i i).trans hS
      have he : biasDccTarget (425/3208) i i = 1 := by fin_cases i <;> rfl
      rw [Matrix.sub_apply,he] at hh
      linarith only [(abs_le.mp hh).1,hδ]
    have htPrev : start+(len-1)+1 = t := by dsimp [t]; omega
    have hn := hRun false (len-1) (by omega)
    have hp := hRun true 0 hlen
    have hNeg : biasTrueCovariance (t : ℤ) ω = biasDccCorrelation (1/8) false true false := by
      rw [← htPrev]
      apply biasTrueCovariance_succ_of_shock
      simpa only [Bool.false_eq_true, ite_false, add_zero, hShock] using hn
    have hPos : biasTrueCovariance ((t+1 : ℕ) : ℤ) ω = biasDccCorrelation (1/8) true true false := by
      apply biasTrueCovariance_succ_of_shock
      simpa only [t, ite_true, add_zero, hShock] using hp
    let R (k : ℕ) := conditionalCovariance (fun _ => 1) (rawState fit k)
    let V (k : ℕ) := biasTrueCovariance (k : ℤ) ω
    have hTrue : (49/288 : ℝ) ≤ ‖V (t+1)-V t‖ := by
      have hh := matrix_entry_abs_le_operator_norm (V (t+1)-V t) 0 1
      have he : (V (t+1)-V t) 0 1 = (49/288 : ℝ) := by
        simp only [Matrix.sub_apply, V, hNeg, hPos, (biasDccCorrelation_cross _ _ _ _).1]
        norm_num [biasSign]
      rw [he, abs_of_nonneg (by norm_num)] at hh
      exact hh
    have hStep : ‖R (t+1)-R t‖ ≤ 12000*(1-fit.b) :=
      biasDccRefit_succ_change_le fit ω ha hb hab hS₁ hI hSd hId hShock t
    by_cases hNegFit : (1/4000 : ℝ) ≤ ‖R t-V t‖
    · exact ⟨t,le_rfl,by dsimp [t]; omega,hNegFit⟩
    refine ⟨t+1,by dsimp [t]; omega,by dsimp [t]; omega,?_⟩
    have hTri : ‖V (t+1)-V t‖ ≤ ‖R (t+1)-V (t+1)‖+‖R (t+1)-R t‖+‖R t-V t‖ := by
      calc
        _ = ‖(V (t+1)-R (t+1))+(R (t+1)-R t)+(R t-V t)‖ := by
          congr 1
          abel
        _ ≤ _ := by
          rw [norm_sub_rev (R (t+1)) (V (t+1))]
          exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    change (1/4000 : ℝ) ≤ ‖R (t+1)-V (t+1)‖
    linarith only [hTrue,hStep,hTri,lt_of_not_ge hB,lt_of_not_ge hNegFit]

end
end PoetFormal.DCC
