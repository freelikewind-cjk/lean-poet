import PoetFormal.DCCBiasSample
import PoetFormal.DCCShockTarget

/-! The stationary targeting bias persists in the original thresholded
one-step forecast, with parameters and marginal variances given. -/

open MeasureTheory Filter
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

theorem originalBiasTarget_posDef : (biasDccTarget (1/8)).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [biasDccTarget,Matrix.conjTranspose_apply]
  · intro x hx
    have hnorm : 0 < (x 0)^2+(x 1)^2 := by
      by_contra! h
      have h0 : x 0 = 0 := by nlinarith only [h,sq_nonneg (x 1)]
      have h1 : x 1 = 0 := by nlinarith only [h,sq_nonneg (x 0)]
      apply hx
      ext i
      fin_cases i
      · exact h0
      · exact h1
    have he : star x ⬝ᵥ (biasDccTarget (1/8) *ᵥ x) =
        (7/8)*((x 0)^2+(x 1)^2)+(1/8)*(x 0+x 1)^2 := by
      simp [dotProduct,Matrix.mulVec,Fin.sum_univ_two,biasDccTarget]
      ring
    rw [he]
    nlinarith only [hnorm,sq_nonneg (x 0+x 1)]

private theorem biasedPopulationRaw_opNorm_le (h u swap : Bool) :
    ‖biasDccRaw (425/3208) h u swap‖ ≤ 3 := by
  apply symmetric_opNorm_le_of_row_bound
  · norm_num
  · intro i j
    simp only [biasDccRaw,Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]
    have he : biasDccTarget (425/3208) i j = biasDccTarget (425/3208) j i := by
      fin_cases i <;> fin_cases j <;> norm_num [biasDccTarget]
    rw [he,mul_comm (biasInnovation h u swap i)]
  · intro i
    rw [Fin.sum_univ_two]
    fin_cases i <;> cases h <;> cases u <;> cases swap <;>
      norm_num [biasDccRaw,biasDccTarget,biasInnovation,biasAmplitude,biasSign,
        Matrix.add_apply,Matrix.smul_apply,Matrix.vecMulVec_apply]

/-- Uniform sensitivity of the normalizing map on a neighborhood of the
population target, over all eight possible most-recent shocks. -/
theorem biasStepCovariance_target_error_le (S : Matrix (Fin 2) (Fin 2) ℝ) (h u swap : Bool)
    (hS : ‖S-biasDccTarget (425/3208)‖ ≤ 1/2) :
    ‖biasStepCovariance S (biasInnovation h u swap)-
      biasDccCorrelation (425/3208) h u swap‖ ≤ 56*‖S-biasDccTarget (425/3208)‖ := by
  let x := biasInnovation h u swap
  let S₀ := biasDccTarget (425/3208)
  let Q := biasDccRaw (425/3208) h u swap
  let F := (17/24 : ℝ) • S + (7/24 : ℝ) • Matrix.vecMulVec x x
  let d : Fin 2 → ℝ := fun _ => 1
  let e := ‖S-S₀‖
  have hR (i : Fin 2) : (1/4 : ℝ) ≤ F i i := by
    have hentry := (matrix_entry_abs_le_operator_norm (S-S₀) i i).trans hS
    have hid : S₀ i i = 1 := by fin_cases i <;> norm_num [S₀,biasDccTarget]
    rw [Matrix.sub_apply,hid] at hentry
    dsimp [F]
    simp only [Matrix.vecMulVec_apply]
    linarith only [(abs_le.mp hentry).1,mul_self_nonneg (x i)]
  have hQ (i : Fin 2) : (1/4 : ℝ) ≤ Q i i := by
    dsimp [Q,biasDccRaw]
    have hid : S₀ i i = 1 := by fin_cases i <;> norm_num [S₀,biasDccTarget]
    change (1/4 : ℝ) ≤ ((17/24 : ℝ) • S₀ + (7/24 : ℝ) • Matrix.vecMulVec x x) i i
    simp only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,Matrix.vecMulVec_apply,hid]
    linarith only [mul_self_nonneg (x i)]
  have hraw : ‖F-Q‖ ≤ e := by
    have hsub : F-Q = (17/24 : ℝ) • (S-S₀) := by
      change (17/24 : ℝ) • S + (7/24 : ℝ) • Matrix.vecMulVec x x -
        ((17/24 : ℝ) • S₀ + (7/24 : ℝ) • Matrix.vecMulVec x x) = _
      rw [smul_sub]
      abel
    rw [hsub,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num)]
    exact mul_le_of_le_one_left (norm_nonneg _) (by norm_num)
  have hd : ‖d‖ ≤ 1 := by simp [d]
  have hnorm : ‖Q‖ ≤ 3 := biasedPopulationRaw_opNorm_le h u swap
  have h := conditionalCovariance_error_le d d F Q (by norm_num : (0 : ℝ) < 1/4) hR hQ hraw
  have hs : Real.sqrt (1/4 : ℝ) = 1/2 := by
    rw [show (1/4 : ℝ) = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [hs,sub_self,norm_zero,zero_div,zero_add] at h
  change ‖conditionalCovariance d F-conditionalCovariance d Q‖ ≤ 56*e
  refine h.trans ?_
  have he : 0 ≤ e := norm_nonneg _
  calc
    _ ≤ (1/(1/2 : ℝ))^2*e + ((1+1)/(1/2 : ℝ))*3*(1*e/(2*(1/2 : ℝ)^3)) := by gcongr
    _ ≤ _ := by norm_num; linarith

private theorem biasShockProduct_bound (t : ℤ) (ω : SeedPath 3) (i j : Fin 2) :
    |biasShockPath t ω i*biasShockPath t ω j| ≤ 2 := by
  rw [abs_mul]
  exact (mul_le_mul (biasInnovation_abs_le _ _ _ i) (biasInnovation_abs_le _ _ _ j)
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

private theorem biasSampleTarget_entry_bound (n : ℕ) (ω : SeedPath 3) (i j : Fin 2) :
    |standardizedShockTarget (biasGarchInput ω) n i j| ≤ 2 := by
  cases n with
  | zero => simp [standardizedShockTarget_entry]
  | succ n =>
    rw [standardizedShockTarget_entry,abs_mul,abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    simp only [standardizedShockSample,biasGarchInput_standardized]
    have hs : |∑ s : Fin (n+1), biasShockPath ((s.val : ℤ)+1) ω i *
        biasShockPath ((s.val : ℤ)+1) ω j| ≤ (n+1 : ℕ)* (2 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (n+1))))
          fun s _ => biasShockProduct_bound ((s.val : ℤ)+1) ω i j).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq (by field_simp)

private theorem biasSampleThreshold_level_le (n : ℕ) (ω : SeedPath 3) {c rate : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ rate) (i j : Fin 2) :
    residualThresholdLevels (standardizedShockSample (biasGarchInput ω) n)
      (standardizedShockTarget (biasGarchInput ω) n) c rate i j ≤ 4*c*rate := by
  let g := biasGarchInput ω
  let Z := standardizedShockTarget g n
  have hV : ((n : ℝ)⁻¹ * ∑ s : Fin n,
      (standardizedShockSample g n s i*standardizedShockSample g n s j-Z i j)^2) ≤ 16 := by
    cases n with
    | zero => norm_num
    | succ n =>
      have hsum : (∑ s : Fin (n+1),
          (standardizedShockSample g (n+1) s i*standardizedShockSample g (n+1) s j-
            standardizedShockTarget g (n+1) i j)^2) ≤ (n+1 : ℕ)*(16 : ℝ) := by
        calc
          _ ≤ ∑ _s : Fin (n+1), (16 : ℝ) := by
            apply Finset.sum_le_sum
            intro s _
            simp only [g,standardizedShockSample,biasGarchInput_standardized]
            have ha := biasShockProduct_bound ((s.val : ℤ)+1) ω i j
            have hb := biasSampleTarget_entry_bound (n+1) ω i j
            have hle := (abs_sub _ _).trans (add_le_add ha hb)
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (by norm_num)
          _ = _ := by simp
      change (↑(n+1) : ℝ)⁻¹ * _ ≤ 16
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq (by field_simp)
  have hs := Real.sqrt_le_sqrt hV
  change c*rate*Real.sqrt _ ≤ 4*c*rate
  have he : Real.sqrt (16 : ℝ) = 4 := by rw [show (16 : ℝ) = 4^2 by norm_num,Real.sqrt_sq (by norm_num)]
  rw [he] at hs
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hc hr)).trans_eq (by ring)

/-- The original soft threshold changes the sample target by at most a
constant times its supplied threshold multiplier and rate. -/
theorem biasResidualTarget_threshold_error_le (n : ℕ) (ω : SeedPath 3) {c rate : ℝ}
    (hc : 0 ≤ c) (hr : 0 ≤ rate) :
    ‖standardizedResidualTarget (biasGarchInput ω) n c rate-
      standardizedShockTarget (biasGarchInput ω) n‖ ≤ 8*c*rate := by
  let g := biasGarchInput ω
  let Z := standardizedShockTarget g n
  let L := residualThresholdLevels (standardizedShockSample g n) Z c rate
  have hZ : ∀ i j, Z i j=Z j i := residualSampleCovariance_symmetric _
  have hL : ∀ i j, L i j=L j i := by
    intro i j
    dsimp only [L,Z]
    rw [standardizedResidualThreshold_eq,standardizedResidualThreshold_eq]
    unfold standardizedShockVariance
    rw [empiricalProductVariance_symmetric _ i j]
  change ‖offDiagonalThreshold softThreshold L Z-Z‖ ≤ _
  apply symmetric_opNorm_le_of_row_bound
  · positivity
  · intro i j
    simp only [Matrix.sub_apply,offDiagonalThreshold_symmetric softThreshold L Z hL hZ i j,hZ i j]
  · intro i
    calc
      _ ≤ ∑ j : Fin 2, (4*c*rate) := by
        apply Finset.sum_le_sum
        intro j _
        rw [Matrix.sub_apply]
        by_cases hij : i=j
        · subst j
          rw [offDiagonalThreshold_diagonal,sub_self,abs_zero]
          positivity
        · simp only [offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij]
          have hnon : 0 ≤ L i j := by
            change 0 ≤ c*rate*Real.sqrt _
            positivity
          exact (softThreshold_rule.deviation hnon).trans (biasSampleThreshold_level_le n ω hc hr i j)
      _ = _ := by simp; ring

def biasOracleResidualForecast (n : ℕ) (ω : SeedPath 3) (c rate : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  biasStepCovariance (standardizedResidualTarget (biasGarchInput ω) n c rate) (biasShockPath n ω)

/-- Identification with the residual block in the original pipeline.
The supplied initial matrix drops out because the true coefficient b is zero. -/
theorem biasOracleResidualForecast_eq_DCC_block (n : ℕ) (ω : SeedPath 3) (c rate : ℝ)
    (initial : Matrix (Fin 2) (Fin 2) ℝ) :
    (dccBlockFromGarch (biasGarchInput ω) (7/24) 0
      (standardizedResidualTarget (biasGarchInput ω) n c rate) initial).covariance (n+1) =
      biasOracleResidualForecast n ω c rate := by
  have hd : (biasGarchInput ω).stdev ((n+1 : ℕ) : ℤ) = fun _ => 1 := by
    funext i
    simp [MarginalGarchInputs.stdev,biasGarchInput]
  simp only [DCCVolatilityBlock.covariance,dccBlockFromGarch,rawState,hd,
    biasOracleResidualForecast,biasStepCovariance,zero_smul,add_zero,biasGarchInput_standardized]
  norm_num

/-- Even with the true coefficients and variances fed into the original
step, the fitted residual target produces a forecast error bounded away
from zero with probability tending to one under vanishing thresholds. -/
theorem biasOracleResidualForecast_gap_tail {n : ℕ} (hn : 0 < n) (C : SeedPath 3 → ℝ)
    {Cmax rate : ℝ} (hC : ∀ ω, 0 ≤ C ω ∧ C ω ≤ Cmax)
    (hr : 0 ≤ rate) (hsmall : 8*Cmax*rate ≤ (425/76992 : ℝ)/(4*56)) :
    biasPathLaw.real {ω | ‖biasOracleResidualForecast n ω (C ω) rate-biasTrueCovariance ((n : ℤ)+1) ω‖ <
      (425/76992 : ℝ)/2} ≤ 1088/((n : ℝ)*((425/76992 : ℝ)/(4*56))^2) := by
  let δ : ℝ := (425/76992)/(4*56)
  have hpos : 0 < δ := by norm_num [δ]
  apply (measureReal_mono (s₂ := {ω | δ <
    ‖standardizedShockTarget (biasGarchInput ω) n-biasDccTarget (425/3208)‖}) ?_).trans
    (biasSampleTarget_opNorm_tail hn hpos)
  intro ω hω
  by_contra! hE
  change ¬ δ < ‖standardizedShockTarget (biasGarchInput ω) n-biasDccTarget (425/3208)‖ at hE
  have hClose := le_of_not_gt hE
  let W := standardizedShockTarget (biasGarchInput ω) n
  let S := standardizedResidualTarget (biasGarchInput ω) n (C ω) rate
  have hS : ‖S-biasDccTarget (425/3208)‖ ≤ 2*δ := by
    rw [← sub_add_sub_cancel S W (biasDccTarget (425/3208))]
    refine (norm_add_le _ _).trans ?_
    have ht := biasResidualTarget_threshold_error_le n ω (hC ω).1 hr
    change ‖S-W‖ ≤ 8*C ω*rate at ht
    have hCoeff : 8*C ω*rate ≤ 8*Cmax*rate :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC ω).2 (by norm_num)) hr
    change 8*Cmax*rate ≤ δ at hsmall
    exact (add_le_add (ht.trans (hCoeff.trans hsmall)) hClose).trans_eq (by ring)
  have hLocal : ‖S-biasDccTarget (425/3208)‖ ≤ 1/2 := hS.trans (by norm_num [δ])
  have he := biasStepCovariance_target_error_le S (copyPath (n : ℤ) ω 0)
    ((ω (n : ℤ)).2.2 1) ((ω (n : ℤ)).2.2 2) hLocal
  have hp := biasPopulationForecast_opNorm_lower ((n : ℤ)+1) ω
  rw [biasPopulationTarget_eq,add_sub_cancel_right] at hp
  let G := biasStepCovariance (biasDccTarget (425/3208)) (biasShockPath n ω)
  let F := biasOracleResidualForecast n ω (C ω) rate
  let V := biasTrueCovariance ((n : ℤ)+1) ω
  have hPV : (425/76992 : ℝ) ≤ ‖G-V‖ := hp
  have hFG : ‖F-G‖ ≤ 56*(2*δ) := he.trans (mul_le_mul_of_nonneg_left hS (by norm_num))
  have htriangle : ‖G-V‖ ≤ ‖F-G‖ + ‖F-V‖ := by
    have h := norm_add_le (G-F) (F-V)
    rw [sub_add_sub_cancel,norm_sub_rev G F] at h
    exact h
  change ‖F-V‖ < (425/76992 : ℝ)/2 at hω
  dsimp [δ] at hFG
  linarith only [hPV,htriangle,hFG,hω]

/-- Any bounded same-sample choice of the multiplier has the same
inconsistency when the threshold rate goes to zero. -/
theorem biasOracleResidualForecast_gap_probability_tendsto_zero
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) :
    Tendsto (fun (n : ℕ) => biasPathLaw.real {ω |
      ‖biasOracleResidualForecast n ω (C n ω) (rate n)-biasTrueCovariance ((n : ℤ)+1) ω‖ <
        (425/76992 : ℝ)/2}) atTop (𝓝 0) := by
  let δ : ℝ := (425/76992)/(4*56)
  have hδ : 0 < δ := by norm_num [δ]
  have hmul : Tendsto (fun n => 8*Cmax*rate n) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := 8*Cmax)).mul hRate
  have hlim : Tendsto (fun (n : ℕ) => 1088/((n : ℝ)*δ^2)) atTop (𝓝 0) := by
    simpa only [div_div,zero_div] using
      (tendsto_const_div_atTop_nhds_zero_nat (1088 : ℝ)).div_const (δ^2)
  apply squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hlim
  filter_upwards [hmul (Iio_mem_nhds hδ),eventually_gt_atTop (0 : ℕ)] with n hn hn₁
  exact biasOracleResidualForecast_gap_tail hn₁ (C n) (hC n) (hr n) (le_of_lt hn)

end
end PoetFormal.DCC
