import PoetFormal.DCCFixedTerminalTotalTruth
import PoetFormal.DCCSelectedTotalForecast

/-! Positive fitted marginal standard deviations survive in the actual covariance
forecast and cancel when it is converted back to a correlation. This transfers
the fixed-terminal correlation error without any additional marginal consistency
assumption in this last step. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology BigOperators

namespace PoetFormal.DCC

noncomputable section

private theorem terminalNormThree (A : Matrix (Fin 3) (Fin 3) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i j, |A i j| ≤ C) : ‖A‖ ≤ 3*C := by
  apply matrix_opNorm_le_of_row_col_bounds A (by positivity)
  · intro i
    exact (Finset.sum_le_sum (fun j _ => h i j)).trans_eq (by simp [nsmul_eq_mul])
  · intro j
    exact (Finset.sum_le_sum (fun i _ => h i j)).trans_eq (by simp [nsmul_eq_mul])

private theorem terminalCorrEntry {p : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ) (j k : Fin p) :
    conditionalCovariance (fun _ => 1) Q j k = Q j k/(Real.sqrt (Q j j)*Real.sqrt (Q k k)) := by
  simp only [conditionalCovariance,diagonalScale,Matrix.diagonal_mul,Matrix.mul_diagonal,div_eq_mul_inv,mul_inv]
  ring

private theorem terminalCorr_scale {p : ℕ} (s : Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ j, 0 < s j) :
    conditionalCovariance (fun _ => 1) (Matrix.diagonal s*Q*Matrix.diagonal s) =
      conditionalCovariance (fun _ => 1) Q := by
  let A := Matrix.diagonal s*Q*Matrix.diagonal s
  have hA (j k : Fin p) : A j k = (s j*Q j k)*s k := by
    simp [A,Matrix.diagonal_mul,Matrix.mul_diagonal]
  have hD (j : Fin p) : Real.sqrt (A j j) = s j*Real.sqrt (Q j j) := by
    rw [hA,show s j*Q j j*s j = (s j)^2*Q j j by ring,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (hs j).le]
  change conditionalCovariance (fun _ => 1) A = _
  ext j k
  rw [terminalCorrEntry,terminalCorrEntry,hD,hD,hA]
  simp only [div_eq_mul_inv,mul_inv]
  calc
    _ = (s j*(s j)⁻¹)*(s k*(s k)⁻¹)*(Q j k*((Real.sqrt (Q j j))⁻¹*(Real.sqrt (Q k k))⁻¹)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ (hs j).ne',mul_inv_cancel₀ (hs k).ne',one_mul,one_mul]

private theorem terminalUnitCorr {p : ℕ} (A : Matrix (Fin p) (Fin p) ℝ) (h : ∀ j, A j j = 1) :
    conditionalCovariance (fun _ => 1) A = A := by
  ext j k
  simp [terminalCorrEntry,h]

private theorem terminalCorr_of_covariance {p : ℕ} (s : Fin p → ℝ) (Q : Matrix (Fin p) (Fin p) ℝ)
    (hs : ∀ j, 0 < s j) (hV : ∀ j, 0 < conditionalCovariance s Q j j) :
    conditionalCovariance (fun _ => 1) (conditionalCovariance s Q) = conditionalCovariance (fun _ => 1) Q := by
  have hQ (j : Fin p) : 0 < Q j j := by
    by_contra! hj
    have h := hV j
    simp [conditionalCovariance,diagonalScale,Matrix.diagonal_mul,Matrix.mul_diagonal,Real.sqrt_eq_zero_of_nonpos hj] at h
  have hD (j : Fin p) : conditionalCovariance (fun _ => 1) Q j j = 1 := by
    rw [terminalCorrEntry,Real.mul_self_sqrt (hQ j).le,div_self (hQ j).ne']
  have he : conditionalCovariance s Q = Matrix.diagonal s * conditionalCovariance (fun _ => 1) Q * Matrix.diagonal s := by
    ext i j
    simp only [conditionalCovariance,diagonalScale,Matrix.diagonal_mul,Matrix.mul_diagonal,div_eq_mul_inv]
    ring
  conv_lhs => rw [he]
  rw [terminalCorr_scale _ _ hs,terminalUnitCorr _ hD]

private theorem terminal_true_diag {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) (j : Fin 3) :
    fullBiasTerminalTrueCorrelation i x j j = 1 := by
  let Q := fullBiasRawState x.1 (fun l => (x.2 l : ℝ))
  have hh : 0 < Q (biasTerminalThreeIndex i j) (biasTerminalThreeIndex i j) := (fullBiasRawState_posDef _ _).diag_pos
  rw [fullBiasTerminalTrueCorrelation_entry,Real.mul_self_sqrt hh.le,div_self hh.ne']

private theorem terminal_true_entry_bound {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) (j k : Fin 3) :
    |fullBiasTerminalTrueCorrelation i x j k| ≤ fullBiasShockRadius^2 := by
  let J := biasTerminalThreeIndex i
  rw [fullBiasTerminalTrueCorrelation_entry,← (fullBiasCompactKernel_shock_moments x).2 (J j) (J k)]
  have hh := norm_integral_le_of_norm_le_const (μ := fullBiasCompactKernel d x)
    (f := fun y => fullBiasCompactShock y (J j)*fullBiasCompactShock y (J k)) (C := fullBiasShockRadius^2)
    (Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs,abs_mul,pow_two]
      exact mul_le_mul (fullBiasCompactShock_abs_le _ _) (fullBiasCompactShock_abs_le _ _) (abs_nonneg _)
        fullBiasShockRadius_nonneg)
  simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using hh

/-- Uniform Lipschitz constant for converting a small residual covariance
error, on its original return scale, into a correlation error. -/
def fullBiasTerminalTransferConstant : ℝ := 16+256*(3*fullBiasShockRadius^2)

theorem fullBiasTerminalTransferConstant_pos : 0 < fullBiasTerminalTransferConstant := by
  unfold fullBiasTerminalTransferConstant
  positivity

theorem fullBiasTerminalCorrelation_le_of_residual_error {d : ℕ} (i : Fin d) (x : FullBiasCompactState d)
    (T : ℕ) (ω : SeedPath 3) (s : Fin 3 → ℝ) (Q : Matrix (Fin 3) (Fin 3) ℝ)
    (hs : ∀ j, 0 < s j) {e : ℝ} (he : e ≤ 1/16)
    (hError : ‖conditionalCovariance s Q -
      Matrix.diagonal (fullBiasTerminalScale T ω)*fullBiasTerminalTrueCorrelation i x*Matrix.diagonal (fullBiasTerminalScale T ω)‖ ≤ e) :
    ‖conditionalCovariance (fun _ => 1) Q - fullBiasTerminalTrueCorrelation i x‖ ≤ fullBiasTerminalTransferConstant*e := by
  let v := fullBiasTerminalScale T ω
  let C := fullBiasTerminalTrueCorrelation i x
  let V := Matrix.diagonal v*C*Matrix.diagonal v
  let W := conditionalCovariance s Q
  have hW : ‖W-V‖ ≤ e := hError
  have he₀ : 0 ≤ e := (norm_nonneg _).trans hW
  have hv (j : Fin 3) := fullBiasTerminalScale_bounds T ω j
  have hvp (j : Fin 3) : 0 < v j := (by norm_num : (0 : ℝ) < 1/2).trans_le (hv j).1
  have hV (j k : Fin 3) : V j k = (v j*C j k)*v k := by simp [V,Matrix.diagonal_mul,Matrix.mul_diagonal]
  have hD (j : Fin 3) : (1/4 : ℝ) ≤ V j j := by
    rw [hV,show C j j = 1 from terminal_true_diag i x j,mul_one]
    simpa only [show (1/4 : ℝ) = (1/2)*(1/2) by norm_num] using
      mul_le_mul (hv j).1 (hv j).1 (by norm_num) (hvp j).le
  have hN : ‖V‖ ≤ 3*fullBiasShockRadius^2 := by
    apply terminalNormThree V (sq_nonneg _)
    intro j k
    rw [hV,abs_mul,abs_mul,abs_of_pos (hvp j),abs_of_pos (hvp k)]
    exact (mul_le_of_le_one_right (mul_nonneg (hvp j).le (abs_nonneg _)) (hv k).2).trans
      ((mul_le_of_le_one_left (abs_nonneg _) (hv j).2).trans (terminal_true_entry_bound i x j k))
  have hFloor (j : Fin 3) : (1/16 : ℝ) ≤ W j j := by
    have hj := (matrix_entry_abs_le_operator_norm (W-V) j j).trans hW
    rw [Matrix.sub_apply] at hj
    linarith only [hD j,(abs_le.mp hj).1,he]
  have hh := conditionalCovariance_error_le (1 : Fin 3 → ℝ) 1 W V (by norm_num : (0 : ℝ) < 1/16) hFloor
    (fun j => (by norm_num : (1/16 : ℝ) ≤ 1/4).trans (hD j)) hW
  have hOne : ‖(1 : Fin 3 → ℝ)‖ = 1 := by simp
  have hSq : Real.sqrt (1/16 : ℝ) = 1/4 := by
    rw [show (1/16 : ℝ) = (1/4)^2 by norm_num,Real.sqrt_sq (by norm_num)]
  have hhW : conditionalCovariance (1 : Fin 3 → ℝ) W = conditionalCovariance (fun _ => 1) Q :=
    terminalCorr_of_covariance s Q hs (fun j => (by norm_num : (0 : ℝ) < 1/16).trans_le (hFloor j))
  have hhV : conditionalCovariance (1 : Fin 3 → ℝ) V = C :=
    (terminalCorr_scale v C hvp).trans (terminalUnitCorr C (terminal_true_diag i x))
  rw [hhW,hhV,hOne,hSq] at hh
  simp only [sub_self,norm_zero,zero_div,zero_add,one_mul] at hh
  refine hh.trans ?_
  unfold fullBiasTerminalTransferConstant
  calc
    _ = 16*e+256*(‖V‖*e) := by ring
    _ ≤ 16*e+256*((3*fullBiasShockRadius^2)*e) := by gcongr
    _ = _ := by ring

/-- The auxiliary row lies outside the designated weak loading support;
all three protected rows then have zero true latent loadings. -/
theorem fullBiasTerminalScaledLatent_zero {d m : ℕ} (i : Fin d) (hi : m ≤ i.val) (j : Fin 3) :
    fullBiasScaledLatentLoading d m (fullBiasTerminalRows i j) = 0 := by
  fin_cases j
  · exact fullBiasScaledLatentLoading_protected _ _ 0
  · exact fullBiasScaledLatentLoading_protected _ _ 1
  · change fullBiasScaledLatentLoading d m (finSumFinEquiv (Sum.inr i)) = 0
    simp [fullBiasScaledLatentLoading,fullBiasSparseLatentLoading,not_lt.mpr hi]

/-- The observable OLS loading on the three zero-loading rows is small on
the same sample that is fed to the global SOFAR estimator. -/
theorem fullBiasTerminalSelectedOLS_tail {d T m : ℕ} (hT : 0 < T) (A : Fin (2+d) → ℝ)
    (i : Fin d) (hi : m ≤ i.val) (hA : ∀ j, A (fullBiasTerminalRows i j) = 0)
    (g : FullBiasRankSample d T → Fin (2+d) → ℝ) (f : FullBiasRankSample d T → Fin T → ℝ)
    (hMin : ∀ w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w) (signVector w.2))
      ((T : ℝ)*fullBiasMixedNoiseBound) (g w) (f w)) {δ : ℝ} (hδ : 0 < δ) :
    (fullBiasRankSampleLaw d T).real {w | ∃ j, δ ≤ |fullBiasSelectedObservedLoading m A w (fullBiasTerminalRows i j)|}
      ≤ (d+2 : ℝ)*fullBiasMixedNoiseBound^2/((T : ℝ)*δ^2) := by
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans
    (fullBiasSofar_zero_loading_tail hT A (fullBiasScaledLatentLoading d m) g f hMin hδ)
  rintro w ⟨j,hj⟩
  let k : Fin T := ⟨0,hT⟩
  let row := fullBiasTerminalRows i j
  let b := fullBiasScaledLatentLoading d m
  have hb : b row = 0 := fullBiasTerminalScaledLatent_zero i hi j
  have ha : A row = 0 := hA j
  have hZero := (fullBiasSofar_zero_true_loading hT A b w row hb (hMin w)).1
  refine ⟨row,k,hb,?_⟩
  have hY : fullBiasRankObservation A b w k row = fullBiasMixedNoisePanel T w.1.1 k row := by
    simp only [fullBiasRankObservation,Matrix.add_apply,Matrix.vecMulVec_apply,hb,ha,mul_zero,add_zero]
  have hE : scalarFactorOLSResidual (fullBiasRankObservation A b w) (signVector w.2) k row -
      f w k*g w row-fullBiasMixedNoisePanel T w.1.1 k row =
        -(signVector w.2 k*fullBiasSelectedObservedLoading m A w row) := by
    simp only [scalarFactorOLSResidual,Matrix.of_apply,hZero,mul_zero,sub_zero,hY,fullBiasSelectedObservedLoading]
    ring
  rw [hE,abs_neg,abs_mul,signVector_abs,one_mul]
  exact hj

/-- Actual terminal equation (3.15) estimate, including the fitted observable
factor variance and an arbitrary latent covariance forecast. -/
def fullBiasTerminalPanelEstimate {d T : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ) (f : Fin T → ℝ)
    (w : FullBiasRankSample d T) (θ : Fin (2+d) → MarginalQmlParam) (obs : MarginalQmlParam)
    (F : Matrix (Fin 1) (Fin 1) ℝ) (c rate a b : ℝ) : Matrix (Fin (2+d)) (Fin (2+d)) ℝ :=
  let x := fullBiasSelectedSofarPanelResiduals m A g f w
  let E := (extractedResidualBlockWithCoefficients θ x c rate a b).covariance (T+1)
  epoetCovariance (scalarLoadingColumn (fullBiasSelectedObservedLoading m A w)) (scalarLoadingColumn g)
    (marginalQmlVariance obs (fullBiasSelectedObservedSample w) T • 1) F E

/-- Restricting the actual residual fit to the three selected assets commutes
with computing the QML margins, the thresholded target and the DCC recursion. -/
def fullBiasTerminalSelectedBlock {d T : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ) (f : Fin T → ℝ)
    (w : FullBiasRankSample d T) (i : Fin d) (θ : Fin (2+d) → MarginalQmlParam)
    (c rate a b : ℝ) : DCCVolatilityBlock 3 :=
  let E := fullBiasTerminalRows i
  let x := fullBiasSelectedSofarPanelResiduals m A g f w
  extractedResidualBlockWithCoefficients (θ ∘ E) (fun t => x t ∘ E) c rate a b

theorem fullBiasTerminalExtraction_scale_pos {n k : ℕ} (θ : Fin k → MarginalQmlParam)
    (x : Fin n → Fin k → ℝ) (c rate a b : ℝ) (j : Fin k) :
    0 < (extractedResidualBlockWithCoefficients θ x c rate a b).stdev (n+1) j := by
  apply Real.sqrt_pos.2
  change 0 < if 0 < (↑(n+1 : ℕ) : ℤ) then _ else (1 : ℝ)
  split
  · exact (by norm_num : (0 : ℝ) < 1/4).trans_le (marginalQmlVariance_floor _ _ _)
  · norm_num

set_option maxHeartbeats 700000 in
/-- Deterministic implication for one selected sample. The SOFAR fit removes
the latent contribution exactly, the observable contribution is quadratic in
the three OLS loadings, and the residual fit uses its actual positive margins. -/
theorem fullBiasTerminalSelectedTotal_pointwise {d T m : ℕ} (hT : 2 ≤ T) (A g : Fin (2+d) → ℝ)
    (f : Fin T → ℝ) (w : FullBiasRankSample d T) (i : Fin d) (hi : m ≤ i.val)
    (hMin : IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation A (fullBiasScaledLatentLoading d m) w) (signVector w.2))
      ((T : ℝ)*fullBiasMixedNoiseBound) g f)
    (θ : Fin (2+d) → MarginalQmlParam) (obs : MarginalQmlParam)
    (hObs : ∀ ψ, marginalQmlLoss obs (fullBiasSelectedObservedSample w) T ≤ marginalQmlLoss ψ (fullBiasSelectedObservedSample w) T)
    (F : Matrix (Fin 1) (Fin 1) ℝ) (c rate a b : ℝ) (V : Matrix (Fin (2+d)) (Fin (2+d)) ℝ)
    (hV : V.submatrix (fullBiasTerminalRows i) (fullBiasTerminalRows i) =
      Matrix.diagonal (fullBiasTerminalScale T w.1.1.1)*fullBiasTerminalTrueCorrelation i (w.1.1.2 T)*
        Matrix.diagonal (fullBiasTerminalScale T w.1.1.1))
    {δ e : ℝ} (hδ : 0 ≤ δ) (hLoad : ∀ j, |fullBiasSelectedObservedLoading m A w (fullBiasTerminalRows i j)| ≤ δ)
    (he : e ≤ 1/16) (hTotal : ‖fullBiasTerminalPanelEstimate m A g f w θ obs F c rate a b - V‖ + 3*δ^2 ≤ e) :
    ‖conditionalCovariance (fun _ => 1) (rawState (fullBiasTerminalSelectedBlock m A g f w i θ c rate a b).inputs (T+1)) -
      fullBiasTerminalTrueCorrelation i (w.1.1.2 T)‖ ≤ fullBiasTerminalTransferConstant*e := by
  let rows := fullBiasTerminalRows i
  let x := fullBiasSelectedSofarPanelResiduals m A g f w
  let R := fullBiasTerminalSelectedBlock m A g f w i θ c rate a b
  let E := (extractedResidualBlockWithCoefficients θ x c rate a b).covariance (T+1)
  let W := fullBiasTerminalPanelEstimate m A g f w θ obs F c rate a b
  let v := fullBiasSelectedObservedLoading m A w ∘ rows
  let O := Matrix.vecMulVec v v
  have hX := observedUnitFactor_qml_variance_eq_one obs (fullBiasSelectedObservedSample w) hT
    (fun j hj => by simp [fullBiasSelectedObservedSample,hj,signVector_sq]) hObs T le_rfl
  have hZero (j : Fin 3) (k : Fin 1) : scalarLoadingColumn g (rows j) k = 0 :=
    (fullBiasSofar_zero_true_loading (by omega) A (fullBiasScaledLatentLoading d m) w
      (rows j) (fullBiasTerminalScaledLatent_zero i hi j) hMin).1
  have hBlock : W.submatrix rows rows = O+R.covariance (T+1) := by
    change (epoetCovariance (scalarLoadingColumn (fullBiasSelectedObservedLoading m A w)) (scalarLoadingColumn g)
      (marginalQmlVariance obs (fullBiasSelectedObservedSample w) T • 1) F E).submatrix rows rows = O+_
    rw [hX,one_smul,epoetCovariance_unitFactor_principal _ _ _ _ _ hZero]
    exact congrArg (O+·) (extractedResidualBlockWithCoefficients_submatrix θ x rows c rate a b (T+1))
  have hO : ‖O‖ ≤ 3*δ^2 := by
    apply terminalNormThree _ (sq_nonneg _)
    intro j k
    change |v j*v k| ≤ δ^2
    rw [abs_mul,pow_two]
    exact mul_le_mul (hLoad j) (hLoad k) (abs_nonneg _) hδ
  have hDiff : R.covariance (T+1)-V.submatrix rows rows = (W-V).submatrix rows rows - O := by
    change _ = (W.submatrix rows rows-V.submatrix rows rows)-O
    rw [hBlock]
    abel
  have hE := (norm_sub_le ((W-V).submatrix rows rows) O).trans
    (add_le_add (principalBlock_opNorm_le rows rows.injective _) hO)
  rw [← hDiff,hV] at hE
  exact fullBiasTerminalCorrelation_le_of_residual_error i (w.1.1.2 T) T w.1.1.1 _
    (rawState R.inputs (T+1)) (fullBiasTerminalExtraction_scale_pos _ _ _ _ _ _) he (hE.trans hTotal)

theorem fullBiasTerminalSelected_failure_tendsto
    (d m : ℕ → ℕ) (i : ∀ n, Fin (d n)) (hi : ∀ᶠ n in atTop, m n ≤ (i n).val)
    (A : ∀ n, Fin (2+d n) → ℝ) (hA : ∀ n j, A n (fullBiasTerminalRows (i n) j) = 0)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual (fullBiasRankObservation (A n)
      (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2)) ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDims : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 6 ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      24*dccRankOneDominance ≤ (4*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (fullBiasRankSampleLaw (d n) n).real
      (fullBiasSelectedSofarFailure (m n) (A n) (g n) ∪
        {w | ∃ j, δ ≤ |fullBiasSelectedObservedLoading (m n) (A n) w (fullBiasTerminalRows (i n) j)|})) atTop (𝓝 0) := by
  let K := fullBiasSampleGramConstant + fullBiasMixedNoiseBound^2/δ^2
  let J : ℝ := 8+2*(3/2 : ℝ)^2
  have hLimit : Tendsto (fun n : ℕ => ((d n+2 : ℝ)^2/(n : ℝ))*K + J/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [zero_mul,zero_add] using (hOrder.mul_const K).add (tendsto_const_div_atTop_nhds_zero_nat J)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hLimit
  filter_upwards [hDims,hi] with n hh hi
  obtain ⟨hd,hn,hm,hmd,hEn⟩ := hh
  have hRank := fullBiasSelectedSofar_failure_tail hd hn hm hmd hEn (A n) (g n) (f n) (hMin n) (by norm_num : (0 : ℝ) < 1)
  have hS : (fullBiasRankSampleLaw (d n) n).real (fullBiasSelectedSofarFailure (m n) (A n) (g n)) ≤
      (d n+2 : ℝ)^2*fullBiasSampleGramConstant/(n : ℝ) + J/(n : ℝ) := by
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (hRank.trans_eq (by unfold J; ring))
    intro w hw
    exact hw.elim Or.inl fun h => Or.inr (Or.inl h)
  have hL := fullBiasTerminalSelectedOLS_tail (by omega : 0 < n) (A n) (i n) hi (hA n) (g n) (f n) (hMin n) hδ
  have hSquare : (d n+2 : ℝ) ≤ (d n+2 : ℝ)^2 := by nlinarith [show (0 : ℝ) ≤ d n by positivity,sq_nonneg (d n : ℝ)]
  have hLoad := (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hSquare (sq_nonneg fullBiasMixedNoiseBound))
    (by positivity : 0 ≤ (n : ℝ)*δ^2))
  refine (measureReal_union_le _ _).trans ((add_le_add hS (hL.trans hLoad)).trans_eq ?_)
  unfold K
  ring

set_option maxHeartbeats 900000 in
/-- A positive-probability error in the three-row fitted DCC correlation
persists at the very same terminal date in the full equation (3.15), also
requiring the observed eigenvalue selector and nonzero latent fit to succeed. -/
theorem fullBiasTerminalSelectedTotal_risk_of_correlation_risk
    (d m : ℕ → ℕ) (i : ∀ n, Fin (d n)) (hi : ∀ᶠ n in atTop, m n ≤ (i n).val)
    (A : ∀ n, Fin (2+d n) → ℝ) (hA : ∀ n j, A n (fullBiasTerminalRows (i n) j) = 0)
    (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual (fullBiasRankObservation (A n)
      (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2)) ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDims : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 6 ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      24*dccRankOneDominance ≤ (4*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    (θ : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → MarginalQmlParam)
    (obs : ∀ n, FullBiasRankSample (d n) n → MarginalQmlParam)
    (hObs : ∀ n w ψ, marginalQmlLoss (obs n w) (fullBiasSelectedObservedSample w) n ≤ marginalQmlLoss ψ
      (fullBiasSelectedObservedSample w) n)
    (F : ∀ n, FullBiasRankSample (d n) n → Matrix (Fin 1) (Fin 1) ℝ)
    (c rate a b : ∀ n, FullBiasRankSample (d n) n → ℝ)
    (hCorr : ∃ η > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n in atTop, p ≤ (fullBiasRankSampleLaw (d n) n).real {w |
      let R := fullBiasTerminalSelectedBlock (m n) (A n) (g n w) (f n w) w (i n) (θ n w) (c n w) (rate n w) (a n w) (b n w)
      η ≤ ‖conditionalCovariance (fun _ => 1) (rawState R.inputs (n+1)) - fullBiasTerminalTrueCorrelation (i n) (w.1.1.2 n)‖}) :
    ∃ ε > (0 : ℝ), ∃ q > (0 : ℝ), ∀ᶠ n in atTop, q ≤ (fullBiasRankSampleLaw (d n) n).real {w |
      w ∉ fullBiasSelectedSofarFailure (m n) (A n) (g n) ∧ ε ≤
        ‖fullBiasTerminalPanelEstimate (m n) (A n) (g n w) (f n w) w (θ n w) (obs n w) (F n w)
          (c n w) (rate n w) (a n w) (b n w) -
          fullBiasRankReturnConditionalCovariance (T := n) (A n) (fullBiasScaledLatentLoading (d n) (m n)) n w‖} := by
  obtain ⟨η,hη,p,hp,hRisk⟩ := hCorr
  let K := fullBiasTerminalTransferConstant
  have hK : 0 < K := fullBiasTerminalTransferConstant_pos
  let e := min (1/16 : ℝ) (η/(2*K))
  have he : 0 < e := lt_min (by norm_num) (div_pos hη (by positivity))
  have heMax : e ≤ 1/16 := min_le_left _ _
  have heBudget : K*e < η := by
    have h := (le_div_iff₀ (show 0 < 2*K by positivity)).1 (min_le_right (1/16 : ℝ) (η/(2*K)))
    change e*(2*K) ≤ η at h
    nlinarith only [h,hη]
  let δ := Real.sqrt (e/6)
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hSmall : 3*δ^2 = e/2 := by rw [show δ^2=e/6 from Real.sq_sqrt (by positivity)]; ring
  have hTail := fullBiasTerminalSelected_failure_tendsto d m i hi A hA g f hMin hDims hOrder hδ
  refine ⟨e/2,half_pos he,p/2,half_pos hp,?_⟩
  filter_upwards [hRisk,hDims,hi,hTail.eventually (gt_mem_nhds (half_pos hp))] with n hR hDim hi hTail
  let Ω := FullBiasRankSample (d n) n
  let μ := fullBiasRankSampleLaw (d n) n
  let skip := fullBiasSelectedSofarFailure (m n) (A n) (g n)
  let bad := skip ∪ {w | ∃ j, δ ≤ |fullBiasSelectedObservedLoading (m n) (A n) w (fullBiasTerminalRows (i n) j)|}
  let E (w : Ω) := fullBiasTerminalPanelEstimate (m n) (A n) (g n w) (f n w) w (θ n w) (obs n w) (F n w)
    (c n w) (rate n w) (a n w) (b n w)
  let V := fullBiasRankReturnConditionalCovariance (T := n) (A n) (fullBiasScaledLatentLoading (d n) (m n)) n
  let target := {w : Ω | w ∉ skip ∧ e/2 ≤ ‖E w-V w‖}
  let corr := {w : Ω |
    let R := fullBiasTerminalSelectedBlock (m n) (A n) (g n w) (f n w) w (i n) (θ n w) (c n w) (rate n w) (a n w) (b n w)
    η ≤ ‖conditionalCovariance (fun _ => 1) (rawState R.inputs (n+1))-fullBiasTerminalTrueCorrelation (i n) (w.1.1.2 n)‖}
  have hn := hDim.2.1
  have hInc : corr ≤ᵐ[μ] target ∪ bad := by
    filter_upwards [fullBiasRankReturnConditionalCovariance_terminal_three (A n) (fullBiasScaledLatentLoading (d n) (m n))
      (i n) (by omega) (hA n) (fullBiasTerminalScaledLatent_zero (i n) hi)] with w hTrue hw
    by_cases hBad : w ∈ bad
    · exact Or.inr hBad
    left
    have hNot : w ∉ skip := fun h => hBad (Or.inl h)
    refine ⟨hNot,?_⟩
    by_contra! hSmallE
    have hLoad (j : Fin 3) : |fullBiasSelectedObservedLoading (m n) (A n) w (fullBiasTerminalRows (i n) j)| ≤ δ :=
      (lt_of_not_ge fun hj => hBad (Or.inr ⟨j,hj⟩)).le
    have hErr := fullBiasTerminalSelectedTotal_pointwise (by omega : 2 ≤ n) (A n) (g n w) (f n w) w
      (i n) hi (hMin n w) (θ n w) (obs n w) (hObs n w) (F n w) (c n w) (rate n w) (a n w) (b n w)
      (V w) hTrue hδ.le hLoad heMax
      (show ‖E w-V w‖+3*δ^2 ≤ e by rw [hSmall]; linarith only [hSmallE])
    exact (not_lt_of_ge (le_trans hw hErr)) heBudget
  have hQ := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hInc)).trans (measureReal_union_le target bad)
  change μ.real corr ≤ μ.real target + μ.real bad at hQ
  change p ≤ μ.real corr at hR
  change μ.real bad < p/2 at hTail
  change p/2 ≤ μ.real target
  linarith only [hQ,hTail,hR]

end
end PoetFormal.DCC

