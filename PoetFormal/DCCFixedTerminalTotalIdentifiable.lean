import PoetFormal.DCCFixedTerminalTotalIdentifiableTruth
import PoetFormal.DCCFixedTerminalTotalTransfer

/-! Fixed-date transfer from the fitted three-asset DCC correlation to the
full fitted equation (3.15) with identifiable observed and latent factors. -/

open MeasureTheory Filter
open scoped BigOperators Topology MeasureTheory Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC
noncomputable section

theorem identifiableTerminalLatent_zero {d m : ℕ} (i : Fin d) (hi : m ≤ i.val) (j : Fin 3) :
    identifiableFullLatentLoading d m (fullBiasTerminalRows i j) = 0 := by
  fin_cases j
  · exact identifiableFullLatentLoading_protected _ _ 0
  · exact identifiableFullLatentLoading_protected _ _ 1
  · exact identifiableFullLatentLoading_aux _ hi

/-- Observable OLS coefficients calculated from the same sample as the SOFAR fit. -/
def identifiableTerminalObservedLoading {d : ℕ} (T m : ℕ) (A : Fin (2+d) → ℝ)
    (w : IdentifiableFullPanelPath d) : Fin (2+d) → ℝ :=
  factorRawOLS (identifiableMixedPanel (fullBiasMixedNoisePanel T) A (identifiableFullLatentLoading d m) w)
    (identifiablePanelObserved w)

/-- The observable-factor term, compressed to the three assets. -/
def identifiableTerminalObservedTerm {d : ℕ} (T m : ℕ) (A : Fin (2+d) → ℝ) (i : Fin d)
    (w : IdentifiableFullPanelPath d) (obs : MarginalQmlParam) : Matrix (Fin 3) (Fin 3) ℝ :=
  let v := identifiableTerminalObservedLoading T m A w ∘ fullBiasTerminalRows i
  marginalQmlVariance obs (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) T • Matrix.vecMulVec v v

/-- Actual fitted total covariance at the first date after the sample. -/
def identifiableTerminalPanelEstimate {d T : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ) (f : Fin T → ℝ)
    (w : IdentifiableFullPanelPath d) (θ : Fin (2+d) → MarginalQmlParam) (obs : MarginalQmlParam)
    (F : Matrix (Fin 1) (Fin 1) ℝ) (c rate a b : ℝ) : Matrix (Fin (2+d)) (Fin (2+d)) ℝ :=
  let x := identifiableFullPanelExtracted m A g f w
  let E := (extractedResidualBlockWithCoefficients θ x c rate a b).covariance (T+1)
  epoetCovariance (scalarLoadingColumn (identifiableTerminalObservedLoading T m A w)) (scalarLoadingColumn g)
    (marginalQmlVariance obs (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) T • 1) F E

/-- The scalar observable QML forecast uses only the T observed factor readings. -/
theorem identifiableTerminalObservedVariance_sample {d : ℕ} (T : ℕ) (w : IdentifiableFullPanelPath d)
    (θ : MarginalQmlParam) :
    marginalQmlVariance θ (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) T =
      marginalQmlVariance θ (fun k => if h : k < T then identifiablePanelObserved w (⟨k,h⟩ : Fin T) else 0) T := by
  apply marginalQmlVariance_depends_on_prefix θ T _ T le_rfl
  intro k hk
  simp only [dite_eq_left hk]
  rfl

def identifiableTerminalSelectedBlock {d T : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ) (f : Fin T → ℝ)
    (w : IdentifiableFullPanelPath d) (i : Fin d) (θ : Fin (2+d) → MarginalQmlParam)
    (c rate a b : ℝ) : DCCVolatilityBlock 3 :=
  let rows := fullBiasTerminalRows i
  let x := identifiableFullPanelExtracted m A g f w
  extractedResidualBlockWithCoefficients (θ ∘ rows) (fun t => x t ∘ rows) c rate a b

/-- Failure of at least one rank iteration or of retention of the fitted latent factor. -/
def identifiableTerminalSelectionFailure {d T : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    (g : IdentifiableFullPanelPath d → Fin (2+d) → ℝ) : Set (IdentifiableFullPanelPath d) :=
  {w | (∃ j, dccEdgeIterations (identifiableFullPanelOLS (T := T) m A w) 2 (j+1) ≠ some 1) ∨ g w = 0}

set_option maxHeartbeats 700000 in
theorem identifiableTerminalSelectedTotal_pointwise {d T m : ℕ} (hT : 0 < T) (A g : Fin (2+d) → ℝ)
    (f : Fin T → ℝ) (w : IdentifiableFullPanelPath d) (i : Fin d) (hi : m ≤ i.val)
    (hMin : IsRankOneSofarMin (identifiableFullPanelOLS m A w) ((T : ℝ)*fullBiasMixedNoiseBound) g f)
    (θ : Fin (2+d) → MarginalQmlParam) (obs : MarginalQmlParam)
    (F : Matrix (Fin 1) (Fin 1) ℝ) (c rate a b : ℝ) (V : Matrix (Fin (2+d)) (Fin (2+d)) ℝ)
    (hV : V.submatrix (fullBiasTerminalRows i) (fullBiasTerminalRows i) =
      Matrix.diagonal (fullBiasTerminalScale T w.1.1.1.1)*fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T)*
        Matrix.diagonal (fullBiasTerminalScale T w.1.1.1.1))
    {e : ℝ} (he : e ≤ 1/16) (hTotal : ‖identifiableTerminalPanelEstimate m A g f w θ obs F c rate a b - V‖
      + ‖identifiableTerminalObservedTerm T m A i w obs‖ ≤ e) :
    ‖conditionalCovariance (fun _ => 1) (rawState (identifiableTerminalSelectedBlock m A g f w i θ c rate a b).inputs (T+1)) -
      fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T)‖ ≤ fullBiasTerminalTransferConstant*e := by
  let rows := fullBiasTerminalRows i
  let x := identifiableFullPanelExtracted m A g f w
  let R := identifiableTerminalSelectedBlock m A g f w i θ c rate a b
  let E := (extractedResidualBlockWithCoefficients θ x c rate a b).covariance (T+1)
  let W := identifiableTerminalPanelEstimate m A g f w θ obs F c rate a b
  let O := identifiableTerminalObservedTerm T m A i w obs
  have hZero (j : Fin 3) : g (rows j) = 0 := (identifiableMixedPanel_sofar_protected hT
    (fullBiasMixedNoisePanel T) A (identifiableFullLatentLoading d m) (rows j) (identifiableTerminalLatent_zero i hi j)
    fullBiasMixedNoiseBound fullBiasMixedNoiseBound_pos.le (fun z t => fullNoise_abs z t _) w le_rfl hMin).1
  have hBlock : W.submatrix rows rows = O+R.covariance (T+1) := by
    change (epoetCovariance (scalarLoadingColumn (identifiableTerminalObservedLoading T m A w)) (scalarLoadingColumn g)
      (marginalQmlVariance obs (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) T • 1) F E).submatrix rows rows = O+_
    have h := identifiableMixedPanel_principal_total rows (identifiableTerminalObservedLoading T m A w) g
      (marginalQmlVariance obs (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) T) F E hZero
    exact h.trans (congrArg (O+·) (extractedResidualBlockWithCoefficients_submatrix θ x rows c rate a b (T+1)))
  have hDiff : R.covariance (T+1)-V.submatrix rows rows = (W-V).submatrix rows rows - O := by
    change _ = (W.submatrix rows rows-V.submatrix rows rows)-O
    rw [hBlock]
    abel
  have hE := (norm_sub_le ((W-V).submatrix rows rows) O).trans
    (add_le_add (principalBlock_opNorm_le rows rows.injective _) le_rfl)
  rw [← hDiff,hV] at hE
  exact fullBiasTerminalCorrelation_le_of_residual_error i (w.1.1.1.2 T) T w.1.1.1.1 _
    (rawState R.inputs (T+1)) (fullBiasTerminalExtraction_scale_pos _ _ _ _ _ _) he (hE.trans hTotal)

theorem identifiableTerminalSelected_failure_tendsto (d m : ℕ → ℕ) (i : ∀ n, Fin (d n))
    (hi : ∀ᶠ n in atTop, m n ≤ (i n).val) (A : ∀ n, Fin (2+d n) → ℝ)
    (hA : ∀ n j, A n (fullBiasTerminalRows (i n) j) = 0)
    (g : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → ℝ)
    (f : ∀ n, IdentifiableFullPanelPath (d n) → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n:ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDim : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      100*(dccRankOneDominance*12) ≤ (32*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    (obs : ∀ n, IdentifiableFullPanelPath (d n) → MarginalQmlParam) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n => (identifiableFullPanelLaw (d n)).real
      (identifiableTerminalSelectionFailure (T := n) (m n) (A n) (g n) ∪
        {w | 9*δ^2 < ‖identifiableTerminalObservedTerm n (m n) (A n) (i n) w (obs n w)‖})) atTop (𝓝 0) := by
  have hRank := identifiableFullPanel_rank_sofar_tendsto d m A g f hMin hDim hOrder
  have h0 := (tendsto_const_div_atTop_nhds_zero_nat ((100*fullBiasMixedNoiseBound)^2)).div_const (δ^2)
  have hK : Tendsto (fun n : ℕ => 3*((100*fullBiasMixedNoiseBound)^2/((n : ℝ)*δ^2))) atTop (𝓝 0) := by
    simpa only [zero_div,mul_zero,div_div] using h0.const_mul 3
  have hTail := hRank.add hK
  rw [zero_add] at hTail
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hTail
  filter_upwards [hi,eventually_gt_atTop (0 : ℕ)] with n hin hn
  have h := identifiableMixedPanel_factorTerm_tail (fullBiasCoupledPathLaw (d n)) hn (fullBiasMixedNoisePanel n)
    (A n) (identifiableFullLatentLoading (d n) (m n)) (fullBiasTerminalRows (i n)) (hA n)
    (identifiableTerminalLatent_zero (i n) hin) fullBiasMixedNoiseBound δ hδ
    (fun j w t => fullNoise_abs w t _) (fun j t => fullNoise_measurable t _) (obs n)
  have hBound : (identifiableFullPanelLaw (d n)).real
      {w | 9*δ^2 < ‖identifiableTerminalObservedTerm n (m n) (A n) (i n) w (obs n w)‖} ≤
      3*((100*fullBiasMixedNoiseBound)^2/((n:ℝ)*δ^2)) := by
    change (identifiableFullPanelLaw (d n)).real
      {w | (3 : ℝ)*(3*δ^2) < ‖identifiableTerminalObservedTerm n (m n) (A n) (i n) w (obs n w)‖} ≤ (3 : ℝ)*_ at h
    rwa [show (3 : ℝ)*(3*δ^2) = 9*δ^2 by ring] at h
  exact (measureReal_union_le _ _).trans (add_le_add le_rfl hBound)

set_option maxHeartbeats 900000 in
/-- A positive-probability correlation error at the fixed terminal date implies
a positive-probability spectral error for the full sample-based forecast at
that same date, intersected with correct rank selection and nonzero latent fit. -/
theorem identifiableTerminalSelectedTotal_risk_of_correlation_risk_given
    (d m : ℕ → ℕ) (i : ∀ n, Fin (d n)) (hi : ∀ᶠ n in atTop, m n ≤ (i n).val)
    (A : ∀ n, Fin (2+d n) → ℝ) (hA : ∀ n j, A n (fullBiasTerminalRows (i n) j) = 0)
    (g : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → ℝ)
    (f : ∀ n, IdentifiableFullPanelPath (d n) → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n:ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDim : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      100*(dccRankOneDominance*12) ≤ (32*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    (θ : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → MarginalQmlParam)
    (obs : ∀ n, IdentifiableFullPanelPath (d n) → MarginalQmlParam)
    (F : ∀ n, IdentifiableFullPanelPath (d n) → Matrix (Fin 1) (Fin 1) ℝ)
    (c rate a b : ∀ n, IdentifiableFullPanelPath (d n) → ℝ)
    (V : ∀ n, IdentifiableFullPanelPath (d n) → Matrix (Fin (2+d n)) (Fin (2+d n)) ℝ)
    (hTruth : ∀ᶠ n in atTop, ∀ᵐ w ∂identifiableFullPanelLaw (d n),
      (V n w).submatrix (fullBiasTerminalRows (i n)) (fullBiasTerminalRows (i n)) =
        Matrix.diagonal (fullBiasTerminalScale n w.1.1.1.1)*fullBiasTerminalTrueCorrelation (i n) (w.1.1.1.2 n)*
          Matrix.diagonal (fullBiasTerminalScale n w.1.1.1.1))
    (hCorr : ∃ η > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n in atTop, p ≤ (identifiableFullPanelLaw (d n)).real {w |
      let R := identifiableTerminalSelectedBlock (m n) (A n) (g n w) (f n w) w (i n) (θ n w)
        (c n w) (rate n w) (a n w) (b n w)
      η ≤ ‖conditionalCovariance (fun _ => 1) (rawState R.inputs (n+1)) - fullBiasTerminalTrueCorrelation (i n) (w.1.1.1.2 n)‖}) :
    ∃ ε > (0 : ℝ), ∃ q > (0 : ℝ), ∀ᶠ n in atTop, q ≤ (identifiableFullPanelLaw (d n)).real {w |
      w ∉ identifiableTerminalSelectionFailure (T := n) (m n) (A n) (g n) ∧ ε ≤
        ‖identifiableTerminalPanelEstimate (m n) (A n) (g n w) (f n w) w (θ n w) (obs n w) (F n w)
          (c n w) (rate n w) (a n w) (b n w) -
          V n w‖} := by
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
  let δ := Real.sqrt (e/18)
  have hδ : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have hSmall : 9*δ^2 = e/2 := by rw [show δ^2=e/18 from Real.sq_sqrt (by positivity)]; ring
  have hTail := identifiableTerminalSelected_failure_tendsto d m i hi A hA g f hMin hDim hOrder obs hδ
  refine ⟨e/2,half_pos he,p/2,half_pos hp,?_⟩
  filter_upwards [hRisk,hTruth,hi,eventually_gt_atTop (0 : ℕ),hTail.eventually (gt_mem_nhds (half_pos hp))] with n hR hTrueN hin hn hTail
  let Ω := IdentifiableFullPanelPath (d n)
  let μ := identifiableFullPanelLaw (d n)
  let skip := identifiableTerminalSelectionFailure (T := n) (m n) (A n) (g n)
  let term (w : Ω) := identifiableTerminalObservedTerm n (m n) (A n) (i n) w (obs n w)
  let bad := skip ∪ {w | 9*δ^2 < ‖term w‖}
  let E (w : Ω) := identifiableTerminalPanelEstimate (m n) (A n) (g n w) (f n w) w (θ n w) (obs n w) (F n w)
    (c n w) (rate n w) (a n w) (b n w)
  let target := {w : Ω | w ∉ skip ∧ e/2 ≤ ‖E w-V n w‖}
  let corr := {w : Ω |
    let R := identifiableTerminalSelectedBlock (m n) (A n) (g n w) (f n w) w (i n) (θ n w) (c n w) (rate n w) (a n w) (b n w)
    η ≤ ‖conditionalCovariance (fun _ => 1) (rawState R.inputs (n+1))-fullBiasTerminalTrueCorrelation (i n) (w.1.1.1.2 n)‖}
  have hInc : corr ≤ᵐ[μ] target ∪ bad := by
    filter_upwards [hTrueN] with w hTrue hw
    by_cases hBad : w ∈ bad
    · exact Or.inr hBad
    left
    have hNot : w ∉ skip := fun h => hBad (Or.inl h)
    refine ⟨hNot,?_⟩
    by_contra! hSmallE
    have hO : ‖term w‖ ≤ 9*δ^2 := le_of_not_gt (fun h => hBad (Or.inr h))
    rw [hSmall] at hO
    have hErr := identifiableTerminalSelectedTotal_pointwise hn (A n) (g n w) (f n w) w (i n) hin
      (hMin n w) (θ n w) (obs n w) (F n w) (c n w) (rate n w) (a n w) (b n w) (V n w) hTrue heMax
      (show ‖E w-V n w‖+‖term w‖ ≤ e by linarith only [hSmallE,hO])
    exact (not_lt_of_ge (le_trans hw hErr)) heBudget
  have hQ := (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hInc)).trans (measureReal_union_le target bad)
  change μ.real corr ≤ μ.real target + μ.real bad at hQ
  change p ≤ μ.real corr at hR
  change μ.real bad < p/2 at hTail
  change p/2 ≤ μ.real target
  linarith only [hQ,hTail,hR]

/-- Transfer for the observable return filtration with its two-sided protected history. -/
theorem identifiableTerminalSelectedTotal_risk_of_correlation_risk
    (d m : ℕ → ℕ) (i : ∀ n, Fin (d n)) (hi : ∀ᶠ n in atTop, m n ≤ (i n).val)
    (A : ∀ n, Fin (2+d n) → ℝ) (hA : ∀ n j, A n (fullBiasTerminalRows (i n) j) = 0)
    (g : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → ℝ)
    (f : ∀ n, IdentifiableFullPanelPath (d n) → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n:ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDim : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      100*(dccRankOneDominance*12) ≤ (32*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0))
    (θ : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → MarginalQmlParam)
    (obs : ∀ n, IdentifiableFullPanelPath (d n) → MarginalQmlParam)
    (F : ∀ n, IdentifiableFullPanelPath (d n) → Matrix (Fin 1) (Fin 1) ℝ)
    (c rate a b : ∀ n, IdentifiableFullPanelPath (d n) → ℝ)
    (hCorr : ∃ η > (0 : ℝ), ∃ p > (0 : ℝ), ∀ᶠ n in atTop, p ≤ (identifiableFullPanelLaw (d n)).real {w |
      let R := identifiableTerminalSelectedBlock (m n) (A n) (g n w) (f n w) w (i n) (θ n w)
        (c n w) (rate n w) (a n w) (b n w)
      η ≤ ‖conditionalCovariance (fun _ => 1) (rawState R.inputs (n+1)) - fullBiasTerminalTrueCorrelation (i n) (w.1.1.1.2 n)‖}) :
    ∃ ε > (0 : ℝ), ∃ q > (0 : ℝ), ∀ᶠ n in atTop, q ≤ (identifiableFullPanelLaw (d n)).real {w |
      w ∉ identifiableTerminalSelectionFailure (T := n) (m n) (A n) (g n) ∧ ε ≤
        ‖identifiableTerminalPanelEstimate (m n) (A n) (g n w) (f n w) w (θ n w) (obs n w) (F n w)
          (c n w) (rate n w) (a n w) (b n w) -
          identifiableTerminalConditionalCovariance (A n) (identifiableFullLatentLoading (d n) (m n)) n w‖} := by

  apply identifiableTerminalSelectedTotal_risk_of_correlation_risk_given d m i hi A hA g f hMin hDim hOrder θ obs F c rate a b
    (fun n => identifiableTerminalConditionalCovariance (A n) (identifiableFullLatentLoading (d n) (m n)) n) _ hCorr
  filter_upwards [hi,eventually_gt_atTop (0 : ℕ)] with n hin hn
  exact identifiableTerminalConditionalCovariance_three (A n) (identifiableFullLatentLoading (d n) (m n))
    (i n) hn (hA n) (identifiableTerminalLatent_zero (i n) hin)

end
end PoetFormal.DCC
