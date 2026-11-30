import PoetFormal.DCCFixedTerminalFittedTarget

/-! At the fixed date, concentration of the actual three-row marginal shocks
controls the adaptive target and the complete raw recursion simultaneously. -/

open Filter MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

theorem fullBiasTerminalSampleGram_tendsto_under_map
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (d : ℕ → ℕ) (i : ∀ n, Fin (d n))
    (path : ∀ n, Ω n → ℕ → FullBiasCompactState (d n))
    (hLaw : ∀ n, MeasurePreserving (path n) (μ n) (fullBiasPathLaw (d n))) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ε ≤ ‖fullBiasTerminalSampleGram (i n) (path n w) n-terminalTarget‖})
      atTop (𝓝 0) := by
  have hRate := (tendsto_const_div_atTop_nhds_zero_nat ((3 : ℝ)^2*fullBiasSampleGramConstant)).div_const (ε^2)
  simp only [zero_div] at hRate
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hRate
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h := fullBiasStandardizedGram_submatrix_opNorm_tail (d := d n) hn (terminalRows (i n)) hε
  let E := {z : ℕ → FullBiasCompactState (d n) | ε ≤
    ‖(dccColumnGram (fullBiasStandardizedPanel n z)-fullBiasPopulationGram (d n)).submatrix
      (terminalRows (i n)) (terminalRows (i n))‖}
  have he (w : Ω n) : ((dccColumnGram (fullBiasStandardizedPanel n (path n w))-fullBiasPopulationGram (d n)).submatrix
      (terminalRows (i n)) (terminalRows (i n))) = fullBiasTerminalSampleGram (i n) (path n w) n-terminalTarget := by
    rw [← terminalTarget_eq_population (i n)]
    rfl
  refine (measureReal_mono (s₂ := path n ⁻¹' E) ?_ (measure_ne_top _ _)).trans
    ((measureReal_preimage_le (hLaw n) E).trans h)
  intro w hw
  change ε ≤ ‖(dccColumnGram (fullBiasStandardizedPanel n (path n w))-fullBiasPopulationGram (d n)).submatrix
    (terminalRows (i n)) (terminalRows (i n))‖
  rw [he w]
  exact hw

private theorem terminalRaw_sample_budget {d n k : ℕ} (i : Fin d) (w : ℕ → FullBiasCompactState d)
    (θ : Fin 3 → MarginalQmlParam) (x : Fin n → Fin 3 → ℝ) (c rate a b : ℝ)
    {R δ gErr : ℝ} (hR : 0 ≤ R) (hRad : fullBiasShockRadius ≤ R)
    (hδ : 0 ≤ δ) (hg : 0 ≤ gErr) (hc : 0 ≤ c) (hr : 0 ≤ rate)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b ≤ 1) (hn : 0 < n) (hk : k ≤ n)
    (hShocks : ¬fullBiasTerminalShockFailure i w (initializedResidualGarchInput θ (finiteResidualPairPath x)) n k R δ)
    (hGram : ‖fullBiasTerminalSampleGram i w n-terminalTarget‖ ≤ gErr) :
    let B := 12*R^2
    ‖rawState (extractedResidualBlockWithCoefficients θ x c rate a b).inputs (n+1)-
      rawState (fullBiasTerminalReferenceInputs i w a b) n‖ ≤
      6*R^2*c*rate+3*(B*(k : ℝ)/(n : ℝ))+24*R*δ+gErr+
        B*((k : ℝ)+1)/(((n-k : ℕ) : ℝ)+1)+(‖terminalTarget‖+1)/((n : ℝ)+1) := by
  intro B
  let g := initializedResidualGarchInput θ (finiteResidualPairPath x)
  let z (t : ℕ) := standardizedMarginalShock g ((t : ℤ)+1)
  let u := (fullBiasTerminalReferenceInputs i w a b).shock
  let diff (t : ℕ) := Matrix.vecMulVec (z t) (z t)-Matrix.vecMulVec (u t) (u t)
  have hFit (t : Fin n) (j : Fin 3) : |standardizedShockSample g n t j| ≤ R :=
    le_of_not_gt fun h => hShocks (Or.inl ⟨t,j,h⟩)
  have hz (t : ℕ) (ht : t < n) (j : Fin 3) : |z t j| ≤ R := hFit ⟨t,ht⟩ j
  have hu (t : ℕ) (j : Fin 3) : |u t j| ≤ R :=
    (fullBiasCompactShock_abs_le (w (t+1)) _).trans hRad
  have hEarly (t : ℕ) (ht : t < k) : ‖diff t‖ ≤ B := by
    have hDiff (j : Fin 3) : |z t j-u t j| ≤ 2*R := (abs_sub _ _).trans
      ((add_le_add (hz t (ht.trans_le hk) j) (hu t j)).trans_eq (by ring))
    exact (terminalOuter_three_diff (z t) (u t) hR (by positivity)
      (hz t (ht.trans_le hk)) (hu t) hDiff).trans_eq (by dsimp [B]; ring)
  have hLate (t : ℕ) (hkt : k ≤ t) (ht : t < n) : ‖diff t‖ ≤ 6*R*δ :=
    terminalOuter_three_diff (z t) (u t) hR hδ (hz t ht) (hu t) (fun j =>
      (lt_of_not_ge (fun hh => hShocks (Or.inr ⟨t,hkt,ht,j,hh⟩))).le)
  have hTarget := fullBiasTerminalFittedTarget_error i w g hn hk (show 0 ≤ 6*R*δ by positivity)
    hR hc hr hFit hEarly hLate
  let e := 6*R^2*c*rate+3*(B*(k : ℝ)/(n : ℝ))+24*R*δ+gErr
  have hBn : 0 ≤ B := by dsimp [B]; positivity
  have heS : 6*R*δ ≤ e := by
    dsimp [e]
    have h₁ : 0 ≤ 6*R^2*c*rate := by positivity
    have h₂ : 0 ≤ B*(k : ℝ)/(n : ℝ) := by positivity
    nlinarith only [h₁,h₂,hg,mul_nonneg hR hδ]
  have hBound : ‖standardizedResidualTarget g n c rate-terminalTarget‖ ≤ e := by
    dsimp [e]
    linarith only [hTarget,hGram,mul_nonneg hR hδ]
  have hZ (t : ℕ) : (extractedResidualBlockWithCoefficients θ x c rate a b).inputs.shock (t+1) = z t := by
    change standardizedMarginalShock g ((t+1 : ℕ) : ℤ) = standardizedMarginalShock g ((t : ℤ)+1)
    rw [Nat.cast_succ]
  exact fullBiasTerminalFittedRaw_sample_error i w θ x c rate a b ha hb hab hk
    ((by positivity : 0 ≤ 6*R*δ).trans heS) hBn hBound
    (fun t ht => by rw [hZ]; exact hEarly t ht)
    (fun t ht htn => by rw [hZ]; exact (hLate t ht htn).trans heS)

/-- No raw-state consistency assumption is needed here: the estimator uses the fitted
margins both for every shock and for its entry-specific thresholded target. -/
theorem fullBiasTerminalRaw_tendsto_of_fitted_shocks
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (d : ℕ → ℕ) (i : ∀ n, Fin (d n))
    (path : ∀ n, Ω n → ℕ → FullBiasCompactState (d n))
    (hLaw : ∀ n, MeasurePreserving (path n) (μ n) (fullBiasPathLaw (d n)))
    (θ : ∀ n, Ω n → Fin 3 → MarginalQmlParam) (x : ∀ n, Ω n → Fin n → Fin 3 → ℝ)
    (C a b : ∀ n, Ω n → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n w, 0 ≤ C n w ∧ C n w ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) (hAB : ∀ n w, 0 ≤ a n w ∧ 0 ≤ b n w ∧ a n w+b n w ≤ 1)
    (hShocks : ∃ D : ℝ, ∀ δ > (0 : ℝ), ∃ k : ℕ, Tendsto (fun n => (μ n).real {w |
      fullBiasTerminalShockFailure (i n) (path n w)
        (initializedResidualGarchInput (θ n w) (finiteResidualPairPath (x n w))) n k D δ}) atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ε ≤ ‖rawState
        (extractedResidualBlockWithCoefficients (θ n w) (x n w) (C n w) (rate n) (a n w) (b n w)).inputs (n+1)-
      rawState (fullBiasTerminalReferenceInputs (i n) (path n w) (a n w) (b n w)) n‖}) atTop (𝓝 0) := by
  obtain ⟨D,hD⟩ := hShocks
  let R := max (max D fullBiasShockRadius) 1
  have hR : 0 ≤ R := le_trans (by norm_num : (0 : ℝ) ≤ 1) (le_max_right _ _)
  have hRD : D ≤ R := (le_max_left _ _).trans (le_max_left _ _)
  have hRad : fullBiasShockRadius ≤ R := (le_max_right _ _).trans (le_max_left _ _)
  let δ := ε/(192*(R+1))
  have hδ : 0 < δ := div_pos hε (by positivity)
  obtain ⟨k,hWork⟩ := hD δ hδ
  have hG := fullBiasTerminalSampleGram_tendsto_under_map μ d i path hLaw (show 0 < ε/8 by positivity)
  let B := 12*R^2
  let v (n : ℕ) := 6*R^2*Cmax*rate n+3*(B*(k : ℝ)/(n : ℝ))+
    B*((k : ℝ)+1)/(((n-k : ℕ) : ℝ)+1)+(‖terminalTarget‖+1)/((n : ℝ)+1)
  have hInv (J : ℝ) : Tendsto (fun n : ℕ => J/((n : ℝ)+1)) atTop (𝓝 0) := by
    convert (tendsto_const_div_atTop_nhds_zero_nat J).comp (tendsto_add_atTop_nat 1) using 1
    funext n
    simp
  have hv : Tendsto v atTop (𝓝 0) := by
    have hh := (((hRate.const_mul (6*R^2*Cmax)).add
      ((tendsto_const_div_atTop_nhds_zero_nat (B*(k : ℝ))).const_mul 3)).add
      ((hInv (B*((k : ℝ)+1))).comp (tendsto_sub_atTop_nat k))).add (hInv (‖terminalTarget‖+1))
    simpa only [v,Function.comp_apply,mul_zero,add_zero] using hh
  have hδB : 24*R*δ ≤ ε/8 := by
    have h := (div_mul_cancel₀ ε (show 192*(R+1) ≠ 0 by positivity))
    change δ*(192*(R+1)) = ε at h
    nlinarith only [h,hδ.le]
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (by simpa using hWork.add hG)
  filter_upwards [eventually_gt_atTop (0 : ℕ),eventually_ge_atTop k,
    hv.eventually (gt_mem_nhds (show 0 < ε/2 by positivity))] with n hn hk hSmall
  let Xbad := {w : Ω n | fullBiasTerminalShockFailure (i n) (path n w)
    (initializedResidualGarchInput (θ n w) (finiteResidualPairPath (x n w))) n k D δ}
  let Gbad := {w : Ω n | ε/8 ≤ ‖fullBiasTerminalSampleGram (i n) (path n w) n-terminalTarget‖}
  refine (measureReal_mono (s₂ := Xbad ∪ Gbad) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro w hw
  by_contra hBad
  rw [Set.mem_union,not_or] at hBad
  have hx : ¬ fullBiasTerminalShockFailure (i n) (path n w)
      (initializedResidualGarchInput (θ n w) (finiteResidualPairPath (x n w))) n k R δ := by
    rintro (⟨t,j,h⟩ | h)
    · exact hBad.1 (Or.inl ⟨t,j,hRD.trans_lt h⟩)
    · exact hBad.1 (Or.inr h)
  have hg : ‖fullBiasTerminalSampleGram (i n) (path n w) n-terminalTarget‖ ≤ ε/8 := (lt_of_not_ge hBad.2).le
  obtain ⟨ha,hb,hab⟩ := hAB n w
  have hh := terminalRaw_sample_budget (i n) (path n w) (θ n w) (x n w)
    (C n w) (rate n) (a n w) (b n w) hR hRad hδ.le (show 0 ≤ ε/8 by positivity)
    (hC n w).1 (hr n) ha hb hab hn hk hx hg
  have hc := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hC n w).2
    (show 0 ≤ 6*R^2 by positivity)) (hr n)
  change ε ≤ _ at hw
  change v n < ε/2 at hSmall
  dsimp only [v,B] at hSmall
  linarith only [hSmall,hδB,hh,hw,hc,hε]

end

end PoetFormal.DCC
