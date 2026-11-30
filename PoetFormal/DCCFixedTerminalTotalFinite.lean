import PoetFormal.DCCFixedTerminalTotalIdentifiable

/-! Exactly observable conditional covariance for the finite trading sample.
One current protected return reveals its signed discrete innovation and its
current scale. One GARCH step then gives the next scale exactly. -/

open MeasureTheory Filter
open scoped BigOperators Topology MeasureTheory Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC
noncomputable section

/-- The two well-separated innovation amplitudes can be read directly from a
return, even though the GARCH scale is unknown. -/
def identifiableTerminalDecodeShock (y : ℝ) : ℝ :=
  if y < -(1/2 : ℝ) then -(7/5) else if y < 0 then -(1/5) else if y < 1/2 then 1/5 else 7/5

private theorem decodeMeasurable : Measurable identifiableTerminalDecodeShock := by
  unfold identifiableTerminalDecodeShock
  exact Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const
      (Measurable.ite (measurableSet_lt measurable_id measurable_const) measurable_const measurable_const))

private theorem protectedShock_values (t : ℤ) (ω : SeedPath 3) (k : Fin 2) :
    biasShockPath t ω k = 1/5 ∨ biasShockPath t ω k = -(1/5) ∨
      biasShockPath t ω k = 7/5 ∨ biasShockPath t ω k = -(7/5) := by
  have h (a b c : Bool) : biasInnovation a b c k = 1/5 ∨ biasInnovation a b c k = -(1/5) ∨
      biasInnovation a b c k = 7/5 ∨ biasInnovation a b c k = -(7/5) := by
    fin_cases k <;> cases a <;> cases b <;> cases c <;> norm_num [biasInnovation,biasAmplitude,biasSign]
  exact h _ _ _

private theorem decode_scaled {s z : ℝ} (hs : 1/2 ≤ s) (ht : s ≤ 1)
    (hz : z = 1/5 ∨ z = -(1/5) ∨ z = 7/5 ∨ z = -(7/5)) : identifiableTerminalDecodeShock (s*z) = z := by
  rcases hz with rfl | rfl | rfl | rfl <;> unfold identifiableTerminalDecodeShock <;> split_ifs <;> norm_num at * <;> linarith

theorem identifiableTerminalDecodeShock_return (t : ℤ) (ω : SeedPath 3) (k : Fin 2) :
    identifiableTerminalDecodeShock (biasVaryingReturn t ω k) = biasShockPath t ω k := by
  have h := biasVaryingVariance_bounds t ω k
  have hlo : (1/2 : ℝ) ≤ Real.sqrt (biasVaryingVariance t ω k) := by
    apply (Real.le_sqrt (by norm_num) (by linarith only [h.1])).2
    linarith only [h.1]
  exact decode_scaled hlo ((Real.sqrt_le_sqrt h.2).trans_eq Real.sqrt_one) (protectedShock_values t ω k)

/-- This next-period variance is calculated from only the current traded return. -/
def identifiableTerminalDecodeNextVariance (y : ℝ) : ℝ :=
  1/2+(1/8)*y^2+(1/4)*(y/identifiableTerminalDecodeShock y)^2

theorem identifiableTerminalDecodeNextVariance_return (t : ℤ) (ω : SeedPath 3) (k : Fin 2) :
    identifiableTerminalDecodeNextVariance (biasVaryingReturn t ω k) = biasVaryingVariance (t+1) ω k := by
  have hn : biasShockPath t ω k ≠ 0 := by rcases protectedShock_values t ω k with h | h | h | h <;> rw [h] <;> norm_num
  have hv : 0 ≤ biasVaryingVariance t ω k := (by norm_num : (0:ℝ) ≤ 1/2).trans (biasVaryingVariance_bounds _ _ _).1
  rw [biasVaryingVariance_garch_recursion,add_sub_cancel_right,identifiableTerminalDecodeNextVariance,
    identifiableTerminalDecodeShock_return,show biasVaryingReturn t ω k/biasShockPath t ω k = Real.sqrt (biasVaryingVariance t ω k)
      from by rw [biasVaryingReturn,mul_div_cancel_right₀ _ hn],Real.sq_sqrt hv]

private theorem decodeVarianceMeasurable : Measurable identifiableTerminalDecodeNextVariance := by
  unfold identifiableTerminalDecodeNextVariance
  exact (measurable_const.add (measurable_const.mul (measurable_id.pow_const 2))).add
    (measurable_const.mul ((measurable_id.div decodeMeasurable).pow_const 2))

/-- All T observed factor scores and all T vectors of traded returns, including
the auxiliary assets. No date before the sample is included. -/
abbrev identifiableTerminalFinitePast {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ) :
    MeasurableSpace (IdentifiableFullPanelPath d) :=
  ⨆ t ∈ Set.Icc 1 T, MeasurableSpace.comap (fun w : IdentifiableFullPanelPath d =>
    (identifiableTerminalObservable (t : ℤ) w,identifiableTerminalReturn A B t w)) inferInstance

private theorem terminalFinitePair_measurable {d T : ℕ} (A B : Fin (2+d) → ℝ) (t : ℕ) (ht : t ∈ Set.Icc 1 T) :
    Measurable[identifiableTerminalFinitePast A B T] (fun w : IdentifiableFullPanelPath d =>
      (identifiableTerminalObservable (t : ℤ) w,identifiableTerminalReturn A B t w)) := by
  apply Measurable.of_comap_le
  apply le_iSup_of_le t
  exact le_iSup_of_le ht le_rfl

theorem identifiableTerminalFinitePast_le {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ) :
    identifiableTerminalFinitePast A B T ≤ identifiableTerminalObservedPast A B T := by
  apply iSup_le
  intro t
  apply iSup_le
  intro ht
  apply measurable_iff_comap_le.mp
  have hObs : Measurable[identifiableTerminalObservedPast A B T] (identifiableTerminalObservable (d := d) t) := by
    have hFull : Measurable[identifiableTerminalObservedPast A B T] (fun w : IdentifiableFullPanelPath d =>
      (identifiableTerminalObservable (t : ℤ) w,identifiableTerminalProtected A B (t : ℤ) w)) := by
      apply Measurable.of_comap_le
      apply le_trans _ (le_sup_left : Mixing.pastSigma (fun s (w : IdentifiableFullPanelPath d) =>
        (identifiableTerminalObservable s w,identifiableTerminalProtected A B s w)) (T : ℤ) ≤ identifiableTerminalObservedPast A B T)
      apply le_iSup_of_le (t : ℤ)
      exact le_iSup_of_le (show (t : ℤ) ∈ Set.Iic (T : ℤ) from by change (t : ℤ) ≤ (T : ℤ); exact_mod_cast ht.2) le_rfl
    exact hFull.fst
  have hY : Measurable[identifiableTerminalObservedPast A B T] (identifiableTerminalReturn A B t) := by
    apply Measurable.of_comap_le
    apply le_trans _ (le_sup_right : (⨆ s ∈ Set.Icc 1 T,
      MeasurableSpace.comap (identifiableTerminalReturn A B s) inferInstance) ≤ identifiableTerminalObservedPast A B T)
    apply le_iSup_of_le t
    exact le_iSup_of_le ht le_rfl
  exact hObs.prodMk hY

/-- The conditioning field is exactly the one generated by the observable
factor vector and the return matrix passed to OLS and SOFAR. -/
theorem identifiableTerminalFinitePast_sample {d T : ℕ} (A B : Fin (2+d) → ℝ) :
    identifiableTerminalFinitePast A B T = MeasurableSpace.comap
      (fun w : IdentifiableFullPanelPath d => (identifiablePanelObserved (T := T) w,
        identifiableMixedPanel (fullBiasMixedNoisePanel T) A B w)) inferInstance := by
  let Ω := IdentifiableFullPanelPath d
  let data (w : Ω) := (identifiablePanelObserved (T := T) w,identifiableMixedPanel (fullBiasMixedNoisePanel T) A B w)
  let M := MeasurableSpace.comap data inferInstance
  have hF (t : Fin T) : (fun w : Ω => identifiableTerminalObservable (↑(t.val+1 : ℕ)) w) =
      fun w => identifiablePanelObserved w t := by
    funext w
    simp only [identifiableTerminalObservable,identifiablePanelObserved,Nat.cast_add,Nat.cast_one]
  have hR (t : Fin T) : (fun w : Ω => identifiableTerminalReturn A B (t.val+1) w) =
      fun w => identifiableMixedPanel (fullBiasMixedNoisePanel T) A B w t := by
    funext w j
    exact identifiableTerminalReturn_sample A B w t j
  apply le_antisymm
  · apply iSup_le
    intro k
    apply iSup_le
    intro hk
    let t : Fin T := ⟨k-1,by have := hk.1; have := hk.2; omega⟩
    have he : t.val+1 = k := by have := hk.1; dsimp [t]; omega
    have hData : Measurable[M] data := Measurable.of_comap_le le_rfl
    apply measurable_iff_comap_le.mp
    rw [← he]
    apply Measurable.prodMk
    · have h : Measurable[M] (fun w : Ω => identifiablePanelObserved w t) := (measurable_pi_apply t).comp hData.fst
      rwa [← hF t] at h
    · have h : Measurable[M] (fun w : Ω => identifiableMixedPanel (fullBiasMixedNoisePanel T) A B w t) :=
        (measurable_pi_apply t).comp hData.snd
      rwa [← hR t] at h
  · apply measurable_iff_comap_le.mp
    let : MeasurableSpace Ω := identifiableTerminalFinitePast A B T
    apply Measurable.prodMk
    · apply Measurable.of_eval
      intro t
      rw [← hF]
      exact (terminalFinitePair_measurable A B (t.val+1) ⟨by omega,by omega⟩).fst
    · apply Measurable.of_eval
      intro t
      rw [← hR]
      exact (terminalFinitePair_measurable A B (t.val+1) ⟨by omega,by omega⟩).snd

/-- Entrywise covariance of the next return, for a specified observation field. -/
def identifiableTerminalCovarianceGiven {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ)
    (M : MeasurableSpace (IdentifiableFullPanelPath d)) (w : IdentifiableFullPanelPath d) :
    Matrix (Fin (2+d)) (Fin (2+d)) ℝ :=
  let μ := identifiableFullPanelLaw d
  let Y (j : Fin (2+d)) (w : IdentifiableFullPanelPath d) := identifiableTerminalReturn A B (T+1) w j
  Matrix.of fun j k => μ[Y j*Y k | M] w - μ[Y j | M] w * μ[Y k | M] w

private theorem selectedCurrent_pair {d : ℕ} (A B : Fin (2+d) → ℝ) (t : ℕ) (i : Fin d)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) (k : Fin 2) :
    (fun w : IdentifiableFullPanelPath d => identifiableTerminalReturn A B t w (finSumFinEquiv (Sum.inl k))) =
      fun w => biasVaryingReturn (t : ℤ) w.1.1.1.1 k := by
  have ha : A (finSumFinEquiv (Sum.inl k)) = 0 := by fin_cases k <;> first | exact hA 0 | exact hA 1
  have hb : B (finSumFinEquiv (Sum.inl k)) = 0 := by fin_cases k <;> first | exact hB 0 | exact hB 1
  funext w
  simp only [identifiableTerminalReturn,Equiv.symm_apply_apply,ha,hb,mul_zero,add_zero]

private theorem currentDecoded_scale_shock {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0)
    (M : MeasurableSpace (IdentifiableFullPanelPath d))
    (hCurrent : ∀ j, Measurable[M] (fun w : IdentifiableFullPanelPath d => identifiableTerminalReturn A B T w (fullBiasTerminalRows i j))) :
    (∀ j, Measurable[M] (fun w : IdentifiableFullPanelPath d => fullBiasTerminalScale T w.1.1.1.1 j)) ∧
    (∀ j, AEStronglyMeasurable[M] (fun w : IdentifiableFullPanelPath d =>
      fullBiasCompactShock (w.1.1.1.2 T) (biasTerminalThreeIndex i j)) (identifiableFullPanelLaw d)) := by
  have hPair (k : Fin 2) : Measurable[M] (fun w : IdentifiableFullPanelPath d => biasVaryingReturn (T : ℤ) w.1.1.1.1 k) := by
    rw [← selectedCurrent_pair A B T i hA hB k]
    fin_cases k
    · exact hCurrent 0
    · exact hCurrent 1
  have hNext (k : Fin 2) : Measurable[M] (fun w : IdentifiableFullPanelPath d =>
      Real.sqrt (biasVaryingVariance ((T : ℤ)+1) w.1.1.1.1 k)) := by
    simp_rw [← identifiableTerminalDecodeNextVariance_return]
    exact (decodeVarianceMeasurable.comp (hPair k)).sqrt
  have hShock (k : Fin 2) : AEStronglyMeasurable[M] (fun w : IdentifiableFullPanelPath d =>
      fullBiasCompactShock (w.1.1.1.2 T) (Sum.inl k)) (identifiableFullPanelLaw d) := by
    apply (decodeMeasurable.comp (hPair k)).stronglyMeasurable.aestronglyMeasurable.congr
    filter_upwards [identifiableFullPanel_pairShocks d] with w hw
    exact (identifiableTerminalDecodeShock_return _ _ _).trans (hw T k).symm
  have hAux : Measurable[M] (fun w : IdentifiableFullPanelPath d => fullBiasCompactShock (w.1.1.1.2 T) (Sum.inr i)) := by
    have ha : A (finSumFinEquiv (Sum.inr i)) = 0 := hA 2
    have hb : B (finSumFinEquiv (Sum.inr i)) = 0 := hB 2
    have h : Measurable[M] (fun w : IdentifiableFullPanelPath d => identifiableTerminalReturn A B T w (finSumFinEquiv (Sum.inr i))) := hCurrent 2
    simpa only [identifiableTerminalReturn,Equiv.symm_apply_apply,ha,hb,mul_zero,add_zero] using h
  constructor
  · intro j
    fin_cases j
    · exact hNext 0
    · exact hNext 1
    · exact measurable_const
  · intro j
    fin_cases j
    · exact hShock 0
    · exact hShock 1
    · exact hAux.stronglyMeasurable.aestronglyMeasurable

private theorem decodedCorrelation_pred {d T : ℕ} (i : Fin d) (M : MeasurableSpace (IdentifiableFullPanelPath d))
    (hz : ∀ j, AEStronglyMeasurable[M] (fun w : IdentifiableFullPanelPath d =>
      fullBiasCompactShock (w.1.1.1.2 T) (biasTerminalThreeIndex i j)) (identifiableFullPanelLaw d)) (j k : Fin 3) :
    AEStronglyMeasurable[M] (fun w : IdentifiableFullPanelPath d => fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T) j k)
      (identifiableFullPanelLaw d) := by
  let J := biasTerminalThreeIndex i
  let Q (w : IdentifiableFullPanelPath d) := fullBiasRawState (w.1.1.1.2 T).1 (fun l => ((w.1.1.1.2 T).2 l : ℝ))
  let z (j : Fin 3) (w : IdentifiableFullPanelPath d) := fullBiasCompactShock (w.1.1.1.2 T) (J j)
  have hQ (a b : Fin 3) : AEStronglyMeasurable[M] (fun w => Q w (J a) (J b)) (identifiableFullPanelLaw d) := by
    change AEStronglyMeasurable[M]
      (fun w => (17/24 : ℝ)*fullBiasTarget d (J a) (J b)+(7/24 : ℝ)*(z a w*z b w)) (identifiableFullPanelLaw d)
    exact aestronglyMeasurable_const.add (aestronglyMeasurable_const.mul ((hz a).mul (hz b)))
  simp_rw [fullBiasTerminalTrueCorrelation_entry]
  exact (hQ j k).div₀ ((Real.continuous_sqrt.comp_aestronglyMeasurable (hQ j j)).mul
    (Real.continuous_sqrt.comp_aestronglyMeasurable (hQ k k)))

set_option maxHeartbeats 700000 in
/-- On the three assets, the exact covariance is unchanged when conditioning
on any subfield of the visible history that includes the three current traded
returns. In particular the complete finite sample is sufficient. -/
theorem identifiableTerminalCovarianceGiven_three {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hT : 0 < T) (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0)
    (M : MeasurableSpace (IdentifiableFullPanelPath d)) (hm : M ≤ identifiableTerminalObservedPast A B T)
    (hCurrent : ∀ j, Measurable[M] (fun w : IdentifiableFullPanelPath d => identifiableTerminalReturn A B T w (fullBiasTerminalRows i j))) :
    let rows := fullBiasTerminalRows i
    (fun w : IdentifiableFullPanelPath d => (identifiableTerminalCovarianceGiven A B T M w).submatrix rows rows)
      =ᵐ[identifiableFullPanelLaw d] fun w =>
        Matrix.diagonal (fullBiasTerminalScale T w.1.1.1.1)*fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T)*
          Matrix.diagonal (fullBiasTerminalScale T w.1.1.1.1) := by
  intro rows
  let Ω := IdentifiableFullPanelPath d
  let μ := identifiableFullPanelLaw d
  let big := identifiableTerminalObservedPast A B T
  let Y (j : Fin 3) (w : Ω) := identifiableTerminalReturn A B (T+1) w (rows j)
  let v (j : Fin 3) (w : Ω) := fullBiasTerminalScale T w.1.1.1.1 j
  let C (j k : Fin 3) (w : Ω) := fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T) j k
  let P (j k : Fin 3) (w : Ω) := (v j w*C j k w)*v k w
  have hBig := identifiableTerminalObservedPast_le A B T
  have hMom := identifiableTerminalReturn_conditionalMoments_three A B i hT hA hB
  obtain ⟨hScale,hShock⟩ := currentDecoded_scale_shock A B i hA hB M hCurrent
  have hMean (j : Fin 3) : μ[Y j | M] =ᵐ[μ] 0 := by
    have hY : μ[Y j | big] =ᵐ[μ] 0 := hMom.mono fun _ h => h.1 j
    refine (condExp_condExp_of_le hm hBig).symm.trans ((condExp_congr_ae hY).trans ?_)
    simp
  have hSecond (j k : Fin 3) : μ[Y j*Y k | M] =ᵐ[μ] P j k := by
    have hY : μ[Y j*Y k | big] =ᵐ[μ] P j k := hMom.mono fun _ h => h.2 j k
    have hC := decodedCorrelation_pred i M hShock j k
    have hPred : AEStronglyMeasurable[M] (P j k) μ :=
      (((hScale j).stronglyMeasurable.aestronglyMeasurable.mul hC).mul (hScale k).stronglyMeasurable.aestronglyMeasurable)
    exact (condExp_condExp_of_le hm hBig).symm.trans ((condExp_congr_ae hY).trans
      (condExp_of_aestronglyMeasurable' (hm.trans hBig) hPred (integrable_condExp.congr hY)))
  filter_upwards [ae_all_iff.mpr hMean,ae_all_iff.mpr fun j => ae_all_iff.mpr (hSecond j)] with w hM hS
  ext j k
  rw [Matrix.submatrix_apply,Matrix.mul_diagonal,Matrix.diagonal_mul]
  change μ[Y j*Y k | M] w - μ[Y j | M] w*μ[Y k | M] w = P j k w
  rw [hM j,hM k,hS j k]
  simp

/-- Full conditional covariance for the exact finite sample supplied to the fitted estimator. -/
abbrev identifiableTerminalFiniteCovariance {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ) :=
  identifiableTerminalCovarianceGiven A B T (identifiableTerminalFinitePast A B T)

theorem identifiableTerminalFiniteCovariance_three {d T : ℕ} (A B : Fin (2+d) → ℝ) (i : Fin d)
    (hT : 0 < T) (hA : ∀ j, A (fullBiasTerminalRows i j) = 0) (hB : ∀ j, B (fullBiasTerminalRows i j) = 0) :
    let rows := fullBiasTerminalRows i
    (fun w : IdentifiableFullPanelPath d => (identifiableTerminalFiniteCovariance A B T w).submatrix rows rows)
      =ᵐ[identifiableFullPanelLaw d] fun w =>
        Matrix.diagonal (fullBiasTerminalScale T w.1.1.1.1)*fullBiasTerminalTrueCorrelation i (w.1.1.1.2 T)*
          Matrix.diagonal (fullBiasTerminalScale T w.1.1.1.1) := by
  apply identifiableTerminalCovarianceGiven_three A B i hT hA hB _ (identifiableTerminalFinitePast_le A B T)
  exact fun j => (measurable_pi_apply (fullBiasTerminalRows i j)).comp
    (terminalFinitePair_measurable A B T ⟨hT,le_rfl⟩).snd

/-- Fixed-date spectral risk against the conditional covariance given exactly the fitted finite sample. -/
theorem identifiableTerminalSelectedTotalFinite_risk_of_correlation_risk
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
          identifiableTerminalFiniteCovariance (A n) (identifiableFullLatentLoading (d n) (m n)) n w‖} := by

  apply identifiableTerminalSelectedTotal_risk_of_correlation_risk_given d m i hi A hA g f hMin hDim hOrder θ obs F c rate a b
    (fun n => identifiableTerminalFiniteCovariance (A n) (identifiableFullLatentLoading (d n) (m n)) n) _ hCorr
  filter_upwards [hi,eventually_gt_atTop (0 : ℕ)] with n hin hn
  exact identifiableTerminalFiniteCovariance_three (A n) (identifiableFullLatentLoading (d n) (m n))
    (i n) hn (hA n) (identifiableTerminalLatent_zero (i n) hin)

end
end PoetFormal.DCC
