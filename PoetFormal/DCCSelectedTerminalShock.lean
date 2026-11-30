import PoetFormal.DCCSelectedAuxQml
import PoetFormal.DCCFixedTerminalFittedTarget

/-! Simultaneous boundedness and late-date accuracy of the three fitted
standardized shocks used in the terminal reference comparison. -/

open Filter MeasureTheory
open scoped BigOperators Topology Matrix

namespace PoetFormal.DCC

noncomputable section

/-- Restricting the fitted full GARCH panel commutes with refitting its selected rows. -/
theorem initializedFittedPanelGarchInput_onCoordinates {p q n : ℕ} (x : Fin n → Fin p → ℝ)
    (fit : Fin p → (Fin n → ℝ) → MarginalQmlParam) (rows : Fin q → Fin p) :
    (initializedFittedPanelGarchInput x fit).onCoordinates rows =
      initializedFittedPanelGarchInput (fun j => x j ∘ rows) (fit ∘ rows) := by
  have hh (t : ℤ) (j : Fin q) : finiteResidualPairPath x t (rows j) = finiteResidualPairPath (fun s => x s ∘ rows) t j := by
    by_cases ht : 0 < t ∧ t ≤ (n : ℤ) <;> simp [finiteResidualPairPath,ht]
  simp only [initializedFittedPanelGarchInput,MarginalGarchInputs.onCoordinates,initializedResidualGarchInput,
    Function.comp_def,hh]

private theorem terminalPairShockControl {n : ℕ} (x : Fin n → Fin 2 → ℝ) (θ : Fin 2 → MarginalQmlParam)
    (ω : SeedPath 3) {e : ℝ} (he : 0 ≤ e) (he' : e ≤ 1/2)
    (hData : ∀ j l, |x j l-biasVaryingReturn ((j.val : ℤ)+1) ω l| ≤ e) (t : ℕ) (ht : t < n) (l : Fin 2) :
    let z := standardizedMarginalShock (initializedResidualGarchInput θ (finiteResidualPairPath x)) ((t : ℤ)+1) l
    |z| ≤ 4 ∧ |z-biasShockPath ((t : ℤ)+1) ω l| ≤ 18*e +112*((1/2 : ℝ)^(t+1)+biasFittedMarginalDistance θ) := by
  intro z
  let X := finiteResidualPairPath x
  let Y := fun s => biasVaryingReturn s ω
  have hB (j : ℕ) (l : Fin 2) : |Y ((j : ℤ)+1) l| ≤ 3/2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (biasVaryingReturn_sq_le_two l ω _).trans (by norm_num)
  have hX (j : ℕ) (l : Fin 2) : |X ((j : ℤ)+1) l| ≤ 2 := by
    by_cases hj : j < n
    · rw [show X ((j : ℤ)+1) = x ⟨j,hj⟩ from finiteResidualPairPath_date x _ hj]
      have h := abs_sub_le (x ⟨j,hj⟩ l) (Y ((j : ℤ)+1) l) 0
      rw [sub_zero,sub_zero] at h
      linarith only [h,hData ⟨j,hj⟩ l,hB j l,he']
    · simp [X,finiteResidualPairPath,hj]
  have hY (j : ℕ) (l : Fin 2) : |Y ((j : ℤ)+1) l| ≤ 2 := (hB j l).trans (by norm_num)
  have hXY (j : ℕ) (hj : j < n) (l : Fin 2) : |X ((j : ℤ)+1) l-Y ((j : ℤ)+1) l| ≤ e := by
    rw [show X ((j : ℤ)+1) = x ⟨j,hj⟩ from finiteResidualPairPath_date x _ hj]
    exact hData ⟨j,hj⟩ l
  have hFit := initializedResidualGarchInput_shock_error θ he hX hY hXY (t+1) (by omega) l
  rw [show initializedResidualGarchInput θ Y = biasSampleFittedGarchInput θ ω from initializedResidualGarchInput_eq_bias _ _] at hFit
  have hTruth := biasSampleFittedGarchInput_shock_error θ ω (t+1) l
  rw [biasVaryingGarchInput_standardized] at hTruth
  simp only [Nat.cast_succ] at hFit hTruth
  exact ⟨by simpa only [z,Nat.cast_succ] using initializedResidualGarchInput_shock_bound θ X hX (t+1) l,
    (abs_sub_le _ _ _).trans (add_le_add hFit hTruth)⟩

private theorem terminalIndex_cases {d : ℕ} (i : Fin d) (j : Fin 3) :
    (∃ l : Fin 2, biasTerminalThreeIndex i j = Sum.inl l) ∨ biasTerminalThreeIndex i j = Sum.inr i := by
  fin_cases j <;> simp [biasTerminalThreeIndex]

/-- Both comparison recursions lie inside the stationary compact box with
`β ≥ 1/8`. Rowwise global QML there supplies both inequalities. -/
def terminalMarginalComparisons {p n : ℕ} (fit : Fin p → (Fin n → ℝ) → MarginalQmlParam) : Prop :=
  ∀ row (z : ℕ → ℝ), let L := marginalQmlLoss (fit row fun j => z j.val) z n
    L ≤ marginalQmlLoss trueMarginalQmlParam z n ∧ L ≤ marginalQmlLoss auxUnitQmlParam z n

set_option maxHeartbeats 750000 in
/-- Arbitrary observed panels sharing the two witness paths have the same
three-coordinate prediction property once their three residual rows converge.
The burn-in length depends only on the requested error tolerance. -/
theorem fullBiasTerminalThreeShocks_tendsto_under_maps
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (d : ℕ → ℕ) (i : ∀ n, Fin (d n))
    (path : ∀ n, Ω n → ℕ → FullBiasCompactState (d n))
    (hPath : ∀ n, MeasurePreserving (path n) (μ n) (fullBiasPathLaw (d n)))
    (seed : ∀ n, Ω n → SeedPath 3) (hSeed : ∀ n, MeasurePreserving (seed n) (μ n) biasPathLaw)
    (hMatch : ∀ n, ∀ᵐ w ∂μ n, ∀ t l, fullBiasCompactShock ((path n w) t) (Sum.inl l) =
      biasShockPath (t : ℤ) (seed n w) l)
    (panel : ∀ n, Ω n → Fin n → Fin (2+d n) → ℝ)
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n, terminalMarginalComparisons (fit n))
    (hPair : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w | ∃ (l : Fin 2) (j : Fin n), e ≤
      |panel n w j (fullBiasProtectedRows (d n) l)-biasVaryingReturn ((j.val : ℤ)+1) (seed n w) l|}) atTop (𝓝 0))
    (hAux : ∀ e > (0 : ℝ), Tendsto (fun n => (μ n).real {w | ∃ j : Fin n, e ≤
      |panel n w j (finSumFinEquiv (Sum.inr (i n)))-fullBiasAuxSampleShock (i n) j.val (path n w)|}) atTop (𝓝 0)) :
    let G n (w : Ω n) := (initializedFittedPanelGarchInput (panel n w) (fit n)).onCoordinates (terminalRows (i n))
    ∃ C ≥ (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k : ℕ, Tendsto (fun n => (μ n).real {w |
      fullBiasTerminalShockFailure (i n) (path n w) (G n w) n k C δ}) atTop (𝓝 0) := by
  intro G
  let X n (w : Ω n) (t : Fin n) := panel n w t ∘ fullBiasProtectedRows (d n)
  let fitP : BiasMarginalFit := fun l n => fit n (fullBiasProtectedRows (d n) l)
  let θ n (w : Ω n) := extractedResidualMarginalParameters fitP (X n w)
  let E n (w : Ω n) := protectedResidualMaxError (X n w) (seed n w)
  let D n (w : Ω n) := biasFittedMarginalDistance (θ n w)
  have hE (e : ℝ) (he : 0 < e) : Tendsto (fun n => (μ n).real {w | e ≤ E n w}) atTop (𝓝 0) := by
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (hPair e he)
    exact .of_forall fun n => measureReal_mono (fun w hw => protectedResidualMaxError_leading_event (X n w) (seed n w) he hw) (measure_ne_top _ _)
  have hD (e : ℝ) (he : 0 < e) : Tendsto (fun n => (μ n).real {w | e ≤ D n w}) atTop (𝓝 0) :=
    biasExtractedMarginalDistance_tendsto_of_true_comparison μ seed hSeed fitP
      (fun l n z => (hFit n (fullBiasProtectedRows (d n) l) z).1) X E
      (fun n w => protectedResidualMaxError_nonneg _ _) (fun n w => protectedResidual_abs_error_le_max _ _) hE he
  let large n (w : Ω n) := initializedFittedPanelGarchInput (panel n w) (fit n)
  let aux n : Fin (2+d n) := finSumFinEquiv (Sum.inr (i n))
  let U n (t : ℕ) (w : Ω n) := standardizedMarginalShock (large n w) ((t : ℤ)+1) (aux n)
  let Z n (t : ℕ) (w : Ω n) := fullBiasAuxSampleShock (i n) t (path n w)
  let C := max 4 (fullBiasShockRadius+1)
  refine ⟨C,(by norm_num : (0 : ℝ) ≤ 4).trans (le_max_left _ _),?_⟩
  intro δ hδ
  let e := min (1/2) (δ/500)
  have he : 0 < e := lt_min (by norm_num) (by positivity)
  have he1 : e ≤ 1/2 := min_le_left _ _
  have hed : e ≤ δ/500 := min_le_right _ _
  have hPow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  obtain ⟨k,hk⟩ := eventually_atTop.1 (hPow (Iio_mem_nhds he))
  refine ⟨k,?_⟩
  let A n := {w : Ω n | e ≤ E n w}
  let B n := {w : Ω n | e ≤ D n w}
  let N n := {w : Ω n | ∃ t < n, e ≤ |U n t w-Z n t w|}
  have hN : Tendsto (fun n => (μ n).real (N n)) atTop (𝓝 0) :=
    (fullBiasAuxQml_panel_tendsto_of_unit_comparison μ d i path hPath panel fit
      (fun n row z => (hFit n row z).2) hAux he).2
  have hTot : Tendsto (fun n => ((μ n).real (A n)+(μ n).real (B n))+(μ n).real (N n)) atTop (𝓝 0) := by
    simpa only [add_zero] using ((hE e he).add (hD e he)).add hN
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (.of_forall fun n => ?_) hTot
  have hIncl : {w | fullBiasTerminalShockFailure (i n) (path n w) (G n w) n k C δ} ≤ᵐ[μ n]
      (A n ∪ B n) ∪ N n := by
    filter_upwards [hMatch n] with w hw
    intro hBad
    by_contra hOut
    have hm : E n w < e := lt_of_not_ge (fun h => hOut (Or.inl (Or.inl h)))
    have hd : D n w < e := lt_of_not_ge (fun h => hOut (Or.inl (Or.inr h)))
    have hN' (t : ℕ) (ht : t < n) : |U n t w-Z n t w| < e := lt_of_not_ge (fun h => hOut (Or.inr ⟨t,ht,h⟩))
    have hP (t : ℕ) (ht : t < n) (l : Fin 2) :
        let z := standardizedMarginalShock (large n w) ((t : ℤ)+1) (fullBiasProtectedRows (d n) l)
        |z| ≤ 4 ∧ |z-biasShockPath ((t : ℤ)+1) (seed n w) l| ≤ 18*e+112*((1/2 : ℝ)^(t+1)+D n w) := by
      intro z
      have heq : z = standardizedMarginalShock (initializedResidualGarchInput (θ n w) (finiteResidualPairPath (X n w))) ((t : ℤ)+1) l := by
        have hh := congrArg (fun a => standardizedMarginalShock a ((t : ℤ)+1) l)
          (initializedFittedPanelGarchInput_onCoordinates (panel n w) (fit n) (fullBiasProtectedRows (d n)))
        exact hh
      rw [heq]
      exact terminalPairShockControl (X n w) (θ n w) (seed n w) he.le he1
        (fun j p => (protectedResidual_abs_error_le_max (X n w) (seed n w) j p).trans hm.le) t ht l
    have hProperty (t : ℕ) (ht : t < n) (j : Fin 3) :
        let z := standardizedMarginalShock (G n w) ((t : ℤ)+1) j
        |z| ≤ C ∧ (k ≤ t → |z-fullBiasCompactShock ((path n w) (t+1)) (biasTerminalThreeIndex (i n) j)| < δ) := by
      intro z
      rcases terminalIndex_cases (i n) j with ⟨l,hl⟩ | hl
      · have hZeq : z = standardizedMarginalShock (large n w) ((t : ℤ)+1) (fullBiasProtectedRows (d n) l) := by
          change standardizedMarginalShock (large n w) _ (finSumFinEquiv (biasTerminalThreeIndex (i n) j)) = _
          rw [hl]; rfl
        rw [hZeq,hl,hw (t+1) l,Nat.cast_succ]
        have hp := hP t ht l
        refine ⟨hp.1.trans (le_max_left _ _),?_⟩
        intro hkt
        have hh : (1/2 : ℝ)^(t+1) < e := hk (t+1) (by omega)
        have h := hp.2
        linarith only [h,hh,hd,hed,hδ]
      · have hZeq : z = U n t w := by
          change standardizedMarginalShock (large n w) _ (finSumFinEquiv (biasTerminalThreeIndex (i n) j)) = _
          rw [hl]
        rw [hZeq,hl]
        have hT : |Z n t w| ≤ fullBiasShockRadius := fullBiasCompactShock_abs_le _ _
        have hh := abs_add_le (U n t w-Z n t w) (Z n t w)
        rw [sub_add_cancel] at hh
        have hN'' := hN' t ht
        refine ⟨(show |U n t w| ≤ fullBiasShockRadius+1 by linarith only [hh,hT,hN'',he1]).trans
          (le_max_right _ _), fun _ => ?_⟩
        change |U n t w-Z n t w| < δ
        linarith only [hN'',hed,hδ]
    rcases hBad with ⟨t,j,h⟩ | ⟨t,hkt,ht,j,h⟩
    · exact (not_lt_of_ge (hProperty t.val t.isLt j).1) (by simpa only [standardizedShockSample,Nat.cast_succ] using h)
    · exact (not_le_of_gt ((hProperty t ht j).2 hkt)) h
  exact (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hIncl)).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

/-- Simultaneous three-row control on the actual selected SOFAR residuals. -/
theorem fullBiasSelectedTerminalThreeShocks_tendsto
    (d m : ℕ → ℕ) (i : ∀ n, Fin (d n)) (hi : ∀ᶠ n in atTop, m n ≤ (i n).val)
    (A : ∀ n, Fin (2+d n) → ℝ) (g : ∀ n, FullBiasRankSample (d n) n → Fin (2+d n) → ℝ)
    (f : ∀ n, FullBiasRankSample (d n) n → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (scalarFactorOLSResidual
      (fullBiasRankObservation (A n) (fullBiasScaledLatentLoading (d n) (m n)) w) (signVector w.2))
      ((n : ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (fit : ∀ n, Fin (2+d n) → (Fin n → ℝ) → MarginalQmlParam)
    (hFit : ∀ n row (z : ℕ → ℝ) ψ, marginalQmlLoss (fit n row (fun j => z j.val)) z n ≤ marginalQmlLoss ψ z n) :
    let G n (w : FullBiasRankSample (d n) n) :=
      (fullBiasSelectedGarchInput (m n) (A n) (g n w) (f n w) w (fit n)).onCoordinates (terminalRows (i n))
    ∃ C ≥ (0 : ℝ), ∀ δ > (0 : ℝ), ∃ k : ℕ, Tendsto (fun n => (fullBiasRankSampleLaw (d n) n).real {w |
      fullBiasTerminalShockFailure (i n) w.1.1.2 (G n w) n k C δ}) atTop (𝓝 0) := by
  let panel n (w : FullBiasRankSample (d n) n) := fullBiasSelectedSofarPanelResiduals (m n) (A n) (g n w) (f n w) w
  refine fullBiasTerminalThreeShocks_tendsto_under_maps (fun n => fullBiasRankSampleLaw (d n) n) d i
    (fun _ w => w.1.1.2) (fun n => fullBiasRankSampleLaw_path _ _) (fun _ w => w.1.1.1)
    (fun n => fullBiasRankSampleLaw_protectedPath _ _) ?_ panel fit
    (fun n row z => ⟨hFit n row z _,hFit n row z _⟩) ?_ ?_
  · intro n
    have hQ : QuasiMeasurePreserving (fun w : FullBiasRankSample (d n) n => w.1.1)
        (fullBiasRankSampleLaw (d n) n) (fullBiasCoupledPathLaw (d n)) :=
      Measure.quasiMeasurePreserving_fst.comp Measure.quasiMeasurePreserving_fst
    exact hQ.ae (fullBiasCoupledPathLaw_pairShocks _)
  · intro e he
    have hRate := (tendsto_const_div_atTop_nhds_zero_nat (2*(3/2 : ℝ)^2)).div_const (e^2)
    simp only [zero_div,div_div] at hRate
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hRate
    filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
    exact fullBiasSofar_protected_tail hn (A n) (fullBiasScaledLatentLoading (d n) (m n))
      (fullBiasScaledLatentLoading_protected (d n) (m n)) (g n) (f n) (hMin n) he
  · intro e he
    refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (fullBiasAuxExtractedSample_tendsto d m i hi A g f hMin he)
    refine .of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)
    rintro w ⟨j,h⟩
    exact ⟨j.val,j.isLt,by simpa only [fullBiasAuxExtractedSample,dite_eq_left j.isLt] using h⟩

end
end PoetFormal.DCC
