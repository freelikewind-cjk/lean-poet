import PoetFormal.DCCEpoetFixedTerminalCounterexample
import PoetFormal.DCCFixedTerminalTotalFinite
import PoetFormal.PCAMeasurable

/-! Ambient measurability of the raw panel, sample fits, and fixed-date
error for the growing-panel experiment in equation (3.15). -/

open MeasureTheory
open scoped BigOperators Matrix Matrix.Norms.L2Operator MeasureTheory Topology

namespace PoetFormal.DCC

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω]

theorem identifiableTerminalPanelObserved_measurable (d T : ℕ) :
    Measurable (fun w : IdentifiableFullPanelPath d => identifiablePanelObserved (T := T) w) := by
  refine Measurable.of_eval fun t => (identifiableFactor_measurable 0 ((t.val : ℤ)+1)).comp ?_
  exact measurable_snd.prodMk measurable_fst.fst.snd

theorem identifiableTerminalMixedPanel_measurable {d T : ℕ} (A B : Fin (2+d) → ℝ) :
    Measurable (identifiableMixedPanel (fullBiasMixedNoisePanel T) A B) := by
  apply Measurable.of_eval_matrix
  intro t j
  change Measurable (fun w : IdentifiableFullPanelPath d => fullBiasMixedNoisePanel T w.1.1.1 t j +
    (Real.sqrt (5/4 : ℝ)*identifiableFactor 0 ((t.val : ℤ)+1) w.1.2)*B j +
    identifiablePanelObserved w t*A j)
  exact (((fullNoise_measurable t j).comp measurable_fst.fst.fst).add
    ((measurable_const.mul ((identifiableFactor_measurable 0 _).comp measurable_fst.snd)).mul
      measurable_const)).add (((identifiableTerminalPanelObserved_measurable d T).eval).mul measurable_const)

private theorem rawOLS_measurable {T p : ℕ} {Y : Ω → Matrix (Fin T) (Fin p) ℝ}
    {x : Ω → Fin T → ℝ} (hY : Measurable Y) (hx : Measurable x) :
    Measurable (fun w => factorRawOLS (Y w) (x w)) := by
  refine Measurable.of_eval fun i => ?_
  exact (Finset.measurable_fun_sum _ fun t _ => hx.eval.mul (hY.eval_matrix (i := t) (j := i))).div
    (Finset.measurable_fun_sum _ fun _ _ => hx.eval.pow_const 2)

theorem identifiableTerminalObservedLoading_measurable {d : ℕ} (T m : ℕ) (A : Fin (2+d) → ℝ) :
    Measurable (identifiableTerminalObservedLoading T m A) :=
  rawOLS_measurable (identifiableTerminalMixedPanel_measurable A _) (identifiableTerminalPanelObserved_measurable d T)

theorem identifiableFullPanelOLS_measurable {d T : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ) :
    Measurable (identifiableFullPanelOLS (T := T) m A) := by
  apply Measurable.of_eval_matrix
  intro t j
  exact (identifiableTerminalMixedPanel_measurable (T := T) A (identifiableFullLatentLoading d m)).eval_matrix.sub
    ((identifiableTerminalPanelObserved_measurable d T).eval.mul
      (identifiableTerminalObservedLoading_measurable T m A).eval)

theorem identifiableFullPanelExtracted_measurable {d T : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    {g : IdentifiableFullPanelPath d → Fin (2+d) → ℝ} {f : IdentifiableFullPanelPath d → Fin T → ℝ}
    (hg : Measurable g) (hf : Measurable f) :
    Measurable (fun w => identifiableFullPanelExtracted m A (g w) (f w) w) :=
  Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    (identifiableFullPanelOLS_measurable (T := T) m A).eval_matrix.sub (hf.eval.mul hg.eval)

private theorem variance_joint_measurable {θ : Ω → MarginalQmlParam} {x : Ω → ℕ → ℝ}
    (hθ : Measurable θ) (hx : ∀ t, Measurable (fun w => x w t)) (n : ℕ) :
    Measurable (fun w => marginalQmlVariance (θ w) (x w) n) := by
  have hv := measurable_subtype_coe.comp hθ
  induction n with
  | zero => exact measurable_const
  | succ n ih =>
    exact (hv.fst.add (hv.snd.fst.mul ((hx n).pow_const 2))).add (hv.snd.snd.mul ih)

private theorem soft_joint_measurable {l z : Ω → ℝ} (hl : Measurable l) (hz : Measurable z) :
    Measurable (fun w => softThreshold (l w) (z w)) :=
  Measurable.ite (measurableSet_lt hz hl.neg) (hz.add hl)
    (Measurable.ite (measurableSet_lt hl hz) (hz.sub hl) measurable_const)

/-- Standard deviations, standardized shocks and all thresholded target entries
are measurable for data-dependent marginal fits and threshold multipliers. -/
theorem extractedResidualInputs_measurable {d n : ℕ}
    {θ : Ω → Fin d → MarginalQmlParam} {x : Ω → Fin n → Fin d → ℝ} {c rate : Ω → ℝ}
    (hθ : Measurable θ) (hx : Measurable x) (hc : Measurable c) (hrate : Measurable rate) :
    let g (w : Ω) := initializedResidualGarchInput (θ w) (finiteResidualPairPath (x w))
    (∀ k i, Measurable (fun w => (g w).stdev k i)) ∧
      (∀ k i, Measurable (fun w => standardizedMarginalShock (g w) k i)) ∧
      (∀ i j, Measurable (fun w => standardizedResidualTarget (g w) n (c w) (rate w) i j)) := by
  let g (w : Ω) := initializedResidualGarchInput (θ w) (finiteResidualPairPath (x w))
  have hX (k : ℤ) (i : Fin d) : Measurable (fun w => finiteResidualPairPath (x w) k i) := by
    unfold finiteResidualPairPath
    split
    · exact hx.eval.eval
    · exact measurable_const
  have hSD (k : ℤ) (i : Fin d) : Measurable (fun w => (g w).stdev k i) := by
    refine Real.continuous_sqrt.measurable.comp ?_
    change Measurable (fun w => if 0 < k then marginalQmlVariance (θ w i)
      (fun j : ℕ => finiteResidualPairPath (x w) ((j : ℤ)+1) i) (k-1).toNat else 1)
    split
    · exact variance_joint_measurable hθ.eval (fun j => hX ((j : ℤ)+1) i) _
    · exact measurable_const
  have hZ (k : ℤ) (i : Fin d) : Measurable (fun w => standardizedMarginalShock (g w) k i) := by
    refine Measurable.div ?_ (hSD k i)
    change Measurable (fun w => if 0 < k then finiteResidualPairPath (x w) k i else 0)
    split
    · exact hX k i
    · exact measurable_const
  have hSample (s : Fin n) (i : Fin d) : Measurable (fun w => standardizedShockSample (g w) n s i) :=
    hZ _ i
  have hGram (i j : Fin d) : Measurable (fun w => standardizedShockTarget (g w) n i j) := by
    simp only [standardizedShockTarget_entry]
    exact measurable_const.mul (Finset.measurable_fun_sum _ fun s _ => (hSample s i).mul (hSample s j))
  have hTar (i j : Fin d) : Measurable (fun w => standardizedResidualTarget (g w) n (c w) (rate w) i j) := by
    by_cases hi : i = j
    · subst j
      simpa only [standardizedResidualTarget_diagonal] using hGram i i
    · simp only [standardizedResidualTarget,thresholdedResidualTarget,offDiagonalThreshold,Matrix.of_apply,
        ite_eq_right hi,residualThresholdLevels]
      exact soft_joint_measurable ((hc.mul hrate).mul (Real.continuous_sqrt.measurable.comp
        (measurable_const.mul (Finset.measurable_fun_sum _ fun s _ =>
          (((hSample s i).mul (hSample s j)).sub (hGram i j)).pow_const 2)))) (hGram i j)
  exact ⟨hSD,hZ,hTar⟩

/-- All coefficients, margins and the threshold may be estimated from the same sample. -/
theorem extractedResidualBlockCovariance_measurable {d n : ℕ}
    {θ : Ω → Fin d → MarginalQmlParam} {x : Ω → Fin n → Fin d → ℝ} {c rate a b : Ω → ℝ}
    (hθ : Measurable θ) (hx : Measurable x) (hc : Measurable c) (hrate : Measurable rate)
    (ha : Measurable a) (hb : Measurable b) (t : ℕ) :
    Measurable (fun w => (extractedResidualBlockWithCoefficients (θ w) (x w) (c w) (rate w) (a w) (b w)).covariance t) := by
  let g (w : Ω) := initializedResidualGarchInput (θ w) (finiteResidualPairPath (x w))
  let U (w : Ω) := extractedResidualBlockWithCoefficients (θ w) (x w) (c w) (rate w) (a w) (b w)
  obtain ⟨hSD,hZ,hTar⟩ := extractedResidualInputs_measurable hθ hx hc hrate
  have hRaw (k : ℕ) (i j : Fin d) : Measurable (fun w => rawState (U w).inputs k i j) := by
    induction k with
    | zero => exact measurable_const
    | succ k ih =>
      exact ((((measurable_const.sub ha).sub hb).mul (hTar i j)).add
        (ha.mul ((hZ (k : ℤ) i).mul (hZ k j)))).add (hb.mul ih)
  have hScale (i j : Fin d) : Measurable (fun w => diagonalScale ((g w).stdev t) (rawState (U w).inputs t) i j) := by
    rw [show (fun w => diagonalScale ((g w).stdev t) (rawState (U w).inputs t) i j) =
      (fun w => if i = j then (g w).stdev t i / Real.sqrt (rawState (U w).inputs t i i) else 0) from rfl]
    split
    · exact (hSD _ i).div (Real.continuous_sqrt.measurable.comp (hRaw t i i))
    · exact measurable_const
  apply Measurable.of_eval_matrix
  intro i j
  change Measurable (fun w => (diagonalScale ((g w).stdev t) (rawState (U w).inputs t) *
    rawState (U w).inputs t * diagonalScale ((g w).stdev t) (rawState (U w).inputs t)) i j)
  simp only [Matrix.mul_apply]
  exact Finset.measurable_fun_sum _ fun k _ =>
    (Finset.measurable_fun_sum _ fun l _ => (hScale i l).mul (hRaw t l k)).mul (hScale k j)

private theorem scalarEpoet_measurable {p : ℕ} {A B : Ω → Fin p → ℝ}
    {v : Ω → ℝ} {F : Ω → Matrix (Fin 1) (Fin 1) ℝ} {E : Ω → Matrix (Fin p) (Fin p) ℝ}
    (hA : Measurable A) (hB : Measurable B) (hv : Measurable v) (hF : Measurable F) (hE : Measurable E) :
    Measurable (fun w => epoetCovariance (scalarLoadingColumn (A w)) (scalarLoadingColumn (B w))
      (v w • 1) (F w) (E w)) := by
  have hG : Measurable (fun w => scalarLoadingColumn (A w)) := Measurable.of_eval_matrix _ fun _ _ => hA.eval
  have hL : Measurable (fun w => scalarLoadingColumn (B w)) := Measurable.of_eval_matrix _ fun _ _ => hB.eval
  have hV : Measurable (fun w => v w • (1 : Matrix (Fin 1) (Fin 1) ℝ)) :=
    Measurable.of_eval_matrix _ fun _ _ => hv.mul measurable_const
  have hX := matrix_mul_measurable _ _ (matrix_mul_measurable _ _ hG hV) (matrix_transpose_measurable _ hG)
  have hY := matrix_mul_measurable _ _ (matrix_mul_measurable _ _ hL hF) (matrix_transpose_measurable _ hL)
  exact Measurable.of_eval_matrix _ fun _ _ => (hX.eval_matrix.add hY.eval_matrix).add hE.eval_matrix

theorem identifiableTerminalPanelEstimate_measurable {d T : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    {g : IdentifiableFullPanelPath d → Fin (2+d) → ℝ} {f : IdentifiableFullPanelPath d → Fin T → ℝ}
    {θ : IdentifiableFullPanelPath d → Fin (2+d) → MarginalQmlParam}
    {obs : IdentifiableFullPanelPath d → MarginalQmlParam}
    {F : IdentifiableFullPanelPath d → Matrix (Fin 1) (Fin 1) ℝ}
    {c rate a b : IdentifiableFullPanelPath d → ℝ}
    (hg : Measurable g) (hf : Measurable f) (hθ : Measurable θ) (ho : Measurable obs)
    (hF : Measurable F) (hc : Measurable c) (hrate : Measurable rate) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun w => identifiableTerminalPanelEstimate m A (g w) (f w) w
      (θ w) (obs w) (F w) (c w) (rate w) (a w) (b w)) := by
  have hv : Measurable (fun w => marginalQmlVariance (obs w) (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) T) := variance_joint_measurable ho
    (fun j => (identifiableFactor_measurable 0 _).comp (measurable_snd.prodMk measurable_fst.fst.snd)) T
  have hE := extractedResidualBlockCovariance_measurable hθ (identifiableFullPanelExtracted_measurable m A hg hf)
    hc hrate ha hb (T+1)
  exact scalarEpoet_measurable (identifiableTerminalObservedLoading_measurable T m A) hg hv hF hE

theorem identifiableTerminalConditionalCovariance_measurable {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ) :
    Measurable (identifiableTerminalConditionalCovariance A B T) := by
  let μ := identifiableFullPanelLaw d
  have hf (f : IdentifiableFullPanelPath d → ℝ) : Measurable (μ[f | identifiableTerminalObservedPast A B T]) :=
    stronglyMeasurable_condExp.measurable.mono (identifiableTerminalObservedPast_le A B T) le_rfl
  exact Measurable.of_eval_matrix _ fun _ _ => (hf _).sub ((hf _).mul (hf _))

theorem identifiableTerminalFiniteCovariance_measurable {d : ℕ} (A B : Fin (2+d) → ℝ) (T : ℕ) :
    Measurable (identifiableTerminalFiniteCovariance A B T) := by
  let μ := identifiableFullPanelLaw d
  have hf (f : IdentifiableFullPanelPath d → ℝ) : Measurable (μ[f | identifiableTerminalFinitePast A B T]) :=
    stronglyMeasurable_condExp.measurable.mono
      ((identifiableTerminalFinitePast_le A B T).trans (identifiableTerminalObservedPast_le A B T)) le_rfl
  exact Measurable.of_eval_matrix _ fun _ _ => (hf _).sub ((hf _).mul (hf _))

theorem terminalExampleSofar_measurable (n : ℕ) : Measurable (terminalExampleSofar n) :=
  (terminalSampleSofar_measurable n _).comp (identifiableFullPanelOLS_measurable _ _)

theorem terminalExampleResiduals_measurable (n : ℕ) : Measurable (terminalExampleResiduals n) :=
  identifiableFullPanelExtracted_measurable _ _
    (terminalExampleSofar_measurable n).fst (terminalExampleSofar_measurable n).snd

/-- The exact information in the observed factor and return panel at dates 1 through n. -/
abbrev terminalExampleDataField (n : ℕ) : MeasurableSpace (TerminalExamplePath n) :=
  identifiableTerminalFinitePast (identifiableGrowthObservedLoading n)
    (identifiableFullLatentLoading (identifiableGrowthD n) (identifiableGrowthM n)) n

theorem terminalExampleDataField_le (n : ℕ) :
    terminalExampleDataField n ≤ (inferInstance : MeasurableSpace (TerminalExamplePath n)) :=
  (identifiableTerminalFinitePast_le _ _ n).trans (identifiableTerminalObservedPast_le _ _ n)

private theorem terminalExampleData_finite_measurable (n : ℕ) :
    Measurable[terminalExampleDataField n] (fun w : TerminalExamplePath n =>
      (identifiablePanelObserved (T := n) w, identifiableMixedPanel (fullBiasMixedNoisePanel n)
        (identifiableGrowthObservedLoading n) (identifiableFullLatentLoading (identifiableGrowthD n)
          (identifiableGrowthM n)) w)) := by
  rw [terminalExampleDataField,identifiableTerminalFinitePast_sample]
  exact Measurable.of_comap_le le_rfl

private theorem terminalExampleOLS_finite_measurable (n : ℕ) :
    Measurable[terminalExampleDataField n] (identifiableFullPanelOLS (T := n) (identifiableGrowthM n)
      (identifiableGrowthObservedLoading n)) := by
  let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
  have h := terminalExampleData_finite_measurable n
  have hL := rawOLS_measurable h.snd h.fst
  exact Measurable.of_eval_matrix _ fun _ _ => h.snd.eval_matrix.sub (h.fst.eval.mul hL.eval)

theorem terminalExampleSofar_finite_measurable (n : ℕ) : Measurable[terminalExampleDataField n] (terminalExampleSofar n) :=
  (terminalSampleSofar_measurable n _).comp (terminalExampleOLS_finite_measurable n)

theorem terminalExampleResiduals_finite_measurable (n : ℕ) :
    Measurable[terminalExampleDataField n] (terminalExampleResiduals n) := by
  let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
  have hU := terminalExampleOLS_finite_measurable n
  have hs := terminalExampleSofar_finite_measurable n
  exact Measurable.of_eval fun _ => Measurable.of_eval fun _ =>
    hU.eval_matrix.sub (hs.snd.eval.mul hs.fst.eval)

theorem terminalSampleFactorCovariance_measurable (n : ℕ) : Measurable (@terminalSampleFactorCovariance n) := by
  have hv : Measurable (fun score : Fin n → ℝ => marginalQmlVariance (terminalSampleMarginal n score)
      (fun t => if h : t < n then score ⟨t,h⟩ else 0) n) := by
    apply variance_joint_measurable (terminalSampleMarginal_measurable n)
    intro t
    split
    · exact measurable_pi_apply _
    · exact measurable_const
  exact Measurable.of_eval_matrix _ fun _ _ => hv.mul measurable_const

theorem terminalExampleForecast_measurable (n : ℕ) {C a b : TerminalExamplePath n → ℝ}
    (hC : Measurable C) (ha : Measurable a) (hb : Measurable b) :
    Measurable (fun w => terminalExampleForecast n w (C w) (a w) (b w)) := by
  have hs := terminalExampleSofar_measurable n
  have hx := terminalExampleResiduals_measurable n
  have hθ : Measurable (fun w => terminalPanelMargins (terminalExampleResiduals n w) fun _ => terminalSampleMarginal n) :=
    Measurable.of_eval fun _ => (terminalSampleMarginal_measurable n).comp
      (Measurable.of_eval fun _ => hx.eval.eval)
  exact identifiableTerminalPanelEstimate_measurable _ _ hs.fst hs.snd hθ
    ((terminalSampleMarginal_measurable n).comp (identifiableTerminalPanelObserved_measurable _ n))
    ((terminalSampleFactorCovariance_measurable n).comp hs.snd) hC measurable_const ha hb

/-- The entire forecast uses only dates 1 through n whenever the three
supplied tuning and correlation coefficients are selected from those dates. -/
theorem terminalExampleForecast_finite_measurable (n : ℕ) {C a b : TerminalExamplePath n → ℝ}
    (hC : Measurable[terminalExampleDataField n] C) (ha : Measurable[terminalExampleDataField n] a)
    (hb : Measurable[terminalExampleDataField n] b) :
    Measurable[terminalExampleDataField n] (fun w => terminalExampleForecast n w (C w) (a w) (b w)) := by
  let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
  have hD := terminalExampleData_finite_measurable n
  have hs := terminalExampleSofar_finite_measurable n
  have hx := terminalExampleResiduals_finite_measurable n
  have hθ : Measurable (fun w => terminalPanelMargins (terminalExampleResiduals n w) fun _ => terminalSampleMarginal n) :=
    Measurable.of_eval fun _ => (terminalSampleMarginal_measurable n).comp
      (Measurable.of_eval fun _ => hx.eval.eval)
  let obs (w : TerminalExamplePath n) := terminalSampleMarginal n (identifiablePanelObserved w)
  have hv : Measurable (fun w => marginalQmlVariance (obs w) (identifiableFactorQmlPath 0 (w.2,w.1.1.2)) n) := by
    simp_rw [identifiableTerminalObservedVariance_sample]
    refine variance_joint_measurable ((terminalSampleMarginal_measurable n).comp hD.fst) (fun j => ?_) n
    split
    · exact hD.fst.eval
    · exact measurable_const
  have hE := extractedResidualBlockCovariance_measurable hθ hx hC (measurable_const (a := terminalExampleRate n)) ha hb (n+1)
  exact scalarEpoet_measurable (rawOLS_measurable hD.snd hD.fst) hs.fst hv
    ((terminalSampleFactorCovariance_measurable n).comp hs.snd) hE

theorem terminalExampleTruth_measurable (n : ℕ) : Measurable (terminalExampleTruth n) :=
  identifiableTerminalConditionalCovariance_measurable _ _ n

theorem terminalExampleFiniteTruth_measurable (n : ℕ) : Measurable (terminalExampleFiniteTruth n) :=
  identifiableTerminalFiniteCovariance_measurable _ _ n

theorem terminalExampleFiniteTruth_finite_measurable (n : ℕ) :
    Measurable[terminalExampleDataField n] (terminalExampleFiniteTruth n) := by
  let μ := identifiableFullPanelLaw (identifiableGrowthD n)
  have h (f : TerminalExamplePath n → ℝ) : Measurable[terminalExampleDataField n] (μ[f | terminalExampleDataField n]) :=
    stronglyMeasurable_condExp.measurable
  let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
  exact Measurable.of_eval_matrix _ fun _ _ => (h _).sub ((h _).mul (h _))

/-- The tail in the inconsistency conclusion is an ambient measurable event
for any measurable same-sample threshold and correlation coefficients. -/
theorem terminalExampleErrorTail_measurableSet (n : ℕ) {C a b : TerminalExamplePath n → ℝ}
    (hC : Measurable C) (ha : Measurable a) (hb : Measurable b) (ε : ℝ) :
    MeasurableSet {w | ε ≤ ‖terminalExampleForecast n w (C w) (a w) (b w)-terminalExampleTruth n w‖} :=
  measurableSet_le measurable_const ((terminalExampleForecast_measurable n hC ha hb).sub
    (terminalExampleTruth_measurable n)).norm

theorem terminalExampleFiniteErrorTail_measurableSet (n : ℕ) {C a b : TerminalExamplePath n → ℝ}
    (hC : Measurable C) (ha : Measurable a) (hb : Measurable b) (ε : ℝ) :
    MeasurableSet {w | ε ≤ ‖terminalExampleForecast n w (C w) (a w) (b w)-terminalExampleFiniteTruth n w‖} :=
  measurableSet_le measurable_const ((terminalExampleForecast_measurable n hC ha hb).sub
    (terminalExampleFiniteTruth_measurable n)).norm

private theorem edgeEigenvalue_continuous {T N : ℕ} (i : Fin T) :
    Continuous (fun U : Matrix (Fin T) (Fin N) ℝ =>
      orderedMatrixEigenvalues (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian i) := by
  have hGram : Continuous (dccEdgeGram (T := T) (N := N)) := by
    unfold dccEdgeGram
    have hi : Continuous (fun U : Matrix (Fin T) (Fin N) ℝ => U) := continuous_id
    exact (hi.matrix_mul hi.matrix_transpose).const_smul (((max N T : ℕ) : ℝ)⁻¹)
  have hc := (Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp hGram
  apply continuous_iff_continuousAt.mpr
  intro U
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp (hc.continuousAt (x := U)) ε hε
  refine ⟨δ,hδ,fun V hV => lt_of_le_of_lt ?_ (hclose hV)⟩
  have hVU := orderedMatrixEigenvalues_sub_le_norm (dccEdgeGram V) (dccEdgeGram U)
    (dccEdgeGram_posSemidef V).isHermitian (dccEdgeGram_posSemidef U).isHermitian i
  have hUV := orderedMatrixEigenvalues_sub_le_norm (dccEdgeGram U) (dccEdgeGram V)
    (dccEdgeGram_posSemidef U).isHermitian (dccEdgeGram_posSemidef V).isHermitian i
  rw [map_sub] at hVU
  rw [map_sub,norm_sub_rev] at hUV
  rw [Real.dist_eq,dist_eq_norm]
  change |orderedMatrixEigenvalues (dccEdgeGram V) (dccEdgeGram_posSemidef V).isHermitian i -
    orderedMatrixEigenvalues (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian i| ≤
      ‖Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (dccEdgeGram V) -
        Matrix.toEuclideanCLM (n := Fin T) (𝕜 := ℝ) (dccEdgeGram U)‖
  exact abs_le.mpr ⟨by linarith only [hUV], hVU⟩

private theorem edgeRank_two_eq_one {T N : ℕ} (hT : 2 ≤ T)
    (U : Matrix (Fin T) (Fin N) ℝ) (δ : ℝ) :
    dccEdgeRank U 2 δ = 1 ↔ δ ≤ dccEdgeGap (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian ⟨0,by omega⟩ := by
  classical
  by_cases h : δ ≤ dccEdgeGap (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian ⟨0,by omega⟩
  · exact iff_of_true (dccEdgeRank_eq_one_of_separated_gaps U (dccEdgeGram U)
      (dccEdgeGram_posSemidef U).isHermitian hT (by decide : 1 < 2) (ε := 0) (by simp)
      (by simpa only [mul_zero,add_zero] using h) (fun i hi hk => by omega)).2 h
  · apply iff_of_false _ h
    have he : dccEdgeCandidates (dccEdgeGram U) (dccEdgeGram_posSemidef U).isHermitian 2 δ = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      simp only [dccEdgeCandidates,Finset.mem_filter,Finset.mem_univ,true_and] at hi
      have heq : i = ⟨0,by omega⟩ := Fin.ext (by have := hi.1; change i.val = 0; omega)
      exact h (heq ▸ hi.2)
    simp [dccEdgeRank,he]

/-- For cap two the initial value is already one. The selection event for all
iterations is therefore determined by the first window, ties included. -/
private theorem terminalSelectionFailure_measurableSet_of_OLS {d T : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    {M : MeasurableSpace (IdentifiableFullPanelPath d)} {g : IdentifiableFullPanelPath d → Fin (2+d) → ℝ}
    (h : Measurable[M] (identifiableFullPanelOLS (T := T) m A)) (hg : Measurable[M] g) :
    MeasurableSet[M] (identifiableTerminalSelectionFailure (T := T) m A g) := by
  let : MeasurableSpace (IdentifiableFullPanelPath d) := M
  let U := identifiableFullPanelOLS (T := T) m A
  have hU : Measurable U := h
  let failure := {w | dccEdgeCalibratedStep (U w) 2 1 ≠ some 1}
  have hEq : identifiableTerminalSelectionFailure (T := T) m A g = failure ∪ {w | g w = 0} := by
    ext w
    change ((∃ j, dccEdgeIterations (U w) 2 (j+1) ≠ some 1) ∨ g w = 0) ↔
      (dccEdgeCalibratedStep (U w) 2 1 ≠ some 1 ∨ g w = 0)
    apply or_congr_left
    constructor
    · rintro ⟨j,hj⟩ h1
      have hp : Function.IsFixedPt (fun q : Option ℕ => q.bind (dccEdgeCalibratedStep (U w) 2)) (some 1) := h1
      exact hj (hp.iterate (j+1))
    · exact fun h => ⟨0,h⟩
  rw [hEq]
  refine MeasurableSet.union ?_ (measurableSet_eq_fun hg measurable_const)
  by_cases hT : 1+5 ≤ T
  · let δ (w : IdentifiableFullPanelPath d) := dccEdgeCalibrationThreshold (1+1)
      (dccEdgeWindow (dccEdgeGram (U w)) (dccEdgeGram_posSemidef (U w)).isHermitian 1 hT)
    have heig (i : Fin T) : Measurable (fun w =>
        orderedMatrixEigenvalues (dccEdgeGram (U w)) (dccEdgeGram_posSemidef (U w)).isHermitian i) :=
      (edgeEigenvalue_continuous i).measurable.comp hU
    have hwin (i : Fin 5) : Measurable (fun w =>
        dccEdgeWindow (dccEdgeGram (U w)) (dccEdgeGram_posSemidef (U w)).isHermitian 1 hT i) :=
      heig _
    have hδ : Measurable δ := by
      unfold δ dccEdgeCalibrationThreshold
      refine measurable_const.mul (continuous_abs.measurable.comp ?_)
      exact (Finset.measurable_fun_sum _ fun i _ => measurable_const.mul
        ((hwin i).sub ((Finset.measurable_fun_sum _ fun z _ => hwin z).div measurable_const))).div measurable_const
    have hGap : Measurable (fun w => dccEdgeGap (dccEdgeGram (U w)) (dccEdgeGram_posSemidef (U w)).isHermitian
      ⟨0,by omega⟩) := (heig _).sub (heig _)
    have he : failure = {w | δ w ≤ dccEdgeGap (dccEdgeGram (U w)) (dccEdgeGram_posSemidef (U w)).isHermitian
      ⟨0,by omega⟩}ᶜ := by
      ext w
      simp only [failure,Set.mem_ofPred_eq,Set.mem_compl_iff,dccEdgeCalibratedStep,dite_eq_left hT,ne_eq,
        Option.some.injEq]
      exact not_congr (edgeRank_two_eq_one (by omega) (U w) (δ w))
    rw [he]
    exact (measurableSet_le hδ hGap).compl
  · have he : failure = Set.univ := by ext w; simp [failure,dccEdgeCalibratedStep,hT]
    rw [he]
    exact MeasurableSet.univ

theorem identifiableTerminalSelectionFailure_measurableSet {d T : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ)
    {g : IdentifiableFullPanelPath d → Fin (2+d) → ℝ} (hg : Measurable g) :
    MeasurableSet (identifiableTerminalSelectionFailure (T := T) m A g) :=
  terminalSelectionFailure_measurableSet_of_OLS m A (identifiableFullPanelOLS_measurable m A) hg

theorem terminalExampleSelectionFailure_measurableSet (n : ℕ) : MeasurableSet (terminalExampleSelectionFailure n) :=
  identifiableTerminalSelectionFailure_measurableSet _ _ (terminalExampleSofar_measurable n).fst

theorem terminalExampleSelectionFailure_finite_measurableSet (n : ℕ) :
    MeasurableSet[terminalExampleDataField n] (terminalExampleSelectionFailure n) :=
  terminalSelectionFailure_measurableSet_of_OLS _ _ (terminalExampleOLS_finite_measurable n) (terminalExampleSofar_finite_measurable n).fst

/-- Rank recovery and the fixed-date norm error jointly define an event in
the finite observation field used to form both sides of the forecast error. -/
theorem terminalExampleJointFiniteErrorTail_dataMeasurableSet (n : ℕ) {C a b : TerminalExamplePath n → ℝ}
    (hC : Measurable[terminalExampleDataField n] C) (ha : Measurable[terminalExampleDataField n] a)
    (hb : Measurable[terminalExampleDataField n] b) (ε : ℝ) :
    MeasurableSet[terminalExampleDataField n] {w | w ∉ terminalExampleSelectionFailure n ∧
      ε ≤ ‖terminalExampleForecast n w (C w) (a w) (b w)-terminalExampleFiniteTruth n w‖} := by
  let : MeasurableSpace (TerminalExamplePath n) := terminalExampleDataField n
  exact (terminalExampleSelectionFailure_finite_measurableSet n).compl.inter
    (measurableSet_le measurable_const ((terminalExampleForecast_finite_measurable n hC ha hb).sub
      (terminalExampleFiniteTruth_finite_measurable n)).norm)

theorem terminalExampleJointFiniteErrorTail_measurableSet (n : ℕ) {C a b : TerminalExamplePath n → ℝ}
    (hC : Measurable C) (ha : Measurable a) (hb : Measurable b) (ε : ℝ) :
    MeasurableSet {w | w ∉ terminalExampleSelectionFailure n ∧
      ε ≤ ‖terminalExampleForecast n w (C w) (a w) (b w)-terminalExampleFiniteTruth n w‖} :=
  (terminalExampleSelectionFailure_measurableSet n).compl.inter (terminalExampleFiniteErrorTail_measurableSet n hC ha hb ε)

theorem terminalExampleJointErrorTail_measurableSet (n : ℕ) {C a b : TerminalExamplePath n → ℝ}
    (hC : Measurable C) (ha : Measurable a) (hb : Measurable b) (ε : ℝ) :
    MeasurableSet {w | w ∉ terminalExampleSelectionFailure n ∧
      ε ≤ ‖terminalExampleForecast n w (C w) (a w) (b w)-terminalExampleTruth n w‖} :=
  (terminalExampleSelectionFailure_measurableSet n).compl.inter (terminalExampleErrorTail_measurableSet n hC ha hb ε)

end
end PoetFormal.DCC
