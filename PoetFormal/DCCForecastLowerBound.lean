import PoetFormal.DCCForecastRisk
import PoetFormal.DCCLocalAlternatives

/-! A two-point prediction lower bound with a data-dependent covariance target.
The predictor sees only the finite stationary sample. The target conditions on
the entire past, including the history before that sample. -/

open MeasureTheory
open scoped ENNReal BigOperators Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

private def observedHistory {N T : ℕ} (z : Fin T → SignState N) (k : ℕ) (i : Fin N) : ℝ :=
  if hk : k < T then signVector (z ⟨T-1-k, by omega⟩) i else 1

private theorem observedHistory_sq {N T : ℕ} (z : Fin T → SignState N) (k : ℕ) (i : Fin N) :
    (observedHistory z k i)^2 = 1 := by
  unfold observedHistory
  split <;> simp [signVector_sq]

private theorem observedHistory_copySample {N T : ℕ} (ω : SeedPath N) {k : ℕ} (hk : k < T) :
    observedHistory (copySample T ω) k = copyHistory ((T : ℤ)+1) ω k := by
  funext i
  simp only [observedHistory, dite_eq_left hk, copySample, copyHistory, copyCoordinate]
  congr 2
  omega

private def observedTarget {N M T : ℕ} (select : Fin M → Fin N)
    (a : CopyParameter) (z : Fin T → SignState N) : Matrix (Fin M) (Fin M) ℝ :=
  truncatedForecast (a : ℝ) (fun k i => observedHistory z k (select i)) T

private theorem observedTarget_copySample {N M : ℕ} (select : Fin M → Fin N)
    (T : ℕ) (a : CopyParameter) (ω : SeedPath N) :
    observedTarget select a (copySample T ω) =
      truncatedForecast (a : ℝ) (fun k i => copyHistory ((T : ℤ)+1) ω k (select i)) T := by
  unfold observedTarget truncatedForecast
  congr 2
  unfold truncatedResponse
  apply Finset.sum_congr rfl
  intro k hk
  exact congrArg (fun u : Fin N → ℝ => (1/4 : ℝ)^k • lagMatrix (u ∘ select))
    (observedHistory_copySample ω (Finset.mem_range.mp hk))

private theorem stationaryCopyForecast_submatrix {N M : ℕ} (select : Fin M → Fin N)
    (hselect : Function.Injective select) (a : CopyParameter) (t : ℤ) (ω : SeedPath N) :
    (stationaryCopyForecast a t ω).submatrix select select =
      fullHistoryForecast (a : ℝ) (fun k i => copyHistory t ω k (select i)) := by
  ext i j
  change fullHistoryForecast (a : ℝ) (copyHistory t ω) (select i) (select j) = _
  have hs (k : ℕ) (l : Fin N) : (copyHistory t ω k l)^2 = 1 := signVector_sq _ _
  rw [fullHistoryForecast_apply _ (copyHistory t ω) hs,
    fullHistoryForecast_apply _ (fun k l => copyHistory t ω k (select l))
      (fun k l => hs k (select l))]
  simp only [Matrix.one_apply,hselect.eq_iff]

private theorem truncationScale_le {T : ℕ} (hT : 20 ≤ T) :
    Real.sqrt T * (1/4 : ℝ)^T ≤ 1/6144 := by
  have hseq : (T : ℝ) * (1/4 : ℝ)^T ≤ 1/6144 := by
    induction T, hT using Nat.le_induction with
    | base => norm_num
    | succ k hk ih =>
      have hk' : (20 : ℝ) ≤ k := by exact_mod_cast hk
      rw [Nat.cast_succ, pow_succ]
      calc
        _ = (((k : ℝ)+1)/4) * (1/4 : ℝ)^k := by ring
        _ ≤ (k : ℝ) * (1/4 : ℝ)^k :=
          mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ _ := ih
  have hcast : (1 : ℝ) ≤ T := by exact_mod_cast (show 1 ≤ T by omega)
  have hs : Real.sqrt T ≤ T := by
    calc
      _ ≤ Real.sqrt ((T : ℝ)^2) := Real.sqrt_le_sqrt (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hcast) (Nat.cast_nonneg (α := ℝ) T)])
      _ = _ := Real.sqrt_sq (Nat.cast_nonneg T)
  exact (mul_le_mul_of_nonneg_right hs (by positivity)).trans hseq

private def separationThreshold (N T : ℕ) : ℝ := (N : ℝ) / (12288 * Real.sqrt T)

private theorem observedTarget_error_le {N M T : ℕ} (select : Fin M → Fin N)
    (hselect : Function.Injective select) (hN : 2 ≤ M) (hT : 400 ≤ T)
    (a : CopyParameter) (ω : SeedPath N) :
    ‖observedTarget select a (copySample T ω) -
        (stationaryCopyForecast a ((T : ℤ)+1) ω).submatrix select select‖ ≤
      separationThreshold M T := by
  rw [observedTarget_copySample,stationaryCopyForecast_submatrix select hselect]
  have ha0 : 0 ≤ (a : ℝ) := le_trans (by norm_num) a.property.1
  have ha1 : (a : ℝ) ≤ 1/4 := a.property.2
  have hN' : (2 : ℝ) ≤ M := by exact_mod_cast hN
  have hT' : (0 : ℝ) < T := Nat.cast_pos.mpr (by omega)
  have hscale : ((1/4 : ℝ)^T) ≤ (1/6144) / Real.sqrt T := by
    apply (le_div_iff₀ (Real.sqrt_pos.mpr hT')).2
    simpa only [mul_comm] using truncationScale_le (T := T) (by omega)
  calc
    _ ≤ |(a : ℝ)| * ((M : ℝ)+1) * (1/4 : ℝ)^T / (1-1/4) :=
      forecast_truncation_error _ _ _ (fun k i => signVector_sq _ _)
    _ ≤ ((M : ℝ)/2) * (1/4 : ℝ)^T := by
      rw [abs_of_nonneg ha0]
      have hl : (a : ℝ) * ((M : ℝ)+1) ≤ (1/4 : ℝ) * ((M : ℝ)+1) :=
        mul_le_mul_of_nonneg_right ha1 (by positivity)
      have hu := mul_le_mul_of_nonneg_right (hl.trans (show (1/4 : ℝ)*((M : ℝ)+1) ≤
        (3/4)*((M : ℝ)/2) by linarith)) (show 0 ≤ (1/4 : ℝ)^T by positivity)
      apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 1-1/4)).2
      convert hu using 1
      ring
    _ ≤ ((M : ℝ)/2) * ((1/6144) / Real.sqrt T) := mul_le_mul_of_nonneg_left hscale (by positivity)
    _ = _ := by unfold separationThreshold; ring

private def forecastFailure {N T : ℕ} (a : CopyParameter)
    (est : (Fin T → SignState N) → Matrix (Fin N) (Fin N) ℝ) : Set (SeedPath N) :=
  {ω | separationThreshold N T ≤ ‖est (copySample T ω) - stationaryCopyForecast a ((T : ℤ)+1) ω‖}

private def projectedFailure {N M T : ℕ} (select : Fin M → Fin N) (a : CopyParameter)
    (est : (Fin T → SignState N) → Matrix (Fin M) (Fin M) ℝ) : Set (SeedPath N) :=
  {ω | separationThreshold M T ≤ ‖est (copySample T ω) -
      (stationaryCopyForecast a ((T : ℤ)+1) ω).submatrix select select‖}

/-- The same pair of local alternatives gives a lower bound for every estimator
of a principal block, even when all coordinates of the sample are available. -/
theorem stationaryCopyProjected_twoPoint_sum {N M T : ℕ} (select : Fin M → Fin N)
    (hselect : Function.Injective select) (hM : 2 ≤ M) (hT : 400 ≤ T)
    (est : (Fin T → SignState N) → Matrix (Fin M) (Fin M) ℝ) :
    let a₀ := lowerBoundCenter
    let a₁ := lowerBoundAlternative T (by omega)
    (7/8 : ℝ) ≤ (stationaryCopyLaw N a₀).real
      {ω | (M : ℝ) / (12288 * Real.sqrt T) ≤ ‖est (copySample T ω) -
        (stationaryCopyForecast a₀ ((T : ℤ)+1) ω).submatrix select select‖} +
      (stationaryCopyLaw N a₁).real
      {ω | (M : ℝ) / (12288 * Real.sqrt T) ≤ ‖est (copySample T ω) -
        (stationaryCopyForecast a₁ ((T : ℤ)+1) ω).submatrix select select‖} := by
  let a₀ := lowerBoundCenter
  let a₁ := lowerBoundAlternative T (by omega)
  let c := separationThreshold M T
  let E : Set (Fin T → SignState N) := {z | 2*c ≤ ‖est z - observedTarget select a₀ z‖}
  have hE : MeasurableSet E := (Set.to_countable _).measurableSet
  have hsep (z : Fin T → SignState N) : 4*c ≤ ‖observedTarget select a₁ z - observedTarget select a₀ z‖ := by
    have h := truncatedForecast_separation hM (show 0 < T by omega) (fun k i => observedHistory z k (select i))
      (fun i => observedHistory_sq z 0 (select i)) (a₀ : ℝ) (a₁ : ℝ)
    rw [lowerBoundAlternative_sub, abs_of_nonneg (by positivity)] at h
    change (1/1024 : ℝ) / Real.sqrt T * ((M : ℝ)/3) ≤ ‖observedTarget select a₁ z - observedTarget select a₀ z‖ at h
    calc
      _ = (1/1024 : ℝ) / Real.sqrt T * ((M : ℝ)/3) := by unfold c separationThreshold; ring
      _ ≤ _ := h
  have he₀ : copySample T ⁻¹' E ⊆ projectedFailure select a₀ est := by
    intro ω hω
    have hh : 2*c ≤ ‖est (copySample T ω) - observedTarget select a₀ (copySample T ω)‖ := hω
    have htri := norm_sub_le_norm_sub_add_norm_sub (est (copySample T ω))
      ((stationaryCopyForecast a₀ ((T : ℤ)+1) ω).submatrix select select) (observedTarget select a₀ (copySample T ω))
    rw [norm_sub_rev ((stationaryCopyForecast a₀ ((T : ℤ)+1) ω).submatrix select select) (observedTarget select a₀ (copySample T ω))] at htri
    have ht : ‖observedTarget select a₀ (copySample T ω) - (stationaryCopyForecast a₀ ((T : ℤ)+1) ω).submatrix select select‖ ≤ c :=
      observedTarget_error_le select hselect hM hT a₀ ω
    change c ≤ _
    linarith
  have he₁ : copySample T ⁻¹' Eᶜ ⊆ projectedFailure select a₁ est := by
    intro ω hω
    have hh : ‖est (copySample T ω) - observedTarget select a₀ (copySample T ω)‖ < 2*c :=
      lt_of_not_ge hω
    have htri := norm_sub_le_norm_sub_add_norm_sub (observedTarget select a₁ (copySample T ω))
      (est (copySample T ω)) (observedTarget select a₀ (copySample T ω))
    rw [norm_sub_rev (observedTarget select a₁ (copySample T ω)) (est (copySample T ω))] at htri
    have ht := norm_sub_le_norm_sub_add_norm_sub (est (copySample T ω))
      ((stationaryCopyForecast a₁ ((T : ℤ)+1) ω).submatrix select select) (observedTarget select a₁ (copySample T ω))
    rw [norm_sub_rev ((stationaryCopyForecast a₁ ((T : ℤ)+1) ω).submatrix select select) (observedTarget select a₁ (copySample T ω))] at ht
    have htail := observedTarget_error_le select hselect hM hT a₁ ω
    change _ ≤ _ at htail
    change c ≤ _
    linarith [hsep (copySample T ω)]
  have hmap (a : CopyParameter) {S : Set (Fin T → SignState N)} (hS : MeasurableSet S) :
      (stationaryCopySampleLaw N T a).real S = (stationaryCopyLaw N a).real (copySample T ⁻¹' S) := by
    rw [stationaryCopySampleLaw, measureReal_def, Measure.map_apply (copySample_measurable T) hS,
      measureReal_def]
  have hgap := stationaryCopySampleLaw_localAlternatives_eventGap_le hT hE
  have hproba := measureReal_mono (μ := stationaryCopyLaw N a₀) he₀
  have hprobb := measureReal_mono (μ := stationaryCopyLaw N a₁) he₁
  rw [← hmap a₀ hE] at hproba
  rw [← hmap a₁ hE.compl] at hprobb
  let μ₁ := stationaryCopySampleLaw N T a₁
  have : IsProbabilityMeasure μ₁ :=
    (Measure.isProbabilityMeasure_map_iff (copySample_measurable T).aemeasurable).2 inferInstance
  have hc : μ₁.real Eᶜ = 1 - μ₁.real E := by rw [measureReal_compl hE]; simp
  change μ₁.real Eᶜ ≤ _ at hprobb
  rw [hc] at hprobb
  have h := le_of_abs_le hgap
  change μ₁.real E - (stationaryCopySampleLaw N T a₀).real E ≤ 1/8 at h
  change (7/8 : ℝ) ≤ (stationaryCopyLaw N a₀).real (projectedFailure select a₀ est) +
    (stationaryCopyLaw N a₁).real (projectedFailure select a₁ est)
  linarith

/-- For any forecast, one of two close stationary DCC laws gives an error
of order N/√T with probability at least 1/4. -/
theorem stationaryCopyForecast_twoPoint_lower {N T : ℕ} (hN : 2 ≤ N) (hT : 400 ≤ T)
    (est : (Fin T → SignState N) → Matrix (Fin N) (Fin N) ℝ) :
    ∃ a : CopyParameter, (1/4 : ℝ) ≤ (stationaryCopyLaw N a).real
      {ω | (N : ℝ) / (12288 * Real.sqrt T) ≤
        ‖est (copySample T ω) - stationaryCopyForecast a ((T : ℤ)+1) ω‖} := by
  let a₀ := lowerBoundCenter
  let a₁ := lowerBoundAlternative T (by omega)
  have hs := stationaryCopyProjected_twoPoint_sum id Function.injective_id hN hT est
  simp only [Matrix.submatrix_id_id] at hs
  by_cases h : (1/4 : ℝ) ≤ (stationaryCopyLaw N a₀).real (forecastFailure a₀ est)
  · exact ⟨a₀,h⟩
  · refine ⟨a₁, ?_⟩
    change (1/4 : ℝ) ≤ (stationaryCopyLaw N a₁).real (forecastFailure a₁ est)
    change (7/8 : ℝ) ≤ (stationaryCopyLaw N a₀).real (forecastFailure a₀ est) +
      (stationaryCopyLaw N a₁).real (forecastFailure a₁ est) at hs
    linarith

/-- Expectation lower bound for arbitrary predictors on the observed sample. -/
theorem stationaryCopyForecast_expected_error_lower {N T : ℕ} (hN : 2 ≤ N) (hT : 400 ≤ T)
    (est : (Fin T → SignState N) → Matrix (Fin N) (Fin N) ℝ) :
    ∃ a : CopyParameter, ENNReal.ofReal ((N : ℝ) / (49152 * Real.sqrt T)) ≤
      ∫⁻ ω, ENNReal.ofReal
        ‖est (copySample T ω) - stationaryCopyForecast a ((T : ℤ)+1) ω‖ ∂stationaryCopyLaw N a := by
  obtain ⟨a, ha⟩ := stationaryCopyForecast_twoPoint_lower hN hT est
  refine ⟨a, ?_⟩
  let μ := stationaryCopyLaw N a
  let c := separationThreshold N T
  let E := forecastFailure a est
  let loss := fun ω => ‖est (copySample T ω) - stationaryCopyForecast a ((T : ℤ)+1) ω‖
  have hE : MeasurableSet E := by
    have hest : Measurable est := measurable_of_countable _
    have hloss : Measurable loss := by
      simpa only [loss, Pi.sub_apply, Function.comp_apply] using ((hest.comp (copySample_measurable T)).sub
        (stationaryCopyForecast_measurable a ((T : ℤ)+1))).norm
    exact measurableSet_le measurable_const hloss
  have hmass : ENNReal.ofReal (1/4 : ℝ) ≤ μ E := by
    change (1/4 : ℝ) ≤ (μ E).toReal at ha
    simpa only [ENNReal.ofReal_toReal (measure_ne_top μ E)] using ENNReal.ofReal_le_ofReal ha
  have hc : 0 ≤ c := by dsimp [c, separationThreshold]; positivity
  have hsmall : (N : ℝ) / (49152 * Real.sqrt T) = c * (1/4) := by
    dsimp [c, separationThreshold]
    ring
  calc
    _ = ENNReal.ofReal c * ENNReal.ofReal (1/4 : ℝ) := by rw [hsmall, ENNReal.ofReal_mul hc]
    _ ≤ ENNReal.ofReal c * μ E := by gcongr
    _ = ∫⁻ ω, E.indicator (fun _ => ENNReal.ofReal c) ω ∂μ :=
      (lintegral_indicator_const hE _).symm
    _ ≤ _ := by
      apply lintegral_mono
      intro ω
      by_cases h : ω ∈ E
      · rw [Set.indicator_of_mem h]
        exact ENNReal.ofReal_le_ofReal h
      · simp [Set.indicator_of_notMem h]

private theorem stationaryCopyForecast_norm_le {N : ℕ} (a : CopyParameter) (t : ℤ)
    (ω : SeedPath N) :
    ‖stationaryCopyForecast a t ω‖ ≤ ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ + ((N : ℝ)+1)/3 := by
  let f := fun k : ℕ => (1/4 : ℝ)^k • lagMatrix (copyHistory t ω k)
  let bound := fun k : ℕ => (1/4 : ℝ)^k * ((N : ℝ)+1)
  have hfb (k : ℕ) : ‖f k‖ ≤ bound k := by
    dsimp [f, bound]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (lagMatrix_opNorm_le _ (fun i => signVector_sq _ _))
      (by positivity)
  have hg := (summable_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)).mul_right
    ((N : ℝ)+1)
  have h := (norm_tsum_le_tsum_norm (f := f) (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfb hg)).trans
    (Summable.tsum_le_tsum hfb (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hfb hg) hg)
  have hsum : ‖∑' k, f k‖ ≤ (4/3 : ℝ)*((N : ℝ)+1) := by
    have hb : (∑' k, bound k) = (4/3 : ℝ)*((N : ℝ)+1) := by
      simp only [bound, tsum_mul_right]
      rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
      norm_num
    exact h.trans_eq hb
  have ha0 : 0 ≤ (a : ℝ) := le_trans (by norm_num) a.property.1
  have ha1 : (a : ℝ) ≤ 1/4 := a.property.2
  change ‖1 + (a : ℝ) • ∑' k, f k‖ ≤ _
  apply (norm_add_le _ _).trans
  apply add_le_add_right
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ha0]
  exact (mul_le_mul ha1 hsum (norm_nonneg _) (by norm_num)).trans_eq (by ring)

/-- Both the target and any estimator on the finite sign sample have integrable loss. -/
theorem stationaryCopyForecast_loss_integrable {N T : ℕ} (a : CopyParameter)
    (est : (Fin T → SignState N) → Matrix (Fin N) (Fin N) ℝ) :
    Integrable (fun ω => ‖est (copySample T ω) - stationaryCopyForecast a ((T : ℤ)+1) ω‖)
      (stationaryCopyLaw N a) := by
  classical
  let μ := stationaryCopyLaw N a
  let K := ∑ z : Fin T → SignState N, ‖est z‖
  let C := ‖(1 : Matrix (Fin N) (Fin N) ℝ)‖ + ((N : ℝ)+1)/3
  let loss := fun ω => ‖est (copySample T ω) - stationaryCopyForecast a ((T : ℤ)+1) ω‖
  have hest : Measurable est := measurable_of_countable _
  have hm : Measurable loss := by
    simpa only [loss, Pi.sub_apply, Function.comp_apply] using ((hest.comp (copySample_measurable T)).sub
      (stationaryCopyForecast_measurable a ((T : ℤ)+1))).norm
  refine (integrable_const (K+C)).mono' hm.aestronglyMeasurable (.of_forall fun ω => ?_)
  have hk : ‖est (copySample T ω)‖ ≤ K := Finset.single_le_sum (fun z _ => norm_nonneg (est z)) (Finset.mem_univ _)
  rw [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)]
  exact (norm_sub_le _ _).trans (add_le_add hk (stationaryCopyForecast_norm_le a _ ω))

private def resetPathForSample {N T : ℕ} (z : Fin T → SignState N) : SeedPath N :=
  fun t => (0, false, if h : 1 ≤ t ∧ t ≤ T then z ⟨(t-1).toNat, by omega⟩ else fun _ => false)

private theorem resetPathForSample_matches {N T : ℕ} (z : Fin T → SignState N)
    {t : ℤ} (h₀ : 1 ≤ t) (h₁ : t ≤ T) :
    copyPath t (resetPathForSample z) = z ⟨(t-1).toNat, by omega⟩ := by
  have h : 1 ≤ t ∧ t ≤ T := ⟨h₀, h₁⟩
  apply copyPath_eq_of_trace _ (n := 1) (d := 0)
  simp [traceSeeds, resetPathForSample, h]

/-- The upper and lower risk bounds quantify over predictors on the same
finite sample and use the same infinite-past conditional covariance target. -/
theorem stationaryCopyForecast_minimax_bounds {N T : ℕ} (hN : 2 ≤ N) (hT : 400 ≤ T) :
    (∀ est : (Fin T → SignState N) → Matrix (Fin N) (Fin N) ℝ,
      ∃ a : CopyParameter, (N : ℝ) / (49152 * Real.sqrt T) ≤
        ∫ ω, ‖est (copySample T ω) - stationaryCopyForecast a ((T : ℤ)+1) ω‖ ∂stationaryCopyLaw N a) ∧
    (∃ est : (Fin T → SignState N) → Matrix (Fin N) (Fin N) ℝ,
      ∀ a : CopyParameter,
        (∫ ω, ‖est (copySample T ω) - stationaryCopyForecast a ((T : ℤ)+1) ω‖ ∂stationaryCopyLaw N a) ≤
        7*((N : ℝ)+1) / Real.sqrt (T-1 : ℕ)) := by
  constructor
  · intro est
    obtain ⟨a, ha⟩ := stationaryCopyForecast_expected_error_lower hN hT est
    have hi := stationaryCopyForecast_loss_integrable a est
    rw [← ofReal_integral_eq_lintegral_ofReal hi (.of_forall fun ω => norm_nonneg _)] at ha
    exact ⟨a, (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun _ => norm_nonneg _)).mp ha⟩
  · obtain ⟨n, rfl⟩ : ∃ n, T = n+1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    let i : Fin N := ⟨0, by omega⟩
    let j : Fin N := ⟨1, by omega⟩
    have hij : i ≠ j := by intro h; have he := congrArg Fin.val h; change 0 = 1 at he; omega
    refine ⟨fun z => sampleCopyForecast i j n (resetPathForSample z), ?_⟩
    intro a
    have he (ω : SeedPath N) : sampleCopyForecast i j n (resetPathForSample (copySample (n+1) ω)) =
        sampleCopyForecast i j n ω := by
      apply sampleCopyForecast_depends_on_sample i j n
      intro t h₀ h₁
      have ht : t ≤ ((n+1 : ℕ) : ℤ) := by omega
      rw [resetPathForSample_matches (copySample (n+1) ω) h₀ ht]
      change copyPath ((((t-1).toNat : ℕ) : ℤ)+1) ω = copyPath t ω
      rw [show (((t-1).toNat : ℕ) : ℤ)+1 = t by omega]
    simp_rw [he, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one,
      show ∀ x : ℤ, x + 1 + 1 = x + 2 from fun x => by ring]
    exact sampleCopyForecast_expected_opNorm_error_le a hij (by omega)

end

end PoetFormal.DCC
