import PoetFormal.DCCShockTargetProbability

/-! Control the empirical product-variance scale in (3.14) using fourth
moments of the actual standardization error. -/

open MeasureTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

variable {d p q : ℕ}

def standardizedShockFourthMoment (g : MarginalGarchInputs d p q) (T : ℕ) (i j : Fin d) : ℝ :=
  empiricalMoment (fun t => (standardizedShockSample g T t i)^2)
    (fun t => (standardizedShockSample g T t j)^2)

def standardizedShockRowFourthError (fit truth : MarginalGarchInputs d p q) (T : ℕ) (i : Fin d) : ℝ :=
  (∑ t : Fin T, (standardizedShockSample fit T t i-standardizedShockSample truth T t i)^4)/(T : ℝ)

theorem standardizedShockVariance_eq (g : MarginalGarchInputs d p q) {T : ℕ}
    (hT : 0 < T) (i j : Fin d) :
    standardizedShockVariance g T i j =
      standardizedShockFourthMoment g T i j - (standardizedShockTarget g T i j)^2 :=
  empiricalProductVariance_eq _ hT i j

/-- A fourth-power row error controls the mean square of the difference
of squared shocks. No uniform control over time is needed here. -/
theorem squared_shock_row_error_le {T : ℕ} (hT : 0 < T) (x delta : Fin T → ℝ) {J e : ℝ}
    (hJ : 0 ≤ J) (he : 0 ≤ e)
    (hx : (∑ t, (x t)^4)/(T : ℝ) ≤ J) (hd : (∑ t, (delta t)^4)/(T : ℝ) ≤ e) :
    (∑ t, ((x t+delta t)^2-(x t)^2)^2)/(T : ℝ) ≤ 8*Real.sqrt (J*e)+2*e := by
  have hCross := empirical_cross_bound hT (fun t => (x t)^2) (fun t => (delta t)^2)
    hJ he (by simpa only [← pow_mul, show 2*2 = 4 from rfl] using hx)
    (by simpa only [← pow_mul, show 2*2 = 4 from rfl] using hd)
  have hC : (∑ t, (x t)^2*(delta t)^2)/(T : ℝ) ≤ Real.sqrt (J*e) :=
    (le_abs_self _).trans hCross
  have hsum : (∑ t, ((x t+delta t)^2-(x t)^2)^2) ≤
      ∑ t, (8*((x t)^2*(delta t)^2)+2*(delta t)^4) := by
    apply Finset.sum_le_sum
    intro t _
    nlinarith only [sq_nonneg (2*x t*delta t-(delta t)^2)]
  calc
    _ ≤ (∑ t, (8*((x t)^2*(delta t)^2)+2*(delta t)^4))/(T : ℝ) :=
      div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)
    _ = 8*((∑ t, (x t)^2*(delta t)^2)/(T : ℝ))+2*((∑ t, (delta t)^4)/(T : ℝ)) := by
      simp only [Finset.sum_add_distrib,← Finset.mul_sum,add_div,mul_div_assoc]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hC (by norm_num))
      (mul_le_mul_of_nonneg_left hd (by norm_num))

/-- Fourth moment perturbation of the sample products in (3.14).
The required losses are row averages over the same fitted sample. -/
theorem standardizedShockFourthMoment_perturbation
    (fit truth : MarginalGarchInputs d p q) {T : ℕ} (hT : 0 < T)
    {J e : ℝ} (hJ : 0 ≤ J) (he : 0 ≤ e)
    (hTruth : ∀ i, standardizedShockFourthMoment truth T i i ≤ J)
    (hFit : ∀ i, standardizedShockRowFourthError fit truth T i ≤ e) (i j : Fin d) :
    let D := 8*Real.sqrt (J*e)+2*e
    |standardizedShockFourthMoment fit T i j-standardizedShockFourthMoment truth T i j| ≤
      2*Real.sqrt (J*D)+D := by
  dsimp only
  let U (a : Fin d) (t : Fin T) := (standardizedShockSample truth T t a)^2
  let V (a : Fin d) (t : Fin T) := (standardizedShockSample fit T t a)^2
  let D := 8*Real.sqrt (J*e)+2*e
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hU (a : Fin d) : (∑ t, (U a t)^2)/(T : ℝ) ≤ J := by
    simpa only [standardizedShockFourthMoment,empiricalMoment,U,pow_two] using hTruth a
  have hE (a : Fin d) : (∑ t, ((V-U) a t)^2)/(T : ℝ) ≤ D := by
    have hh := squared_shock_row_error_le hT (fun t => standardizedShockSample truth T t a)
      (fun t => standardizedShockSample fit T t a-standardizedShockSample truth T t a)
      hJ he (by simpa only [U,← pow_mul, show 2*2 = 4 from rfl] using hU a) (hFit a)
    have heq (t : Fin T) : standardizedShockSample truth T t a +
        (standardizedShockSample fit T t a - standardizedShockSample truth T t a) =
        standardizedShockSample fit T t a := by ring
    simpa only [V,U,Pi.sub_apply,heq] using hh
  have h := residual_secondMoment_bound hT (U i) (U j) ((V-U) i) ((V-U) j) hJ hD
    (hU i) (hU j) (hE i) (hE j)
  have hFn (a : Fin d) : U a + (V-U) a = V a := by ext t; simp
  rw [hFn i,hFn j] at h
  exact h

/-- The sample-variance error uses the fourth moment of fitting error
and oracle concentration for the second and fourth sample moments. -/
def fittedShockVarianceRadius (K a b e : ℝ) : ℝ :=
  let D := 8*Real.sqrt ((K+b)*e)+2*e
  2*Real.sqrt ((K+b)*D)+D+b+(2*K+1)*a

theorem fittedShockVariance_error_le (fit truth : MarginalGarchInputs d p q)
    {T : ℕ} (hT : 0 < T) (mean fourth : Matrix (Fin d) (Fin d) ℝ)
    {K a b e : ℝ} (hK : 0 ≤ K) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hFourthDiag : ∀ i, fourth i i ≤ K)
    (hFourth : ∀ i j, |standardizedShockFourthMoment truth T i j-fourth i j| ≤ b)
    (hFitFourth : ∀ i, standardizedShockRowFourthError fit truth T i ≤ e)
    (hMean : ∀ i j, |standardizedShockTarget fit T i j-mean i j| ≤ a)
    (hMeanPop : ∀ i j, |mean i j| ≤ K) (ha₁ : a ≤ 1) (i j : Fin d) :
    |standardizedShockVariance fit T i j-(fourth i j-(mean i j)^2)| ≤
      fittedShockVarianceRadius K a b e := by
  dsimp only [fittedShockVarianceRadius]
  have hTruth (k : Fin d) : standardizedShockFourthMoment truth T k k ≤ K+b := by
    linarith only [(abs_le.mp (hFourth k k)).2,hFourthDiag k]
  have h4 := standardizedShockFourthMoment_perturbation fit truth hT (add_nonneg hK hb) he
    hTruth hFitFourth i j
  have h2 := square_error_of_bounded_target hK ha ha₁ (hMeanPop i j) (hMean i j)
  rw [standardizedShockVariance_eq fit hT]
  have hsplit : standardizedShockFourthMoment fit T i j-(standardizedShockTarget fit T i j)^2 -
        (fourth i j-(mean i j)^2) =
      (standardizedShockFourthMoment fit T i j-fourth i j) -
        ((standardizedShockTarget fit T i j)^2-(mean i j)^2) := by ring
  rw [hsplit]
  refine (abs_sub _ _).trans (add_le_add ?_ h2)
  exact (abs_sub_le _ (standardizedShockFourthMoment truth T i j) _).trans
    (add_le_add h4 (hFourth i j))

/-- Derive the empirical threshold band from the population variance band
and the error events of the fitted and oracle shock paths. -/
theorem fittedResidualTarget_error_on_moment_events (fit truth : MarginalGarchInputs d p q)
    {T : ℕ} (hT : 0 < T) (mean fourth S : Matrix (Fin d) (Fin d) ℝ)
    {power C c₀ c₁ rate L U K w e₂ e₄ bias s : ℝ}
    (hpower : 0 ≤ power) (hpower₁ : power < 1) (hs : 0 ≤ s)
    (hK : 0 ≤ K) (hw : 0 ≤ w) (he₂ : 0 ≤ e₂) (he₄ : 0 ≤ e₄) (hbias : 0 ≤ bias)
    (hc₀ : 0 ≤ c₀) (hc : c₀ ≤ C) (hc₁ : C ≤ c₁) (hrate : 0 ≤ rate)
    (hSmall : fittedShockTargetRadius K w e₂ 0 ≤ 1)
    (hMargin : fittedShockTargetRadius K w e₂ bias ≤ c₀*rate*Real.sqrt L/2)
    (hSym : ∀ i j, S i j = S j i)
    (hSparse : ∀ i, ∑ j ∈ Finset.univ.erase i, sparsityWeight power (S i j) ≤ s)
    (hMean : ∀ i j, |mean i j| ≤ K)
    (hFourthDiag : ∀ i, fourth i i ≤ K)
    (hBias : ∀ i j, |mean i j-S i j| ≤ bias)
    (hPopVar : let Δ := fittedShockVarianceRadius K (fittedShockTargetRadius K w e₂ 0) w e₄
      ∀ i j, i ≠ j → L+Δ ≤ fourth i j-(mean i j)^2 ∧ fourth i j-(mean i j)^2 ≤ U-Δ)
    (hSecond : ∀ i j, |standardizedShockTarget truth T i j-mean i j| ≤ w)
    (hFourth : ∀ i j, |standardizedShockFourthMoment truth T i j-fourth i j| ≤ w)
    (hFit₂ : ∀ i, standardizedShockRowError fit truth T i ≤ e₂)
    (hFit₄ : ∀ i, standardizedShockRowFourthError fit truth T i ≤ e₄) :
    ‖standardizedResidualTarget fit T C rate-S‖ ≤
      fittedShockTargetRadius K w e₂ bias+3*((c₁*rate*Real.sqrt U)^(1-power)*s) := by
  have hm (i : Fin d) : mean i i ≤ K := (le_abs_self _).trans (hMean i i)
  have hPopMean := fittedShockTarget_entry_error_le fit truth hT mean mean hK hw he₂ hm
    (fun i j => by rw [sub_self,abs_zero]) hSecond hFit₂
  have hTarget := fittedShockTarget_entry_error_le fit truth hT mean S hK hw he₂ hm hBias hSecond hFit₂
  have hNonneg : 0 ≤ fittedShockTargetRadius K w e₂ 0 := by unfold fittedShockTargetRadius; positivity
  have hδ : 0 ≤ fittedShockTargetRadius K w e₂ bias := by unfold fittedShockTargetRadius; positivity
  apply standardizedResidualTarget_error_on_band fit T S hpower hpower₁ hs hc₀ hc hc₁ hrate
    hδ hMargin hSym hSparse hTarget
  intro i j hij
  have hv := fittedShockVariance_error_le fit truth hT mean fourth hK hNonneg hw he₄
    hFourthDiag hFourth hFit₄ hPopMean hMean hSmall i j
  obtain ⟨hlo,hhi⟩ := hPopVar i j hij
  constructor
  · linarith only [(abs_le.mp hv).1,hlo]
  · linarith only [(abs_le.mp hv).2,hhi]

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]

/-- Exponential-mixing bound for the oracle fourth moment of the true DCC
shocks, using the same paths and sample convention as the target. -/
theorem trueShockFourthMoment_confidence_of_mixing (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℤ → Ω → E) (shock : Fin d → E → ℝ) (truth : Ω → MarginalGarchInputs d p q)
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ t, Measurable (Z t)) (hu : ∀ i, Measurable (shock i))
    {c r p₄ a b : ℝ} (hc : 0 < c) (hp : 0 < p₄) (hr : 2*p₄ ≤ r/2)
    (ha : 0 < a) (hb : 0 < b)
    (hTail : ∀ i t x, 0 < x → μ {ω | x < |shock i (Z t ω)|} ≤ ENNReal.ofReal (Real.exp (-c*x^r)))
    (hMix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma Z 0) (Mixing.futureSigma Z k) ≤
      Real.exp (-a*(k : ℝ)^b))
    {T : ℕ} (hT : 0 < T) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2*(prefactorBlockLength a b (productTailCoefficient c c p₄) T y : ℝ)^
      (1+b/p₄+b) ≤ Real.sqrt T)
    (hAlign : ∀ ω (t : Fin T) i, standardizedShockSample (truth ω) T t i = shock i (Z (t : ℤ) ω)) :
    μ {ω | ∃ i j, productConfidenceScale c c p₄ * outerGaussianRadius T y / T <
      |standardizedShockFourthMoment (truth ω) T i j -
        processPopulationSecondMoment μ Z (fun i x => (shock i x)^2) i j|} ≤
      (d : ℝ≥0∞)*d*ENNReal.ofReal (productConfidenceFailure c c p₄ a b y) := by
  let u (i : Fin d) (x : E) := (shock i x)^2
  have hMeas (i : Fin d) : Measurable (u i) := (hu i).pow_const 2
  have hTail' (i : Fin d) (t : ℤ) (x : ℝ) (hx : 0 < x) :
      μ {ω | x < |u i (Z t ω)|} ≤ ENNReal.ofReal (Real.exp (-c*x^(r/2))) :=
    square_exp_tail (hTail i t) x hx
  have h := sampleProductError_uniform_confidence μ hs hZ hMeas hMeas hc hc hp hr hr ha hb
    hTail' hTail' hMix hT hy hsize
  have hEq (ω : Ω) (i j : Fin d) : standardizedShockFourthMoment (truth ω) T i j -
      processPopulationSecondMoment μ Z u i j = sampleProductError μ Z u u T ω i j := by
    rw [sampleProductError_eq μ Z u u hs hZ hMeas hMeas hT]
    simp only [standardizedShockFourthMoment,empiricalMoment,hAlign,processPopulationSecondMoment,Matrix.of_apply,u]
  simpa only [hEq,u] using h

/-- Confidence for the fitted and thresholded DCC residual target. The
remaining fit events involve only second and fourth row losses and the
selected threshold multiplier. There is no separate empirical variance
event and no need for the fitted path to be independent of the oracle path. -/
theorem standardizedResidualTarget_confidence_moments (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℤ → Ω → E) (shock : Fin d → E → ℝ) (fit truth : Ω → MarginalGarchInputs d p q)
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ t, Measurable (Z t)) (hu : ∀ i, Measurable (shock i))
    {c r p₄ a b : ℝ} (hc : 0 < c) (hp : 0 < p₄) (hr : 2*p₄ ≤ r/2)
    (ha : 0 < a) (hb : 0 < b)
    (hTail : ∀ i t x, 0 < x → μ {ω | x < |shock i (Z t ω)|} ≤ ENNReal.ofReal (Real.exp (-c*x^r)))
    (hMix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma Z 0) (Mixing.futureSigma Z k) ≤
      Real.exp (-a*(k : ℝ)^b))
    {T : ℕ} (hT : 0 < T) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2*(prefactorBlockLength a b (productTailCoefficient c c p₄) T y : ℝ)^
      (1+b/p₄+b) ≤ Real.sqrt T)
    (hAlign : ∀ ω (t : Fin T) i, standardizedShockSample (truth ω) T t i = shock i (Z (t : ℤ) ω))
    (S : Matrix (Fin d) (Fin d) ℝ) (C : Ω → ℝ) {c₀ c₁ rate L U K e₂ e₄ bias power s : ℝ}
    (hc₀ : 0 ≤ c₀) (hrate : 0 ≤ rate) (hK : 0 ≤ K) (he₂ : 0 ≤ e₂) (he₄ : 0 ≤ e₄) (hBias0 : 0 ≤ bias)
    (hpower : 0 ≤ power) (hpower₁ : power < 1) (hsparse : 0 ≤ s)
    (hSym : ∀ i j, S i j = S j i)
    (hSparse : ∀ i, ∑ j ∈ Finset.univ.erase i, sparsityWeight power (S i j) ≤ s)
    (hMean : ∀ i j, |processPopulationSecondMoment μ Z shock i j| ≤ K)
    (hDiag : ∀ i, processPopulationSecondMoment μ Z (fun j x => (shock j x)^2) i i ≤ K)
    (hBias : ∀ i j, |processPopulationSecondMoment μ Z shock i j-S i j| ≤ bias)
    (hSmall : fittedShockTargetRadius K
      (productConfidenceScale c c p₄ * outerGaussianRadius T y / T) e₂ 0 ≤ 1)
    (hMargin : fittedShockTargetRadius K
      (productConfidenceScale c c p₄ * outerGaussianRadius T y / T) e₂ bias ≤ c₀*rate*Real.sqrt L/2)
    (hPopVar : let w := productConfidenceScale c c p₄ * outerGaussianRadius T y / T
      let Δ := fittedShockVarianceRadius K (fittedShockTargetRadius K w e₂ 0) w e₄
      ∀ i j, i ≠ j →
        L+Δ ≤ processPopulationSecondMoment μ Z (fun k x => (shock k x)^2) i j -
          (processPopulationSecondMoment μ Z shock i j)^2 ∧
        processPopulationSecondMoment μ Z (fun k x => (shock k x)^2) i j -
          (processPopulationSecondMoment μ Z shock i j)^2 ≤ U-Δ) :
    let w := productConfidenceScale c c p₄ * outerGaussianRadius T y / T
    let δ := fittedShockTargetRadius K w e₂ bias
    μ {ω | δ+3*((c₁*rate*Real.sqrt U)^(1-power)*s) <
        ‖standardizedResidualTarget (fit ω) T (C ω) rate-S‖} ≤
      2*((d : ℝ≥0∞)*d*ENNReal.ofReal (productConfidenceFailure c c p₄ a b y)) +
      μ {ω | ∃ i, e₂ < standardizedShockRowError (fit ω) (truth ω) T i ∨
        e₄ < standardizedShockRowFourthError (fit ω) (truth ω) T i} +
      μ {ω | C ω < c₀ ∨ c₁ < C ω} := by
  dsimp only
  let w := productConfidenceScale c c p₄ * outerGaussianRadius T y / T
  let δ := fittedShockTargetRadius K w e₂ bias
  let M := processPopulationSecondMoment μ Z shock
  let F := processPopulationSecondMoment μ Z (fun k x => (shock k x)^2)
  let A : Set Ω := {ω | ∃ i j, w < |sampleProductError μ Z shock shock T ω i j|}
  let Q : Set Ω := {ω | ∃ i j, w < |standardizedShockFourthMoment (truth ω) T i j-F i j|}
  let B : Set Ω := {ω | ∃ i, e₂ < standardizedShockRowError (fit ω) (truth ω) T i ∨
    e₄ < standardizedShockRowFourthError (fit ω) (truth ω) T i}
  let R : Set Ω := {ω | C ω < c₀ ∨ c₁ < C ω}
  let prob := (d : ℝ≥0∞)*d*ENNReal.ofReal (productConfidenceFailure c c p₄ a b y)
  have hw : 0 ≤ w := by
    have h := productConfidenceScale_pos c c p₄
    dsimp [w,outerGaussianRadius]
    positivity
  have hr' : 2*p₄ ≤ r := by linarith
  have hA : μ A ≤ prob :=
    sampleProductError_uniform_confidence μ hs hZ hu hu hc hc hp hr' hr' ha hb hTail hTail hMix hT hy hsize
  have hQ : μ Q ≤ prob := trueShockFourthMoment_confidence_of_mixing μ Z shock truth
    hs hZ hu hc hp hr ha hb hTail hMix hT hy hsize hAlign
  change μ {ω | δ+3*((c₁*rate*Real.sqrt U)^(1-power)*s) <
      ‖standardizedResidualTarget (fit ω) T (C ω) rate-S‖} ≤ 2*prob + μ B + μ R
  rw [two_mul]
  refine (measure_mono (t := ((A ∪ Q) ∪ B) ∪ R) ?_).trans
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hA hQ)) le_rfl)) le_rfl))
  intro ω hlarge
  by_contra hbad
  simp only [Set.mem_union,A,Q,B,R,Set.mem_ofPred_eq,not_or,not_exists,not_lt] at hbad
  obtain ⟨⟨⟨hSample,hFourth⟩,hFit⟩,hC⟩ := hbad
  have hTrue (i j : Fin d) : |standardizedShockTarget (truth ω) T i j-M i j| ≤ w := by
    change |standardizedShockTarget (truth ω) T i j-processPopulationSecondMoment μ Z shock i j| ≤ w
    rw [trueShockTarget_error_eq μ Z shock truth hs hZ hu hT hAlign]
    exact hSample i j
  have hBound := fittedResidualTarget_error_on_moment_events (fit ω) (truth ω) hT M F S
    hpower hpower₁ hsparse hK hw he₂ he₄ hBias0 hc₀ hC.1 hC.2 hrate hSmall hMargin
    hSym hSparse hMean hDiag hBias hPopVar hTrue hFourth
    (fun i => (hFit i).1) (fun i => (hFit i).2)
  exact (not_lt_of_ge hBound) hlarge

end
end PoetFormal.DCC
