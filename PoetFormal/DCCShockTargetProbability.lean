import PoetFormal.DCCShockTarget
import PoetFormal.ProductUniformConcentration

/-! Apply dependent sample-product concentration to the actual shock target
of Fig. A.1. Fitting uses the same data, and its required error events are
retained in the failure probability. -/

open MeasureTheory
open scoped BigOperators ENNReal Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
variable {d p q : ℕ}

theorem trueShockTarget_error_eq (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℤ → Ω → E) (shock : Fin d → E → ℝ) (truth : Ω → MarginalGarchInputs d p q)
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ t, Measurable (Z t))
    (hu : ∀ i, Measurable (shock i)) {T : ℕ} (hT : 0 < T)
    (hAlign : ∀ ω (t : Fin T) i, standardizedShockSample (truth ω) T t i = shock i (Z (t : ℤ) ω))
    (ω : Ω) (i j : Fin d) :
    standardizedShockTarget (truth ω) T i j - processPopulationSecondMoment μ Z shock i j =
      sampleProductError μ Z shock shock T ω i j := by
  rw [sampleProductError_eq μ Z shock shock hs hZ hu hu hT,standardizedShockTarget_entry]
  simp only [hAlign,processPopulationSecondMoment,Matrix.of_apply,div_eq_mul_inv]
  rw [mul_comm ((T : ℝ)⁻¹)]

/-- Average squared fitting error in each coordinate of the standardized
path, using the same sample as the target. -/
def standardizedShockRowError (fit truth : MarginalGarchInputs d p q) (T : ℕ) (i : Fin d) : ℝ :=
  (∑ t : Fin T, (standardizedShockSample fit T t i-standardizedShockSample truth T t i)^2)/(T : ℝ)

/-- Noise from the oracle sample, the input fit, and population targeting
enter the margin against the true sparse DCC target. -/
def fittedShockTargetRadius (J w e bias : ℝ) : ℝ :=
  w + 2*Real.sqrt ((J+w)*e) + e + bias

theorem fittedShockTarget_entry_error_le (fit truth : MarginalGarchInputs d p q)
    {T : ℕ} (hT : 0 < T) (mean S : Matrix (Fin d) (Fin d) ℝ)
    {J w e bias : ℝ} (hJ : 0 ≤ J) (hw : 0 ≤ w) (he : 0 ≤ e)
    (hMean : ∀ i, mean i i ≤ J) (hBias : ∀ i j, |mean i j-S i j| ≤ bias)
    (hSample : ∀ i j, |standardizedShockTarget truth T i j-mean i j| ≤ w)
    (hFit : ∀ i, standardizedShockRowError fit truth T i ≤ e) (i j : Fin d) :
    |standardizedShockTarget fit T i j-S i j| ≤ fittedShockTargetRadius J w e bias := by
  have hV (i : Fin d) : (∑ t : Fin T, (standardizedShockSample truth T t i)^2)/(T : ℝ) ≤ J+w := by
    have heq : (∑ t : Fin T, (standardizedShockSample truth T t i)^2)/(T : ℝ) =
        standardizedShockTarget truth T i i := by
      rw [standardizedShockTarget_entry]
      simp only [pow_two,div_eq_mul_inv,mul_comm]
    rw [heq]
    linarith only [(abs_le.mp (hSample i i)).2,hMean i]
  have hFit' := standardizedShockTarget_entry_error_le fit truth hT (add_nonneg hJ hw) he hV hFit i j
  simp only [Matrix.sub_apply] at hFit'
  let a := standardizedShockTarget fit T i j
  let b := standardizedShockTarget truth T i j
  let c := mean i j
  let x := S i j
  calc
    |a-x| ≤ |a-b|+|b-x| := abs_sub_le _ _ _
    _ ≤ |a-b|+(|b-c|+|c-x|) := add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ (2*Real.sqrt ((J+w)*e)+e)+(w+bias) :=
      add_le_add hFit' (add_le_add (hSample i j) (hBias i j))
    _ = fittedShockTargetRadius J w e bias := by unfold fittedShockTargetRadius; ring

/-- Confidence bound for the original thresholded residual target, using
exponential mixing of the true standardized innovations. The remaining
events refer to the actual fitted GARCH shocks and the selected multiplier. -/
theorem standardizedResidualTarget_confidence_of_mixing (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Z : ℤ → Ω → E) (shock : Fin d → E → ℝ) (fit truth : Ω → MarginalGarchInputs d p q)
    (hs : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ t, Measurable (Z t))
    (hu : ∀ i, Measurable (shock i))
    {tailCt tailPow productPow mixCt mixPow : ℝ}
    (htailCt : 0 < tailCt) (hproductPow : 0 < productPow) (hpow : 2*productPow ≤ tailPow)
    (hmixCt : 0 < mixCt) (hmixPow : 0 < mixPow)
    (hTail : ∀ i t x, 0 < x → μ {ω | x < |shock i (Z t ω)|} ≤
      ENNReal.ofReal (Real.exp (-tailCt*x^tailPow)))
    (hMix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma Z 0) (Mixing.futureSigma Z k) ≤
      Real.exp (-mixCt*(k : ℝ)^mixPow))
    {T : ℕ} (hT : 0 < T) {y : ℝ} (hy : 1 ≤ y)
    (hsize : 2*(prefactorBlockLength mixCt mixPow (productTailCoefficient tailCt tailCt productPow) T y : ℝ)^
      (1+mixPow/productPow+mixPow) ≤ Real.sqrt T)
    (hAlign : ∀ ω (t : Fin T) i, standardizedShockSample (truth ω) T t i = shock i (Z (t : ℤ) ω))
    (S : Matrix (Fin d) (Fin d) ℝ) (C : Ω → ℝ) {c₀ c₁ rate L U J e bias power s : ℝ}
    (hc₀ : 0 ≤ c₀) (hrate : 0 ≤ rate) (hJ : 0 ≤ J) (he : 0 ≤ e) (hbias : 0 ≤ bias)
    (hpower : 0 ≤ power) (hpower₁ : power < 1) (hsparse : 0 ≤ s)
    (hSym : ∀ i j, S i j = S j i)
    (hSparse : ∀ i, ∑ j ∈ Finset.univ.erase i, sparsityWeight power (S i j) ≤ s)
    (hMean : ∀ i, processPopulationSecondMoment μ Z shock i i ≤ J)
    (hBias : ∀ i j, |processPopulationSecondMoment μ Z shock i j-S i j| ≤ bias)
    (hMargin : fittedShockTargetRadius J
      (productConfidenceScale tailCt tailCt productPow * outerGaussianRadius T y / T) e bias ≤
      c₀*rate*Real.sqrt L/2) :
    let w := productConfidenceScale tailCt tailCt productPow * outerGaussianRadius T y / T
    let δ := fittedShockTargetRadius J w e bias
    μ {ω | δ+3*((c₁*rate*Real.sqrt U)^(1-power)*s) <
        ‖standardizedResidualTarget (fit ω) T (C ω) rate-S‖} ≤
      (d : ℝ≥0∞)*d*ENNReal.ofReal (productConfidenceFailure tailCt tailCt productPow mixCt mixPow y) +
      μ {ω | ∃ i, e < standardizedShockRowError (fit ω) (truth ω) T i} +
      μ {ω | ∃ i j, i ≠ j ∧ (standardizedShockVariance (fit ω) T i j < L ∨
        U < standardizedShockVariance (fit ω) T i j)} +
      μ {ω | C ω < c₀ ∨ c₁ < C ω} := by
  dsimp only
  let w := productConfidenceScale tailCt tailCt productPow * outerGaussianRadius T y / T
  let δ := fittedShockTargetRadius J w e bias
  let A : Set Ω := {ω | ∃ i j, w < |sampleProductError μ Z shock shock T ω i j|}
  let B : Set Ω := {ω | ∃ i, e < standardizedShockRowError (fit ω) (truth ω) T i}
  let V : Set Ω := {ω | ∃ i j, i ≠ j ∧ (standardizedShockVariance (fit ω) T i j < L ∨
    U < standardizedShockVariance (fit ω) T i j)}
  let R : Set Ω := {ω | C ω < c₀ ∨ c₁ < C ω}
  have hw : 0 ≤ w := by
    have h := productConfidenceScale_pos tailCt tailCt productPow
    dsimp [w,outerGaussianRadius]
    positivity
  have hδ : 0 ≤ δ := by dsimp [δ,fittedShockTargetRadius]; positivity
  have hA : μ A ≤ (d : ℝ≥0∞)*d*
      ENNReal.ofReal (productConfidenceFailure tailCt tailCt productPow mixCt mixPow y) :=
    sampleProductError_uniform_confidence μ hs hZ hu hu htailCt htailCt hproductPow hpow hpow
      hmixCt hmixPow hTail hTail hMix hT hy hsize
  change μ {ω | δ+3*((c₁*rate*Real.sqrt U)^(1-power)*s) <
      ‖standardizedResidualTarget (fit ω) T (C ω) rate-S‖} ≤ _ + μ B + μ V + μ R
  refine (measure_mono (t := ((A ∪ B) ∪ V) ∪ R) ?_).trans
    ((measure_union_le _ _).trans (add_le_add
      ((measure_union_le _ _).trans (add_le_add
        ((measure_union_le _ _).trans (add_le_add hA le_rfl)) le_rfl)) le_rfl))
  intro ω hlarge
  by_contra hbad
  simp only [Set.mem_union, A,B,V,R,Set.mem_ofPred_eq,not_or,not_exists,not_and,not_lt] at hbad
  obtain ⟨⟨⟨hSample,hFit⟩,hVar⟩,hc⟩ := hbad
  have hTrue (i j : Fin d) : |standardizedShockTarget (truth ω) T i j -
      processPopulationSecondMoment μ Z shock i j| ≤ w := by
    rw [trueShockTarget_error_eq μ Z shock truth hs hZ hu hT hAlign]
    exact hSample i j
  have hMoment := fittedShockTarget_entry_error_le (fit ω) (truth ω) hT _ S
    hJ hw he hMean hBias hTrue hFit
  have hBound := standardizedResidualTarget_error_on_band (fit ω) T S
    hpower hpower₁ hsparse hc₀ hc.1 hc.2 hrate hδ hMargin hSym hSparse hMoment hVar
  exact (not_lt_of_ge hBound) hlarge

end
end PoetFormal.DCC
