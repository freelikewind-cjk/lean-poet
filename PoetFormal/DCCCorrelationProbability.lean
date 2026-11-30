import PoetFormal.DCCCorrelationTransfer

/-! Probabilistic control of the actual two-stage sample criterion. This
does not require consistency of its correlation-coefficient optimizers. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

private def empiricalCorrelationTargetError (T : ℕ) (ω : SeedPath 3) : ℝ :=
  ‖standardizedShockTarget (biasGarchInput ω) T-biasDccTarget (425/3208)‖

private theorem empiricalCorrelationTargetError_tendsto :
    TendstoInMeasure biasPathLaw empiricalCorrelationTargetError atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  let K := 1088/(ε/2)^2
  have he : 0 < ε/2 := half_pos hε
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hLim : Tendsto (fun n : ℕ => K*(n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero] using hInv.const_mul K
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hLim
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have h := biasSampleTarget_opNorm_tail hn he
  refine ((measureReal_mono ?_ (measure_ne_top _ _)).trans h).trans_eq ?_
  · intro ω hω
    change ε ≤ |empiricalCorrelationTargetError n ω-0| at hω
    have hp : 0 ≤ empiricalCorrelationTargetError n ω := norm_nonneg _
    rw [sub_zero,abs_of_nonneg hp] at hω
    change ε/2 < empiricalCorrelationTargetError n ω
    linarith only [hω,hε]
  · unfold K
    ring

private theorem referenceTarget_error_le (T : ℕ) (ω : SeedPath 3)
    {C rate : ℝ} (hC : 0 ≤ C) (hr : 0 ≤ rate) :
    ‖standardizedResidualTarget (biasVaryingGarchInput ω) T C rate-biasDccTarget (425/3208)‖ ≤
      8*C*rate+empiricalCorrelationTargetError T ω := by
  rw [biasVaryingGarchInput_target_eq]
  rw [← sub_add_sub_cancel (standardizedResidualTarget (biasGarchInput ω) T C rate)
    (standardizedShockTarget (biasGarchInput ω) T) (biasDccTarget (425/3208))]
  exact (norm_add_le _ _).trans (add_le_add (biasResidualTarget_threshold_error_le T ω hC hr) le_rfl)

def biasConsistentCorrelationSampleBudget_under_map {Ω : Type*}
    (path : Ω → SeedPath 3) (parameters : ℕ → Ω → Fin 2 → MarginalQmlParam)
    (C : ℕ → Ω → ℝ) (rate : ℕ → ℝ) (n : ℕ) (ω : Ω) : ℝ :=
  let θ := parameters n ω
  biasCorrelationInputError θ (path ω) n (C n ω) (rate n)+(n : ℝ)⁻¹+biasFittedMarginalDistance θ

def biasConsistentCorrelationSampleBudget
    (parameters : ℕ → SeedPath 3 → Fin 2 → MarginalQmlParam)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) :=
  biasConsistentCorrelationSampleBudget_under_map id parameters C rate

def biasCorrelationSampleBudget (fit : BiasMarginalFit) (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) :=
  biasConsistentCorrelationSampleBudget (biasSampleFittedMarginalParameters fit) C rate

theorem biasConsistentCorrelationSampleBudget_tendsto_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    (parameters : ℕ → Ω → Fin 2 → MarginalQmlParam)
    (hY : TendstoInMeasure μ
      (fun n ω => biasFittedMarginalDistance (parameters n ω)) atTop (fun _ => 0))
    (C : ℕ → Ω → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) :
    TendstoInMeasure μ (biasConsistentCorrelationSampleBudget_under_map path parameters C rate)
      atTop (fun _ => 0) := by
  let Y (n : ℕ) (ω : Ω) := biasFittedMarginalDistance (parameters n ω)
  let E (n : ℕ) := 14337*(n : ℝ)⁻¹+14344*Cmax*rate n
  have hZ := tendstoInMeasure_pullback_zero hLaw empiricalCorrelationTargetError
    empiricalCorrelationTargetError_tendsto
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hE : Tendsto E atTop (𝓝 0) := by
    simpa only [E,mul_assoc,mul_zero,zero_add] using
      ((hInv.const_mul (14337 : ℝ)).add (hRate.const_mul (14344*Cmax)))
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  let δ := ε/(3*14337)
  let τ := ε/3
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hY' := tendstoInMeasure_iff_measureReal_norm.mp hY δ hδ
  have hZ' := tendstoInMeasure_iff_measureReal_norm.mp hZ τ hτ
  have hT := hY'.add hZ'
  rw [zero_add] at hT
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hT
  filter_upwards [hE (Iio_mem_nhds hτ)] with n hn
  refine (measureReal_mono ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  change ε ≤ |biasConsistentCorrelationSampleBudget_under_map path parameters C rate n ω-0| at hω
  let θ := parameters n ω
  have hY₀ : 0 ≤ Y n ω := biasFittedMarginalDistance_nonneg θ
  have hYn : 0 ≤ biasFittedMarginalDistance θ := hY₀
  have hNN : 0 ≤ biasConsistentCorrelationSampleBudget_under_map path parameters C rate n ω := by
    unfold biasConsistentCorrelationSampleBudget_under_map biasCorrelationInputError
    have hCc := (hC n ω).1
    have hrr := hr n
    positivity
  rw [sub_zero,abs_of_nonneg hNN] at hω
  change ω ∈ {ω | δ ≤ ‖Y n ω-0‖} ∪ {ω | τ ≤ ‖empiricalCorrelationTargetError n (path ω)-0‖}
  have hD := referenceTarget_error_le n (path ω) (hC n ω).1 (hr n)
  have hD' := mul_le_mul_of_nonneg_right (hC n ω).2 (hr n)
  have hApprox : biasConsistentCorrelationSampleBudget_under_map path parameters C rate n ω ≤
      E n+14337*Y n ω+empiricalCorrelationTargetError n (path ω) := by
    change 14336*((n : ℝ)⁻¹+Y n ω+C n ω*rate n)+
      ‖standardizedResidualTarget (biasVaryingGarchInput (path ω)) n (C n ω) (rate n)-biasDccTarget (425/3208)‖+
      (n : ℝ)⁻¹+Y n ω ≤ _
    unfold E
    linarith only [hD,hD']
  by_contra! hnot
  have hYsmall : Y n ω < δ := by
    have h := lt_of_not_ge (fun hh : δ ≤ ‖Y n ω-0‖ => hnot (Or.inl hh))
    simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg hY₀] using h
  have hZsmall : empiricalCorrelationTargetError n (path ω) < τ := by
    have h := lt_of_not_ge (fun hh : τ ≤ ‖empiricalCorrelationTargetError n (path ω)-0‖ => hnot (Or.inr hh))
    have hp : 0 ≤ empiricalCorrelationTargetError n (path ω) := norm_nonneg _
    simpa only [sub_zero,Real.norm_eq_abs,abs_of_nonneg hp] using h
  have hn' : E n < τ := hn
  dsimp only [τ,δ] at hn' hYsmall hZsmall
  linarith only [hω,hApprox,hn',hYsmall,hZsmall]

theorem biasConsistentCorrelationSampleBudget_tendsto
    (parameters : ℕ → SeedPath 3 → Fin 2 → MarginalQmlParam)
    (hY : TendstoInMeasure biasPathLaw
      (fun n ω => biasFittedMarginalDistance (parameters n ω)) atTop (fun _ => 0))
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) :
    TendstoInMeasure biasPathLaw (biasConsistentCorrelationSampleBudget parameters C rate)
      atTop (fun _ => 0) :=
  biasConsistentCorrelationSampleBudget_tendsto_under_map biasPathLaw id
    (MeasurePreserving.id biasPathLaw) parameters hY C rate hC hr hRate

theorem biasCorrelationSampleBudget_tendsto (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) :
    TendstoInMeasure biasPathLaw (biasCorrelationSampleBudget fit C rate) atTop (fun _ => 0) :=
  biasConsistentCorrelationSampleBudget_tendsto (biasSampleFittedMarginalParameters fit)
    (biasSampleFittedMarginalDistance_tendsto fit hMarginal) C rate hC hr hRate

set_option maxHeartbeats 600000 in
/-- With probability tending to one an exact joint optimizer exists, and
the actual initialized sample criterion is uniformly close to its initialized
reference criterion. The two criteria use the same admissible parameters. -/
theorem biasFittedCorrelationLoss_uniform_reference (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => biasPathLaw.real {ω |
      let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
      (¬ ∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) ∨
      ∃ p : CorrelationQmlParam, ε ≤ |L p-biasReferenceCorrelationLoss ω n p|}) atTop (𝓝 0) := by
  let R := correlationNormalizationConstant
  let K := 8397312*(R*43009+224)
  have hR : 0 ≤ R := correlationNormalizationConstant_nonneg
  have hK : 0 ≤ K := by dsimp only [K]; positivity
  let τ := min (1/8 : ℝ) (ε/(K+1))
  have hτ : 0 < τ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hTail := tendstoInMeasure_iff_measureReal_norm.mp
    (biasCorrelationSampleBudget_tendsto fit hMarginal C rate hC hr hRate) τ hτ
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hTail
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  let θ := biasSampleFittedMarginalParameters fit n ω
  let S := biasCorrelationSampleBudget fit C rate n ω
  let E := biasCorrelationInputError θ ω n (C n ω) (rate n)
  have hI : 0 ≤ (n : ℝ)⁻¹ := by positivity
  have hδ := biasFittedMarginalDistance_nonneg θ
  have hE : 0 ≤ E := by
    dsimp only [E,biasCorrelationInputError]
    have hm := mul_nonneg (hC n ω).1 (hr n)
    positivity
  have hEq : S = E+(n : ℝ)⁻¹+biasFittedMarginalDistance θ := rfl
  have hES : E ≤ S := by linarith only [hEq,hI,hδ]
  have hIS : (n : ℝ)⁻¹ ≤ S := by linarith only [hEq,hE,hδ]
  have hDS : (n : ℝ)⁻¹+biasFittedMarginalDistance θ ≤ S := by linarith only [hEq,hE]
  change τ ≤ |S-0|
  rw [sub_zero,abs_of_nonneg (hE.trans hES)]
  by_contra! hSmall
  have hGood : E ≤ 1/8 := hES.trans (hSmall.le.trans (min_le_left _ _))
  have hEx := biasFittedCorrelationLoss_exists_minimizer θ ω n (hC n ω).1 (hr n)
    ((biasFittedCorrelationTarget_error θ ω hn (hC n ω).1 (hr n)).trans hGood)
  rcases hω with hω | ⟨p,hω⟩
  · exact hω hEx
  have hA : E+43008*(n : ℝ)⁻¹ ≤ 43009*S := by linarith only [hES,hIS]
  have hClose := biasFittedCorrelationLoss_reference_error θ ω hn (hC n ω).1 (hr n) hGood p
  have hKBound : 8397312*(R*(E+43008*(n : ℝ)⁻¹)+224*((n : ℝ)⁻¹+biasFittedMarginalDistance θ)) ≤ K*S := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hA hR)
      (mul_le_mul_of_nonneg_left hDS (by norm_num))) (by norm_num)).trans_eq ?_
    unfold K
    ring
  have hKPos : 0 < K+1 := by positivity
  have hSmall' : S < ε/(K+1) := hSmall.trans_le (min_le_right _ _)
  have hProd : S*(K+1) < ε := (lt_div_iff₀ hKPos).mp hSmall'
  have hLe : ε ≤ K*S := hω.trans (hClose.trans hKBound)
  linarith only [hLe,hProd,hE.trans hES]

/-- An exact sample fit has asymptotically the same criterion value as an
exact optimum of the reference criterion. This does not presuppose a
limiting correlation parameter for the sample fit. -/
theorem biasFittedCorrelationOptimizer_reference_nearly_minimal (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (C : ℕ → SeedPath 3 → ℝ) (rate : ℕ → ℝ) {Cmax : ℝ}
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax) (hr : ∀ n, 0 ≤ rate n)
    (hRate : Tendsto rate atTop (𝓝 0))
    (select : ℕ → SeedPath 3 → CorrelationQmlParam)
    (hSelect : ∀ n ω,
      let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
      (∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) → ∀ q, L (select n ω) ≤ L q)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n : ℕ => biasPathLaw.real {ω |
      ∃ q : CorrelationQmlParam, ε ≤ biasReferenceCorrelationLoss ω n (select n ω)-
        biasReferenceCorrelationLoss ω n q}) atTop (𝓝 0) := by
  have h := biasFittedCorrelationLoss_uniform_reference fit hMarginal C rate hC hr hRate (half_pos hε)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_mono ?_ (measure_ne_top _ _)) h
  rintro ω ⟨q,hq⟩
  let L := biasFittedCorrelationLoss (biasSampleFittedMarginalParameters fit n ω) ω n (C n ω) (rate n)
  let U := biasReferenceCorrelationLoss ω n
  change (¬ ∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q) ∨ ∃ p : CorrelationQmlParam, ε/2 ≤ |L p-U p|
  by_cases hEx : ∃ p : CorrelationQmlParam, ∀ q, L p ≤ L q
  · right
    by_contra! hSmall
    have hMin : L (select n ω) ≤ L q := hSelect n ω hEx q
    have h₁ : -(ε/2) < L (select n ω)-U (select n ω) := (abs_lt.mp (hSmall (select n ω))).1
    have h₂ : L q-U q < ε/2 := (abs_lt.mp (hSmall q)).2
    change ε ≤ U (select n ω)-U q at hq
    linarith only [hMin,h₁,h₂,hq]
  · exact Or.inl hEx

end
end PoetFormal.DCC
