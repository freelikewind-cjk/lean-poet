import PoetFormal.DCCBiasFittedForecast

/-! A residual-only prediction result that fits the marginal variances from
the observed sample. The effective correlation weight is an explicit input. -/

open MeasureTheory Filter
open scoped Matrix Matrix.Norms.L2Operator Topology

namespace PoetFormal.DCC

noncomputable section

abbrev BiasMarginalFit := Fin 2 → (n : ℕ) → (Fin n → ℝ) → MarginalQmlParam

def biasSampleFittedMarginalParameters (fit : BiasMarginalFit) (n : ℕ) (ω : SeedPath 3) :
    Fin 2 → MarginalQmlParam :=
  fun i => fit i n (biasMarginalQmlSample i n ω)

theorem biasFittedMarginalDistance_tendsto_of_coordinatewise
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    (parameters : ℕ → Ω → Fin 2 → MarginalQmlParam)
    (hFit : ∀ i, TendstoInMeasure μ (fun n ω => parameters n ω i) atTop
      (fun _ => trueMarginalQmlParam)) :
    TendstoInMeasure μ
      (fun n ω => biasFittedMarginalDistance (parameters n ω)) atTop
      (fun _ => (0 : ℝ)) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  have h (i : Fin 2) := tendstoInMeasure_iff_measureReal_dist.mp
    (hFit i) ε hε
  have hsum := (h 0).add (h 1)
  rw [zero_add] at hsum
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) (Eventually.of_forall fun n => ?_) hsum
  let E (i : Fin 2) := {ω | ε ≤ dist (parameters n ω i) trueMarginalQmlParam}
  refine (measureReal_mono (s₂ := E 0 ∪ E 1) ?_ (measure_ne_top _ _)).trans (measureReal_union_le _ _)
  intro ω hω
  let θ := parameters n ω
  change ε ≤ ‖biasFittedMarginalDistance θ-0‖ at hω
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg (biasFittedMarginalDistance_nonneg θ)] at hω
  exact le_max_iff.mp hω

theorem biasSampleFittedMarginalDistance_tendsto (fit : BiasMarginalFit)
    (hFit : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n) :
    TendstoInMeasure biasPathLaw
      (fun n ω => biasFittedMarginalDistance (biasSampleFittedMarginalParameters fit n ω)) atTop
      (fun _ => (0 : ℝ)) :=
  biasFittedMarginalDistance_tendsto_of_coordinatewise (biasSampleFittedMarginalParameters fit)
    (fun i => biasMarginalQmlEstimator_tendsto i (fit i) (hFit i))

set_option maxHeartbeats 650000 in
theorem biasConsistentMarginalDccBlock_terminal_tendsto_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (path : Ω → SeedPath 3)
    (parameters : ℕ → Ω → Fin 2 → MarginalQmlParam)
    (hMarginal : TendstoInMeasure μ
      (fun n ω => biasFittedMarginalDistance (parameters n ω)) atTop (fun _ => 0))
    (a b C : ℕ → Ω → ℝ) (initial : ℕ → Ω → Matrix (Fin 2) (Fin 2) ℝ)
    (rate : ℕ → ℝ) {B Cmax : ℝ} (hB : B < 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3)
    (hInit : ∀ n ω i, 0 ≤ initial n ω i i) :
    TendstoInMeasure μ (fun n ω =>
      (biasSampleFittedDccBlock n (parameters n ω) (path ω)
        (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1)-
      (biasVaryingRefittedBlock n (path ω) (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1))
      atTop (fun _ => 0) := by
  let q := fittedDccPersistence B
  let K := fittedDccCovarianceConstant B
  let U (n : ℕ) := (n : ℝ)⁻¹+Cmax*rate n+(↑(n+1) : ℝ)*q^(n+1)+(1/2 : ℝ)^(n+1)
  have hK : 0 ≤ K := fittedDccCovarianceConstant_nonneg hB
  have hq₀ : 0 ≤ q := (fittedDccPersistence_pos B).le
  have hq₁ : q < 1 := fittedDccPersistence_lt_one hB
  have hInv : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hPow : Tendsto (fun n : ℕ => (↑(n+1) : ℝ)*q^(n+1)) atTop (𝓝 0) :=
    (tendsto_self_mul_const_pow_of_lt_one hq₀ hq₁).comp (tendsto_add_atTop_nat 1)
  have hExp : Tendsto (fun n : ℕ => (1/2 : ℝ)^(n+1)) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)).comp
      (tendsto_add_atTop_nat 1)
  have hU : Tendsto U atTop (𝓝 0) := by
    simpa only [U,mul_zero,zero_add] using ((hInv.add (hRate.const_mul Cmax)).add hPow).add hExp
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  let τ := ε/(2*(K+1))
  have hτ : 0 < τ := by dsimp only [τ]; positivity
  have hProd : K*(τ+τ) < ε := by
    have hp : 0 < K+1 := by linarith
    have hEq : (K+1)*(τ+τ) = ε := by
      dsimp only [τ]
      field_simp [hp.ne']
      ring
    linarith only [hEq,hτ]
  have hTail := tendstoInMeasure_iff_measureReal_norm.mp
    hMarginal τ hτ
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hTail
  filter_upwards [hU (Iio_mem_nhds hτ),eventually_gt_atTop (0 : ℕ)] with n hSmall hn
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  let θ := parameters n ω
  let d := biasSampleFittedDccBlock n θ (path ω) (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)
  let e := biasVaryingRefittedBlock n (path ω) (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)
  let δ := biasFittedMarginalDistance θ
  change ε ≤ ‖d.covariance (n+1)-e.covariance (n+1)-0‖ at hω
  rw [sub_zero] at hω
  change τ ≤ ‖δ-0‖
  rw [sub_zero,Real.norm_eq_abs,abs_of_nonneg (biasFittedMarginalDistance_nonneg θ)]
  have hSmall' : U n < τ := hSmall
  obtain ⟨ha,hb,hab,hbB,hN⟩ := hFit n ω
  have h := biasSampleFittedDccBlock_terminal_error θ (path ω) hn ha hb hab hbB hB (hC n ω).1 (hr n)
    (initial n ω) hN (hInit n ω)
  have hE : ‖d.covariance (n+1)-e.covariance (n+1)‖ ≤ K*(U n+δ) := by
    refine h.trans (mul_le_mul_of_nonneg_left ?_ hK)
    dsimp only [U,δ,q]
    linarith only [mul_le_mul_of_nonneg_right (hC n ω).2 (hr n)]
  by_contra! hδ
  have hMax : K*(U n+δ) ≤ K*(τ+τ) :=
    mul_le_mul_of_nonneg_left (add_le_add hSmall'.le hδ.le) hK
  exact (not_lt_of_ge (hω.trans (hE.trans hMax))) hProd

theorem biasConsistentMarginalDccBlock_terminal_tendsto
    (parameters : ℕ → SeedPath 3 → Fin 2 → MarginalQmlParam)
    (hMarginal : TendstoInMeasure biasPathLaw
      (fun n ω => biasFittedMarginalDistance (parameters n ω)) atTop (fun _ => 0))
    (a b C : ℕ → SeedPath 3 → ℝ) (initial : ℕ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (rate : ℕ → ℝ) {B Cmax : ℝ} (hB : B < 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3)
    (hInit : ∀ n ω i, 0 ≤ initial n ω i i) :
    TendstoInMeasure biasPathLaw (fun n ω =>
      (biasSampleFittedDccBlock n (parameters n ω) ω
        (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1)-
      (biasVaryingRefittedBlock n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1))
      atTop (fun _ => 0) :=
  biasConsistentMarginalDccBlock_terminal_tendsto_under_map biasPathLaw id
    parameters hMarginal a b C initial rate hB hr hRate hC hFit hInit

theorem biasSampleFittedDccBlock_terminal_tendsto (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (a b C : ℕ → SeedPath 3 → ℝ) (initial : ℕ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (rate : ℕ → ℝ) {B Cmax : ℝ} (hB : B < 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3)
    (hInit : ∀ n ω i, 0 ≤ initial n ω i i) :
    TendstoInMeasure biasPathLaw (fun n ω =>
      (biasSampleFittedDccBlock n (biasSampleFittedMarginalParameters fit n ω) ω
        (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1)-
      (biasVaryingRefittedBlock n ω (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1))
      atTop (fun _ => 0) :=
  biasConsistentMarginalDccBlock_terminal_tendsto (biasSampleFittedMarginalParameters fit)
    (biasSampleFittedMarginalDistance_tendsto fit hMarginal) a b C initial rate hB hr hRate hC hFit hInit

set_option maxHeartbeats 600000 in
/-- The terminal bias survives estimated GARCH margins. Correlation
parameters may depend on the same data and need only a limiting weight. -/
theorem biasSampleFittedDcc_terminal_risk_eventually_positive (fit : BiasMarginalFit)
    (hMarginal : ∀ i n (x : ℕ → ℝ) θ,
      marginalQmlLoss (fit i n (fun k => x k.val)) x n ≤ marginalQmlLoss θ x n)
    (a b C : ℕ → SeedPath 3 → ℝ) (initial : ℕ → SeedPath 3 → Matrix (Fin 2) (Fin 2) ℝ)
    (rate : ℕ → ℝ) {B Cmax reference : ℝ} (hB₀ : 0 ≤ B) (hB₁ : B < 1)
    (href₀ : 0 ≤ reference) (href₁ : reference ≤ 1)
    (hr : ∀ n, 0 ≤ rate n) (hRate : Tendsto rate atTop (𝓝 0))
    (hC : ∀ n ω, 0 ≤ C n ω ∧ C n ω ≤ Cmax)
    (hFit : ∀ n ω,
      0 ≤ a n ω ∧ 0 ≤ b n ω ∧ a n ω+b n ω ≤ 1 ∧ b n ω ≤ B ∧ ‖initial n ω‖ ≤ 3)
    (hInit : ∀ n ω i, 0 ≤ initial n ω i i)
    (hWeight : TendstoInMeasure biasPathLaw (fun n ω => a n ω/(1-b n ω)) atTop (fun _ => reference)) :
    ∃ c > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      c ≤ biasPathLaw.real {ω | (1/16000 : ℝ) ≤
        ‖(biasSampleFittedDccBlock n (biasSampleFittedMarginalParameters fit n ω) ω
          (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1) -
          biasVaryingCovariance (↑(n+1) : ℤ) ω‖} := by
  let F (n : ℕ) (ω : SeedPath 3) := (biasSampleFittedDccBlock n
    (biasSampleFittedMarginalParameters fit n ω) ω (a n ω) (b n ω) (C n ω)
    (rate n) (initial n ω)).covariance (n+1)
  let O (n : ℕ) (ω : SeedPath 3) := (biasVaryingRefittedBlock n ω
    (a n ω) (b n ω) (C n ω) (rate n) (initial n ω)).covariance (n+1)
  let V (n : ℕ) (ω : SeedPath 3) := biasVaryingCovariance (↑(n+1) : ℤ) ω
  obtain ⟨c,hc,hRisk⟩ := biasVaryingTerminal_risk_eventually_positive a b C initial rate hB₀ hB₁
    href₀ href₁ hr hRate hC hFit hWeight
  have hClose : TendstoInMeasure biasPathLaw (fun n ω => F n ω-O n ω) atTop (fun _ => 0) :=
    biasSampleFittedDccBlock_terminal_tendsto fit hMarginal a b C initial rate hB₁ hr hRate hC hFit hInit
  have hTail : Tendsto (fun n : ℕ => biasPathLaw.real {ω | (1/16000 : ℝ) ≤ ‖F n ω-O n ω‖}) atTop (𝓝 0) := by
    simpa only [sub_zero] using tendstoInMeasure_iff_measureReal_norm.mp hClose (1/16000) (by norm_num)
  refine ⟨c/2,half_pos hc,?_⟩
  filter_upwards [hRisk,hTail (Iio_mem_nhds (half_pos hc))] with n hn hSmall
  let A := {ω | (1/8000 : ℝ) ≤ ‖O n ω-V n ω‖}
  let D := {ω | (1/16000 : ℝ) ≤ ‖F n ω-V n ω‖}
  let E := {ω | (1/16000 : ℝ) ≤ ‖F n ω-O n ω‖}
  change c ≤ biasPathLaw.real A at hn
  change biasPathLaw.real E < c/2 at hSmall
  change c/2 ≤ biasPathLaw.real D
  have hSub : A ⊆ D ∪ E := by
    intro ω hω
    by_contra! hNot
    have hω' : (1/8000 : ℝ) ≤ ‖O n ω-V n ω‖ := hω
    have hd : ‖F n ω-V n ω‖ < (1/16000 : ℝ) := lt_of_not_ge (fun h => hNot (Or.inl h))
    have he : ‖F n ω-O n ω‖ < (1/16000 : ℝ) := lt_of_not_ge (fun h => hNot (Or.inr h))
    have hTri := norm_add_le (O n ω-F n ω) (F n ω-V n ω)
    rw [sub_add_sub_cancel,norm_sub_rev (O n ω) (F n ω)] at hTri
    linarith only [hω',hd,he,hTri]
  have hUnion : c ≤ biasPathLaw.real D+biasPathLaw.real E :=
    (hn.trans (measureReal_mono hSub (measure_ne_top _ _))).trans (measureReal_union_le _ _)
  linarith only [hUnion,hSmall]

end
end PoetFormal.DCC
