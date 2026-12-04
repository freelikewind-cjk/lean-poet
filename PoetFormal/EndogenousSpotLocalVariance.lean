import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Kernel.CondDistrib
import PoetFormal.EndogenousSpotGaussian

/-! The instantaneous conditional second moment of a smooth transform of Brownian
motion, calculated with the exact Gaussian transition law. The increment has
length s² in calendar time and scale s in price. -/

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory Topology

namespace PoetFormal.EndogenousSpotLocalVariance

noncomputable section

/-- Squared price increment divided by its calendar-time length. -/
def scaledSquare (H : ℝ → ℝ) (x s z : ℝ) : ℝ :=
  ((H (x + s * z) - H x) / s) ^ 2

/-- The Gaussian transition expectation given starting state x. -/
def localSecondMoment (H : ℝ → ℝ) (x s : ℝ) : ℝ :=
  ∫ z, scaledSquare H x s z ∂gaussianReal 0 1

private theorem standard_integrable_sq :
    Integrable (fun z : ℝ ↦ z ^ 2) (gaussianReal 0 1) :=
  (memLp_id_gaussianReal' (μ := 0) (v := 1) 2 (by norm_num)).integrable_sq

private theorem standard_second_moment :
    ∫ z, z ^ 2 ∂gaussianReal 0 1 = 1 := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := 1)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa using h

theorem scaledSquare_bound {H : ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H)
    (x s z : ℝ) : scaledSquare H x s z ≤ (K : ℝ) ^ 2 * z ^ 2 := by
  by_cases hs : s = 0
  · simp [scaledSquare, hs]
    positivity
  have hdiff : |H (x + s * z) - H x| ≤ (K : ℝ) * (|s| * |z|) := by
    simpa [Real.dist_eq, abs_mul] using hH.dist_le_mul (x + s * z) x
  have hb : |(H (x + s * z) - H x) / s| ≤ (K : ℝ) * |z| := by
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hs)]
    simpa [mul_assoc, mul_left_comm, mul_comm] using hdiff
  calc
    scaledSquare H x s z = |(H (x + s * z) - H x) / s| ^ 2 := (sq_abs _).symm
    _ ≤ ((K : ℝ) * |z|) ^ 2 := by gcongr
    _ = (K : ℝ) ^ 2 * z ^ 2 := by rw [mul_pow, sq_abs]

/-- A Gaussian increment at scale s has limiting normalized second moment d².
Only the derivative at x and a global Lipschitz bound on H are needed. -/
theorem gaussian_local_second_moment {H : ℝ → ℝ} {K : ℝ≥0} {x d : ℝ}
    (hH : LipschitzWith K H) (hd : HasDerivAt H d x) :
    Tendsto (localSecondMoment H x) (𝓝[>] 0) (𝓝 (d ^ 2)) := by
  have hcont := hH.continuous
  have hpoint (z : ℝ) :
      Tendsto (fun s ↦ scaledSquare H x s z) (𝓝[>] 0) (𝓝 ((d * z) ^ 2)) := by
    have hlin : HasDerivAt (fun u : ℝ ↦ x + u * z) z 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).mul_const z).const_add x
    have hd' : HasDerivAt H d (x + 0 * z) := by simpa using hd
    have hc : HasDerivAt (fun u : ℝ ↦ H (x + u * z)) (d * z) 0 := hd'.comp 0 hlin
    simpa [scaledSquare, smul_eq_mul, div_eq_inv_mul] using hc.tendsto_slope_zero_right.pow 2
  have hlim : (∫ z, (d * z) ^ 2 ∂gaussianReal 0 1) = d ^ 2 := by
    simp_rw [mul_pow]
    rw [integral_const_mul, standard_second_moment, mul_one]
  rw [← hlim]
  apply tendsto_integral_filter_of_dominated_convergence
      (fun z : ℝ ↦ (K : ℝ) ^ 2 * z ^ 2)
  · exact .of_forall fun s ↦ (show Continuous (scaledSquare H x s) by
      unfold scaledSquare
      fun_prop).aestronglyMeasurable
  · refine .of_forall fun s ↦ ae_of_all _ fun z ↦ ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ scaledSquare H x s z from sq_nonneg _)]
    exact scaledSquare_bound hH x s z
  · exact standard_integrable_sq.const_mul _
  · exact ae_of_all _ hpoint

/-- Price transform in the deterministic plateau of the time bump. -/
def plateauPrice (x : ℝ) : ℝ := x + 2 + Real.tanh x / 4

theorem plateauPrice_hasDerivAt (x : ℝ) :
    HasDerivAt plateauPrice (1 + 1 / (4 * Real.cosh x ^ 2)) x := by
  have hfun : plateauPrice = fun y ↦ EndogenousSpotClock.effectivePrice (1/2) y + 2 := by
    funext y
    unfold plateauPrice EndogenousSpotClock.effectivePrice
    ring
  rw [hfun]
  convert (EndogenousSpotClock.effectivePrice_hasDerivAt (1/2) x).add_const 2 using 1
  unfold EndogenousSpotClock.effectiveLoading
  field_simp [(Real.cosh_pos x).ne']
  ring

theorem plateauPrice_lipschitz : LipschitzWith 2 plateauPrice := by
  apply lipschitzWith_of_nnnorm_deriv_le (𝕜 := ℝ) (fun x ↦ (plateauPrice_hasDerivAt x).differentiableAt)
  intro x
  change ‖deriv plateauPrice x‖ ≤ (2 : ℝ)
  rw [(plateauPrice_hasDerivAt x).deriv, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hc := Real.one_le_cosh x
  have hs : 1 ≤ 4 * Real.cosh x ^ 2 := by nlinarith [sq_nonneg (Real.cosh x - 1)]
  have hi : 1 / (4 * Real.cosh x ^ 2) ≤ 1 :=
    (div_le_one (by have := Real.cosh_pos x; positivity)).2 hs
  linarith

theorem plateau_second_moment (x : ℝ) :
    Tendsto (localSecondMoment plateauPrice x) (𝓝[>] 0)
      (𝓝 (EndogenousSpotGaussian.transformedVariance x)) :=
  gaussian_local_second_moment plateauPrice_lipschitz (plateauPrice_hasDerivAt x)

/-- The square of a real price scale is its nonnegative calendar-time length. -/
def timeStep (s : ℝ) : ℝ≥0 := ⟨s ^ 2, sq_nonneg s⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ}

/-- The real Brownian trajectory up to and including calendar time t. -/
def priceHistory (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) (u : Iic t) : ℝ := B u ω

private def standardIncrement (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (s : ℝ) (ω : Ω) : ℝ :=
  (B (t + timeStep s) ω - B t ω) / s

private theorem independent_gaussian_transition {S : Type*} [mS : MeasurableSpace S]
    [IsProbabilityMeasure P] {past : Ω → S} {Z : Ω → ℝ} {state : S → ℝ}
    {H : ℝ → ℝ} {K : ℝ≥0} (hH : LipschitzWith K H) (s : ℝ)
    (hp : Measurable past) (hs : Measurable state) (hZ : HasLaw Z (gaussianReal 0 1) P)
    (hi : IndepFun past Z P) :
    P[fun ω ↦ scaledSquare H (state (past ω)) s (Z ω) | mS.comap past] =ᵐ[P]
      fun ω ↦ localSecondMoment H (state (past ω)) s := by
  let f : S × ℝ → ℝ := fun p ↦ scaledSquare H (state p.1) s p.2
  have hmH := hH.continuous.measurable
  have hf : Measurable f := by
    dsimp [f, scaledSquare]
    fun_prop
  have hb : Integrable (fun ω ↦ (K : ℝ) ^ 2 * Z ω ^ 2) P :=
    hZ.integrable_comp (standard_integrable_sq.const_mul _)
  have hfi : Integrable (fun ω ↦ f (past ω, Z ω)) P := by
    apply hb.mono' (hf.comp_aemeasurable (hp.aemeasurable.prodMk hZ.aemeasurable)).aestronglyMeasurable
    refine ae_of_all _ fun ω ↦ ?_
    change ‖scaledSquare H (state (past ω)) s (Z ω)‖ ≤ _
    rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ scaledSquare H _ _ _ from sq_nonneg _)]
    exact scaledSquare_bound hH _ _ _
  have hk : condDistrib Z past P =ᵐ[P.map past] Kernel.const S (gaussianReal 0 1) := by
    apply condDistrib_ae_eq_of_measure_eq_compProd hp.aemeasurable hZ.aemeasurable
    rw [Measure.compProd_const, ← hZ.map_eq]
    exact hi.map_prod_eq_prod_map_map hp.aemeasurable hZ.aemeasurable
  have hc := condExp_prod_ae_eq_integral_condDistrib hp hZ.aemeasurable hf.stronglyMeasurable hfi
  filter_upwards [hc, ae_of_ae_map hp.aemeasurable hk] with ω hω heq
  exact hω.trans (by rw [heq]; rfl)

/-- The Gaussian kernel is a version of the actual conditional second moment
given the full past up to t. We use time slices measurable on the ambient
space, so the displayed pullback is the natural past sigma-algebra. -/
theorem brownian_conditional_second_moment (hB : IsBrownianReal B P)
    (t : ℝ≥0) (hm : ∀ u ≤ t, Measurable (B u)) {H : ℝ → ℝ} {K : ℝ≥0}
    (hH : LipschitzWith K H) {s : ℝ} (hs : 0 < s) :
    P[fun ω ↦ ((H (B (t + timeStep s) ω) - H (B t ω)) / s) ^ 2 |
      (inferInstance : MeasurableSpace (Iic t → ℝ)).comap (priceHistory B t)] =ᵐ[P]
        fun ω ↦ localSecondMoment H (B t ω) s := by
  let _ : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  have hD : HasLaw (fun ω ↦ B (t + timeStep s) ω - B t ω) (gaussianReal 0 (timeStep s)) P :=
    (hB.toIsPreBrownianReal.shift t).hasLaw_eval (timeStep s)
  have hstep : timeStep s ≠ 0 := ne_of_gt (show 0 < timeStep s from sq_pos_of_pos hs)
  have hZ : HasLaw (standardIncrement B t s) (gaussianReal 0 1) P := by
    have h : HasLaw (standardIncrement B t s)
        (gaussianReal (0 / s) (timeStep s / timeStep s)) P := gaussianReal_div_const hD s
    simpa [hstep] using h
  have hInc : Measurable (fun q : ℝ≥0 → ℝ ↦ q (timeStep s) / s) :=
    (measurable_pi_apply _).div_const _
  have hi : IndepFun (priceHistory B t) (standardIncrement B t s) P :=
    ((hB.toIsPreBrownianReal.indepFun_shift t).comp hInc measurable_id).symm
  have hp : Measurable (priceHistory B t) :=
    Measurable.of_eval (fun u : Iic t ↦ hm (u : ℝ≥0) u.property)
  let lastTime : Iic t := ⟨t, Set.mem_Iic.mpr le_rfl⟩
  have heval : Measurable (fun q : Iic t → ℝ ↦ q lastTime) :=
    measurable_pi_apply lastTime
  have hk := independent_gaussian_transition hH s hp heval hZ hi
  have hstate (ω : Ω) : B t ω + s * standardIncrement B t s ω = B (t + timeStep s) ω := by
    unfold standardIncrement
    field_simp [hs.ne']
    ring
  change P[fun ω ↦ ((H (B t ω + s * standardIncrement B t s ω) - H (B t ω)) / s) ^ 2 |
    (inferInstance : MeasurableSpace (Iic t → ℝ)).comap (priceHistory B t)] =ᵐ[P] _ at hk
  have hlast (ω : Ω) : priceHistory B t ω lastTime = B t ω := rfl
  simpa only [hstate, hlast] using hk

/-- Along any deterministic sequence of positive scales tending to zero,
the actual conditional second moments converge almost surely. Countability
provides one full-probability event for all versions along the sequence. -/
theorem brownian_plateau_local_variance (hB : IsBrownianReal B P)
    (t : ℝ≥0) (hm : ∀ u ≤ t, Measurable (B u)) (s : ℕ → ℝ) (hs : ∀ n, 0 < s n)
    (hzero : Tendsto s atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (P[fun a ↦ ((plateauPrice (B (t + timeStep (s n)) a) -
        plateauPrice (B t a)) / s n) ^ 2 |
        (inferInstance : MeasurableSpace (Iic t → ℝ)).comap (priceHistory B t)]) ω)
      atTop (𝓝 (EndogenousSpotGaussian.transformedVariance (B t ω))) := by
  have hs' : Tendsto s atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hzero, .of_forall hs⟩
  have ha := ae_all_iff.2 (fun n ↦ brownian_conditional_second_moment hB t hm plateauPrice_lipschitz (hs n))
  filter_upwards [ha] with ω hω
  exact ((plateau_second_moment (B t ω)).comp hs').congr' (.of_forall fun n ↦ (hω n).symm)

/-- The untransformed Brownian model has conditional normalized second moment
one at every positive scale, under the same full-past conditioning. -/
theorem brownian_identity_conditional_second_moment (hB : IsBrownianReal B P)
    (t : ℝ≥0) (hm : ∀ u ≤ t, Measurable (B u)) {s : ℝ} (hs : 0 < s) :
    P[fun ω ↦ ((B (t + timeStep s) ω - B t ω) / s) ^ 2 |
      (inferInstance : MeasurableSpace (Iic t → ℝ)).comap (priceHistory B t)] =ᵐ[P]
        fun _ ↦ (1 : ℝ) := by
  have he (x z : ℝ) : scaledSquare id x s z = z ^ 2 := by
    unfold scaledSquare
    simp [hs.ne', mul_div_cancel_left₀]
  simpa only [id_eq, localSecondMoment, he, standard_second_moment] using
    brownian_conditional_second_moment hB t hm (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)) hs

/-- The time-dependent observation model uses this deterministic time bump. -/
def bumpedPrice (w : ℝ → ℝ) (t : ℝ≥0) (x : ℝ) : ℝ :=
  x + w t * (2 + Real.tanh x / 4)

/-- A time bump equal to one near the evaluation time has exactly the
plateau transformation at both endpoints for all sufficiently short increments.
Consequently the claim applies to the actual time-dependent price model. -/
theorem brownian_bumped_local_variance (hB : IsBrownianReal B P)
    (t : ℝ≥0) (hm : ∀ u ≤ t, Measurable (B u)) (w : ℝ → ℝ)
    (hw : ∀ᶠ r in 𝓝 (t : ℝ), w r = 1)
    (s : ℕ → ℝ) (hs : ∀ n, 0 < s n) (hzero : Tendsto s atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (P[fun a ↦ ((bumpedPrice w (t + timeStep (s n)) (B (t + timeStep (s n)) a) -
        bumpedPrice w t (B t a)) / s n) ^ 2 |
        (inferInstance : MeasurableSpace (Iic t → ℝ)).comap (priceHistory B t)]) ω)
      atTop (𝓝 (EndogenousSpotGaussian.transformedVariance (B t ω))) := by
  have wt : w t = 1 := mem_of_mem_nhds (s := {r : ℝ | w r = 1}) hw
  have ht : Tendsto (fun n ↦ (t : ℝ) + s n ^ 2) atTop (𝓝 (t : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (t : ℝ))).add (hzero.pow 2)
  have hfuture : ∀ᶠ n in atTop, w ((t : ℝ) + s n ^ 2) = 1 := ht hw
  have eqPrice (u : ℝ≥0) (hu : w u = 1) (x : ℝ) : bumpedPrice w u x = plateauPrice x := by
    rw [bumpedPrice, hu, one_mul, plateauPrice, add_assoc]
  filter_upwards [brownian_plateau_local_variance hB t hm s hs hzero] with ω hω
  apply hω.congr'
  filter_upwards [hfuture] with n hn
  have hf : w (t + timeStep (s n) : ℝ≥0) = 1 := hn
  simp only [eqPrice t wt, eqPrice (t + timeStep (s n)) hf]

end

end PoetFormal.EndogenousSpotLocalVariance
