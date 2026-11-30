import PoetFormal.DCCBoundedInnovationAverage
import PoetFormal.DCCAuxQmlBounds
import PoetFormal.DCCJointPath

/-! Sample identification of a constant conditional variance on an auxiliary DCC row. -/

open Filter MeasureTheory
open scoped BigOperators Topology BoundedContinuousFunction ProbabilityTheory

namespace PoetFormal.DCC

noncomputable section

/-- The sample starts at model date 1. -/
def fullBiasAuxSampleShock {d : ℕ} (i : Fin d) (k : ℕ) (w : ℕ → FullBiasCompactState d) : ℝ :=
  fullBiasCompactShock (w (k+1)) (Sum.inr i)

theorem fullBiasAuxSampleShock_measurable {d : ℕ} (i : Fin d) (k : ℕ) :
    Measurable[fullBiasHistorySigma d (k+1)] (fullBiasAuxSampleShock i k) :=
  (fullBiasCompactShock_continuous (Sum.inr i)).measurable.comp (fullBiasHistorySigma_eval d (k+1))

private def squareInnovation {d : ℕ} (i : Fin d) : FullBiasCompactState d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => (fullBiasCompactShock x (Sum.inr i))^2-1,
    ((fullBiasCompactShock_continuous _).pow 2).sub continuous_const⟩

private def variationTest {d : ℕ} (i : Fin d) : FullBiasCompactState d →ᵇ ℝ :=
  BoundedContinuousFunction.mkOfCompact ⟨fun x => (squareInnovation i x)^2,
    (squareInnovation i).continuous.pow 2⟩

private theorem squareInnovation_bound {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) :
    |squareInnovation i x| ≤ fullBiasShockRadius^2+1 := by
  let u := fullBiasCompactShock x (Sum.inr i)
  have h : u^2 ≤ fullBiasShockRadius^2 := by
    rw [← sq_abs u]
    exact pow_le_pow_left₀ (abs_nonneg _) (fullBiasCompactShock_abs_le x _) 2
  change |u^2-1| ≤ _
  rw [abs_le]
  constructor <;> linarith only [h,sq_nonneg u,sq_nonneg fullBiasShockRadius]

theorem fullBiasAuxSampleShock_cond_centered_square {d : ℕ} (i : Fin d) (k : ℕ) :
    (fullBiasPathLaw d)[fun w => (fullBiasAuxSampleShock i k w)^2-1 | fullBiasHistorySigma d k]
      =ᵐ[fullBiasPathLaw d] fun _ => (0 : ℝ) := by
  have hc := fullBiasPathLaw_condExp (n := k) (squareInnovation i)
  filter_upwards [hc] with w hw
  refine hw.trans ?_
  change (∫ y, (fullBiasCompactShock y (Sum.inr i))^2-1 ∂fullBiasCompactKernel d (w k)) = 0
  have hi : Integrable (fun y => (fullBiasCompactShock y (Sum.inr i))^2)
      (fullBiasCompactKernel d (w k)) := by
    refine (integrable_const (fullBiasShockRadius^2)).mono'
      (((fullBiasCompactShock_continuous (Sum.inr i)).pow 2).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun y => ?_
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (fullBiasCompactShock_abs_le y _) 2
  rw [integral_sub hi (integrable_const _),fullBiasCompactKernel_shock_unitSecond]
  simp

private theorem variation_bound {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) :
    variationTest i x ∈ Set.Icc (0 : ℝ) ((fullBiasShockRadius^2+1)^2) := by
  change 0 ≤ (squareInnovation i x)^2 ∧ (squareInnovation i x)^2 ≤ _
  refine ⟨sq_nonneg _,?_⟩
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (squareInnovation_bound i x) 2

private theorem variationStep_bounds {d : ℕ} (i : Fin d) (x : FullBiasCompactState d) :
    fullBiasAuxSquareVariationConstant fullBiasShockRadius*(fullBiasCompactShock x (Sum.inr i))^2 ≤
        fullBiasStepTest (variationTest i) x ∧
      fullBiasStepTest (variationTest i) x ≤ (fullBiasShockRadius^2+1)^2 := by
  rw [fullBiasStepTest_apply]
  refine ⟨fullBiasCompactKernel_aux_square_variation x i,?_⟩
  have h := integral_mono (μ := fullBiasCompactKernel d x)
    ((variationTest i).integrable (μ := fullBiasCompactKernel d x))
    (integrable_const ((fullBiasShockRadius^2+1)^2)) (fun y => (variation_bound i y).2)
  simpa using h

private def variationResidual {d : ℕ} (i : Fin d) (k : ℕ) (w : ℕ → FullBiasCompactState d) : ℝ :=
  variationTest i (w (k+1)) - fullBiasStepTest (variationTest i) (w k)

private theorem variationResidual_centered {d : ℕ} (i : Fin d) (k : ℕ) :
    (fullBiasPathLaw d)[variationResidual i k | fullBiasHistorySigma d k] =ᵐ[fullBiasPathLaw d]
      fun _ => (0 : ℝ) := by
  let μ := fullBiasPathLaw d
  let g := variationTest i
  let h := fullBiasStepTest g
  have hi (t : ℕ) (v : FullBiasCompactState d →ᵇ ℝ) : Integrable (fun w => v (w t)) μ :=
    (v.integrable (μ := μ.map (fun w : ℕ → FullBiasCompactState d => w t))).comp_measurable (measurable_pi_apply t)
  have hm : Measurable[fullBiasHistorySigma d k] (fun w => h (w k)) :=
    h.continuous.measurable.comp (fullBiasHistorySigma_eval d k)
  have he := condExp_sub (hi (k+1) g) (hi k h) (fullBiasHistorySigma d k)
  rw [condExp_of_stronglyMeasurable (fullBiasHistorySigma_le d k) hm.stronglyMeasurable (hi k h)] at he
  have hc := fullBiasPathLaw_condExp (n := k) g
  filter_upwards [he,hc] with w hw h₀
  change _ = (μ[fun u => g (u (k+1)) | fullBiasHistorySigma d k] w) - h (w k) at hw
  change μ[fun u => g (u (k+1)) | fullBiasHistorySigma d k] w = h (w k) at h₀
  exact hw.trans (sub_eq_zero.mpr h₀)

private theorem variationResidual_measurable {d : ℕ} (i : Fin d) (k : ℕ) :
    Measurable[fullBiasHistorySigma d (k+1)] (variationResidual i k) :=
  ((variationTest i).continuous.measurable.comp (fullBiasHistorySigma_eval d (k+1))).sub
    (((fullBiasStepTest (variationTest i)).continuous.measurable.comp
      (fullBiasHistorySigma_eval d k)).mono (fullBiasHistorySigma_mono k.le_succ) le_rfl)

private theorem variationResidual_bound {d : ℕ} (i : Fin d) (k : ℕ) (w : ℕ → FullBiasCompactState d) :
    |variationResidual i k w| ≤ (fullBiasShockRadius^2+1)^2 := by
  obtain ⟨hl,hu⟩ := variationStep_bounds i (w k)
  have hNonneg := mul_nonneg (fullBiasAuxSquareVariationConstant_pos fullBiasShockRadius).le
    (sq_nonneg (fullBiasCompactShock (w k) (Sum.inr i)))
  obtain ⟨hx,hy⟩ := variation_bound i (w (k+1))
  unfold variationResidual
  rw [abs_le]
  constructor <;> linarith only [hl,hu,hx,hy,hNonneg]

/-- The empirical mean of squared shocks minus one, allowing changing row and dimension. -/
theorem fullBiasAuxSampleShock_mean_tendsto (d : ℕ → ℕ) (i : ∀ n, Fin (d n)) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (fullBiasPathLaw (d n)).real {w |
      ε ≤ |auxQmlAverage n (fun k => (fullBiasAuxSampleShock (i n) k w)^2-1)|}) atTop (𝓝 0) := by
  have h := boundedInnovation_weightedAverage_tendsto (fun n => fullBiasPathLaw (d n))
    (fun n => fullBiasHistorySigma (d n)) (fun _ _ _ h => fullBiasHistorySigma_mono h)
    (fun n => fullBiasHistorySigma_le (d n))
    (fun n k w => (fullBiasAuxSampleShock (i n) k w)^2-1) (fun _ _ _ => (1 : ℝ))
    (fun n k => ((fullBiasAuxSampleShock_measurable (i n) k).pow_const 2).sub measurable_const)
    (fun _ _ => measurable_const) (fun n k => fullBiasAuxSampleShock_cond_centered_square (i n) k)
    (M := fullBiasShockRadius^2+1) (K := 1)
    (fun n k w => squareInnovation_bound (i n) (w (k+1))) (by intros; norm_num) hε
  simpa only [mul_one,auxQmlAverage] using h

/-- With probability tending to one the sample contains a dimension-independent
amount of variation in squared shocks. This also applies to any deterministic
choice of auxiliary coordinate along the growing panels. -/
theorem fullBiasAuxSampleShock_spread_tendsto (d : ℕ → ℕ) (i : ∀ n, Fin (d n)) :
    let c := fullBiasAuxSquareVariationConstant fullBiasShockRadius/2
    0 < c ∧ Tendsto (fun n => (fullBiasPathLaw (d n)).real {w |
      auxQmlAverage n (fun k => ((fullBiasAuxSampleShock (i n) k w)^2-1)^2) < c}) atTop (𝓝 0) := by
  let κ := fullBiasAuxSquareVariationConstant fullBiasShockRadius
  have hκ : 0 < κ := fullBiasAuxSquareVariationConstant_pos _
  refine ⟨half_pos hκ,?_⟩
  let prior (n : ℕ) (w : ℕ → FullBiasCompactState (d n)) :=
    auxQmlAverage n (fun k => (fullBiasCompactShock (w k) (Sum.inr (i n)))^2-1)
  let badPrior (n : ℕ) := {w | (1/4 : ℝ) ≤ |prior n w|}
  let badNoise (n : ℕ) := {w | κ/4 ≤ |auxQmlAverage n (fun k => variationResidual (i n) k w)|}
  have hPrior : Tendsto (fun n => (fullBiasPathLaw (d n)).real (badPrior n)) atTop (𝓝 0) := by
    have h := fullBiasAuxSampleShock_mean_tendsto d i (ε := 1/4) (by norm_num)
    convert h using 1
    funext n
    have hm : Measurable (prior n) := by
      unfold prior auxQmlAverage
      apply Measurable.div_const
      apply Finset.measurable_fun_sum
      intro k _
      exact ((((fullBiasCompactShock_continuous (Sum.inr (i n))).measurable.comp
        (measurable_pi_apply k)).pow_const 2).sub measurable_const)
    have hB : MeasurableSet (badPrior n) := measurableSet_le measurable_const (continuous_abs.measurable.comp hm)
    exact ((fullBiasPathLaw_shift (d n)).measureReal_preimage hB.nullMeasurableSet).symm
  have hNoise : Tendsto (fun n => (fullBiasPathLaw (d n)).real (badNoise n)) atTop (𝓝 0) := by
    have h := boundedInnovation_weightedAverage_tendsto (fun n => fullBiasPathLaw (d n))
      (fun n => fullBiasHistorySigma (d n)) (fun _ _ _ h => fullBiasHistorySigma_mono h)
      (fun n => fullBiasHistorySigma_le (d n)) (fun n k => variationResidual (i n) k)
      (fun _ _ _ => (1 : ℝ)) (fun n k => variationResidual_measurable (i n) k)
      (fun _ _ => measurable_const) (fun n k => variationResidual_centered (i n) k)
      (M := (fullBiasShockRadius^2+1)^2) (K := 1) (fun n k => variationResidual_bound (i n) k)
      (by intros; norm_num) (show 0 < κ/4 by positivity)
    simpa only [badNoise,auxQmlAverage,mul_one] using h
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_
    (by simpa only [add_zero] using hPrior.add hNoise)
  filter_upwards [eventually_gt_atTop 0] with n hn
  refine (measureReal_mono ?_ (measure_ne_top _ (badPrior n ∪ badNoise n))).trans
    (measureReal_union_le (badPrior n) (badNoise n))
  intro w hw
  by_contra h
  rw [Set.mem_union,not_or] at h
  have hp : |prior n w| < 1/4 := lt_of_not_ge h.1
  have he : |auxQmlAverage n (fun k => variationResidual (i n) k w)| < κ/4 := lt_of_not_ge h.2
  let u k := (fullBiasCompactShock (w k) (Sum.inr (i n)))^2
  let V k := variationTest (i n) (w (k+1))
  let H k := fullBiasStepTest (variationTest (i n)) (w k)
  have hL := auxQmlAverage_mono (n := n) (f := fun k => κ*u k) (g := H)
    (fun k _ => (variationStep_bounds (i n) (w k)).1)
  rw [auxQmlAverage_mul] at hL
  have hp' : prior n w = auxQmlAverage n u-1 := by
    change auxQmlAverage n (fun k => u k-1) = _
    rw [auxQmlAverage_sub,auxQmlAverage_const hn]
  have he' : auxQmlAverage n (fun k => variationResidual (i n) k w) =
      auxQmlAverage n V-auxQmlAverage n H := auxQmlAverage_sub n V H
  change auxQmlAverage n V < κ/2 at hw
  rw [hp',abs_lt] at hp
  rw [he',abs_lt] at he
  nlinarith only [hw,he.1,hL,mul_lt_mul_of_pos_left hp.1 hκ]

end

end PoetFormal.DCC
