import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.BrownianMotion.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import PoetFormal.EndogenousSpotClock

/-! The half-time Brownian marginal and the two-model spot-variance risk.
The variance of the transformed price at the selected time is supplied by the
Itô computation in the manuscript. The probability of target separation is
derived here from the Brownian law. -/

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PoetFormal.EndogenousSpotGaussian

noncomputable section

/-- Spot variance of the transformed price at a time where its bump equals one. -/
def transformedVariance (x : ℝ) : ℝ :=
  (1 + 1 / (4 * Real.cosh x ^ 2)) ^ 2

/-- The Gaussian probability of the state interval used for target separation. -/
def halfWindowMass : ℝ≥0∞ :=
  gaussianReal 0 (1 / 2) (Icc (-1 : ℝ) 1)

theorem transformed_variance_gap {x : ℝ} (hx : |x| ≤ 1) :
    (1 / 8 : ℝ) < |transformedVariance x - 1| := by
  have hc : Real.cosh x ≤ 2 := by
    calc
      Real.cosh x ≤ Real.cosh 1 := Real.cosh_le_cosh.mpr (by simpa using hx)
      _ ≤ 2 := by
        have he : Real.exp (-1 : ℝ) ≤ 1 := by simp
        rw [Real.cosh_eq]
        linarith [Real.exp_one_lt_three]
  have hcpos := Real.cosh_pos x
  have hs : Real.cosh x ^ 2 ≤ 4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) hcpos.le]
  have hi : (1 / 16 : ℝ) ≤ 1 / (4 * Real.cosh x ^ 2) := by
    apply (le_div_iff₀ (show 0 < 4 * Real.cosh x ^ 2 by positivity)).2
    linarith
  have hiPos : 0 < 1 / (4 * Real.cosh x ^ 2) := by positivity
  apply lt_of_lt_of_le _ (le_abs_self _)
  unfold transformedVariance
  nlinarith [sq_pos_of_pos hiPos]

/-- The nondegenerate Gaussian gives positive mass to this interval, since its
density is strictly positive and the Lebesgue measure of the interval is two. -/
theorem halfWindowMass_pos : 0 < halfWindowMass := by
  apply pos_iff_ne_zero.mpr
  intro hz
  have hvol : (volume : Measure ℝ) (Icc (-1) 1) = 0 :=
    gaussianReal_absolutelyContinuous' 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0) hz
  norm_num [Real.volume_Icc] at hvol

theorem halfWindowMass_eq_integral :
    halfWindowMass = ENNReal.ofReal
      (∫ x in Icc (-1 : ℝ) 1, (Real.sqrt Real.pi)⁻¹ * Real.exp (-(x ^ 2))) := by
  rw [halfWindowMass, gaussianReal_apply_eq_integral 0 (by norm_num : (1 / 2 : ℝ≥0) ≠ 0)]
  congr 1
  apply setIntegral_congr_fun measurableSet_Icc
  intro x _
  unfold gaussianPDFReal
  norm_num [mul_assoc, mul_comm, mul_left_comm]

variable {Ω : Type*} [MeasurableSpace Ω] {B : ℝ≥0 → Ω → ℝ} {P Q : Measure Ω}

/-- The mass in the risk bound is exactly the probability of the Brownian event. -/
theorem brownian_half_window (hB : IsBrownianReal B Q) :
    Q {ω | |B (1 / 2) ω| ≤ 1} = halfWindowMass := by
  have hset : {ω | |B (1 / 2) ω| ≤ 1} =
      {ω | B (1 / 2) ω ∈ Icc (-1 : ℝ) 1} := by
    ext ω
    simp [abs_le]
  rw [hset]
  exact (hB.toIsPreBrownianReal.hasLaw_eval (1 / 2)).measure_eq
    (p := fun x : ℝ ↦ x ∈ Icc (-1) 1) measurableSet_Icc

theorem brownian_target_separation (hB : IsBrownianReal B Q) :
    halfWindowMass ≤ Q {ω | (1 / 8 : ℝ) < |transformedVariance (B (1 / 2) ω) - 1|} := by
  rw [← brownian_half_window hB]
  exact measure_mono fun _ hω ↦ transformed_variance_gap hω

theorem brownian_target_separation_pos (hB : IsBrownianReal B Q) :
    0 < Q {ω | (1 / 8 : ℝ) < |transformedVariance (B (1 / 2) ω) - 1|} :=
  lt_of_lt_of_le halfWindowMass_pos (brownian_target_separation hB)

/-- A discrepancy on the observed decision event suffices. In particular the
bound applies when total variation controls that discrepancy. -/
theorem brownian_two_law_risk (hB : IsBrownianReal B Q) (estimate : Ω → ℝ) (d : ℝ≥0∞)
    (h : Q {ω | (1 / 16 : ℝ) < |estimate ω - 1|} ≤
      P {ω | (1 / 16 : ℝ) < |estimate ω - 1|} + d) :
    halfWindowMass ≤ (P {ω | (1 / 16 : ℝ) < |estimate ω - 1|} + d) +
      Q {ω | (1 / 16 : ℝ) < |estimate ω - transformedVariance (B (1 / 2) ω)|} := by
  apply (brownian_target_separation hB).trans
  simpa only [show 2 * (1 / 16 : ℝ) = 1 / 8 by norm_num] using
    EndogenousSpotClock.two_law_risk_bound P Q estimate
      (fun ω ↦ transformedVariance (B (1 / 2) ω)) 1 (1 / 16) d h

/-- On a coupling where both panels agree almost surely, the bound holds for
every statistic of the whole panel, including its observed timestamps. -/
theorem identical_panels_risk {Data : Type*} (hB : IsBrownianReal B P)
    (dataA dataB : Ω → Data) (heq : dataA =ᵐ[P] dataB) (stat : Data → ℝ) :
    halfWindowMass ≤ P {ω | (1 / 16 : ℝ) < |stat (dataA ω) - 1|} +
      P {ω | (1 / 16 : ℝ) < |stat (dataB ω) - transformedVariance (B (1 / 2) ω)|} := by
  have hm : P {ω | (1 / 16 : ℝ) < |stat (dataA ω) - 1|} =
      P {ω | (1 / 16 : ℝ) < |stat (dataB ω) - 1|} := by
    apply measure_congr
    filter_upwards [heq] with ω hω
    simp only [hω]
  rw [hm]
  simpa only [add_zero] using
    (brownian_two_law_risk (P := P) hB (fun ω ↦ stat (dataB ω)) 0 (by simp))

theorem identical_panels_max_risk {Data : Type*} (hB : IsBrownianReal B P)
    (dataA dataB : Ω → Data) (heq : dataA =ᵐ[P] dataB) (stat : Data → ℝ) :
    halfWindowMass / 2 ≤ max (P {ω | (1 / 16 : ℝ) < |stat (dataA ω) - 1|})
      (P {ω | (1 / 16 : ℝ) < |stat (dataB ω) - transformedVariance (B (1 / 2) ω)|}) := by
  let a := P {ω | (1 / 16 : ℝ) < |stat (dataA ω) - 1|}
  let b := P {ω | (1 / 16 : ℝ) < |stat (dataB ω) - transformedVariance (B (1 / 2) ω)|}
  change halfWindowMass / 2 ≤ max a b
  have hr : halfWindowMass ≤ a + b := identical_panels_risk hB dataA dataB heq stat
  have twice : halfWindowMass ≤ max a b * 2 := by
    rw [mul_two]
    exact hr.trans (add_le_add (le_max_left a b) (le_max_right a b))
  exact ENNReal.div_le_of_le_mul twice

end

end PoetFormal.EndogenousSpotGaussian
