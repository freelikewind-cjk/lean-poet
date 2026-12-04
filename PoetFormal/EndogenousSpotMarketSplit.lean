import PoetFormal.EndogenousSpotClock
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Order.IntermediateValue

/-! Conditional sign experiment for a two-trade market block, and classification of the
spot variance of an effective scalar price x + m(x). Time is measured in units for which
a block has length two. The present state fixes g, a and the sign mean r. -/

open Set MeasureTheory
open PoetFormal.EndogenousSpotClock (fairPairMean)

namespace PoetFormal.EndogenousSpotMarketSplit

noncomputable section

/-- Q and B are independent fair signs. Conditional on the current state, V is
independent of them and takes values ±1 with probabilities (1±r)/2. -/
def signExperiment (r : ℝ) (f : ℝ → ℝ → ℝ → ℝ) : ℝ :=
  (1 + r) / 2 * fairPairMean (fun q b => f q 1 b) +
    (1 - r) / 2 * fairPairMean (fun q b => f q (-1) b)

theorem signExperiment_one (r : ℝ) :
    signExperiment r (fun _ _ _ => 1) = 1 := by
  unfold signExperiment fairPairMean
  ring

theorem signExperiment_nonneg {r : ℝ} (hr : |r| ≤ 1) {f : ℝ → ℝ → ℝ → ℝ}
    (hf : ∀ q v b, 0 ≤ f q v b) : 0 ≤ signExperiment r f := by
  have h₁ : 0 ≤ (1 + r) / 2 := by linarith [(abs_le.mp hr).1]
  have h₂ : 0 ≤ (1 - r) / 2 := by linarith [(abs_le.mp hr).2]
  have hmean (v : ℝ) : 0 ≤ fairPairMean (fun q b => f q v b) := by
    unfold fairPairMean
    linarith [hf 1 v 1, hf 1 v (-1), hf (-1) v 1, hf (-1) v (-1)]
  exact add_nonneg (mul_nonneg h₁ (hmean 1)) (mul_nonneg h₂ (hmean (-1)))

theorem signExperiment_mean_v (r : ℝ) :
    signExperiment r (fun _ v _ => v) = r := by
  unfold signExperiment fairPairMean
  ring

def firstDuration (g a q : ℝ) : ℝ := 1 + g + a * q

def secondDuration (g a q : ℝ) : ℝ := 1 - g - a * q

theorem duration_pair_valid {g a q : ℝ} (hga : |g| + |a| < 1) (hq : |q| = 1) :
    0 < firstDuration g a q ∧ 0 < secondDuration g a q ∧
      firstDuration g a q + secondDuration g a q = 2 := by
  have hab : |g + a * q| < 1 := by
    apply (abs_add_le _ _).trans_lt
    simpa [abs_mul, hq] using hga
  have h := abs_lt.mp hab
  unfold firstDuration secondDuration
  exact ⟨by linarith [h.1], by linarith [h.2], by ring⟩

/-- Equality of the conditional joint law of the two quote innovations for every r. -/
theorem quote_pair_law (r : ℝ) (h : ℝ → ℝ → ℝ) :
    signExperiment r (fun q v b => h (q * v) b) = fairPairMean h := by
  simp [signExperiment, fairPairMean]
  ring

/-- Equality of the conditional joint law of the two durations for every r. -/
theorem duration_pair_law (g a r : ℝ) (h : ℝ → ℝ → ℝ) :
    signExperiment r (fun q _ _ => h (firstDuration g a q) (secondDuration g a q)) =
      (h (firstDuration g a 1) (secondDuration g a 1) +
        h (firstDuration g a (-1)) (secondDuration g a (-1))) / 2 := by
  unfold signExperiment fairPairMean
  ring

/-- The duration-weighted quote error, normalized by the total duration of a block. -/
def blockQuoteError (g a q v b : ℝ) : ℝ :=
  (firstDuration g a q * (q * v) + secondDuration g a q * b) / 2

theorem mean_block_quote_error (g a r : ℝ) :
    signExperiment r (blockQuoteError g a) = (a / 2) * r := by
  unfold signExperiment fairPairMean blockQuoteError firstDuration secondDuration
  ring

theorem equal_marginals_different_bias (g a r s : ℝ) (ha : a ≠ 0) (hrs : r ≠ s) :
    (∀ h : ℝ → ℝ → ℝ, signExperiment r (fun q v b => h (q * v) b) =
      signExperiment s (fun q v b => h (q * v) b)) ∧
    (∀ h : ℝ → ℝ → ℝ, signExperiment r (fun q _ _ => h (firstDuration g a q) (secondDuration g a q)) =
      signExperiment s (fun q _ _ => h (firstDuration g a q) (secondDuration g a q))) ∧
    signExperiment r (blockQuoteError g a) ≠ signExperiment s (blockQuoteError g a) := by
  refine ⟨fun h => (quote_pair_law r h).trans (quote_pair_law s h).symm,
    fun h => (duration_pair_law g a r h).trans (duration_pair_law g a s h).symm, ?_⟩
  rw [mean_block_quote_error, mean_block_quote_error]
  exact fun eq => hrs (mul_left_cancel₀ (div_ne_zero ha (by norm_num : (2 : ℝ) ≠ 0)) eq)

/-- Spot variance multiplier for price x + m(x), with baseline spot variance one. -/
def varianceMultiplier (m : ℝ → ℝ) (x : ℝ) : ℝ := (1 + deriv m x) ^ 2

theorem varianceMultiplier_eq_price_derivative_sq {m : ℝ → ℝ} {x : ℝ}
    (hm : DifferentiableAt ℝ m x) :
    varianceMultiplier m x = (deriv (fun y => y + m y) x) ^ 2 := by
  have h : HasDerivAt (fun y => y + m y) (1 + deriv m x) x := by
    simpa only [id_eq] using (hasDerivAt_id x).fun_add hm.hasDerivAt
  rw [varianceMultiplier, h.deriv]

/-- Without boundedness the two possibilities are a translation or a reflection of price. -/
theorem variance_one_iff_translation_or_reflection {m : ℝ → ℝ} (hm : Differentiable ℝ m)
    (hd : Continuous (deriv m)) :
    (∀ x, varianceMultiplier m x = 1) ↔
      (∃ c : ℝ, ∀ x, m x = c) ∨ (∃ c : ℝ, ∀ x, m x = c - 2 * x) := by
  constructor
  · intro hvar
    have hroots (x : ℝ) : deriv m x = 0 ∨ deriv m x = -2 := by
      have hx := hvar x
      unfold varianceMultiplier at hx
      have hprod : deriv m x * (deriv m x + 2) = 0 := by nlinarith
      rcases mul_eq_zero.mp hprod with h | h
      · exact Or.inl h
      · exact Or.inr (by linarith)
    by_cases hzero : ∀ x, deriv m x = 0
    · exact Or.inl ⟨m 0, fun x => is_const_of_deriv_eq_zero hm hzero x 0⟩
    obtain ⟨z, hz⟩ := not_forall.mp hzero
    have hz' := (hroots z).resolve_left hz
    have hneg (x : ℝ) : deriv m x = -2 := by
      rcases hroots x with hx | hx
      · have hone : (-1 : ℝ) ∈ uIcc (deriv m z) (deriv m x) := by
          rw [hz', hx]
          norm_num [uIcc]
        obtain ⟨y, _, hy⟩ := intermediate_value_uIcc (a := z) (b := x) hd.continuousOn hone
        rcases hroots y with h | h <;> linarith
      · exact hx
    have hflat (x : ℝ) : HasDerivAt (fun y => m y + 2 * y) 0 x := by
      simpa only [id_eq, hneg x, mul_one, neg_add_cancel] using
        ((hm x).hasDerivAt.fun_add ((hasDerivAt_id x).const_mul 2))
    have href (x : ℝ) := is_const_of_deriv_eq_zero
      (fun y => (hflat y).differentiableAt) (fun y => (hflat y).deriv) x 0
    exact Or.inr ⟨m 0, fun x => by have h : m x + 2*x = m 0 + 2*0 := href x; linarith⟩
  · rintro (⟨c, hc⟩ | ⟨c, hc⟩) x
    · rw [show m = fun _ => c from funext hc]
      simp [varianceMultiplier]
    · have h : HasDerivAt (fun y : ℝ => c - 2 * y) (-2) x := by
        simpa using (hasDerivAt_const x c).fun_sub ((hasDerivAt_id x).const_mul 2)
      rw [show m = (fun y => c - 2 * y) from funext hc]
      norm_num [varianceMultiplier, h.deriv]

theorem bounded_variance_one_iff_constant {m : ℝ → ℝ} (hm : Differentiable ℝ m)
    (hd : Continuous (deriv m)) (hb : ∃ C : ℝ, ∀ x, |m x| ≤ C) :
    (∀ x, varianceMultiplier m x = 1) ↔ ∃ c : ℝ, ∀ x, m x = c := by
  rw [variance_one_iff_translation_or_reflection hm hd]
  constructor
  · rintro (hc | ⟨c, h⟩)
    · exact hc
    · obtain ⟨C, hC⟩ := hb
      have hl := (abs_le.mp (hC ((c + C + 1) / 2))).1
      rw [h] at hl
      linarith
  · exact Or.inl

/-- A bounded nonconstant state-dependent bias separates spot variance throughout
one open interval by a common positive amount. -/
theorem nonconstant_gap_on_interval {m : ℝ → ℝ} (hm : Differentiable ℝ m)
    (hd : Continuous (deriv m)) (hb : ∃ C : ℝ, ∀ x, |m x| ≤ C)
    (hn : ¬ ∃ c : ℝ, ∀ x, m x = c) :
    ∃ l u ε : ℝ, l < u ∧ 0 < ε ∧ ∀ y ∈ Ioo l u, ε ≤ |varianceMultiplier m y - 1| := by
  obtain ⟨x, hx⟩ := not_forall.mp (mt (bounded_variance_one_iff_constant hm hd hb).mp hn)
  let D := fun y => |varianceMultiplier m y - 1|
  have hD : Continuous D := (((continuous_const.add hd).pow 2).sub continuous_const).abs
  have hp : 0 < D x := abs_pos.mpr (sub_ne_zero.mpr hx)
  have ho : IsOpen {y | D x / 2 < D y} := isOpen_lt continuous_const hD
  have hmem : x ∈ {y | D x / 2 < D y} := by change D x / 2 < D x; linarith
  obtain ⟨R, hR, hsub⟩ := Metric.mem_nhds_iff.mp (ho.mem_nhds hmem)
  refine ⟨x - R, x + R, D x / 2, by linarith, by linarith, ?_⟩
  intro y hy
  apply le_of_lt
  apply hsub
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- A probability law with full support assigns positive mass to a fixed-size gap.
The statement also applies to an arbitrary measure positive on nonempty open sets. -/
theorem nonconstant_gap_positive_measure (μ : Measure ℝ) [μ.IsOpenPosMeasure]
    {m : ℝ → ℝ} (hm : Differentiable ℝ m) (hd : Continuous (deriv m))
    (hb : ∃ C : ℝ, ∀ x, |m x| ≤ C) (hn : ¬ ∃ c : ℝ, ∀ x, m x = c) :
    ∃ ε : ℝ, 0 < ε ∧ 0 < μ {y | ε ≤ |varianceMultiplier m y - 1|} := by
  obtain ⟨l, u, ε, hlu, hε, hgap⟩ := nonconstant_gap_on_interval hm hd hb hn
  exact ⟨ε, hε, (IsOpen.measure_pos μ isOpen_Ioo (nonempty_Ioo.mpr hlu)).trans_le
    (measure_mono (fun _ hy => hgap _ hy))⟩

def responseA (_x : ℝ) : ℝ := 1 / 2

def responseB (x : ℝ) : ℝ := (1 + Real.tanh x) / 2

def biasProfile (a : ℝ) (r : ℝ → ℝ) (x : ℝ) : ℝ := (a / 2) * r x

theorem responses_admissible (x : ℝ) :
    0 < responseA x ∧ responseA x < 1 ∧ 0 < responseB x ∧ responseB x < 1 := by
  unfold responseA responseB
  constructor
  · norm_num
  constructor
  · norm_num
  constructor <;> linarith [Real.neg_one_lt_tanh x, Real.tanh_lt_one x]

theorem common_bias_at_zero (g a : ℝ) :
    signExperiment (responseA 0) (blockQuoteError g a) = a / 4 ∧
    signExperiment (responseB 0) (blockQuoteError g a) = a / 4 := by
  simp only [mean_block_quote_error, responseA, responseB, Real.tanh_zero, add_zero]
  constructor <;> ring

theorem variance_A (a x : ℝ) : varianceMultiplier (biasProfile a responseA) x = 1 := by
  change (1 + deriv (fun _ : ℝ => a / 2 * (1 / 2)) x) ^ 2 = 1
  simp

theorem variance_B (a x : ℝ) :
    varianceMultiplier (biasProfile a responseB) x =
      (1 + (a / 4) * (1 / Real.cosh x ^ 2)) ^ 2 := by
  have ht : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
    simpa only [← sq, Real.cosh_sq_sub_sinh_sq] using
      (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have h : HasDerivAt (biasProfile a responseB) ((a / 4) * (1 / Real.cosh x ^ 2)) x := by
    convert (((hasDerivAt_const x (1 : ℝ)).add ht).div_const 2).const_mul (a / 2) using 1 <;>
      first | rfl | ring
  simp only [varianceMultiplier, h.deriv]

theorem variance_B_gt_A {a : ℝ} (ha : 0 < a) (x : ℝ) :
    varianceMultiplier (biasProfile a responseA) x < varianceMultiplier (biasProfile a responseB) x := by
  rw [variance_A, variance_B]
  have hp : 0 < (a / 4) * (1 / Real.cosh x ^ 2) := by have := Real.cosh_pos x; positivity
  nlinarith [sq_nonneg ((a / 4) * (1 / Real.cosh x ^ 2))]

end

end PoetFormal.EndogenousSpotMarketSplit
