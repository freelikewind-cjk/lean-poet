import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Measure.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Finite and analytic steps for the endogenous-clock spot covariance problem.
The continuous-time probabilistic argument is in
`research/endogenous-spot-poet/counterexample.md`. -/

open Finset
open scoped BigOperators

namespace PoetFormal.EndogenousSpotClock

noncomputable section

/-- The two durations as shares of the block's total length. -/
def firstWeight (c u : ℝ) : ℝ := (1 + c * u) / 2

def secondWeight (c u : ℝ) : ℝ := (1 - c * u) / 2

def blockNoise (c u v : ℝ) : ℝ :=
  firstWeight c u * u + secondWeight c u * v

/-- Expectation for two independent fair signs, conditional on the block coefficient. -/
def fairPairMean (f : ℝ → ℝ → ℝ) : ℝ :=
  (f 1 1 + f 1 (-1) + f (-1) 1 + f (-1) (-1)) / 4

theorem weights_valid {c u : ℝ} (hc : |c| < 1) (hu : |u| = 1) :
    0 < firstWeight c u ∧ 0 < secondWeight c u ∧
    firstWeight c u + secondWeight c u = 1 := by
  have h : |c * u| < 1 := by simpa [abs_mul, hu] using hc
  obtain ⟨hl, hr⟩ := abs_lt.mp h
  unfold firstWeight secondWeight
  exact ⟨by linarith, by linarith, by ring⟩

theorem block_noise_decomposition (c u v : ℝ) (hu : u ^ 2 = 1) :
    blockNoise c u v = (u + v + c * (1 - u * v)) / 2 := by
  unfold blockNoise firstWeight secondWeight
  linear_combination c / 2 * hu

theorem duration_weighted_mean (c : ℝ) :
    fairPairMean (blockNoise c) = c / 2 := by
  unfold fairPairMean blockNoise firstWeight secondWeight
  ring

theorem equal_weighted_mean :
    fairPairMean (fun u v => (u + v) / 2) = 0 := by norm_num [fairPairMean]

def effectivePrice (a x : ℝ) : ℝ := x + (a / 2) * Real.tanh x

def effectiveLoading (a x : ℝ) : ℝ := 1 + (a / 2) * (1 / Real.cosh x ^ 2)

theorem effectivePrice_hasDerivAt (a x : ℝ) :
    HasDerivAt (effectivePrice a) (effectiveLoading a x) x := by
  have h := (Real.hasDerivAt_sinh x).div (Real.hasDerivAt_cosh x) (Real.cosh_pos x).ne'
  have ht : HasDerivAt Real.tanh (1 / Real.cosh x ^ 2) x := by
    rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
    simpa only [← sq, Real.cosh_sq_sub_sinh_sq] using h
  exact (hasDerivAt_id x).add (ht.const_mul (a / 2))

theorem effectiveLoading_gt_one {a : ℝ} (ha : 0 < a) (x : ℝ) :
    1 < effectiveLoading a x := by
  unfold effectiveLoading
  have hp := Real.cosh_pos x
  have hd : 0 < a / 2 * (1 / Real.cosh x ^ 2) := by positivity
  linarith

/-- Both the off-diagonal covariance (v=1) and variance (v=2) increase. -/
theorem spot_entry_increases {a v : ℝ} (ha : 0 < a) (hv : 0 < v) (x y : ℝ) :
    v < effectiveLoading a x * effectiveLoading a y * v := by
  have hx := effectiveLoading_gt_one ha x
  have hy := effectiveLoading_gt_one ha y
  have hxy : 1 < effectiveLoading a x * effectiveLoading a y := by
    nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
  nlinarith [mul_pos (sub_pos.mpr hxy) hv]

theorem spot_variance_at_zero :
    2 * effectiveLoading (1/4) 0 ^ 2 = 81 / 32 := by
  norm_num [effectiveLoading, Real.cosh_zero]

theorem variance_gap_of_cosh_le_two (x : ℝ) (hx : Real.cosh x ≤ 2) :
    1 / 8 < 2 * effectiveLoading (1/4) x ^ 2 - 2 := by
  have hc := Real.cosh_pos x
  have hs : Real.cosh x ^ 2 ≤ 4 := by nlinarith [mul_nonneg (sub_nonneg.mpr hx) hc.le]
  have hi : (1/4 : ℝ) ≤ 1 / Real.cosh x ^ 2 := by
    apply (le_div_iff₀ (sq_pos_of_pos hc)).2
    linarith
  have hd : (33/32 : ℝ) ≤ effectiveLoading (1/4) x := by
    unfold effectiveLoading
    linarith
  nlinarith [sq_nonneg (effectiveLoading (1/4) x - 33/32)]

/-- The entrywise change caused by residual shrinkage in LLZ (2.9)–(2.11). -/
theorem threshold_change {common residual shrunk ρ : ℝ} (h : |shrunk - residual| ≤ ρ) :
    |(common + shrunk) - (common + residual)| ≤ ρ := by
  simpa only [add_sub_add_left_eq_sub] using h

private theorem product_perturbation (x y dx dy d : ℝ) (hx : |dx| ≤ d) (hy : |dy| ≤ d) :
    |(x + dx) * (y + dy) - x * y| ≤ d * (|x| + |y|) + d ^ 2 := by
  have hd : 0 ≤ d := (abs_nonneg dx).trans hx
  calc
    _ = |dx * y + dy * x + dx * dy| := by congr 1; ring
    _ ≤ (|dx * y| + |dy * x|) + |dx * dy| :=
      (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    _ = |dx| * |y| + |dy| * |x| + |dx| * |dy| := by rw [abs_mul, abs_mul, abs_mul]
    _ ≤ d * |y| + d * |x| + d * d := by gcongr
    _ = _ := by ring

/-- Deterministic error transfer in the raw kernel-weighted covariance (2.8). -/
theorem weighted_covariance_perturbation {ι : Type*} (s : Finset ι)
    (w x y dx dy : ι → ℝ) (d : ℝ) (hw : ∀ j ∈ s, 0 ≤ w j)
    (hx : ∀ j ∈ s, |dx j| ≤ d) (hy : ∀ j ∈ s, |dy j| ≤ d) :
    |(∑ j ∈ s, w j * ((x j + dx j) * (y j + dy j))) -
      ∑ j ∈ s, w j * (x j * y j)| ≤
      d * (∑ j ∈ s, w j * (|x j| + |y j|)) + d ^ 2 * (∑ j ∈ s, w j) := by
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ s, w j * (d * (|x j| + |y j|) + d ^ 2) := by
      apply Finset.sum_le_sum
      intro j hj
      rw [← mul_sub, abs_mul, abs_of_nonneg (hw j hj)]
      exact mul_le_mul_of_nonneg_left
        (product_perturbation _ _ _ _ _ (hx j hj) (hy j hj)) (hw j hj)
    _ = _ := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring

/-- Summation by parts on a consecutive block in trade order. -/
theorem trade_block_abel (c S : ℕ → ℝ) (m : ℕ) :
    (∑ j ∈ range m, c j * (S (j+1) - S j)) =
      c m * S m - c 0 * S 0 + ∑ j ∈ range m, (c j - c (j+1)) * S (j+1) := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, sum_range_succ, ih]; ring

/-- Freezing a possibly rough noise amplitude on a local block costs its
oscillation times the sum of absolute marks on that block. -/
theorem trade_block_oscillation_bound {ι : Type*} (s : Finset ι) (c e : ι → ℝ)
    (c₀ δ : ℝ) (hc : ∀ i ∈ s, |c i - c₀| ≤ δ) :
    |∑ i ∈ s, c i * e i| ≤ |c₀| * |∑ i ∈ s, e i| + δ * ∑ i ∈ s, |e i| := by
  have split : (∑ i ∈ s, c i * e i) =
      c₀ * (∑ i ∈ s, e i) + ∑ i ∈ s, (c i - c₀) * e i := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [split]
  apply (abs_add_le _ _).trans
  rw [abs_mul]
  apply add_le_add le_rfl
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hc i hi) (abs_nonneg _)

/-- A pathwise bound valid at a data-selected block, provided its partial sums are bounded. -/
theorem trade_block_variation_bound (c S : ℕ → ℝ) (m : ℕ) (B : ℝ) (h0 : S 0 = 0)
    (hs : ∀ j ≤ m, |S j| ≤ B) :
    |∑ j ∈ range m, c j * (S (j+1) - S j)| ≤
      (|c m| + ∑ j ∈ range m, |c j - c (j+1)|) * B := by
  rw [trade_block_abel, h0, mul_zero, sub_zero, add_mul]
  apply (abs_add_le _ _).trans
  apply add_le_add
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hs m le_rfl) (abs_nonneg _)
  · apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro j hj
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hs _ (mem_range.mp hj)) (abs_nonneg _)

/-- Whitening by a known positive amplitude removes that amplitude from the
event-noise sum, including when the indices were chosen using the errors. -/
theorem inverse_scale_noise_sum {ι : Type*} (s : Finset ι) (x c e : ι → ℝ)
    (g : ℝ) (hc : ∀ j ∈ s, c j ≠ 0) :
    (∑ j ∈ s, (x j + g * c j * e j) / c j) =
      (∑ j ∈ s, x j / c j) + g * (∑ j ∈ s, e j) := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j hj
  field_simp [hc j hj]

/-- In the two observation models with a common signed noise scale, the common
Gaussian innovation cancels. Only the change in the price transform remains. -/
theorem coupled_quote_difference (x shift encoded s z : ℝ) (hs : s ^ 2 = 1) :
    (x + shift + encoded * s * (-s + z) / 2) -
      (x + encoded * s * (s + z) / 2) = shift - encoded := by
  linear_combination -encoded * hs

/-- At a hit, the change in the efficient price is exactly absorbed by the two
positive amplitudes. Both models use the very same sign innovation. -/
theorem exact_positive_scale_quotes (x w baseline signed f s : ℝ) (hhit : signed * s = f) :
    (x + w * f) + (baseline - w * signed / 2) * s =
      x + (baseline + w * signed / 2) * s := by
  linear_combination -w * hhit

/-- The common-factor covariance shift passes undiminished to every portfolio
with signed weights that sum to one. -/
theorem common_shift_portfolio {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hbudget : ∑ i ∈ s, w i = 1) (shift : ℝ) :
    (∑ i ∈ s, ∑ j ∈ s, w i * w j * shift) = shift := by
  calc
    _ = ∑ i ∈ s, (w i * shift) * (∑ j ∈ s, w j) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = shift := by simp [hbudget, ← Finset.sum_mul]

/-- If an observation event transfers between the two laws with discrepancy d,
truths separated by 2ε impose a joint lower bound on the two estimation errors.
The first truth is constant and the second can be random. -/
theorem two_law_risk_bound {Ω : Type*} [MeasurableSpace Ω]
    (P Q : MeasureTheory.Measure Ω) (estimate target : Ω → ℝ) (v ε : ℝ) (d : ENNReal)
    (h : Q {ω | ε < |estimate ω - v|} ≤ P {ω | ε < |estimate ω - v|} + d) :
    Q {ω | 2 * ε < |target ω - v|} ≤
      (P {ω | ε < |estimate ω - v|} + d) + Q {ω | ε < |estimate ω - target ω|} := by
  have sub : {ω | 2 * ε < |target ω - v|} ⊆
      {ω | ε < |estimate ω - v|} ∪ {ω | ε < |estimate ω - target ω|} := by
    intro ω hgap
    change 2 * ε < |target ω - v| at hgap
    change ε < |estimate ω - v| ∨ ε < |estimate ω - target ω|
    by_contra! hclose
    have htri := abs_sub_le (target ω) (estimate ω) v
    rw [abs_sub_comm (target ω) (estimate ω)] at htri
    linarith [hclose.1, hclose.2]
  exact (MeasureTheory.measure_mono sub).trans
    ((MeasureTheory.measure_union_le _ _).trans (add_le_add h le_rfl))

/-- When the observation laws coincide, at the two explicit common-factor
targets the error probabilities sum to at least one for every sample size. -/
theorem indistinguishable_covariance_risk {Ω : Type*} [MeasurableSpace Ω]
    (law : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure law]
    (estimate : Ω → ℝ) (idiosyncratic : ℝ) :
    1 ≤ law {ω | (1/4 : ℝ) < |estimate ω - (idiosyncratic + 1)|} +
      law {ω | (1/4 : ℝ) < |estimate ω - (idiosyncratic + 25/16)|} := by
  have bound := two_law_risk_bound law law estimate (fun _ => idiosyncratic + 25/16)
    (idiosyncratic + 1) (1/4) 0 (by simp)
  have gap : 2 * (1/4 : ℝ) < |(idiosyncratic + 25/16) - (idiosyncratic + 1)| := by
    rw [show (idiosyncratic + 25/16) - (idiosyncratic + 1) = 9/16 by ring]
    norm_num
  have whole : { _ω : Ω | 2 * (1/4 : ℝ) < |(idiosyncratic + 25/16) -
      (idiosyncratic + 1)|} = Set.univ := Set.eq_univ_of_forall fun _ => gap
  rw [whole] at bound
  simpa only [MeasureTheory.measure_univ, add_zero] using bound

/-- Data available to the statistician include every time stamp and every quote.
The index can include assets, trade numbers, and sampling frequencies. -/
def sampledQuotes {Ω ι : Type*} (time price : Ω → ι → ℝ) (scale : ℝ → ℝ)
    (mark : Ω → ι → ℝ) (ω : Ω) (j : ι) : ℝ × ℝ :=
  (time ω j, price ω j + scale (time ω j) * mark ω j)

/-- Risk of an arbitrary estimator applied to the two full data panels in the
common-factor construction. Its probabilistic input is the simultaneous hitting
identity. The manuscript establishes that input by constructing stopping times. -/
theorem exact_market_panel_risk {Ω ι : Type*} [MeasurableSpace Ω]
    (law : MeasureTheory.Measure Ω) [MeasureTheory.IsProbabilityMeasure law]
    (time price state mark : Ω → ι → ℝ) (w g : ℝ → ℝ) (baseline idiosyncratic : ℝ)
    (stat : (ι → ℝ × ℝ) → ℝ)
    (hhit : ∀ᵐ ω ∂law, ∀ j, w (time ω j) = 0 ∨ g (time ω j) * mark ω j = state ω j) :
    let dataA := sampledQuotes time price (fun u => baseline + w u * g u / 2) mark
    let dataB := sampledQuotes time (fun ω j => price ω j + w (time ω j) * state ω j)
      (fun u => baseline - w u * g u / 2) mark
    1 ≤ law {ω | (1/4 : ℝ) < |stat (dataA ω) - (idiosyncratic + 1)|} +
      law {ω | (1/4 : ℝ) < |stat (dataB ω) - (idiosyncratic + 25/16)|} := by
  intro dataA dataB
  have heq : dataB =ᵐ[law] dataA := by
    filter_upwards [hhit] with ω hω
    funext j
    apply Prod.ext
    · rfl
    · change (price ω j + w (time ω j) * state ω j) +
          (baseline - w (time ω j) * g (time ω j) / 2) * mark ω j =
        price ω j + (baseline + w (time ω j) * g (time ω j) / 2) * mark ω j
      rcases hω j with hz | h
      · simp [hz]
      · exact exact_positive_scale_quotes _ _ _ _ _ _ h
  have hm : law {ω | (1/4 : ℝ) < |stat (dataB ω) - (idiosyncratic + 25/16)|} =
      law {ω | (1/4 : ℝ) < |stat (dataA ω) - (idiosyncratic + 25/16)|} := by
    apply MeasureTheory.measure_congr
    filter_upwards [heq] with ω hω
    simp only [hω]
  rw [hm]
  exact indistinguishable_covariance_risk law (fun ω => stat (dataA ω)) idiosyncratic

end
end PoetFormal.EndogenousSpotClock
