import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # The nonaligned terminal pseudo-return of the LLZ estimator

This module verifies the triangular mass, the floor-grid geometry, the
individual return weight and the pathwise divergence implication. The
stochastic bounds for the price smoothing and for the remaining matrix are
proved in the accompanying mathematical note.
-/

namespace PoetFormal.EndogenousSpotEndpointAudit

open Set Filter MeasureTheory
open scoped Topology BigOperators NNReal

noncomputable section

def triangle (x : ℝ) : ℝ := max 0 (1 - |x|)

theorem triangle_left {x : ℝ} (hx : x ∈ Icc (-1) 0) : triangle x = 1 + x := by
  rw [triangle, abs_of_nonpos hx.2, sub_neg_eq_add, max_eq_right]
  linarith [hx.1]

theorem triangle_right {x : ℝ} (hx : x ∈ Icc 0 1) : triangle x = 1 - x := by
  rw [triangle, abs_of_nonneg hx.1, max_eq_right (sub_nonneg.mpr hx.2)]

theorem retained_mass : (∫ x in (-1 : ℝ)..1/2, triangle x) = 7/8 := by
  have hc : Continuous triangle := continuous_const.max (continuous_const.sub continuous_abs)
  have left : (∫ x in (-1 : ℝ)..0, triangle x) = (1 : ℝ)/2 := by
    rw [intervalIntegral.integral_congr (g := fun x => 1+x) (fun _ hx =>
      triangle_left (by simpa only [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] using hx))]
    rw [intervalIntegral.integral_add (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_id]
  have right : (∫ x in (0 : ℝ)..1/2, triangle x) = (3 : ℝ)/8 := by
    rw [intervalIntegral.integral_congr (g := fun x => 1-x) (fun x hx =>
      triangle_right (by
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
        exact ⟨hx.1, hx.2.trans (by norm_num)⟩))]
    rw [intervalIntegral.integral_sub (f := fun _ : ℝ => (1:ℝ)) (g := fun x : ℝ => x)
      (continuous_const.intervalIntegrable _ _) (continuous_id.intervalIntegrable _ _)]
    norm_num [integral_id]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hc.intervalIntegrable (-1) 0) (hc.intervalIntegrable 0 (1/2)), left, right]
  norm_num

private theorem sum_index (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) = (n : ℝ)*((n : ℝ)-1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

/-- With precisely 2q mesh intervals per bandwidth, the left side contains
offsets -2q through -1 and the right side contains offsets 0 through R. These
are the actual triangular quadrature weights at an aligned kernel centre. -/
def sampledMass (q R : ℕ) : ℝ :=
    ((∑ j ∈ Finset.range (2*q), (j : ℝ)/(2*(q : ℝ))) +
     ∑ j ∈ Finset.range (R+1), (1 - (j : ℝ)/(2*(q : ℝ)))) / (2*(q : ℝ))

private theorem sampledMass_eq {q : ℕ} (R : ℕ) :
    sampledMass q R =
      (((2*(q:ℝ))*(2*(q:ℝ)-1)/2)/(2*(q:ℝ))+
      ((R:ℝ)+1 - (((R:ℝ)+1)*R/2)/(2*(q:ℝ))))/(2*(q:ℝ)) := by
  simp only [sampledMass, ← Finset.sum_div, Finset.sum_sub_distrib, sum_index,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  push_cast
  ring

theorem sampled_full_mass {q : ℕ} (hq : 0 < q) : sampledMass q (2*q) = 1 := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [sampledMass_eq]
  push_cast
  field_simp
  ring

theorem sampled_last_mass {q : ℕ} (hq : 0 < q) :
    sampledMass q q = 7/8 + 1/(8*(q:ℝ)) := by
  have hp : (0:ℝ) < q := by exact_mod_cast hq
  rw [sampledMass_eq]
  field_simp
  ring

/-- LLZ's floor rule for any positive terminal gap smaller than one step. -/
theorem floor_grid {N : ℕ} {r : ℝ} (hN : 0 < N) (hr : 0 ≤ r)
    (hgap : ((N : ℝ) + 1)*r < 1) :
    ⌊1 / ((1-r)/(N : ℝ))⌋₊ = N := by
  have hNp : 0 < (N : ℝ) := by exact_mod_cast hN
  have hr' : r < 1 := by nlinarith [mul_nonneg hNp.le hr]
  have hstep : 0 < (1-r)/(N : ℝ) := div_pos (sub_pos.mpr hr') hNp
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [le_div_iff₀ hstep]
    field_simp
    nlinarith [mul_nonneg hNp.le hr]
  · rw [div_lt_iff₀ hstep]
    field_simp
    nlinarith

/-- At the upper endpoint of the target set the scaled triangular kernel gives
a positive weight whenever the last pseudo-time is strictly before one. -/
theorem last_return_weight {b h : ℝ} (hb : 0 ≤ b) (hh : 0 < h) (hbh : b ≤ 2*h) :
    triangle (((1-b/2)-(1-h))/h) / h = b/(2*h^2) := by
  have hx : (((1-b/2)-(1-h))/h) ∈ Icc (0:ℝ) 1 := by
    constructor
    · apply div_nonneg _ hh.le
      linarith
    · apply (div_le_iff₀ hh).mpr
      linarith
  rw [triangle_right hx]
  field_simp
  ring

theorem concrete_weight {m : ℝ} (hm : 1 ≤ m) :
    triangle (((1-(1/m^5)/2)-(1-1/m^3))/(1/m^3)) / (1/m^3) = m/2 := by
  have hp : 0 < m := lt_of_lt_of_le zero_lt_one hm
  have hb : 1/m^5 ≤ 2*(1/m^3) := by
    field_simp
    nlinarith [show m^3 ≤ m^5 from pow_le_pow_right₀ hm (by decide : 3 ≤ 5)]
  rw [last_return_weight (by positivity) (by positivity) hb]
  field_simp

/-- On the trimmed target interval the last return vanishes for every kernel
that is zero on the closed outer right half-line. This includes globally
continuous compactly supported kernels. -/
theorem inactive_last_return {K : ℝ → ℝ} (hk : ∀ u, 1 ≤ u → K u = 0)
    {t τ h : ℝ} (hh : 0 < h) (htrim : τ ≤ t - h) : K ((t-τ)/h) / h = 0 := by
  rw [hk _ ((le_div_iff₀ hh).mpr (by linarith)), zero_div]

theorem inactive_first_return {K : ℝ → ℝ} (hk : ∀ u, u ≤ -1 → K u = 0)
    {t τ h : ℝ} (hh : 0 < h) (htrim : t+h ≤ τ) : K ((t-τ)/h) / h = 0 := by
  rw [hk _ ((div_le_iff₀ hh).mpr (by linarith)), zero_div]

/-- A nonzero last weight is bounded by the miss of the closing time divided
by the squared bandwidth, for a full-line Lipschitz second-stage kernel. -/
theorem lipschitz_last_weight {K : ℝ → ℝ} {C : ℝ≥0} (hk : LipschitzWith C K)
    (hk1 : K 1 = 0) {T r h : ℝ} (hr : 0 ≤ r) (hh : 0 < h) :
    |K (((T-r)-(T-h))/h) / h| ≤ C*r/h^2 := by
  let u := ((T-r)-(T-h))/h
  have hdiff : u-1 = -(r/h) := by
    dsimp [u]
    field_simp
    ring
  have hdist := hk.dist_le_mul u 1
  rw [Real.dist_eq, hk1, sub_zero, Real.dist_eq, hdiff, abs_neg,
    abs_of_nonneg (div_nonneg hr hh.le)] at hdist
  change |K u / h| ≤ _
  rw [abs_div, abs_of_pos hh]
  calc
    |K u|/h ≤ ((C:ℝ)*(r/h))/h := div_le_div_of_nonneg_right hdist hh.le
    _ = _ := by ring

/-- The smaller root of the characteristic polynomial of a real symmetric
two-by-two matrix with diagonal a,d and off-diagonal c. -/
def smallerGramRoot (a c d : ℝ) : ℝ :=
  (a+d-Real.sqrt ((a-d)^2+4*c^2))/2

theorem smallerGramRoot_characteristic (a c d : ℝ) :
    (a-smallerGramRoot a c d)*(d-smallerGramRoot a c d)-c^2 = 0 := by
  have hs := Real.sq_sqrt (show 0 ≤ (a-d)^2+4*c^2 by positivity)
  unfold smallerGramRoot
  nlinarith

/-- The determinant divided by the trace lower-bounds the surviving second
spike. For the two terminal vectors use a = γ‖v‖², d = p and c = √γ ⟪v,1⟫. -/
theorem smallerGramRoot_lower {a c d : ℝ} (htr : 0 < a+d) (hdet : 0 ≤ a*d-c^2) :
    (a*d-c^2)/(a+d) ≤ smallerGramRoot a c d := by
  have hs := Real.sq_sqrt (show 0 ≤ (a-d)^2+4*c^2 by positivity)
  have hs0 := Real.sqrt_nonneg ((a-d)^2+4*c^2)
  have hsle : Real.sqrt ((a-d)^2+4*c^2) ≤ a+d := by
    nlinarith [sq_nonneg (a-d), sq_nonneg c]
  apply (div_le_iff₀ htr).mpr
  unfold smallerGramRoot
  nlinarith [sq_nonneg (a+d-Real.sqrt ((a-d)^2+4*c^2))]

/-- For a continuous terminal path the two smoothed prices have limits
seven eighths of the terminal level and the full terminal level. Once these
limits hold, the last weighted square forces the raw diagonal to diverge. -/
theorem diagonal_diverges {last prev raw weight : ℕ → ℝ} {x : ℝ} (hx : x ≠ 0)
    (hLast : Tendsto last atTop (𝓝 ((7/8 : ℝ)*x)))
    (hPrev : Tendsto prev atTop (𝓝 x)) (hWeight : Tendsto weight atTop atTop)
    (hLower : ∀ᶠ j in atTop, weight j * (last j - prev j)^2 ≤ raw j) :
    Tendsto raw atTop atTop := by
  have hdiff : Tendsto (fun j => last j - prev j) atTop (𝓝 (-x/8)) := by
    convert hLast.sub hPrev using 2
    ring
  have hpos : 0 < (-x/8)^2 := sq_pos_of_ne_zero (by simpa using hx)
  exact tendsto_atTop_mono' atTop hLower (hWeight.atTop_mul_pos hpos (hdiff.pow 2))

end

end PoetFormal.EndogenousSpotEndpointAudit
