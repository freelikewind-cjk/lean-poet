import PoetFormal.LaplaceBounds
import Mathlib.Probability.Moments.Basic

/-! # Chernoff conversion for the proved bounded-block Laplace shape

The optimization covers either sign and allows scale C=0. Integrability of
the exponential is proved from the actual bounded random variable.
-/

open MeasureTheory ProbabilityTheory
namespace PoetFormal
noncomputable section

def bernsteinChernoffParameter (V C x : ℝ) : ℝ := x / (2 * V + C * x)

theorem bernsteinChernoffParameter_pos {V C x : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hx : 0 < x) :
    0 < bernsteinChernoffParameter V C x := by
  unfold bernsteinChernoffParameter
  positivity

theorem bernsteinChernoffParameter_window {V C x : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hx : 0 < x) :
    |bernsteinChernoffParameter V C x| * C < 1 := by
  rw [abs_of_pos (bernsteinChernoffParameter_pos hV hC hx)]
  unfold bernsteinChernoffParameter
  rw [div_mul_eq_mul_div]
  apply (div_lt_one (by positivity : 0 < 2 * V + C * x)).mpr
  nlinarith only [hV]

theorem bernsteinChernoff_exponent {V C x : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hx : 0 < x) :
    -bernsteinChernoffParameter V C x * x +
      V * (bernsteinChernoffParameter V C x) ^ 2 / (1 - bernsteinChernoffParameter V C x * C) =
      -x ^ 2 / (4 * V + 2 * C * x) := by
  have hd : 0 < 2 * V + C * x := by positivity
  have hd2 : 0 < 4 * V + 2 * C * x := by positivity
  have he : 1 - bernsteinChernoffParameter V C x * C = (2 * V) / (2 * V + C * x) := by
    unfold bernsteinChernoffParameter
    field_simp
    ring
  rw [he]
  unfold bernsteinChernoffParameter
  field_simp [hd.ne', hd2.ne', hV.ne']
  ring

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem bounded_bernstein_upper_tail {X : Ω → ℝ} {M V C : ℝ}
    (hX : Measurable X) (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hV : 0 < V) (hC : 0 ≤ C)
    (hL : ∀ t, |t| * C < 1 → blockLogLaplace μ X t ≤ V * t ^ 2 / (1 - |t| * C))
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ X ω} ≤ Real.exp (-x ^ 2 / (4 * V + 2 * C * x)) := by
  let t := bernsteinChernoffParameter V C x
  have ht : 0 < t := bernsteinChernoffParameter_pos hV hC hx
  have hw : |t| * C < 1 := bernsteinChernoffParameter_window hV hC hx
  have hi := (bounded_exp_memLp μ hX hM t 1).integrable le_rfl
  have h := measure_ge_le_exp_cgf (μ := μ) (X := X) x ht.le hi
  change μ.real {ω | x ≤ X ω} ≤ Real.exp (-t * x + blockLogLaplace μ X t) at h
  apply h.trans
  apply Real.exp_le_exp.mpr
  have hlog := hL t hw
  rw [abs_of_pos ht] at hlog
  calc
    _ ≤ -t * x + V * t ^ 2 / (1 - t * C) := add_le_add (le_refl _) hlog
    _ = _ := bernsteinChernoff_exponent hV hC hx

theorem bounded_bernstein_abs_tail_real {X : Ω → ℝ} {M V C : ℝ}
    (hX : Measurable X) (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hV : 0 < V) (hC : 0 ≤ C)
    (hL : ∀ t, |t| * C < 1 → blockLogLaplace μ X t ≤ V * t ^ 2 / (1 - |t| * C))
    {x : ℝ} (hx : 0 < x) :
    μ.real {ω | x ≤ |X ω|} ≤ 2 * Real.exp (-x ^ 2 / (4 * V + 2 * C * x)) := by
  have hnM : ∀ᵐ ω ∂μ, |(-X ω)| ≤ M := by simpa only [abs_neg] using hM
  have hnL (t : ℝ) (ht : |t| * C < 1) :
      blockLogLaplace μ (fun ω => -X ω) t ≤ V * t ^ 2 / (1 - |t| * C) := by
    have h := hL (-t) (by simpa only [abs_neg] using ht)
    simpa only [blockLogLaplace, blockLaplace, neg_mul, mul_neg, abs_neg, neg_sq] using h
  have hp := bounded_bernstein_upper_tail μ hX hM hV hC hL hx
  have hn := bounded_bernstein_upper_tail μ hX.neg hnM hV hC hnL hx
  have he : {ω | x ≤ |X ω|} = {ω | x ≤ X ω} ∪ {ω | x ≤ -X ω} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_union, le_abs]
  rw [he]
  exact (measureReal_union_le _ _).trans ((add_le_add hp hn).trans_eq (by ring))

theorem bounded_bernstein_abs_tail {X : Ω → ℝ} {M V C : ℝ}
    (hX : Measurable X) (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hV : 0 < V) (hC : 0 ≤ C)
    (hL : ∀ t, |t| * C < 1 → blockLogLaplace μ X t ≤ V * t ^ 2 / (1 - |t| * C))
    {x : ℝ} (hx : 0 < x) :
    μ {ω | x ≤ |X ω|} ≤ 2 * ENNReal.ofReal (Real.exp (-x ^ 2 / (4 * V + 2 * C * x))) := by
  have h := ENNReal.ofReal_le_ofReal (bounded_bernstein_abs_tail_real μ hX hM hV hC hL hx)
  simpa only [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top μ _),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat] using h

end
end PoetFormal
