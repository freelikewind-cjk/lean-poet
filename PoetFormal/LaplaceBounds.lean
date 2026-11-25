import PoetFormal.MixingCovariance
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Analytic bounds for centered bounded block Laplace transforms

These are inputs to a dependent-block concentration proof. No independence or
concentration conclusion is assumed. The small-argument bound keeps variance,
rather than replacing it by the squared essential supremum.
-/

open MeasureTheory ProbabilityTheory
namespace PoetFormal
noncomputable section

theorem exp_sub_exp_le_tangent (x y : ℝ) :
    Real.exp x - Real.exp y ≤ (x - y) * Real.exp x := by
  have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (y - x)) (Real.exp_nonneg x)
  rw [← Real.exp_add, sub_add_cancel] at h
  nlinarith

theorem abs_exp_sub_exp_le_on {x y b : ℝ} (hx : x ≤ b) (hy : y ≤ b) :
    |Real.exp x - Real.exp y| ≤ |x - y| * Real.exp b := by
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact (exp_sub_exp_le_tangent x y).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hx) (sub_nonneg.mpr hyx))
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    have h := (exp_sub_exp_le_tangent y x).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hy) (sub_nonneg.mpr hxy))
    linarith

theorem abs_exp_sub_one_le_global (x : ℝ) :
    |Real.exp x - 1| ≤ |x| * Real.exp |x| := by
  simpa only [Real.exp_zero, sub_zero] using
    abs_exp_sub_exp_le_on (le_abs_self x) (abs_nonneg x)

theorem abs_log_sub_log_le_above_one {x y : ℝ} (hx : 1 ≤ x) (hy : 1 ≤ y) :
    |Real.log x - Real.log y| ≤ |x - y| := by
  have step {a b : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : b ≤ a) :
      Real.log a - Real.log b ≤ a - b := by
    have ha0 : 0 < a := by linarith
    have hb0 : 0 < b := by linarith
    rw [← Real.log_div ha0.ne' hb0.ne']
    have h := Real.log_le_sub_one_of_pos (div_pos ha0 hb0)
    have he : a / b - 1 = (a - b) / b := by field_simp
    rw [he] at h
    exact h.trans (div_le_self (sub_nonneg.mpr hab) hb)
  rcases le_total y x with hyx | hxy
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log (by linarith) hyx)),
      abs_of_nonneg (sub_nonneg.mpr hyx)]
    exact step hx hy hyx
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.log_le_log (by linarith) hxy)),
      abs_of_nonpos (sub_nonpos.mpr hxy)]
    linarith [step hy hx hxy]

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def blockLaplace (X : Ω → ℝ) (t : ℝ) : ℝ := ∫ ω, Real.exp (t * X ω) ∂μ
def blockLogLaplace (X : Ω → ℝ) (t : ℝ) : ℝ := Real.log (blockLaplace μ X t)

theorem bounded_memLp {X : Ω → ℝ} {M : ℝ} (hX : Measurable X)
    (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (q : ENNReal) : MemLp X q μ := by
  exact (memLp_top_of_bound hX.aestronglyMeasurable M
    (by simpa only [Real.norm_eq_abs] using hM)).mono_exponent le_top

theorem bounded_exp_memLp {X : Ω → ℝ} {M : ℝ} (hX : Measurable X)
    (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (t : ℝ) (q : ENNReal) :
    MemLp (fun ω => Real.exp (t * X ω)) q μ := by
  apply bounded_memLp μ ((hX.const_mul t).exp) (M := Real.exp (|t| * M)) _ q
  filter_upwards [hM] with ω hω
  rw [Real.abs_exp]
  exact Real.exp_le_exp.mpr ((le_abs_self _).trans
    (by simpa only [abs_mul] using mul_le_mul_of_nonneg_left hω (abs_nonneg t)))

theorem one_le_blockLaplace {X : Ω → ℝ} {M : ℝ} (hX : Measurable X)
    (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M) (hzero : (∫ ω, X ω ∂μ) = 0) (t : ℝ) :
    1 ≤ blockLaplace μ X t := by
  have hi := (bounded_memLp μ hX hM 1).integrable le_rfl
  have he := (bounded_exp_memLp μ hX hM t 1).integrable le_rfl
  have h := integral_mono_ae ((hi.const_mul t).add (integrable_const 1)) he
    (.of_forall fun ω => Real.add_one_le_exp (t * X ω))
  simp only [Pi.add_apply] at h
  simpa only [integral_add (hi.const_mul t) (integrable_const 1), integral_const_mul,
    hzero, mul_zero, integral_const, probReal_univ, one_smul, zero_add, blockLaplace] using h

theorem bounded_block_logLaplace_le_variance {X : Ω → ℝ} {M t : ℝ}
    (hX : Measurable X) (hM : ∀ᵐ ω ∂μ, |X ω| ≤ M)
    (hzero : (∫ ω, X ω ∂μ) = 0) (ht : |t| * M ≤ 1) :
    blockLogLaplace μ X t ≤ t ^ 2 * ∫ ω, X ω ^ 2 ∂μ := by
  have h2 := bounded_memLp μ hX hM 2
  have hi := h2.integrable one_le_two
  have hsq : Integrable (fun ω => X ω ^ 2) μ := by
    have h := h2.integrable_mul h2
    change Integrable (fun ω => X ω * X ω) μ at h
    simpa only [pow_two] using h
  have he := (bounded_exp_memLp μ hX hM t 1).integrable le_rfl
  have hlin := (integrable_const (1 : ℝ) (μ := μ)).add (hi.const_mul t)
  change Integrable (fun ω => 1 + t * X ω) μ at hlin
  have hb := integral_mono_ae he
    (((integrable_const 1).add (hi.const_mul t)).add (hsq.const_mul (t ^ 2))) ?_
  · have hl := Real.log_le_sub_one_of_pos
      (lt_of_lt_of_le zero_lt_one (one_le_blockLaplace μ hX hM hzero t))
    simp only [Pi.add_apply] at hb
    rw [integral_add hlin (hsq.const_mul (t ^ 2)),
      integral_add (integrable_const 1) (hi.const_mul t)] at hb
    simp only [integral_const_mul, integral_const, probReal_univ,
      one_smul, hzero, mul_zero, add_zero] at hb
    unfold blockLogLaplace blockLaplace at *
    linarith
  · filter_upwards [hM] with ω hω
    have htx : |t * X ω| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_mul_of_nonneg_left hω (abs_nonneg t)).trans ht
    have h := (le_abs_self _).trans (Real.abs_exp_sub_one_sub_id_le htx)
    change Real.exp (t * X ω) ≤ 1 + t * X ω + t ^ 2 * X ω ^ 2
    nlinarith

end
end PoetFormal
