import PoetFormal.MixingCovariance
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.PSeries

/-! # Summable covariance envelopes from stretched-exponential mixing

This module supplies the analytic part of POET Lemma C.5. The decay exponent
can be any positive real number, including exponents below one.
-/

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped BigOperators ProbabilityTheory

namespace PoetFormal.Mixing
noncomputable section

variable {Ω : Type*}

theorem summable_exp_neg_rpow {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Summable (fun n : ℕ => Real.exp (-c * (n : ℝ) ^ r)) := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ) ^ r) atTop atTop :=
    (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop
  have ho := (isLittleO_exp_neg_mul_rpow_atTop hc (-2 / r)).comp_tendsto ht
  have heq : (fun n : ℕ => ((n : ℝ) ^ r) ^ (-2 / r)) =
      (fun n : ℕ => (n : ℝ) ^ (-2 : ℝ)) := by
    funext n
    rw [← Real.rpow_mul (Nat.cast_nonneg n)]
    congr 1
    field_simp
  simp only [Function.comp_def] at ho
  rw [heq] at ho
  exact summable_of_isBigO_nat (Real.summable_nat_rpow.mpr (by norm_num)) ho.isBigO

/-- Davydov with fourth moments: the dependence penalty is the square root
of the alpha coefficient. -/
theorem abs_covariance_le_sqrt_alpha {m₁ m₂ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {f g : Ω → ℝ} (hf : Measurable[m₁] f) (hg : Measurable[m₂] g)
    (hf4 : MemLp f 4 μ) (hg4 : MemLp g 4 μ) :
    |cov[f, g; μ]| ≤ 8 * Real.sqrt (alphaMixCoeff μ m₁ m₂) *
      (eLpNorm f 4 μ).toReal * (eLpNorm g 4 μ).toReal := by
  have h := abs_covariance_le_davydov h₁ h₂ hf hg
    (p := 4) (q := 4) (by norm_num) (by norm_num) (by norm_num)
    (by simpa using hf4) (by simpa using hg4)
  norm_num only [show (1 - 1 / (4 : ℝ) - 1 / 4) = 1 / 2 by norm_num,
    show ENNReal.ofReal (4 : ℝ) = 4 by norm_num] at h
  simpa only [Real.sqrt_eq_rpow] using h

/-- Uniform L4 bounds and a mixing envelope give a covariance envelope.
No covariance or estimator rate is an input. -/
theorem abs_covariance_le_exp {m₁ m₂ mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ)
    {f g : Ω → ℝ} (hf : Measurable[m₁] f) (hg : Measurable[m₂] g)
    (hf4 : MemLp f 4 μ) (hg4 : MemLp g 4 μ)
    {D c r : ℝ} (hD : 0 ≤ D) (n : ℕ)
    (hfD : (eLpNorm f 4 μ).toReal ≤ D) (hgD : (eLpNorm g 4 μ).toReal ≤ D)
    (ha : alphaMixCoeff μ m₁ m₂ ≤ Real.exp (-c * (n : ℝ) ^ r)) :
    |cov[f, g; μ]| ≤ 8 * D ^ 2 * Real.exp (-(c / 2) * (n : ℝ) ^ r) := by
  have hs : Real.sqrt (Real.exp (-c * (n : ℝ) ^ r)) =
      Real.exp (-(c / 2) * (n : ℝ) ^ r) := by
    rw [Real.sqrt_eq_rpow, ← Real.exp_mul]
    congr 1
    ring
  calc
    _ ≤ 8 * Real.sqrt (alphaMixCoeff μ m₁ m₂) *
        (eLpNorm f 4 μ).toReal * (eLpNorm g 4 μ).toReal :=
      abs_covariance_le_sqrt_alpha h₁ h₂ hf hg hf4 hg4
    _ ≤ 8 * Real.sqrt (Real.exp (-c * (n : ℝ) ^ r)) * D * D := by
      gcongr
    _ = _ := by rw [hs]; ring

/-- A two-sided lag envelope, with a constant independent of the sample size. -/
def covarianceEnvelope (D c r : ℝ) (k : ℤ) : ℝ :=
  8 * D ^ 2 * Real.exp (-(c / 2) * (k.natAbs : ℝ) ^ r)

theorem covarianceEnvelope_nonneg (D c r : ℝ) (k : ℤ) :
    0 ≤ covarianceEnvelope D c r k := by unfold covarianceEnvelope; positivity

theorem summable_covarianceEnvelope (D : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    Summable (covarianceEnvelope D c r) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa [covarianceEnvelope] using
    (summable_exp_neg_rpow (half_pos hc) hr).mul_left (8 * D ^ 2)

/-- Finite time windows are dominated by the same two-sided sum, whatever
their length or the position of the selected column. -/
theorem sum_covarianceEnvelope_le_tsum {T : ℕ} (D : ℝ) {c r : ℝ}
    (hc : 0 < c) (hr : 0 < r) (t : Fin T) :
    ∑ s : Fin T, covarianceEnvelope D c r ((s : ℤ) - (t : ℤ)) ≤
      ∑' k : ℤ, covarianceEnvelope D c r k := by
  have hi : Function.Injective (fun s : Fin T => (s : ℤ) - (t : ℤ)) := by
    intro a b hab
    apply Fin.ext
    have hab' : (a.val : ℤ) = (b.val : ℤ) := sub_left_injective hab
    exact_mod_cast hab'
  simpa only [tsum_fintype] using
    (hasSum_fintype (fun s : Fin T => covarianceEnvelope D c r ((s : ℤ) - (t : ℤ)))).summable.tsum_le_tsum_of_inj
      (fun s : Fin T => (s : ℤ) - (t : ℤ)) hi
      (fun k _ => covarianceEnvelope_nonneg D c r k) (fun _ => le_rfl)
      (summable_covarianceEnvelope D hc hr)

end
end PoetFormal.Mixing
