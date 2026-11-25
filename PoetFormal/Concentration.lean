import StatsMLlib.Probability.Concentration.SubExponential

/-! Scalar concentration used in the centered sample covariance theorem.
The exponential moment assumptions use lower integrals, not potentially
nonintegrable Bochner integrals. No independence between coordinates is used. -/

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators

noncomputable section

namespace PoetFormal

lemma log_two_pos : 0 < log 2 := log_pos (by norm_num)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  [IsProbabilityMeasure μ]

def centeredPsi1Scale (K : ℝ) : ℝ := K + 2 * K / log 2

lemma centeredPsi1Scale_pos {K : ℝ} (hK : 0 < K) : 0 < centeredPsi1Scale K := by
  unfold centeredPsi1Scale
  have := log_two_pos
  positivity

/-- Centering costs an explicit universal factor in the exponential scale. -/
theorem psi1_centered {X : Ω → ℝ} {K : ℝ} (hXm : AEMeasurable X μ)
    (hK : HasOrliczPsi1Bound X μ K) :
    HasOrliczPsi1Bound (fun ω => X ω - ∫ z, X z ∂μ) μ (centeredPsi1Scale K) := by
  have hmoment : |∫ z, X z ∂μ| ≤ 2 * K :=
    (abs_integral_le_integral_abs).trans (integral_abs_le_of_hasOrliczPsi1Bound hXm hK)
  have hc : HasOrliczPsi1Bound (fun _ : Ω => -(∫ z, X z ∂μ)) μ
      (2 * K / log 2) := by
    refine (hasOrliczPsi1Bound_const_iff _ (div_pos (by linarith [hK.pos])
      log_two_pos)).mpr ?_
    rw [abs_neg]
    exact div_le_div_of_nonneg_right hmoment log_two_pos.le
  simpa [centeredPsi1Scale, sub_eq_add_neg] using
    HasOrliczPsi1Bound.add hXm aemeasurable_const hK hc

/-- A square-exponential bound also bounds the ordinary exponential moment. -/
theorem psi2_as_psi1 {X : Ω → ℝ} {K : ℝ} (hXm : AEMeasurable X μ)
    (hK : HasOrliczPsi2Bound X μ K) :
    HasOrliczPsi1Bound X μ (K / sqrt (log 2)) := by
  have hs : 0 < sqrt (log 2) := sqrt_pos.mpr log_two_pos
  have hc : HasOrliczPsi2Bound (fun _ : Ω => (1 : ℝ)) μ (1 / sqrt (log 2)) :=
    (hasOrliczPsi2Bound_const_iff 1 (div_pos zero_lt_one hs)).mpr (by simp)
  simpa [div_eq_mul_inv] using
    HasOrliczPsi2Bound.mul hXm aemeasurable_const hK hc

/-- The scalar Bernstein tail at the scale of an empirical average. -/
def bernsteinTail (n : ℕ) (K t : ℝ) : ℝ :=
  2 * exp (-(1 / 64) * min (((n : ℝ) * t) ^ 2 / ((n : ℝ) * K ^ 2))
    ((n : ℝ) * t / K))

/-- Concentration of a true empirical mean, derived from exponential moments. -/
theorem mean_bernstein {n : ℕ} (hn : 0 < n) {X : Fin n → Ω → ℝ} {K t : ℝ}
    (hXm : ∀ k, AEMeasurable (X k) μ) (hInd : iIndepFun X μ)
    (hcenter : ∀ k, ∫ ω, X k ω ∂μ = 0)
    (hKpos : 0 < K) (hK : ∀ k, HasOrliczPsi1Bound (X k) μ K) (ht : 0 ≤ t) :
    (μ {ω | t ≤ |(∑ k, X k ω) / (n : ℝ)|}).toReal ≤ bernsteinTail n K t := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h := bernstein_subExponential hXm hInd hcenter hK hKpos (fun _ => le_rfl)
    (v := (n : ℝ) * K ^ 2) (mul_pos hnR (sq_pos_of_pos hKpos))
    (by simp) (mul_nonneg hnR.le ht)
  have hevent : {ω | t ≤ |(∑ k, X k ω) / (n : ℝ)|} =
      {ω | (n : ℝ) * t ≤ |(∑ k, X k) ω|} := by
    ext ω
    simp only [Set.mem_ofPred_eq, abs_div, abs_of_pos hnR, Finset.sum_apply]
    rw [le_div_iff₀ hnR, mul_comm t (n : ℝ)]
  rw [hevent]
  exact h

/-- A convenient explicit choice of deviation at confidence exponent u. -/
def deviationScale (n : ℕ) (K u : ℝ) : ℝ :=
  K * (8 * sqrt (u / (n : ℝ)) + 64 * u / (n : ℝ))

theorem deviationScale_nonneg {n : ℕ} {K u : ℝ} (hK : 0 ≤ K) (hu : 0 ≤ u) :
    0 ≤ deviationScale n K u := by unfold deviationScale; positivity

theorem bernsteinTail_deviationScale {n : ℕ} (hn : 0 < n) {K u : ℝ}
    (hK : 0 < K) (hu : 0 ≤ u) :
    bernsteinTail n K (deviationScale n K u) ≤ 2 * exp (-u) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hn0 := ne_of_gt hnR
  have hK0 := ne_of_gt hK
  let z := 8 * sqrt (u / (n : ℝ)) + 64 * u / (n : ℝ)
  have hsqrt := sqrt_nonneg (u / (n : ℝ))
  have hsq := sq_sqrt (div_nonneg hu hnR.le)
  have hpart : 0 ≤ 64 * u / (n : ℝ) := by positivity
  have hz0 : 0 ≤ z := by dsimp [z]; positivity
  have hz1 : 64 * u ≤ (n : ℝ) * z := by
    have hh : 64 * u / (n : ℝ) ≤ z := by dsimp [z]; linarith
    have hh' := (div_le_iff₀ hnR).mp hh
    nlinarith
  have hz2 : 64 * u ≤ (n : ℝ) * z ^ 2 := by
    have hh : 64 * (u / (n : ℝ)) ≤ z ^ 2 := by
      have hbase : 8 * sqrt (u / (n : ℝ)) ≤ z := by dsimp [z]; linarith
      nlinarith [sq_nonneg (z - 8 * sqrt (u / (n : ℝ)))]
    have hh' := mul_le_mul_of_nonneg_left hh hnR.le
    field_simp at hh'
    nlinarith
  have heq1 : ((n : ℝ) * (K * z)) ^ 2 / ((n : ℝ) * K ^ 2) = (n : ℝ) * z ^ 2 := by
    field_simp
  have heq2 : (n : ℝ) * (K * z) / K = (n : ℝ) * z := by field_simp
  change 2 * exp (-(1 / 64) * min (((n : ℝ) * (K * z)) ^ 2 / ((n : ℝ) * K ^ 2))
    ((n : ℝ) * (K * z) / K)) ≤ _
  rw [heq1, heq2]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply exp_le_exp.mpr
  have hmin := le_min hz2 hz1
  linarith

end PoetFormal
