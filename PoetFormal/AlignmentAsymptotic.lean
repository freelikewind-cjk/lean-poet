import PoetFormal.AlignmentProbability

/-! # Fixed-K C.10: both alignment Gram defects

The covariance and recovery exceptional events are combined explicitly.
Random factor-number selection remains outside this fixed-K theorem.
-/

open MeasureTheory Filter
open scoped Matrix Topology
namespace PoetFormal
noncomputable section
namespace FixedFactorSource

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem alignment_error_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop) :
    IsBigOInProbability μ (fun n => (G n).alignmentError) (fun n => alignmentRate (p n) (T n)) := by
  intro δ hδ
  obtain ⟨A, hA, hcov⟩ := factor_gram_error_isBigO μ G (δ / 2) (by positivity)
  obtain ⟨B, hB, hmean⟩ := mean_error_isBigO μ G hp hT (δ / 2) (by positivity)
  let C := A * (4 * (K : ℝ) + 4) + 2 * Real.sqrt ((K : ℝ) * B) + B + 1
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  have hu : Tendsto (fun n => A * (1 / Real.sqrt (T n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (inverse_sqrt_tendsto_zero hT).const_mul A
  have hv : Tendsto (fun n => B * factorMeanRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (factorMeanRate_tendsto_zero hp hT).const_mul B
  filter_upwards [hcov, hmean, hu.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
    hv.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    (alignmentRate_tendsto_zero hp hT).eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with n hc hm hu' hv' hr
  have hw0 : 0 ≤ factorMeanRate (p n) (T n) := by unfold factorMeanRate; positivity
  have hrad := alignment_radius_rate_bound (p n) (T n) K hA hB hv' hr
  have htail := (G n).alignment_error_tail
    (show 0 ≤ A * (1 / Real.sqrt (T n : ℝ)) by positivity) hu' (mul_nonneg hB.le hw0)
  calc
    _ ≤ (μ n).real {ω | alignmentRadius K (A * (1 / Real.sqrt (T n : ℝ)))
        (B * factorMeanRate (p n) (T n)) < |(G n).alignmentError ω|} :=
      measureReal_mono (μ := μ n) (fun _ hω => lt_of_le_of_lt hrad hω)
    _ ≤ _ := htail.trans (by linarith [add_le_add hc hm])

/-- R=Hᵀ, so these are exactly the HHᵀ and HᵀH defects in C.10. -/
theorem alignment_both_gram_errors_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop) :
    IsBigOInProbability μ (fun n => (G n).alignmentError) (fun n => alignmentRate (p n) (T n)) ∧
    IsBigOInProbability μ (fun n ω =>
      let R := pcaAlignmentTranspose (G n).B ((G n).factors ω) ((G n).residuals ω) (G n).hKT
      matrixFrobenius (R * Rᵀ - 1)) (fun n => alignmentRate (p n) (T n)) := by
  have h := alignment_error_isBigO μ G hp hT
  refine ⟨h, ?_⟩
  have he : (fun n ω =>
      let R := pcaAlignmentTranspose (G n).B ((G n).factors ω) ((G n).residuals ω) (G n).hKT
      matrixFrobenius (R * Rᵀ - 1)) = (fun n => (G n).alignmentError) := by
    funext n ω
    exact (gram_identity_defects_equal _).symm
  rw [he]
  exact h

end FixedFactorSource
end
end PoetFormal
