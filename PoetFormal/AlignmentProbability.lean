import PoetFormal.FactorGramSampling

/-! # Alignment defect probability and rate algebra

The exceptional event for the true factor Gram is retained in the probability
bound. It is subsequently controlled by the source sampling theorem.
-/

open MeasureTheory Filter
open scoped BigOperators Matrix Topology
namespace PoetFormal
noncomputable section

def alignmentRadius (K : ℕ) (u v : ℝ) : ℝ := u * (4 * (K : ℝ) + 4 * v) + 2 * Real.sqrt ((K : ℝ) * v) + v
def alignmentRate (p T : ℕ) : ℝ := 1 / Real.sqrt (T : ℝ) + 1 / Real.sqrt (p : ℝ)

theorem alignment_radius_mono (K : ℕ) {u₁ u₂ v₁ v₂ : ℝ}
    (hu : u₁ ≤ u₂) (hv : v₁ ≤ v₂) (hu₂ : 0 ≤ u₂) (hv₁ : 0 ≤ v₁) :
    alignmentRadius K u₁ v₁ ≤ alignmentRadius K u₂ v₂ := by
  have hm := mul_le_mul hu (show 4 * (K : ℝ) + 4 * v₁ ≤ 4 * (K : ℝ) + 4 * v₂ by linarith)
    (by positivity) hu₂
  have hs := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg K))
  unfold alignmentRadius
  linarith

namespace FixedFactorSource
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

def alignmentError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : ℝ :=
  pcaAlignmentDefect G.B (G.factors ω) (G.residuals ω) G.hKT

omit [IsProbabilityMeasure μ] in
theorem alignmentError_nonneg (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) :
    0 ≤ G.alignmentError ω := matrixFrobenius_nonneg _

theorem alignment_error_tail (G : FixedFactorSource Ω E μ p T K S)
    {u v : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) (_hv0 : 0 ≤ v) :
    μ.real {ω | alignmentRadius K u v < |G.alignmentError ω|} ≤
      μ.real {ω | u < |G.factorGramError ω|} + μ.real {ω | v < |G.meanError ω|} := by
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | u < |G.factorGramError ω|} ∪ {ω | v < |G.meanError ω|}) ?_) (measureReal_union_le _ _)
  intro ω hω
  by_contra hbad
  simp only [Set.mem_union, Set.mem_ofPred_eq, not_or] at hbad
  have hc : G.factorGramError ω ≤ u := (le_abs_self _).trans (le_of_not_gt hbad.1)
  have he : G.meanError ω ≤ v := (le_abs_self _).trans (le_of_not_gt hbad.2)
  have h := pca_alignment_defect_bound G.B (G.factors ω) (G.residuals ω) G.hT G.hKT (hc.trans hu)
  have hm := alignment_radius_mono K hc he hu0 (G.meanError_nonneg ω)
  change G.alignmentError ω ≤ alignmentRadius K (G.factorGramError ω) (G.meanError ω) at h
  change alignmentRadius K u v < |G.alignmentError ω| at hω
  rw [abs_of_nonneg (G.alignmentError_nonneg ω)] at hω
  exact (not_lt_of_ge (h.trans hm)) hω

end FixedFactorSource

theorem inverse_sqrt_tendsto_zero {T : ℕ → ℕ} (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => 1 / Real.sqrt (T n : ℝ)) atTop (𝓝 0) := by
  have h := tendsto_inv_atTop_zero.comp
    (Real.tendsto_sqrt_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT))
  simpa only [Function.comp_def, one_div] using h

theorem alignmentRate_tendsto_zero {p T : ℕ → ℕ}
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => alignmentRate (p n) (T n)) atTop (𝓝 0) := by
  simpa only [alignmentRate, add_zero] using (inverse_sqrt_tendsto_zero hT).add (inverse_sqrt_tendsto_zero hp)

theorem factorMeanRate_tendsto_zero {p T : ℕ → ℕ}
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop) :
    Tendsto (fun n => factorMeanRate (p n) (T n)) atTop (𝓝 0) := by
  have ht := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hT)
  have hp' := tendsto_inv_atTop_zero.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp)
  simpa only [factorMeanRate, one_div, Function.comp_def, add_zero] using ht.add hp'

theorem factorMeanRate_le_alignmentRate_sq (p T : ℕ) :
    factorMeanRate p T ≤ alignmentRate p T ^ 2 := by
  have ht : (1 / Real.sqrt (T : ℝ)) ^ 2 = 1 / (T : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg T)]
  have hp : (1 / Real.sqrt (p : ℝ)) ^ 2 = 1 / (p : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg p)]
  have hm : 0 ≤ (1 / Real.sqrt (T : ℝ)) * (1 / Real.sqrt (p : ℝ)) := by positivity
  unfold factorMeanRate alignmentRate
  nlinarith

theorem alignment_radius_rate_bound (p T K : ℕ) {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hv : B * factorMeanRate p T ≤ 1) (hr : alignmentRate p T ≤ 1) :
    alignmentRadius K (A * (1 / Real.sqrt (T : ℝ))) (B * factorMeanRate p T) ≤
      (A * (4 * (K : ℝ) + 4) + 2 * Real.sqrt ((K : ℝ) * B) + B + 1) * alignmentRate p T := by
  have hr0 : 0 ≤ alignmentRate p T := by unfold alignmentRate; positivity
  have hw0 : 0 ≤ factorMeanRate p T := by unfold factorMeanRate; positivity
  have hu : A * (1 / Real.sqrt (T : ℝ)) ≤ A * alignmentRate p T := by
    apply mul_le_mul_of_nonneg_left _ hA.le
    unfold alignmentRate
    exact le_add_of_nonneg_right (by positivity)
  have hp := mul_le_mul hu (show 4 * (K : ℝ) + 4 * (B * factorMeanRate p T) ≤ 4 * (K : ℝ) + 4 by linarith)
    (by positivity) (mul_nonneg hA.le hr0)
  have hw := mul_le_mul_of_nonneg_left (factorMeanRate_le_alignmentRate_sq p T) hB.le
  have hs : Real.sqrt ((K : ℝ) * (B * factorMeanRate p T)) ≤ Real.sqrt ((K : ℝ) * B) * alignmentRate p T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hr0, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg K)]
  have hwr : B * factorMeanRate p T ≤ B * alignmentRate p T := by
    have hh : alignmentRate p T ^ 2 ≤ alignmentRate p T := by nlinarith
    exact hw.trans (mul_le_mul_of_nonneg_left hh hB.le)
  unfold alignmentRadius
  nlinarith

end
end PoetFormal
