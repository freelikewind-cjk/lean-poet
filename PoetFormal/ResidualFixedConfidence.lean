import PoetFormal.ObservedFixedConfidence

/-! # Fixed-multiplier confidence for actual PCA residual covariance

Recovery O_P constants may depend on a requested failure probability; they
only multiply a quadratic remainder. The final entry threshold is fixed.
-/
open MeasureTheory Filter Asymptotics
open scoped Matrix Topology
namespace PoetFormal
noncomputable section

def projectedResidualQuadraticCoefficient (K : ℕ) (C N d L A : ℝ) : ℝ :=
  let D := spatialProjectionMass K C d
  D * N * (2 + D) + (K : ℝ) * ((1 + D) * K * (2 * L + C * A)) ^ 2

theorem projected_residual_radius_rate_bound {p T K : ℕ} {C N d E L A : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hd : 0 < d) (hE : 0 ≤ E) (hL : 0 ≤ L) (hA : 0 ≤ A)
    (hlog : 1 ≤ Real.log (p : ℝ)) :
    projectedResidualRadius p K C N d (E * Real.sqrt (Real.log p / T))
      (L * loadingRate p T) (A * alignmentRate p T) ≤
      (1 + spatialProjectionMass K C d) ^ 2 * E * loadingRate p T +
        projectedResidualQuadraticCoefficient K C N d L A * loadingRate p T ^ 2 := by
  let D := spatialProjectionMass K C d
  have hD : 0 ≤ D := spatialProjectionMass_nonneg K C hd
  have hw := loadingRate_nonneg p T
  have hi : 1 / (p : ℝ) ≤ loadingRate p T ^ 2 :=
    (show 1 / (p : ℝ) ≤ factorMeanRate p T from le_add_of_nonneg_left (by positivity)).trans
      (factorMeanRate_le_loadingRate_sq hlog)
  have hn := mul_le_mul_of_nonneg_left hi (show 0 ≤ D * N * (2 + D) by positivity)
  have hs : Real.sqrt (Real.log p / T) ≤ loadingRate p T := le_add_of_nonneg_right (by positivity)
  have he := mul_le_mul_of_nonneg_left hs (show 0 ≤ (1 + D) ^ 2 * E by positivity)
  have ha := mul_le_mul_of_nonneg_left (alignmentRate_le_loadingRate (T := T) hlog) hA
  have hc := mul_le_mul_of_nonneg_left ha hC
  have hh : (1 + D) * (K : ℝ) * (2 * (L * loadingRate p T) + C * (A * alignmentRate p T)) ≤
      ((1 + D) * K * (2 * L + C * A)) * loadingRate p T := by
    have h := mul_le_mul_of_nonneg_left hc (show 0 ≤ (1 + D) * (K : ℝ) by positivity)
    nlinarith only [h]
  have hq := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (show 0 ≤ (1 + D) * (K : ℝ) * (2 * (L * loadingRate p T) + C * (A * alignmentRate p T)) by
      unfold alignmentRate; positivity) hh 2) (Nat.cast_nonneg K : (0 : ℝ) ≤ K)
  change (1 + D) ^ 2 * (E * Real.sqrt (Real.log p / T)) + D / p * N * (2 + D) +
    (K : ℝ) * ((1 + D) * K * (2 * (L * loadingRate p T) + C * (A * alignmentRate p T))) ^ 2 ≤
      (1 + D) ^ 2 * E * loadingRate p T +
        (D * N * (2 + D) + (K : ℝ) * ((1 + D) * K * (2 * L + C * A)) ^ 2) * loadingRate p T ^ 2
  simp only [div_eq_mul_inv] at he hn hq ⊢
  nlinarith only [he,hn,hq]

namespace FixedFactorSource
section Finite
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {p T K : ℕ} {S : FactorSourceParameters}

theorem residual_covariance_cancellation_tail (G : FixedFactorSource Ω E μ p T K S)
    {e l a : ℝ} (he : 0 ≤ e) (hl : 0 ≤ l) (ha : 0 ≤ a) (hl1 : l ≤ 1) (ha1 : a ≤ 1)
    (hlarge : S.N ≤ 2 * S.d * (p : ℝ)) :
    μ.real {ω | ∃ i j, projectedResidualRadius p K S.C S.N S.d e l a < |G.fixedResidualCovarianceError ω i j|} ≤
      ((μ.real {ω | ∃ i j, e < |G.observedCovarianceError ω i j|} +
        μ.real {ω | ∃ i k, l < |G.loadingError ω i k|}) +
        μ.real {ω | a < |G.alignmentError ω|}) + S.spectralFailure K T := by
  let A := {ω | ∃ i j, e < |G.observedCovarianceError ω i j|}
  let B := {ω | ∃ i k, l < |G.loadingError ω i k|}
  let C := {ω | a < |G.alignmentError ω|}
  let D := {ω | ∃ k, pcaEigenvalues (G.observed ω) G.hKT k < S.d * (p : ℝ)}
  have hsub : {ω | ∃ i j, projectedResidualRadius p K S.C S.N S.d e l a <
      |G.fixedResidualCovarianceError ω i j|} ⊆ ((A ∪ B) ∪ C) ∪ D := by
    rintro ω ⟨i,j,hij⟩
    by_contra hbad
    simp only [A,B,C,D,Set.mem_union,Set.mem_ofPred_eq,not_or,not_exists,not_lt] at hbad
    exact (not_lt_of_ge (G.residual_covariance_cancellation_bound ω he hl ha hl1 ha1 hbad.2
      hbad.1.1.2 ((le_abs_self _).trans hbad.1.2) hbad.1.1.1 i j)) hij
  exact (measureReal_mono (μ := μ) hsub).trans ((measureReal_union_le _ _).trans
    (add_le_add ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))
      (G.selection_spectrum_tail hlarge)))

end Finite

theorem residual_covariance_fixed_confidence
    {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryFixedConfidence μ (fun n => (G n).fixedResidualCovarianceError)
      (fun n => loadingRate (p n) (T n)) := by
  obtain ⟨E,hE,hobs⟩ := observed_covariance_fixed_confidence μ G hp hT hgrowth
  let D := spatialProjectionMass K S.C S.d
  have hD : 0 ≤ D := spatialProjectionMass_nonneg K S.C S.hd
  let C := (1 + D) ^ 2 * E + 1
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  have hw : Tendsto (fun n => loadingRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [loadingRate,add_zero] using
      (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)
  have hlog : Tendsto (fun n => Real.log (p n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp)
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro δ hδ
    obtain ⟨L,hL,hload⟩ := loading_entries_isBigO μ G hp hT hgrowth (δ / 8) (by positivity)
    obtain ⟨A,hA,halign⟩ := alignment_error_isBigO μ G hp hT (δ / 8) (by positivity)
    let Q := projectedResidualQuadraticCoefficient K S.C S.N S.d L A
    have hl := hw.const_mul L
    have ha := (alignmentRate_tendsto_zero hp hT).const_mul A
    have hq := hw.const_mul Q
    simp only [mul_zero] at hl ha hq
    filter_upwards [hload,halign,hobs.eventually_le_const (show 0 < δ / 8 by positivity),
      (S.spectralFailure_tendsto K hT).eventually_le_const (show 0 < δ / 8 by positivity),
      S.large_dimension_eventually hp,hl.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      ha.eventually_le_const (by norm_num : (0 : ℝ) < 1),hq.eventually_le_const (by norm_num : (0 : ℝ) < 1),
      hlog.eventually (eventually_ge_atTop 1)] with n hl' ha' he' hs' hlarge hl1 ha1 hq1 hlog'
    have hrad := projected_residual_radius_rate_bound (K := K) (T := T n)
      S.hC S.hN S.hd hE.le hL.le hA.le hlog'
    have hmul := mul_le_mul_of_nonneg_right hq1 (loadingRate_nonneg (p n) (T n))
    have hradius : projectedResidualRadius (p n) K S.C S.N S.d (E * Real.sqrt (Real.log (p n) / T n))
        (L * loadingRate (p n) (T n)) (A * alignmentRate (p n) (T n)) ≤ C * loadingRate (p n) (T n) := by
      change _ ≤ ((1 + D) ^ 2 * E + 1) * loadingRate (p n) (T n)
      change _ ≤ (1 + D) ^ 2 * E * loadingRate (p n) (T n) + Q * loadingRate (p n) (T n) ^ 2 at hrad
      nlinarith only [hrad,hmul]
    have ht := (G n).residual_covariance_cancellation_tail
      (e := E * Real.sqrt (Real.log (p n) / T n)) (l := L * loadingRate (p n) (T n))
      (a := A * alignmentRate (p n) (T n)) (by positivity) (by exact mul_nonneg hL.le (loadingRate_nonneg _ _))
      (by unfold alignmentRate; positivity) hl1 ha1 hlarge
    have htail : (μ n).real {ω | ∃ i j, C * loadingRate (p n) (T n) <
        |(G n).fixedResidualCovarianceError ω i j|} ≤ δ / 2 := by
      apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i j,
        projectedResidualRadius (p n) K S.C S.N S.d (E * Real.sqrt (Real.log (p n) / T n))
          (L * loadingRate (p n) (T n)) (A * alignmentRate (p n) (T n)) <
          |(G n).fixedResidualCovarianceError ω i j|}) ?_).trans (ht.trans (by linarith))
      rintro ω ⟨i,j,hij⟩
      exact ⟨i,j,hradius.trans_lt hij⟩
    linarith

end FixedFactorSource
end
end PoetFormal
