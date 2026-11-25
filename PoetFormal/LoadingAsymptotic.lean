import PoetFormal.LoadingRateAlgebra

/-! # Fixed true-K uniform recovery of the actual PCA loadings

All four probability bounds are obtained from the same primitive source.
The conclusion uses outer probabilities; measurable eigenbasis selection and
the actual random choice of K remain distinct obligations.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix
namespace PoetFormal
noncomputable section
namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem loading_entries_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    UniformEntryBigO μ (fun n => (G n).loadingError) (fun n => loadingRate (p n) (T n)) := by
  intro δ hδ
  obtain ⟨A, hA, hgram⟩ := factor_gram_error_isBigO μ G (δ / 4) (by positivity)
  obtain ⟨B, hB, hmean⟩ := mean_error_isBigO μ G hp hT (δ / 4) (by positivity)
  obtain ⟨W, hW, hres⟩ := residual_products_uniform_isBigO μ G hp hT hgrowth (δ / 4) (by positivity)
  obtain ⟨D, hD, hcross⟩ := cross_products_uniform_isBigO μ G hp hT hgrowth (δ / 4) (by positivity)
  refine ⟨loadingRateConstant K S.C S.N A B D, loadingRateConstant_pos K S.hC hA hD, ?_⟩
  have hgsmall : Tendsto (fun n => A * (1 / Real.sqrt (T n : ℝ))) atTop (𝓝 0) := by
    simpa only [mul_zero] using (inverse_sqrt_tendsto_zero hT).const_mul A
  have hesmall : Tendsto (fun n => B * factorMeanRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (factorMeanRate_tendsto_zero hp hT).const_mul B
  have hwsmall : Tendsto (fun n => W * Real.sqrt (Real.log (p n) / T n)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).const_mul W
  have hlog : Tendsto (fun n => Real.log (p n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R := ℝ)).comp hp)
  filter_upwards [hgram,hmean,hres,hcross,
    hgsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2),
    hesmall.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hwsmall.eventually_le_const (by norm_num : (0 : ℝ) < 1),
    hlog.eventually (eventually_ge_atTop 1)] with n hg he hw hz hg' he' hw' hl
  have hrad := loading_radius_rate_bound (K := K) (T := T n) S.hC S.hN hA hB hD hl
  have htail := (G n).loading_entry_tail (g := A * (1 / Real.sqrt (T n : ℝ)))
    (e := B * factorMeanRate (p n) (T n)) (z := D * Real.sqrt (Real.log (p n) / T n))
    (w := W * Real.sqrt (Real.log (p n) / T n))
    (by unfold factorMeanRate; positivity) (by positivity) hg' he' hw'
  apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i j,
    loadingEntryRadius K S.C S.N (A * (1 / Real.sqrt (T n : ℝ))) (B * factorMeanRate (p n) (T n))
      (D * Real.sqrt (Real.log (p n) / T n)) < |(G n).loadingError ω i j|}) ?_).trans
    (htail.trans (by linarith))
  rintro ω ⟨i,j,hij⟩
  exact ⟨i,j,hrad.trans_lt hij⟩

end FixedFactorSource

theorem euclidean_row_norm_le_entry_bound {p K : ℕ} (A : Matrix (Fin p) (Fin K) ℝ)
    {s : ℝ} (hs : 0 ≤ s) (hA : ∀ i j, |A i j| ≤ s) (i : Fin p) :
    ‖WithLp.toLp 2 (A i)‖ ≤ Real.sqrt (K : ℝ) * s := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hs)).mp
  rw [EuclideanSpace.real_norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg K)]
  calc
    _ ≤ ∑ _j : Fin K, s ^ 2 := Finset.sum_le_sum fun j _ => by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hA i j) 2
    _ = _ := by simp

namespace FixedFactorSource
section Definition
variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
  {μ : Measure Ω} {p T K : ℕ} {S : FactorSourceParameters}

def loadingMaxError (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) : ℝ :=
  Finset.univ.sup' (observation_times_nonempty G.hp)
    (fun i => ‖WithLp.toLp 2 (G.loadingError ω i)‖)

theorem loadingMaxError_nonneg (G : FixedFactorSource Ω E μ p T K S) (ω : Ω) :
    0 ≤ G.loadingMaxError ω := by
  unfold loadingMaxError
  exact (norm_nonneg (WithLp.toLp 2 (G.loadingError ω ⟨0,G.hp⟩))).trans
    (Finset.le_sup' (fun i => ‖WithLp.toLp 2 (G.loadingError ω i)‖)
      (Finset.mem_univ (⟨0,G.hp⟩ : Fin p)))

theorem loadingMaxError_bound (G : FixedFactorSource Ω E μ p T K S) (ω : Ω)
    {s : ℝ} (hs : 0 ≤ s) (h : ∀ i j, |G.loadingError ω i j| ≤ s) :
    G.loadingMaxError ω ≤ Real.sqrt (K : ℝ) * s :=
  Finset.sup'_le _ _ (fun i _ => euclidean_row_norm_le_entry_bound _ hs h i)
end Definition

variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K : ℕ} {S : FactorSourceParameters}

theorem loading_max_error_isBigO
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    IsBigOInProbability μ (fun n => (G n).loadingMaxError) (fun n => loadingRate (p n) (T n)) := by
  intro δ hδ
  obtain ⟨C,hC,ht⟩ := loading_entries_isBigO μ G hp hT hgrowth δ hδ
  refine ⟨Real.sqrt (K : ℝ) * C + 1, by positivity, ?_⟩
  filter_upwards [ht] with n hn
  apply (measureReal_mono (μ := μ n) (s₂ := {ω | ∃ i j,
    C * loadingRate (p n) (T n) < |(G n).loadingError ω i j|}) ?_).trans hn
  intro ω hω
  by_contra hbad
  simp only [Set.mem_ofPred_eq, not_exists, not_lt] at hbad
  have hr := loadingRate_nonneg (p n) (T n)
  have h := (G n).loadingMaxError_bound ω (mul_nonneg hC.le hr) hbad
  change (Real.sqrt (K : ℝ) * C + 1) * loadingRate (p n) (T n) < |(G n).loadingMaxError ω| at hω
  rw [abs_of_nonneg ((G n).loadingMaxError_nonneg ω)] at hω
  nlinarith only [h,hr,hω]

theorem fixed_K_joint_recovery_original_rates
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6))) :
    IsBigOInProbability μ (fun n => (G n).loadingMaxError)
      (fun n => Real.sqrt (Real.log (p n) / T n) + 1 / Real.sqrt (p n : ℝ)) ∧
    IsBigOInProbability μ (fun n => (G n).maxError)
      (fun n => 1 / Real.sqrt (T n : ℝ) + (T n : ℝ) ^ (1 / 4 : ℝ) / Real.sqrt (p n : ℝ)) :=
  ⟨loading_max_error_isBigO μ G hp hT hgrowth, uniform_error_isBigO_original_rate μ G hp hT⟩

end FixedFactorSource
end
end PoetFormal
