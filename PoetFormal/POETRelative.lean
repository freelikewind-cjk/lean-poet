import PoetFormal.RelativeCovarianceAsymptotic
import PoetFormal.POETResidualExact

/-! # Original POET Theorem 3.2: population-relative Frobenius rate

Both endpoints concern the actual IC1/IC2-selected estimator with one fixed
threshold multiplier. Every estimator-error rate is discharged from source
conditions. The positive population diagonal supplies the lower sparsity
budget needed to absorb the linear loading error.
-/
open MeasureTheory Filter Asymptotics
open scoped Topology Matrix BigOperators
namespace PoetFormal
noncomputable section

theorem exact_row_budget_pos {p k : ℕ} (A : Matrix (Fin p) (Fin p) ℝ)
    (hp : 0 < p) (hdiag : ∀ i, A i i ≠ 0)
    (hk : ∀ i, (Finset.univ.filter fun j => A i j ≠ 0).card ≤ k) : 0 < k := by
  let i : Fin p := ⟨0, hp⟩
  exact (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdiag i⟩⟩).trans_le (hk i)

namespace FixedFactorSource
variable {Ω E : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] [∀ n, MeasurableSpace (E n)]
  (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
  {p T : ℕ → ℕ} {K M : ℕ} {S : FactorSourceParameters}

theorem selected_POET_relative_covariance_approximate_sparse
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v q : ℝ} (hc : 0 < c) (hv : 0 < v) (hq0 : 0 < q) (hq1 : q < 1)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (m : ℕ → ℝ) (hm0 : ∀ n, 0 ≤ m n)
    (hm : ∀ n i, ∑ j, |processPopulationSecondMoment (μ n) (G n).Z (G n).u i j| ^ q ≤ m n)
    {κ : ℝ} (hκ : 0 < κ)
    (hcoerce : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      IsBigOInProbability μ (fun n => (G n).selectedRelativeCovarianceError (hM n) (g n) C s)
        (fun n => Real.sqrt (p n) * Real.log (p n) / T n + m n * loadingRate (p n) (T n) ^ (1 - q)) := by
  obtain ⟨C₀,hC₀,hres⟩ := selected_residual_covariance_isBigO_approximate_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hq0 hq1 hpop hvar g hg m hm0 hm hs
  have hd : 0 < c ^ q := Real.rpow_pos_of_pos hc q
  have hm_lower n : c ^ q ≤ m n := sparse_row_budget_lower _ (G n).hp hc hq0.le (hpop n) (hm n)
  have hw : Tendsto (fun n => loadingRate (p n) (T n)) atTop (𝓝 0) := by
    simpa only [loadingRate, add_zero] using
      (poet_entry_rate_tendsto_zero S.hru S.hrf S.hr hT hgrowth).add (inverse_sqrt_tendsto_zero hp)
  have habsorb : ∀ᶠ n in atTop, loadingRate (p n) (T n) ≤
      (1 / c ^ q) * (m n * loadingRate (p n) (T n) ^ (1 - q)) := by
    filter_upwards [hw.eventually_le_const zero_lt_one] with n hn
    exact loading_le_sparse_rate (loadingRate_nonneg _ _) hn hd (hm_lower n) hq0.le hq1.le
  refine ⟨C₀,hC₀,fun C hC => ?_⟩
  exact selected_relative_covariance_transfer μ G hM hKM hp hT hgrowth hTp hc hpop g hg C s
    hκ (by positivity : 0 ≤ 1 / c ^ q) hcoerce
    (fun n => m n * loadingRate (p n) (T n) ^ (1 - q))
    (fun n => mul_nonneg (hm0 n) (Real.rpow_nonneg (loadingRate_nonneg _ _) _)) habsorb (hres C hC)

theorem selected_POET_relative_covariance_exact_sparse
    (G : ∀ n, FixedFactorSource (Ω n) (E n) (μ n) (p n) (T n) K S)
    (hM : ∀ n, M ≤ T n) (hKM : K ≤ M)
    (hp : Tendsto p atTop atTop) (hT : Tendsto T atTop atTop)
    (hgrowth : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent S.ru S.rf S.r / 6)))
    (hTp : (fun n => (T n : ℝ)) =o[atTop] (fun n => (p n : ℝ) ^ 2))
    {c v : ℝ} (hc : 0 < c) (hv : 0 < v)
    (hpop : ∀ n i, c ≤ processPopulationSecondMoment (μ n) (G n).Z (G n).u i i)
    (hvar : ∀ n i j, v ≤ (G n).residualProductVariance i j)
    (g : ℕ → ℝ) (hg : ∀ n, g n = poetPenaltyIC1 (p n) (T n) ∨ g n = poetPenaltyIC2 (p n) (T n))
    (k : ℕ → ℕ)
    (hk : ∀ n i, (Finset.univ.filter fun j =>
      processPopulationSecondMoment (μ n) (G n).Z (G n).u i j ≠ 0).card ≤ k n)
    {κ : ℝ} (hκ : 0 < κ)
    (hcoerce : ∀ n, Coercive (processPopulationSecondMoment (μ n) (G n).Z (G n).u) κ)
    {s : ℝ → ℝ → ℝ} (hs : ThresholdRule s) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ C : ℝ, C₀ ≤ C →
      IsBigOInProbability μ (fun n => (G n).selectedRelativeCovarianceError (hM n) (g n) C s)
        (fun n => Real.sqrt (p n) * Real.log (p n) / T n + (k n : ℝ) * loadingRate (p n) (T n)) := by
  obtain ⟨C₀,hC₀,hres⟩ := selected_residual_covariance_isBigO_exact_sparse μ G hM hKM hp hT
    hgrowth hTp hc hv hpop hvar g hg k hk hs
  have hkpos n : 0 < k n := exact_row_budget_pos _ (G n).hp
    (fun i => ne_of_gt (hc.trans_le (hpop n i))) (hk n)
  have habsorb : ∀ᶠ n in atTop, loadingRate (p n) (T n) ≤
      (1 : ℝ) * ((k n : ℝ) * loadingRate (p n) (T n)) := by
    apply Eventually.of_forall
    intro n
    have hkn : (1 : ℝ) ≤ k n := by exact_mod_cast hkpos n
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hkn (loadingRate_nonneg (p n) (T n))
  refine ⟨C₀,hC₀,fun C hC => ?_⟩
  exact selected_relative_covariance_transfer μ G hM hKM hp hT hgrowth hTp hc hpop g hg C s
    hκ zero_le_one hcoerce (fun n => (k n : ℝ) * loadingRate (p n) (T n))
    (fun n => mul_nonneg (Nat.cast_nonneg _) (loadingRate_nonneg _ _)) habsorb (hres C hC)

end FixedFactorSource
end
end PoetFormal
