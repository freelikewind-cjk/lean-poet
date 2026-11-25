import PoetFormal.LoadingSource

/-! # Rate comparisons at the original POET dimension growth -/
open MeasureTheory Filter Asymptotics
open scoped Topology
namespace PoetFormal
noncomputable section

def loadingRate (p T : ℕ) : ℝ := Real.sqrt (Real.log p / T) + 1 / Real.sqrt (p : ℝ)

theorem loadingRate_nonneg (p T : ℕ) : 0 ≤ loadingRate p T := by unfold loadingRate; positivity

theorem alignmentRate_le_loadingRate {p T : ℕ} (hp : 1 ≤ Real.log (p : ℝ)) :
    alignmentRate p T ≤ loadingRate p T := by
  have h := Real.sqrt_le_sqrt (div_le_div_of_nonneg_right hp (Nat.cast_nonneg T))
  rw [Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 1), Real.sqrt_one] at h
  exact add_le_add h le_rfl

theorem factorMeanRate_le_loadingRate_sq {p T : ℕ} (hp : 1 ≤ Real.log (p : ℝ)) :
    factorMeanRate p T ≤ loadingRate p T ^ 2 :=
  (factorMeanRate_le_alignmentRate_sq p T).trans
    (pow_le_pow_left₀ (by unfold alignmentRate; positivity) (alignmentRate_le_loadingRate hp) 2)

theorem poetDimensionExponent_le_one {ru rf rm : ℝ} (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) :
    poetDimensionExponent ru rf rm ≤ 1 := by
  apply inv_le_one_of_one_le₀
  have h1 : 0 ≤ 3 / ru := by positivity
  have h2 : 0 ≤ (3 / 2 : ℝ) / rf := by positivity
  have h3 : 0 ≤ 1 / rm := by positivity
  linarith

theorem poet_entry_rate_tendsto_zero {p T : ℕ → ℕ} {ru rf rm : ℝ}
    (hu : 0 < ru) (hf : 0 < rf) (hm : 0 < rm) (hT : Tendsto T atTop atTop)
    (hg : (fun n => Real.log (p n)) =o[atTop]
      (fun n => (T n : ℝ) ^ (poetDimensionExponent ru rf rm / 6))) :
    Tendsto (fun n => Real.sqrt (Real.log (p n) / T n)) atTop (𝓝 0) := by
  have hβ : poetDimensionExponent ru rf rm / 6 ≤ 1 := by
    have h := poetDimensionExponent_le_one hu hf hm
    linarith
  have hpow : (fun n => (T n : ℝ) ^ (poetDimensionExponent ru rf rm / 6)) =O[atTop]
      (fun n => (T n : ℝ)) := by
    apply IsBigO.of_bound'
    filter_upwards [hT.eventually (eventually_ge_atTop 1)] with n hn
    simp only [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg (T n)) _),
      abs_of_nonneg (show (0 : ℝ) ≤ T n from Nat.cast_nonneg (T n))]
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show (1 : ℝ) ≤ T n by exact_mod_cast hn) hβ
  have hzero := (hg.trans_isBigO hpow).tendsto_div_nhds_zero
  simpa only [Real.sqrt_zero] using hzero.sqrt

def loadingRateConstant (K : ℕ) (C N A B D : ℝ) : ℝ :=
  (K : ℝ) * D * loadingAlignmentBound K + Real.sqrt (loadingObservationBound K C N * B) +
    (K : ℝ) ^ 2 * C * A * loadingAlignmentBound K + 1

theorem loadingRateConstant_pos (K : ℕ) {C N A B D : ℝ}
    (hC : 0 ≤ C) (hA : 0 < A) (hD : 0 < D) : 0 < loadingRateConstant K C N A B D := by
  unfold loadingRateConstant loadingAlignmentBound
  positivity

theorem loading_radius_rate_bound {p T K : ℕ} {C N A B D : ℝ}
    (hC : 0 ≤ C) (hN : 0 ≤ N) (hA : 0 < A) (hB : 0 < B) (hD : 0 < D)
    (hp : 1 ≤ Real.log (p : ℝ)) :
    loadingEntryRadius K C N (A * (1 / Real.sqrt (T : ℝ))) (B * factorMeanRate p T)
      (D * Real.sqrt (Real.log p / T)) ≤ loadingRateConstant K C N A B D * loadingRate p T := by
  have hr0 := loadingRate_nonneg p T
  have hR : 0 ≤ loadingAlignmentBound K := Real.sqrt_nonneg _
  have hV : 0 ≤ loadingObservationBound K C N := by unfold loadingObservationBound; positivity
  have hbase : 1 / Real.sqrt (T : ℝ) ≤ loadingRate p T :=
    (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / Real.sqrt (p : ℝ))).trans
      (alignmentRate_le_loadingRate hp)
  have hlog : Real.sqrt (Real.log p / T) ≤ loadingRate p T := le_add_of_nonneg_right (by positivity)
  have he := mul_le_mul_of_nonneg_left (factorMeanRate_le_loadingRate_sq (T := T) hp) hB.le
  have hmean : Real.sqrt (loadingObservationBound K C N * (B * factorMeanRate p T)) ≤
      Real.sqrt (loadingObservationBound K C N * B) * loadingRate p T := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨mul_nonneg (Real.sqrt_nonneg _) hr0, ?_⟩
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hV hB.le)]
    nlinarith only [mul_le_mul_of_nonneg_left he hV]
  have hz := mul_le_mul_of_nonneg_left hlog (show 0 ≤ (K : ℝ) * D * loadingAlignmentBound K by positivity)
  have hg := mul_le_mul_of_nonneg_left hbase (show 0 ≤ (K : ℝ) ^ 2 * C * A * loadingAlignmentBound K by positivity)
  unfold loadingEntryRadius loadingRateConstant
  nlinarith only [hz, hg, hmean, hr0]

end
end PoetFormal
