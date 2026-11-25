import PoetFormal.TernaryPOETInstance

/-! The actual dense source instance is outside the vanishing-rate regime of
direct sparse covariance thresholding. This compares theorem guarantees; it
does not assert that every direct thresholding estimator is inconsistent. -/
open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology
namespace PoetFormal.TernaryPOETInstance
noncomputable section

def populationCovariance (n : ℕ) : Matrix (Fin (dimension n)) (Fin (dimension n)) ℝ :=
  fun i j => covariance
    (fun ω => factorObservation (G n).B (G n).f (G n).u i ((G n).Z 0 ω))
    (fun ω => factorObservation (G n).B (G n).f (G n).u j ((G n).Z 0 ω)) (μ n)

theorem populationCovariance_apply (n : ℕ) (i j : Fin (dimension n)) :
    populationCovariance n i j = if i = j then 2 else 1 := actual_covariance n i j

theorem dense_row_budget_lower (n : ℕ) (i : Fin (dimension n)) {q : ℝ} (hq : 0 ≤ q) :
    (dimension n : ℝ) ≤ ∑ j, |populationCovariance n i j| ^ q := by
  calc
    (dimension n : ℝ) = ∑ _j : Fin (dimension n), (1 : ℝ) := by simp
    _ ≤ ∑ j, |populationCovariance n i j| ^ q := by
      apply Finset.sum_le_sum
      intro j _
      rw [populationCovariance_apply]
      split_ifs
      · apply Real.one_le_rpow (by norm_num) hq
      · simp

def directSparseRate (n : ℕ) (q : ℝ) (m : ℕ → ℝ) : ℝ :=
  m n * (Real.log (dimension n) / (dimension n : ℝ)) ^ ((1 - q) / 2)

theorem directSparseRate_ge_log (n : ℕ) {q : ℝ} (hq : 0 ≤ q)
    (m : ℕ → ℝ) (hm : ∀ n i, ∑ j, |populationCovariance n i j| ^ q ≤ m n) :
    Real.log (dimension n) ≤ directSparseRate n q m := by
  have hp : (0 : ℝ) < dimension n := by exact_mod_cast dimension_pos n
  have hp1 : (1 : ℝ) ≤ dimension n := by
    exact_mod_cast (show 1 ≤ dimension n by have := dimension_pos n; omega)
  have hx0 : 0 ≤ Real.log (dimension n) / (dimension n : ℝ) :=
    div_nonneg (Real.log_nonneg hp1) hp.le
  have hx1 : Real.log (dimension n) / (dimension n : ℝ) ≤ 1 :=
    (div_le_one hp).mpr (Real.log_le_self hp.le)
  have hm' : (dimension n : ℝ) ≤ m n :=
    (dense_row_budget_lower n ⟨0, dimension_pos n⟩ hq).trans (hm n _)
  have hr := Real.self_le_rpow_of_le_one hx0 hx1 (show (1 - q) / 2 ≤ 1 by linarith)
  unfold directSparseRate
  calc
    Real.log (dimension n) = (dimension n : ℝ) *
        (Real.log (dimension n) / (dimension n : ℝ)) := by field_simp
    _ ≤ m n * (Real.log (dimension n) / (dimension n : ℝ)) :=
      mul_le_mul_of_nonneg_right hm' hx0
    _ ≤ m n * (Real.log (dimension n) / (dimension n : ℝ)) ^ ((1 - q) / 2) :=
      mul_le_mul_of_nonneg_left hr (hp.le.trans hm')

theorem directSparseRate_diverges {q : ℝ} (hq : 0 ≤ q)
    (m : ℕ → ℝ) (hm : ∀ n i, ∑ j, |populationCovariance n i j| ^ q ≤ m n) :
    Tendsto (fun n => directSparseRate n q m) atTop atTop :=
  tendsto_atTop_mono (fun n => directSparseRate_ge_log n hq m hm)
    (Real.tendsto_log_atTop.comp real_dimension_tendsto)

end
end PoetFormal.TernaryPOETInstance
