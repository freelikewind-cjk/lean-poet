import PoetFormal.LaplaceBounds
import Mathlib.MeasureTheory.Function.Floor

/-! # A measurable finite alphabet for bounded block sums

The grid rounds down, with error strictly below epsilon on [-H,H]. The
index is capped outside this interval to keep a finite alphabet globally.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def boundedQuantizationBins (H ε : ℝ) : ℕ := ⌈2 * H / ε⌉₊ + 1

def boundedQuantizationIndex (H ε y : ℝ) : Fin (boundedQuantizationBins H ε) :=
  ⟨min ⌊(y + H) / ε⌋₊ ⌈2 * H / ε⌉₊,
    lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.lt_succ_self _)⟩

def boundedQuantizationValue (H ε : ℝ) (j : Fin (boundedQuantizationBins H ε)) : ℝ :=
  ε * j.val - H

def quantizeDown (H ε y : ℝ) : ℝ :=
  boundedQuantizationValue H ε (boundedQuantizationIndex H ε y)

theorem boundedQuantizationIndex_fiber (H ε : ℝ) (j : Fin (boundedQuantizationBins H ε)) :
    MeasurableSet {y : ℝ | boundedQuantizationIndex H ε y = j} := by
  rcases j with ⟨j, hj⟩
  simp only [boundedQuantizationIndex, Fin.mk.injEq]
  exact measurableSet_eq_fun
    (((measurable_id.add_const H).div_const ε).nat_floor.min measurable_const) measurable_const

theorem boundedQuantizationIndex_measurable (H ε : ℝ) : Measurable (boundedQuantizationIndex H ε) := by
  apply measurable_to_countable'
  intro j
  exact boundedQuantizationIndex_fiber H ε j

theorem quantizeDown_measurable (H ε : ℝ) : Measurable (quantizeDown H ε) := by
  unfold quantizeDown boundedQuantizationValue boundedQuantizationIndex
  have hN : Measurable (fun y : ℝ => min ⌊(y + H) / ε⌋₊ ⌈2 * H / ε⌉₊) :=
    ((measurable_id.add_const H).div_const ε).nat_floor.min measurable_const
  exact (((measurable_of_countable (fun j : ℕ => (j : ℝ))).comp hN).const_mul ε).sub_const H

theorem quantizeDown_error {H ε y : ℝ} (hε : 0 < ε) (hy : |y| ≤ H) :
    quantizeDown H ε y ≤ y ∧ y < quantizeDown H ε y + ε := by
  have hl := (abs_le.mp hy).1
  have hu := (abs_le.mp hy).2
  have hz : 0 ≤ (y + H) / ε := div_nonneg (by linarith) hε.le
  have hcap : ⌊(y + H) / ε⌋₊ ≤ ⌈2 * H / ε⌉₊ := by
    apply Nat.floor_le_of_le
    exact (div_le_div_of_nonneg_right (by linarith : y + H ≤ 2 * H) hε.le).trans (Nat.le_ceil _)
  have hfloor := (le_div_iff₀ hε).mp (Nat.floor_le hz)
  have hceil := (div_lt_iff₀ hε).mp (Nat.lt_floor_add_one ((y + H) / ε))
  simp only [quantizeDown, boundedQuantizationValue, boundedQuantizationIndex, min_eq_left hcap]
  constructor <;> nlinarith only [hfloor, hceil]

theorem quantizeDown_abs_le {H ε y : ℝ} (hε : 0 < ε) (hy : |y| ≤ H) :
    |quantizeDown H ε y| ≤ H + ε := by
  obtain ⟨hl, hu⟩ := quantizeDown_error hε hy
  have hy' := abs_le.mp hy
  rw [abs_le]
  constructor <;> linarith

theorem boundedQuantizationBins_upper {H ε : ℝ} (hH : 0 ≤ H) (hε : 0 < ε) :
    (boundedQuantizationBins H ε : ℝ) ≤ 2 * H / ε + 2 := by
  have h := Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 * H / ε)
  unfold boundedQuantizationBins
  push_cast
  linarith

theorem quantizeDown_sum_error {ι : Type*} (s : Finset ι) {Y : ι → ℝ} {H ε : ℝ}
    (hε : 0 < ε) (hY : ∀ i ∈ s, |Y i| ≤ H) :
    (∑ i ∈ s, quantizeDown H ε (Y i)) ≤ ∑ i ∈ s, Y i ∧
      (∑ i ∈ s, Y i) ≤ (∑ i ∈ s, quantizeDown H ε (Y i)) + s.card * ε := by
  constructor
  · exact Finset.sum_le_sum (fun i hi => (quantizeDown_error hε (hY i hi)).1)
  · have h := Finset.sum_le_sum (fun i hi => (quantizeDown_error hε (hY i hi)).2.le)
    simpa only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] using h

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem quantizeDown_laplace_le {Y : Ω → ℝ} (hY : Measurable Y) {H ε t : ℝ}
    (hε : 0 < ε) (hbound : ∀ᵐ ω ∂μ, |Y ω| ≤ H) (ht : 0 ≤ t) :
    blockLaplace μ (fun ω => quantizeDown H ε (Y ω)) t ≤ blockLaplace μ Y t := by
  have hQ : Measurable (fun ω => quantizeDown H ε (Y ω)) := (quantizeDown_measurable H ε).comp hY
  have hQb : ∀ᵐ ω ∂μ, |quantizeDown H ε (Y ω)| ≤ H + ε := by
    filter_upwards [hbound] with ω hω
    exact quantizeDown_abs_le hε hω
  apply integral_mono_ae ((bounded_exp_memLp μ hQ hQb t 1).integrable le_rfl)
    ((bounded_exp_memLp μ hY hbound t 1).integrable le_rfl)
  filter_upwards [hbound] with ω hω
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (quantizeDown_error hε hω).1 ht)

end
end PoetFormal
