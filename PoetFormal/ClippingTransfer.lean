import PoetFormal.ClippedLaplace

/-! # Transferring clipped concentration to the original observations

The centering bias and exceptional-tail probability are derived from the
source tails. No independence, stationarity or supplied recovery error is
needed for this transfer step.
-/

open MeasureTheory
open scoped BigOperators ENNReal
namespace PoetFormal
noncomputable section

theorem realClip_remove_tail {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |realClip M x - x| ≤ if M < |x| then 2 * |x| else 0 := by
  split_ifs with h
  · exact (abs_sub _ _).trans (by linarith [realClip_abs_le_self hM x])
  · rw [realClip_eq_self (le_of_not_gt h)]
    simp

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem clip_original_L1_of_exp_tail {X : Ω → ℝ} (hX : Measurable X)
    {c r M : ℝ} (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (htail : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    (∫ ω, |realClip M (X ω) - X ω| ∂μ) ≤
      2 * tailL4Budget c r * Real.exp (-c * M ^ r / 2) := by
  have hI := (memLp_four_of_exp_tail hX hc hr htail).1.integrable (by norm_num)
  have hXa : Measurable (fun ω => |X ω|) := by simpa only [Real.norm_eq_abs] using hX.norm
  have hS : MeasurableSet {ω | M < |X ω|} := measurableSet_lt measurable_const hXa
  have hi := ((clip_integrable μ hX hM.le).sub hI).abs
  have hj := (hI.abs.indicator hS).const_mul 2
  have hb := integral_mono_ae hi hj (.of_forall fun ω => ?_)
  · change _ ≤ ∫ ω, 2 * {v | M < |X v|}.indicator (fun v => |X v|) ω ∂μ at hb
    rw [integral_const_mul] at hb
    have h := mul_le_mul_of_nonneg_left (tail_abs_integral_of_exp_tail hX hc hr hM htail)
      (by norm_num : (0 : ℝ) ≤ 2)
    exact hb.trans (by nlinarith only [h])
  · change |realClip M (X ω) - X ω| ≤ _
    simpa only [Set.indicator, Set.mem_ofPred_eq, mul_ite, mul_zero] using
      realClip_remove_tail hM.le (X ω)

theorem clip_mean_bias_of_exp_tail {X : Ω → ℝ} (hX : Measurable X)
    (hzero : (∫ ω, X ω ∂μ) = 0)
    {c r M : ℝ} (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (htail : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (Real.exp (-c * s ^ r))) :
    |∫ ω, realClip M (X ω) ∂μ| ≤ 2 * tailL4Budget c r * Real.exp (-c * M ^ r / 2) := by
  have hI := (memLp_four_of_exp_tail hX hc hr htail).1.integrable (by norm_num)
  have he : (∫ ω, realClip M (X ω) - X ω ∂μ) = ∫ ω, realClip M (X ω) ∂μ := by
    rw [integral_sub (clip_integrable μ hX hM.le) hI, hzero, sub_zero]
  rw [← he]
  exact abs_integral_le_integral_abs.trans (clip_original_L1_of_exp_tail hX hc hr hM htail)

omit [IsProbabilityMeasure μ] in
theorem original_block_bound_on_unclipped {X : ℤ → Ω → ℝ} {M B : ℝ}
    (hbias : ∀ s, |∫ ω, realClip M (X s ω) ∂μ| ≤ B)
    {n : ℕ} (idx : Fin n → ℤ) (ω : Ω) (hgood : ∀ i, |X (idx i) ω| ≤ M) :
    |processBlock X idx ω| ≤ |processBlock (centeredClippedProcess μ X M) idx ω| + n * B := by
  have he : processBlock X idx ω - processBlock (centeredClippedProcess μ X M) idx ω =
      ∑ i, ∫ v, realClip M (X (idx i) v) ∂μ := by
    have hi i : centeredClippedProcess μ X M (idx i) ω =
        X (idx i) ω - ∫ v, realClip M (X (idx i) v) ∂μ := by
      unfold centeredClippedProcess centeredClip
      rw [realClip_eq_self (hgood i)]
    simp only [processBlock, hi, Finset.sum_sub_distrib]
    ring
  have hb : |processBlock X idx ω - processBlock (centeredClippedProcess μ X M) idx ω| ≤ n * B := by
    rw [he]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hbias (idx i))
  have h := abs_sub_le (processBlock X idx ω)
    (processBlock (centeredClippedProcess μ X M) idx ω) 0
  simp only [sub_zero] at h
  linarith

theorem original_block_tail_of_clipped {X : ℤ → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (hzero : ∀ s, (∫ ω, X s ω ∂μ) = 0)
    {c r M : ℝ} (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-c * x ^ r)))
    {n : ℕ} (idx : Fin n → ℤ) (z : ℝ) :
    μ {ω | z + n * (2 * tailL4Budget c r * Real.exp (-c * M ^ r / 2)) < |processBlock X idx ω|} ≤
      μ {ω | z < |processBlock (centeredClippedProcess μ X M) idx ω|} +
        n * ENNReal.ofReal (Real.exp (-c * M ^ r)) := by
  let A := {ω | z < |processBlock (centeredClippedProcess μ X M) idx ω|}
  let E : Fin n → Set Ω := fun i => {ω | M < |X (idx i) ω|}
  have hsub : {ω | z + n * (2 * tailL4Budget c r * Real.exp (-c * M ^ r / 2)) <
      |processBlock X idx ω|} ⊆ A ∪ ⋃ i, E i := by
    intro ω hω
    by_cases he : ω ∈ ⋃ i, E i
    · exact Or.inr he
    · have hgood : ∀ i, |X (idx i) ω| ≤ M := by
        intro i
        exact le_of_not_gt (fun hi => he (Set.mem_iUnion.mpr ⟨i, hi⟩))
      have hb := original_block_bound_on_unclipped
        (fun s => clip_mean_bias_of_exp_tail (hX s) (hzero s) hc hr hM (htail s)) idx ω hgood
      exact Or.inl (by
        change z < |processBlock (centeredClippedProcess μ X M) idx ω|
        change z + n * (2 * tailL4Budget c r * Real.exp (-c * M ^ r / 2)) <
          |processBlock X idx ω| at hω
        linarith)
  have htail' : μ (⋃ i, E i) ≤ n * ENNReal.ofReal (Real.exp (-c * M ^ r)) := by
    apply (measure_iUnion_le E).trans
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => htail (idx i) M hM)
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  exact (measure_mono hsub).trans ((measure_union_le A _).trans (add_le_add (le_refl _) htail'))

end
end PoetFormal
