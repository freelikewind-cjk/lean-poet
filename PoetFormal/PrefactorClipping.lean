import PoetFormal.PrefactorTailMoments
import PoetFormal.ClippingTransfer

/-! # Original-sum transfer retaining the tail prefactor and centering bias -/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem clip_original_L1_of_prefactor_tail {X : Ω → ℝ} (hX : Measurable X)
    {K c r M : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (htail : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r))) :
    (∫ ω, |realClip M (X ω) - X ω| ∂μ) ≤
      2 * prefactorTailL4 K c r * Real.sqrt K * Real.exp (-c * M ^ r / 2) := by
  have hI := (memLp_four_of_prefactor_tail hX hK hc hr htail).1.integrable (by norm_num)
  have hXa : Measurable (fun ω => |X ω|) := by simpa only [Real.norm_eq_abs] using hX.norm
  have hS : MeasurableSet {ω | M < |X ω|} := measurableSet_lt measurable_const hXa
  have hi := ((clip_integrable μ hX hM.le).sub hI).abs
  have hj := (hI.abs.indicator hS).const_mul 2
  have hb := integral_mono_ae hi hj (.of_forall fun ω => ?_)
  · change _ ≤ ∫ ω, 2 * {v | M < |X v|}.indicator (fun v => |X v|) ω ∂μ at hb
    rw [integral_const_mul] at hb
    have h := mul_le_mul_of_nonneg_left (tail_abs_integral_of_prefactor_tail hX hK hc hr hM htail)
      (by norm_num : (0 : ℝ) ≤ 2)
    exact hb.trans (by nlinarith only [h])
  · change |realClip M (X ω) - X ω| ≤ _
    simpa only [Set.indicator, Set.mem_ofPred_eq, mul_ite, mul_zero] using realClip_remove_tail hM.le (X ω)

theorem clip_mean_bias_of_prefactor_tail {X : Ω → ℝ} (hX : Measurable X)
    (hzero : (∫ ω, X ω ∂μ) = 0)
    {K c r M : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (htail : ∀ s, 0 < s → μ {ω | s < |X ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * s ^ r))) :
    |∫ ω, realClip M (X ω) ∂μ| ≤
      2 * prefactorTailL4 K c r * Real.sqrt K * Real.exp (-c * M ^ r / 2) := by
  have hI := (memLp_four_of_prefactor_tail hX hK hc hr htail).1.integrable (by norm_num)
  have he : (∫ ω, realClip M (X ω) - X ω ∂μ) = ∫ ω, realClip M (X ω) ∂μ := by
    rw [integral_sub (clip_integrable μ hX hM.le) hI, hzero, sub_zero]
  rw [← he]
  exact abs_integral_le_integral_abs.trans (clip_original_L1_of_prefactor_tail hX hK hc hr hM htail)

theorem original_block_tail_of_prefactor_clipped {X : ℤ → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (hzero : ∀ s, (∫ ω, X s ω ∂μ) = 0)
    {K c r M : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hM : 0 < M)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (K * Real.exp (-c * x ^ r)))
    {n : ℕ} (idx : Fin n → ℤ) (z : ℝ) :
    μ {ω | z + n * (2 * prefactorTailL4 K c r * Real.sqrt K * Real.exp (-c * M ^ r / 2)) <
      |processBlock X idx ω|} ≤
      μ {ω | z < |processBlock (centeredClippedProcess μ X M) idx ω|} +
        n * ENNReal.ofReal (K * Real.exp (-c * M ^ r)) := by
  let E : Fin n → Set Ω := fun i => {ω | M < |X (idx i) ω|}
  have hsub : {ω | z + n * (2 * prefactorTailL4 K c r * Real.sqrt K * Real.exp (-c * M ^ r / 2)) <
      |processBlock X idx ω|} ⊆ {ω | z < |processBlock (centeredClippedProcess μ X M) idx ω|} ∪ ⋃ i, E i := by
    intro ω hω
    by_cases he : ω ∈ ⋃ i, E i
    · exact Or.inr he
    · have hgood : ∀ i, |X (idx i) ω| ≤ M := fun i =>
        le_of_not_gt (fun hi => he (Set.mem_iUnion.mpr ⟨i, hi⟩))
      have hb := original_block_bound_on_unclipped
        (fun s => clip_mean_bias_of_prefactor_tail (hX s) (hzero s) hK hc hr hM (htail s)) idx ω hgood
      exact Or.inl (by
        change z < |processBlock (centeredClippedProcess μ X M) idx ω|
        change z + _ < |processBlock X idx ω| at hω
        linarith)
  have htail' : μ (⋃ i, E i) ≤ n * ENNReal.ofReal (K * Real.exp (-c * M ^ r)) := by
    apply (measure_iUnion_le E).trans
    have h := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => htail (idx i) M hM)
    simpa only [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using h
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add (le_refl _) htail'))

end
end PoetFormal
