import PoetFormal.ClippingProcess
import PoetFormal.CenteredLaplaceChange

/-! # Source-tail inputs to the adaptive clipped-block Laplace argument

Both the change-of-level error and the small-leaf variance bound now refer
to actual centered clipped observations, not supplied surrogate variables.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem centeredClippedBlock_change_L1 {X : ℤ → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) {c r M N : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hN : 0 < N) (hNM : N ≤ M)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-c * x ^ r)))
    {n : ℕ} (idx : Fin n → ℤ) :
    (∫ ω, |processBlock (centeredClippedProcess μ X M) idx ω -
      processBlock (centeredClippedProcess μ X N) idx ω| ∂μ) ≤
      n * (4 * tailL4Budget c r * Real.exp (-c * N ^ r / 2)) := by
  have hM := hN.le.trans hNM
  have hi (i : Fin n) : Integrable (fun ω =>
      |centeredClip μ M (X (idx i)) ω - centeredClip μ N (X (idx i)) ω|) μ := by
    have hm := (bounded_memLp μ (centeredClip_measurable μ (hX (idx i)) M)
      (.of_forall fun ω => centeredClip_abs_le μ hM ω) 1).integrable le_rfl
    have hn := (bounded_memLp μ (centeredClip_measurable μ (hX (idx i)) N)
      (.of_forall fun ω => centeredClip_abs_le μ hN.le ω) 1).integrable le_rfl
    exact (hm.sub hn).abs
  have hsum := integrable_finsetSum Finset.univ (fun i _ => hi i)
  have hf : Integrable (fun ω =>
      |processBlock (centeredClippedProcess μ X M) idx ω -
        processBlock (centeredClippedProcess μ X N) idx ω|) μ := by
    have hm := (bounded_memLp μ
      (processBlock_measurable (fun s => centeredClip_measurable μ (hX s) M) idx)
      (processBlock_abs_le (fun s => .of_forall fun ω => centeredClip_abs_le μ (X := X s) hM ω) idx) 1).integrable le_rfl
    have hn := (bounded_memLp μ
      (processBlock_measurable (fun s => centeredClip_measurable μ (hX s) N) idx)
      (processBlock_abs_le (fun s => .of_forall fun ω => centeredClip_abs_le μ (X := X s) hN.le ω) idx) 1).integrable le_rfl
    exact (hm.sub hn).abs
  have h := integral_mono_ae hf hsum (.of_forall fun ω => ?_)
  · rw [integral_finsetSum _ (fun i _ => hi i)] at h
    apply h.trans
    have hb := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) =>
      centeredClip_change_L1_of_exp_tail (hX (idx i)) hc hr hN hNM (htail (idx i)))
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hb
  · change |(∑ i, centeredClip μ M (X (idx i)) ω) - (∑ i, centeredClip μ N (X (idx i)) ω)| ≤ _
    rw [← Finset.sum_sub_distrib]
    exact Finset.abs_sum_le_sum_abs _ _

theorem centeredClippedBlock_logLaplace_change {X : ℤ → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) {c r M N : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hN : 0 < N) (hNM : N ≤ M)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-c * x ^ r)))
    {n : ℕ} (idx : Fin n → ℤ) (t : ℝ) :
    |blockLogLaplace μ (processBlock (centeredClippedProcess μ X M) idx) t -
      blockLogLaplace μ (processBlock (centeredClippedProcess μ X N) idx) t| ≤
      (t ^ 2 * (n * (2 * M)) * Real.exp (|t| * (n * (2 * M)))) *
        (n * (4 * tailL4Budget c r * Real.exp (-c * N ^ r / 2))) := by
  have hM := hN.le.trans hNM
  have hMb s : ∀ᵐ ω ∂μ, |centeredClip μ M (X s) ω| ≤ 2 * M :=
    .of_forall fun ω => centeredClip_abs_le μ hM ω
  have hNb s : ∀ᵐ ω ∂μ, |centeredClip μ N (X s) ω| ≤ 2 * M :=
    .of_forall fun ω => (centeredClip_abs_le μ hN.le ω).trans (by linarith)
  have h := centered_block_logLaplace_change_bound μ
    (processBlock_measurable (fun s => centeredClip_measurable μ (hX s) M) idx)
    (processBlock_measurable (fun s => centeredClip_measurable μ (hX s) N) idx)
    (processBlock_abs_le hMb idx) (processBlock_abs_le hNb idx)
    (processBlock_integral_zero (fun s => centeredClip_measurable μ (hX s) M) hMb
      (fun s => centeredClip_integral_zero μ (hX s) hM) idx)
    (processBlock_integral_zero (fun s => centeredClip_measurable μ (hX s) N) hNb
      (fun s => centeredClip_integral_zero μ (hX s) hN.le) idx) t
  exact h.trans (mul_le_mul_of_nonneg_left (centeredClippedBlock_change_L1 hX hc hr hN hNM htail idx) (by positivity))

theorem clipped_leaf_logLaplace_of_exp_tails {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {c r ct rt M t : ℝ} (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt) (hM : 0 ≤ M)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {n : ℕ} (idx : Fin n → ℤ) (hinj : Function.Injective idx) (ht : |t| * (n * (2 * M)) ≤ 1) :
    blockLogLaplace μ (processBlock (centeredClippedProcess μ X M) idx) t ≤
      t ^ 2 * (n * ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k) := by
  have hb s : ∀ᵐ ω ∂μ, |centeredClip μ M (X s) ω| ≤ 2 * M :=
    .of_forall fun ω => centeredClip_abs_le μ hM ω
  have h := bounded_block_logLaplace_le_variance μ
    (processBlock_measurable (fun s => centeredClip_measurable μ (hX s) M) idx)
    (processBlock_abs_le hb idx)
    (processBlock_integral_zero (fun s => centeredClip_measurable μ (hX s) M) hb
      (fun s => centeredClip_integral_zero μ (hX s) hM) idx) ht
  exact h.trans (mul_le_mul_of_nonneg_left
    (clipped_block_variance_of_exp_tails hs hX hc hr hct hrt hM htail hmix idx hinj) (sq_nonneg t))

end
end PoetFormal
