import PoetFormal.PrefactorClipping
import PoetFormal.OuterBlockAssembly

/-! # Direct bounded-block moments for prefactor tails

The original POET growth range is strong enough to use the elementary
bounded-block Laplace window. All source moments are derived from tails.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def prefactorVarianceBudget (K c r ct rt : ℝ) : ℝ :=
  1 + ∑' k : ℤ, Mixing.covarianceEnvelope (prefactorTailL4 K ct rt) c r k

theorem prefactorVarianceBudget_pos (K c r ct rt : ℝ) :
    0 < prefactorVarianceBudget K c r ct rt := by
  have h : 0 ≤ ∑' k : ℤ, Mixing.covarianceEnvelope (prefactorTailL4 K ct rt) c r k :=
    tsum_nonneg (Mixing.covarianceEnvelope_nonneg (prefactorTailL4 K ct rt) c r)
  unfold prefactorVarianceBudget
  linarith

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem prefactor_clipped_block_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {K c r ct rt M t : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hM : 0 ≤ M)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (K * Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {A : ℕ} (idx : Fin A → ℤ) (hinj : Function.Injective idx)
    (ht : |t| * (A * (2 * M)) < 1) :
    blockLogLaplace μ (processBlock (centeredClippedProcess μ X M) idx) t ≤
      (A * prefactorVarianceBudget K c r ct rt) * t ^ 2 / (1 - |t| * (A * (2 * M))) := by
  have h4 z := memLp_four_of_prefactor_tail (hX z) hK hct hrt (htail z)
  have hb z : ∀ᵐ ω ∂μ, |centeredClip μ M (X z) ω| ≤ 2 * M :=
    .of_forall fun ω => centeredClip_abs_le μ hM ω
  have hL := bounded_block_logLaplace_le_variance μ
    (processBlock_measurable (fun z => centeredClip_measurable μ (hX z) M) idx)
    (processBlock_abs_le hb idx)
    (processBlock_integral_zero (fun z => centeredClip_measurable μ (hX z) M) hb
      (fun z => centeredClip_integral_zero μ (hX z) hM) idx) ht.le
  have hv := clipped_block_variance_le hs hX (fun z => (h4 z).1) (prefactorTailL4_nonneg hK ct rt)
    hc hr hM (fun z => (h4 z).2) (Mixing.mixing_bound_of_positive_lags (X := X) hr hmix) idx hinj
  have hV : (∫ ω, processBlock (centeredClippedProcess μ X M) idx ω ^ 2 ∂μ) ≤
      A * prefactorVarianceBudget K c r ct rt := by
    apply hv.trans
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg A)
    unfold prefactorVarianceBudget
    linarith
  apply (hL.trans (mul_le_mul_of_nonneg_left hV (sq_nonneg t))).trans
  have hd : 0 < 1 - |t| * (A * (2 * M)) := by linarith
  apply (le_div_iff₀ hd).mpr
  have hp := prefactorVarianceBudget_pos K c r ct rt
  have hn : 0 ≤ (A * prefactorVarianceBudget K c r ct rt) * t ^ 2 * (|t| * (A * (2 * M))) := by positivity
  nlinarith only [hn]

theorem prefactor_clipped_outer_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {K c r ct rt M : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hM : 0 ≤ M)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (K * Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 2 * A ≤ N) {x : ℝ} (hx : 0 < x) :
    let n := N / (2 * A)
    let R := N % (2 * A)
    μ.real {ω | 2 * x + R * (2 * M) ≤ |∑ k ∈ Finset.range N, centeredClippedProcess μ X M k ω|} ≤
      4 * Real.exp (-x ^ 2 /
        (16 * (n : ℝ) * (A * prefactorVarianceBudget K c r ct rt) + 4 * (A * (2 * M)) * x)) +
        (16 * (n : ℝ) ^ 2 * A * (2 * M) / x + 8 * n) * Real.exp (-c * (A : ℝ) ^ r) := by
  have hV : 0 < (A : ℝ) * prefactorVarianceBudget K c r ct rt :=
    mul_pos (by exact_mod_cast hA) (prefactorVarianceBudget_pos K c r ct rt)
  apply outer_blocks_tail_for_sample (centeredClippedProcess_stationary hs hX M)
    (fun z => centeredClip_measurable μ (hX z) M) (by positivity : 0 ≤ 2 * M)
    (fun z ω => centeredClip_abs_le μ hM ω) (fun z => centeredClip_integral_zero μ (hX z) hM)
    (fun k hk => (centeredClippedProcess_alpha_le X M k).trans (hmix k hk)) hA hN hV (by positivity) hx
  intro t ht
  exact prefactor_clipped_block_logLaplace hs hX hK hc hr hct hrt hM htail hmix _
    (fun i j hij => Fin.ext (by exact_mod_cast hij)) ht

theorem prefactor_original_outer_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hz : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {K c r ct rt M : ℝ} (hK : 0 ≤ K) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hM : 0 < M)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (K * Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k → Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 2 * A ≤ N) {x : ℝ} (hx : 0 < x) :
    let n := N / (2 * A)
    let R := N % (2 * A)
    μ {ω | 2 * x + R * (2 * M) +
      N * (2 * prefactorTailL4 K ct rt * Real.sqrt K * Real.exp (-ct * M ^ rt / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-x ^ 2 /
        (16 * (n : ℝ) * (A * prefactorVarianceBudget K c r ct rt) + 4 * (A * (2 * M)) * x)) +
        (16 * (n : ℝ) ^ 2 * A * (2 * M) / x + 8 * n) * Real.exp (-c * (A : ℝ) ^ r)) +
      N * ENNReal.ofReal (K * Real.exp (-ct * M ^ rt)) := by
  let z := 2 * x + (N % (2 * A) : ℕ) * (2 * M)
  have h := original_block_tail_of_prefactor_clipped hX hz hK hct hrt hM htail
    (fun k : Fin N => (k : ℤ)) z
  have he (Y : ℤ → Ω → ℝ) : processBlock Y (fun k : Fin N => (k : ℤ)) =
      fun ω => ∑ k ∈ Finset.range N, Y k ω := by
    funext ω
    exact Fin.sum_univ_eq_sum_range (fun k : ℕ => Y k ω) N
  rw [he X, he (centeredClippedProcess μ X M)] at h
  apply h.trans
  apply add_le_add _ (le_refl _)
  have hsub : {ω | z < |∑ k ∈ Finset.range N, centeredClippedProcess μ X M k ω|} ⊆
      {ω | z ≤ |∑ k ∈ Finset.range N, centeredClippedProcess μ X M k ω|} := by
    intro ω hω
    change z < |∑ k ∈ Finset.range N, centeredClippedProcess μ X M k ω| at hω
    exact hω.le
  apply (measure_mono hsub).trans
  have hh := ENNReal.ofReal_le_ofReal (prefactor_clipped_outer_tail hs hX hK hc hr hct hrt hM.le htail hmix hA hN hx)
  rw [ofReal_measureReal] at hh
  exact hh

end
end PoetFormal
