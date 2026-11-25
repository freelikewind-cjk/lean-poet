import PoetFormal.ObservationCovarianceIdentity

/-! # Sampling error of Y = Bf + u from the source conditions

All four component sampling errors are derived from the same joint process.
The final constant depends on fixed K, the loading bound, and tail/mixing
parameters, but not on p or T.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E] {p T K : ℕ}

theorem measurable_sampleProductError_entry {m n : ℕ}
    (μ : Measure Ω) (Z : ℤ → Ω → E) (a : Fin m → E → ℝ) (b : Fin n → E → ℝ)
    (hZ : ∀ s, Measurable (Z s)) (ha : ∀ i, Measurable (a i)) (hb : ∀ j, Measurable (b j))
    (i : Fin m) (j : Fin n) : Measurable (fun ω => sampleProductError μ Z a b T ω i j) :=
  measurable_centeredAverage μ _ (fun t => ((ha i).comp (hZ (t : ℤ))).mul ((hb j).comp (hZ (t : ℤ))))

def observationSamplingBudget (K : ℕ) (C LF LFU LUF LU : ℝ) : ℝ :=
  4 * ((K : ℝ) ^ 4 * C ^ 4 * LF + (K : ℝ) ^ 2 * C ^ 2 * LFU +
    (K : ℝ) ^ 2 * C ^ 2 * LUF + LU)

theorem observed_product_error_moment (μ : Measure Ω)
    (Z : ℤ → Ω → E) (B : Matrix (Fin p) (Fin K) ℝ)
    (f : Fin K → E → ℝ) (u : Fin p → E → ℝ)
    (hZ : ∀ s, Measurable (Z s)) (hf : ∀ k, Measurable (f k)) (hu : ∀ i, Measurable (u i))
    {C LF LFU LUF LU : ℝ} (hC : 0 ≤ C) (hB : ∀ i k, |B i k| ≤ C)
    (hff : ∀ k l (t : Fin T), Integrable (fun ω => f k (Z (t : ℤ) ω) * f l (Z (t : ℤ) ω)) μ)
    (hfu : ∀ k j (t : Fin T), Integrable (fun ω => f k (Z (t : ℤ) ω) * u j (Z (t : ℤ) ω)) μ)
    (huf : ∀ i k (t : Fin T), Integrable (fun ω => u i (Z (t : ℤ) ω) * f k (Z (t : ℤ) ω)) μ)
    (huu : ∀ i j (t : Fin T), Integrable (fun ω => u i (Z (t : ℤ) ω) * u j (Z (t : ℤ) ω)) μ)
    (hFF : ∀ k l, Integrable (fun ω => sampleProductError μ Z f f T ω k l ^ 2) μ ∧
      (∫ ω, sampleProductError μ Z f f T ω k l ^ 2 ∂μ) ≤ LF / (T : ℝ))
    (hFU : ∀ k j, Integrable (fun ω => sampleProductError μ Z f u T ω k j ^ 2) μ ∧
      (∫ ω, sampleProductError μ Z f u T ω k j ^ 2 ∂μ) ≤ LFU / (T : ℝ))
    (hUF : ∀ i k, Integrable (fun ω => sampleProductError μ Z u f T ω i k ^ 2) μ ∧
      (∫ ω, sampleProductError μ Z u f T ω i k ^ 2 ∂μ) ≤ LUF / (T : ℝ))
    (hUU : ∀ i j, Integrable (fun ω => sampleProductError μ Z u u T ω i j ^ 2) μ ∧
      (∫ ω, sampleProductError μ Z u u T ω i j ^ 2 ∂μ) ≤ LU / (T : ℝ)) (i j : Fin p) :
    Integrable (fun ω => sampleProductError μ Z (factorObservation B f u)
      (factorObservation B f u) T ω i j ^ 2) μ ∧
    (∫ ω, sampleProductError μ Z (factorObservation B f u)
      (factorObservation B f u) T ω i j ^ 2 ∂μ) ≤ observationSamplingBudget K C LF LFU LUF LU / (T : ℝ) := by
  let FF : (Fin K × Fin K) → Ω → ℝ := fun kl ω => sampleProductError μ Z f f T ω kl.1 kl.2
  let FU : Fin K → Ω → ℝ := fun k ω => sampleProductError μ Z f u T ω k j
  let UF : Fin K → Ω → ℝ := fun k ω => sampleProductError μ Z u f T ω i k
  let UU : Ω → ℝ := fun ω => sampleProductError μ Z u u T ω i j
  let w : Fin K × Fin K → ℝ := fun kl => B i kl.1 * B j kl.2
  have hmFF kl : Measurable (FF kl) := measurable_sampleProductError_entry μ Z f f hZ hf hf kl.1 kl.2
  have hmFU k : Measurable (FU k) := measurable_sampleProductError_entry μ Z f u hZ hf hu k j
  have hmUF k : Measurable (UF k) := measurable_sampleProductError_entry μ Z u f hZ hu hf i k
  have hmUU : Measurable UU := measurable_sampleProductError_entry μ Z u u hZ hu hu i j
  have hw kl : |w kl| ≤ C ^ 2 := by
    calc
      _ = |B i kl.1| * |B j kl.2| := abs_mul _ _
      _ ≤ C * C := mul_le_mul (hB i kl.1) (hB j kl.2) (abs_nonneg _) hC
      _ = _ := by ring
  have h1 := finite_weighted_square_moment μ FF w hmFF hw
    (fun kl => (hFF kl.1 kl.2).1) (fun kl => (hFF kl.1 kl.2).2)
  have h2 := finite_weighted_square_moment μ FU (B i) hmFU (hB i)
    (fun k => (hFU k j).1) (fun k => (hFU k j).2)
  have h3 := finite_weighted_square_moment μ UF (B j) hmUF (hB j)
    (fun k => (hUF i k).1) (fun k => (hUF i k).2)
  have h := four_square_moment μ
    (fun ω => ∑ kl, w kl * FF kl ω) (fun ω => ∑ k, B i k * FU k ω)
    (fun ω => ∑ k, B j k * UF k ω) UU
    (Finset.measurable_sum _ fun kl _ => (hmFF kl).const_mul (w kl))
    (Finset.measurable_sum _ fun k _ => (hmFU k).const_mul (B i k))
    (Finset.measurable_sum _ fun k _ => (hmUF k).const_mul (B j k)) hmUU
    h1.1 h2.1 h3.1 (hUU i j).1 h1.2 h2.2 h3.2 (hUU i j).2
  let O : Ω → ℝ := fun ω => sampleProductError μ Z (factorObservation B f u)
    (factorObservation B f u) T ω i j
  have he : O = (fun ω => (∑ kl, w kl * FF kl ω) + (∑ k, B i k * FU k ω) +
      (∑ k, B j k * UF k ω) + UU ω) := by
    funext ω
    exact observed_product_error_expansion μ Z B f u hff hfu huf huu ω i j
  change Integrable (fun ω => O ω ^ 2) μ ∧ (∫ ω, O ω ^ 2 ∂μ) ≤ _
  rw [he]
  refine ⟨h.1, ?_⟩
  convert h.2 using 1
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, observationSamplingBudget]
  ring

section Source

variable (μ : Measure Ω) [IsProbabilityMeasure μ] (Z : ℤ → Ω → E)
variable (B : Matrix (Fin p) (Fin K) ℝ) (f : Fin K → E → ℝ) (u : Fin p → E → ℝ)
variable (hstat : Mixing.IsStrictlyStationary Z μ) (hZ : ∀ s, Measurable (Z s))
variable (hf : ∀ k, Measurable (f k)) (hu : ∀ i, Measurable (u i))
variable {C bf rf bu ru c r : ℝ} (hC : 0 ≤ C) (hB : ∀ i k, |B i k| ≤ C)
variable (hbf : 0 < bf) (hrf : 0 < rf) (hbu : 0 < bu) (hru : 0 < ru) (hc : 0 < c) (hr : 0 < r)
variable (htf : ∀ k s (x : ℝ), 0 < x → μ {ω | x < |f k (Z s ω)|} ≤
  ENNReal.ofReal (Real.exp (-(x / bf) ^ rf)))
variable (htu : ∀ i s (x : ℝ), 0 < x → μ {ω | x < |u i (Z s ω)|} ≤
  ENNReal.ofReal (Real.exp (-(x / bu) ^ ru)))
variable (hmix : ∀ n : ℕ, 0 < n → Mixing.alphaMixCoeff μ
  (Mixing.pastSigma Z 0) (Mixing.futureSigma Z n) ≤ Real.exp (-c * (n : ℝ) ^ r))

include hstat hZ hf hu hC hB hbf hrf hbu hru hc hr htf htu hmix

theorem observed_product_error_moment_of_source (hT : 0 < T) (i j : Fin p) :
    Integrable (fun ω => sampleProductError μ Z (factorObservation B f u)
      (factorObservation B f u) T ω i j ^ 2) μ ∧
    (∫ ω, sampleProductError μ Z (factorObservation B f u)
      (factorObservation B f u) T ω i j ^ 2 ∂μ) ≤
      observationSamplingBudget K C
        (productSamplingConstant bf rf bf rf c r) (productSamplingConstant bf rf bu ru c r)
        (productSamplingConstant bu ru bf rf c r) (productSamplingConstant bu ru bu ru c r) / (T : ℝ) := by
  have hf2 k s : MemLp (fun ω => f k (Z s ω)) 2 μ :=
    (memLp_four_of_source_tail ((hf k).comp (hZ s)) hbf hrf (htf k s)).1.mono_exponent (by norm_num)
  have hu2 k s : MemLp (fun ω => u k (Z s ω)) 2 μ :=
    (memLp_four_of_source_tail ((hu k).comp (hZ s)) hbu hru (htu k s)).1.mono_exponent (by norm_num)
  exact observed_product_error_moment μ Z B f u hZ hf hu hC hB
    (fun k l t => (hf2 k t).integrable_mul (hf2 l t))
    (fun k j t => (hf2 k t).integrable_mul (hu2 j t))
    (fun i k t => (hu2 i t).integrable_mul (hf2 k t))
    (fun i j t => (hu2 i t).integrable_mul (hu2 j t))
    (sampleProductError_moments_of_source μ Z f f hstat hZ hf hf hbf hrf hbf hrf hc hr htf htf hmix hT)
    (sampleProductError_moments_of_source μ Z f u hstat hZ hf hu hbf hrf hbu hru hc hr htf htu hmix hT)
    (sampleProductError_moments_of_source μ Z u f hstat hZ hu hf hbu hru hbf hrf hc hr htu htf hmix hT)
    (sampleProductError_moments_of_source μ Z u u hstat hZ hu hu hbu hru hbu hru hc hr htu htu hmix hT) i j

theorem observed_second_moment_norm_tail_of_source (hp : 0 < p) (hT : 0 < T)
    {ε : ℝ} (hε : 0 < ε) :
    μ.real {ω | ε * (p : ℝ) < ‖Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)
      (sampleProductError μ Z (factorObservation B f u) (factorObservation B f u) T ω)‖} ≤
      observationSamplingBudget K C
        (productSamplingConstant bf rf bf rf c r) (productSamplingConstant bf rf bu ru c r)
        (productSamplingConstant bu ru bf rf c r) (productSamplingConstant bu ru bu ru c r) /
        ((T : ℝ) * ε ^ 2) := by
  have hm := observed_product_error_moment_of_source μ Z B f u hstat hZ hf hu hC hB
    hbf hrf hbu hru hc hr htf htu hmix hT
  exact matrix_euclidean_norm_scaled_tail μ _ hp hT hε (fun i j => (hm i j).1) (fun i j => (hm i j).2)

end Source

end
end PoetFormal
