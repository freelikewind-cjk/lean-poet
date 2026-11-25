import PoetFormal.MixingLaplace
import PoetFormal.MixingProcess

/-! # Actual finite process blocks and stationary translation

The mixing assumption can stay anchored at time zero, as in the POET source
model. Finite-dimensional stationarity transports block Laplace transforms;
no unproved shift invariance of infinite past/future sigma algebras is assumed.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

namespace Mixing
theorem IsStrictlyStationary.integral_observable_shift {ι : Type*} [Fintype ι]
    {X : ℤ → Ω → ℝ} (hs : IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (idx : ι → ℤ) (k : ℤ) {ψ : (ι → ℝ) → ℝ} (hψ : Measurable ψ) :
    (∫ ω, ψ (fun i => X (idx i + k) ω) ∂μ) =
      ∫ ω, ψ (fun i => X (idx i) ω) ∂μ := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  have hψ' : Measurable (fun z : Fin (Fintype.card ι) → ℝ => ψ (fun i => z (e.symm i))) :=
    hψ.comp (Measurable.of_eval fun i => measurable_pi_apply (e.symm i))
  have hl := integral_map_of_stronglyMeasurable (μ := μ)
    (Measurable.of_eval fun j => hX (idx (e j) + k)) hψ'.stronglyMeasurable
  have hr := integral_map_of_stronglyMeasurable (μ := μ)
    (Measurable.of_eval fun j => hX (idx (e j))) hψ'.stronglyMeasurable
  rw [hs (Fintype.card ι) (fun j => idx (e j)) k] at hl
  simpa only [Equiv.apply_symm_apply] using hl.symm.trans hr
end Mixing

def processBlock {n : ℕ} (X : ℤ → Ω → ℝ) (idx : Fin n → ℤ) (ω : Ω) : ℝ :=
  ∑ i, X (idx i) ω

theorem processBlock_measurable {n : ℕ} {X : ℤ → Ω → ℝ}
    (hX : ∀ s, Measurable (X s)) (idx : Fin n → ℤ) : Measurable (processBlock X idx) :=
  Finset.measurable_fun_sum Finset.univ fun i _ => hX (idx i)

omit [MeasurableSpace Ω] in
theorem processBlock_measurable_past {n : ℕ} (X : ℤ → Ω → ℝ)
    (idx : Fin n → ℤ) {cut : ℤ} (hcut : ∀ i, idx i ≤ cut) :
    Measurable[Mixing.pastSigma X cut] (processBlock X idx) := by
  apply Finset.measurable_fun_sum Finset.univ
  intro i _
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le (idx i) (le_iSup_of_le (hcut i) le_rfl)

omit [MeasurableSpace Ω] in
theorem processBlock_measurable_future {n : ℕ} (X : ℤ → Ω → ℝ)
    (idx : Fin n → ℤ) {cut : ℤ} (hcut : ∀ i, cut ≤ idx i) :
    Measurable[Mixing.futureSigma X cut] (processBlock X idx) := by
  apply Finset.measurable_fun_sum Finset.univ
  intro i _
  apply measurable_iff_comap_le.mpr
  exact le_iSup_of_le (idx i) (le_iSup_of_le (hcut i) le_rfl)

theorem processBlock_abs_le {n : ℕ} {X : ℤ → Ω → ℝ} {M : ℝ}
    (hM : ∀ s, ∀ᵐ ω ∂μ, |X s ω| ≤ M) (idx : Fin n → ℤ) :
    ∀ᵐ ω ∂μ, |processBlock X idx ω| ≤ n * M := by
  have ha : ∀ᵐ ω ∂μ, ∀ i : Fin n, |X (idx i) ω| ≤ M := ae_all_iff.mpr (fun i => hM (idx i))
  filter_upwards [ha] with ω hω
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin n))) => hω i)

theorem processBlock_integral_zero [IsProbabilityMeasure μ] {n : ℕ} {X : ℤ → Ω → ℝ} {M : ℝ}
    (hX : ∀ s, Measurable (X s)) (hM : ∀ s, ∀ᵐ ω ∂μ, |X s ω| ≤ M)
    (hzero : ∀ s, (∫ ω, X s ω ∂μ) = 0) (idx : Fin n → ℤ) :
    (∫ ω, processBlock X idx ω ∂μ) = 0 := by
  unfold processBlock
  rw [integral_finsetSum _ (fun i _ => (bounded_memLp μ (hX (idx i)) (hM (idx i)) 1).integrable le_rfl)]
  simp only [hzero, Finset.sum_const_zero]

theorem processBlock_laplace_shift {n : ℕ} {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (idx : Fin n → ℤ) (k : ℤ) (t : ℝ) :
    blockLaplace μ (processBlock X (fun i => idx i + k)) t =
      blockLaplace μ (processBlock X idx) t := by
  apply hs.integral_observable_shift hX idx k (ψ := fun z => Real.exp (t * ∑ i, z i))
  exact ((Finset.measurable_fun_sum Finset.univ (fun i _ => measurable_pi_apply i)).const_mul t).exp

theorem processBlock_pair_laplace_shift {m n : ℕ} {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (left : Fin m → ℤ) (right : Fin n → ℤ) (k : ℤ) (t : ℝ) :
    blockLaplace μ (fun ω => processBlock X (fun i => left i + k) ω +
      processBlock X (fun j => right j + k) ω) t =
    blockLaplace μ (fun ω => processBlock X left ω + processBlock X right ω) t := by
  have hp : Measurable (fun z : (Fin m ⊕ Fin n) → ℝ =>
      Real.exp (t * ((∑ i, z (.inl i)) + ∑ j, z (.inr j)))) := by
    have hl : Measurable (fun z : (Fin m ⊕ Fin n) → ℝ => ∑ i, z (Sum.inl i)) :=
      Finset.measurable_fun_sum Finset.univ (fun i _ => measurable_pi_apply (Sum.inl i))
    have hr : Measurable (fun z : (Fin m ⊕ Fin n) → ℝ => ∑ j, z (Sum.inr j)) :=
      Finset.measurable_fun_sum Finset.univ (fun j _ => measurable_pi_apply (Sum.inr j))
    exact ((hl.add hr).const_mul t).exp
  exact hs.integral_observable_shift hX (Sum.elim left right) k hp

theorem stationary_block_logLaplace_mixing_error [IsProbabilityMeasure μ]
    {m n : ℕ} {X : ℤ → Ω → ℝ} {M a : ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (hM : ∀ s, ∀ᵐ ω ∂μ, |X s ω| ≤ M) (hzero : ∀ s, (∫ ω, X s ω ∂μ) = 0)
    (left : Fin m → ℤ) (right : Fin n → ℤ) (cut gap : ℤ)
    (hl : ∀ i, left i ≤ cut) (hr : ∀ j, cut + gap ≤ right j)
    (hmix : Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X gap) ≤ a)
    (t : ℝ) :
    |blockLogLaplace μ (fun ω => processBlock X left ω + processBlock X right ω) t -
      (blockLogLaplace μ (processBlock X left) t + blockLogLaplace μ (processBlock X right) t)| ≤
      4 * a * t ^ 2 * (m * M) * (n * M) * Real.exp (|t| * (m * M + n * M)) := by
  let l : Fin m → ℤ := fun i => left i - cut
  let r : Fin n → ℤ := fun j => right j - cut
  have hl0 : ∀ i, l i ≤ 0 := fun i => sub_nonpos.mpr (hl i)
  have hr0 : ∀ j, gap ≤ r j := by intro j; dsimp [r]; linarith [hr j]
  have h := block_logLaplace_mixing_error (Mixing.pastSigma_le hX 0)
    (Mixing.futureSigma_le hX gap) (processBlock_measurable_past X l hl0)
    (processBlock_measurable_future X r hr0) (processBlock_abs_le hM l)
    (processBlock_abs_le hM r) (processBlock_integral_zero hX hM hzero l)
    (processBlock_integral_zero hX hM hzero r) t
  have hL := processBlock_laplace_shift hs hX l cut t
  have hR := processBlock_laplace_shift hs hX r cut t
  have hLR := processBlock_pair_laplace_shift hs hX l r cut t
  simp only [l, r, sub_add_cancel] at hL hR hLR
  unfold blockLogLaplace at h ⊢
  rw [← hL, ← hR, ← hLR] at h
  apply h.trans
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM 0).exists.choose_spec
  gcongr

end
end PoetFormal
