import PoetFormal.ClippingTail
import PoetFormal.BlockLaplaceProcess
import PoetFormal.MixingSampleMean

/-! # Centered clipped stationary processes and arbitrary-subset variance

The variance constant is independent of the clipping level and of the
locations of the selected distinct times, as required by recursive gaps.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

def centeredClippedProcess (μ : Measure Ω) (X : ℤ → Ω → ℝ) (M : ℝ) : ℤ → Ω → ℝ :=
  fun s => centeredClip μ M (X s)

/-- Coordinatewise centering and clipping cannot increase the mixing coefficient.
This holds even without stationarity, since the centering constants are deterministic. -/
theorem centeredClippedProcess_alpha_le (X : ℤ → Ω → ℝ) (M : ℝ) (gap : ℤ) :
    Mixing.alphaMixCoeff μ (Mixing.pastSigma (centeredClippedProcess μ X M) 0)
      (Mixing.futureSigma (centeredClippedProcess μ X M) gap) ≤
    Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X gap) := by
  have hcomp : ∀ s : ℤ,
      MeasurableSpace.comap (centeredClippedProcess μ X M s) inferInstance ≤
        MeasurableSpace.comap (X s) inferInstance := by
    intro s
    change MeasurableSpace.comap
      ((fun x => realClip M x - ∫ v, realClip M (X s v) ∂μ) ∘ X s) _ ≤ _
    rw [← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono ((realClip_measurable M).sub_const _).comap_le
  exact Mixing.alphaMixCoeff_mono
    (iSup₂_mono fun s _ => hcomp s) (iSup₂_mono fun s _ => hcomp s)

omit [IsProbabilityMeasure μ] in
theorem centeredClippedProcess_stationary {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s)) (M : ℝ) :
    Mixing.IsStrictlyStationary (centeredClippedProcess μ X M) μ := by
  let C : ℤ → Ω → ℝ := fun s ω => realClip M (X s ω)
  have hC := hs.comp hX (realClip_measurable M)
  have hCm : ∀ s, Measurable (C s) := fun s => (realClip_measurable M).comp (hX s)
  have he : centeredClippedProcess μ X M =
      (fun s ω => realClip M (X s ω) - ∫ v, realClip M (X 0 v) ∂μ) := by
    funext s ω
    have hm := hC.integral_shift hCm 0 s
    simp only [zero_add] at hm
    exact congrArg (fun z => realClip M (X s ω) - z) hm
  rw [he]
  exact hs.comp hX ((realClip_measurable M).sub_const _)

omit [IsProbabilityMeasure μ] in
theorem clipped_fourth_norm_le {X : Ω → ℝ} (hX : Measurable X) (h4 : MemLp X 4 μ)
    {M : ℝ} (hM : 0 ≤ M) :
    MemLp (fun ω => realClip M (X ω)) 4 μ ∧
      (eLpNorm (fun ω => realClip M (X ω)) 4 μ).toReal ≤ (eLpNorm X 4 μ).toReal := by
  have hm : AEStronglyMeasurable (fun ω => realClip M (X ω)) μ :=
    ((realClip_measurable M).comp hX).aestronglyMeasurable
  have hn : ∀ᵐ ω ∂μ, ‖realClip M (X ω)‖ ≤ ‖X ω‖ :=
    .of_forall fun ω => by simpa only [Real.norm_eq_abs] using realClip_abs_le_self hM (X ω)
  exact ⟨h4.of_le hm hn, ENNReal.toReal_mono h4.eLpNorm_lt_top.ne (eLpNorm_mono_ae hm hn)⟩

theorem centered_sum_square_integral {n : ℕ} (A : Fin n → Ω → ℝ)
    (h2 : ∀ i, MemLp (A i) 2 μ) :
    (∫ ω, (∑ i, (A i ω - ∫ v, A i v ∂μ)) ^ 2 ∂μ) =
      ∑ i, ∑ j, cov[A i, A j; μ] := by
  have hi i j : Integrable (fun ω =>
      (A i ω - ∫ v, A i v ∂μ) * (A j ω - ∫ v, A j v ∂μ)) μ := by
    have h := ((h2 i).sub (memLp_const (∫ v, A i v ∂μ))).integrable_mul
      ((h2 j).sub (memLp_const (∫ v, A j v ∂μ)))
    exact h
  have he (ω : Ω) : (∑ i, (A i ω - ∫ v, A i v ∂μ)) ^ 2 =
      ∑ i, ∑ j, (A i ω - ∫ v, A i v ∂μ) * (A j ω - ∫ v, A j v ∂μ) := by
    rw [pow_two, Finset.sum_mul]
    simp only [Finset.mul_sum]
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hi i j))]
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  rfl

theorem subset_covarianceEnvelope_le_tsum {n : ℕ} (idx : Fin n → ℤ)
    (hinj : Function.Injective idx) (t : ℤ) (D : ℝ) {c r : ℝ} (hc : 0 < c) (hr : 0 < r) :
    (∑ i, Mixing.covarianceEnvelope D c r (idx i - t)) ≤
      ∑' k : ℤ, Mixing.covarianceEnvelope D c r k := by
  have hi : Function.Injective (fun i => idx i - t) := by
    intro i j h
    exact hinj (sub_left_injective h)
  simpa only [tsum_fintype] using
    (hasSum_fintype (fun i : Fin n => Mixing.covarianceEnvelope D c r (idx i - t))).summable.tsum_le_tsum_of_inj
      (fun i : Fin n => idx i - t) hi (fun k _ => Mixing.covarianceEnvelope_nonneg D c r k)
      (fun _ => le_rfl) (Mixing.summable_covarianceEnvelope D hc hr)

theorem clipped_block_variance_le {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    (h4 : ∀ s, MemLp (X s) 4 μ) {D c r M : ℝ} (hD : 0 ≤ D)
    (hc : 0 < c) (hr : 0 < r) (hM : 0 ≤ M)
    (hbound : ∀ s, (eLpNorm (X s) 4 μ).toReal ≤ D)
    (hmix : ∀ k : ℕ, Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
      Real.exp (-c * (k : ℝ) ^ r))
    {n : ℕ} (idx : Fin n → ℤ) (hinj : Function.Injective idx) :
    (∫ ω, processBlock (centeredClippedProcess μ X M) idx ω ^ 2 ∂μ) ≤
      n * ∑' k : ℤ, Mixing.covarianceEnvelope D c r k := by
  let C : ℤ → Ω → ℝ := fun s ω => realClip M (X s ω)
  have hCs := hs.comp hX (realClip_measurable M)
  have hCm : ∀ s, Measurable (C s) := fun s => (realClip_measurable M).comp (hX s)
  have hC4 : ∀ s, MemLp (C s) 4 μ := fun s => (clipped_fourth_norm_le (hX s) (h4 s) hM).1
  have hCb : ∀ s, (eLpNorm (C s) 4 μ).toReal ≤ D :=
    fun s => (clipped_fourth_norm_le (hX s) (h4 s) hM).2.trans (hbound s)
  have hCa : ∀ k : ℕ, Mixing.alphaMixCoeff μ (Mixing.pastSigma C 0) (Mixing.futureSigma C k) ≤
      Real.exp (-c * (k : ℝ) ^ r) := fun k =>
    (Mixing.alpha_process_comp_le (μ := μ) X (realClip_measurable M) k).trans (hmix k)
  change (∫ ω, (∑ i, (C (idx i) ω - ∫ v, C (idx i) v ∂μ)) ^ 2 ∂μ) ≤ _
  rw [centered_sum_square_integral _ (fun i => (hC4 (idx i)).mono_exponent (by norm_num))]
  calc
    _ ≤ ∑ i, ∑ j, Mixing.covarianceEnvelope D c r (idx j - idx i) := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      rw [covariance_comm]
      exact (le_abs_self _).trans (Mixing.stationary_covariance_le hCs hCm hC4 hD hCb hCa (idx j) (idx i))
    _ ≤ ∑ _i : Fin n, ∑' k : ℤ, Mixing.covarianceEnvelope D c r k :=
      Finset.sum_le_sum fun i _ => subset_covarianceEnvelope_le_tsum idx hinj (idx i) D hc hr
    _ = _ := by simp

theorem clipped_block_variance_of_exp_tails {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {c r ct rt M : ℝ} (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt) (hM : 0 ≤ M)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {n : ℕ} (idx : Fin n → ℤ) (hinj : Function.Injective idx) :
    (∫ ω, processBlock (centeredClippedProcess μ X M) idx ω ^ 2 ∂μ) ≤
      n * ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k := by
  exact clipped_block_variance_le hs hX
    (fun s => (memLp_four_of_exp_tail (hX s) hct hrt (htail s)).1)
    (tailL4Budget_nonneg ct rt) hc hr hM
    (fun s => (memLp_four_of_exp_tail (hX s) hct hrt (htail s)).2)
    (Mixing.mixing_bound_of_positive_lags (X := X) hr hmix) idx hinj

end
end PoetFormal
