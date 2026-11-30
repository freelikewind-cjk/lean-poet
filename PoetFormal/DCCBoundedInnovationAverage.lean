import PoetFormal.DCCMartingaleScore

/-! A uniform finite-sample bound for bounded predictable transforms of innovations. -/

open MeasureTheory Filter
open scoped BigOperators ProbabilityTheory Topology

namespace PoetFormal.DCC

noncomputable section

private theorem boundedInnovation_sum_moment {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (hF : Monotone F) (hFm : ∀ k, F k ≤ m) (Z : ℕ → Ω → ℝ)
    (hZ : ∀ k, Measurable[F (k+1)] (Z k))
    (hZero : ∀ k, μ[Z k | F k] =ᵐ[μ] fun _ => (0 : ℝ))
    {B : ℝ} (hB : ∀ k w, |Z k w| ≤ B) (n : ℕ) :
    Integrable (fun w => (∑ k ∈ Finset.range n, Z k w)^2) μ ∧
      (∫ w, (∑ k ∈ Finset.range n, Z k w)^2 ∂μ) ≤ (n : ℝ)*B^2 := by
  have h₂ (k : ℕ) : MemLp (Z k) 2 μ :=
    MemLp.of_bound ((hZ k).mono (hFm _) le_rfl).aestronglyMeasurable B
      (Eventually.of_forall fun w => by simpa only [Real.norm_eq_abs] using hB k w)
  have hi (k l : ℕ) : Integrable (fun w => Z k w*Z l w) μ :=
    (h₂ k).integrable_mul (h₂ l)
  have hLag {k l : ℕ} (hkl : k < l) : (∫ w, Z k w*Z l w ∂μ) = 0 := by
    have hm := ((hZ k).mono (hF (show k+1 ≤ l by omega)) le_rfl).stronglyMeasurable
    have hp := condExp_mul_of_stronglyMeasurable_left hm (hi k l) ((h₂ l).integrable (by norm_num))
    have he : μ[(fun w => Z k w*Z l w) | F l] =ᵐ[μ] fun _ => (0 : ℝ) := by
      filter_upwards [hp,hZero l] with w hw hz
      change _ = Z k w * _ at hw
      simpa only [Pi.mul_def,hz,mul_zero] using hw
    rw [← integral_condExp (hFm l),integral_congr_ae he,integral_zero]
  have ho (k l : ℕ) (hne : l ≠ k) : (∫ w, Z k w*Z l w ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hne with h | h
    · simpa only [mul_comm] using hLag h
    · exact hLag h
  have hd (k : ℕ) : (∫ w, Z k w*Z k w ∂μ) ≤ B^2 := by
    have h := integral_mono (hi k k) (integrable_const (B^2)) (fun w => by
      change Z k w*Z k w ≤ B^2
      rw [← pow_two, ← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hB k w) 2)
    simpa only [integral_const,probReal_univ,one_smul] using h
  have hS : MemLp (fun w => ∑ k ∈ Finset.range n, Z k w) 2 μ :=
    memLp_finsetSum _ fun k _ => h₂ k
  refine ⟨by simpa only [Pi.mul_def,pow_two] using hS.integrable_mul hS,?_⟩
  simp_rw [pow_two (∑ k ∈ Finset.range n, _),Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun k _ => integrable_finsetSum _ fun l _ => hi k l)]
  simp_rw [integral_finsetSum _ (fun l _ => hi _ l)]
  calc
    _ = ∑ k ∈ Finset.range n, ∫ w, Z k w*Z k w ∂μ := by
      apply Finset.sum_congr rfl
      intro k hk
      exact Finset.sum_eq_single_of_mem k hk (fun l _ hl => ho k l hl)
    _ ≤ ∑ _ ∈ Finset.range n, B^2 := Finset.sum_le_sum fun k _ => hd k
    _ = _ := by simp

/-- The weights may depend on the history through the date preceding each innovation. -/
theorem boundedInnovation_weightedAverage_tail {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω)
    (hF : Monotone F) (hFm : ∀ k, F k ≤ m) (X W : ℕ → Ω → ℝ)
    (hX : ∀ k, Measurable[F (k+1)] (X k)) (hW : ∀ k, Measurable[F k] (W k))
    (hZero : ∀ k, μ[X k | F k] =ᵐ[μ] fun _ => (0 : ℝ))
    {M K : ℝ} (hM : ∀ k w, |X k w| ≤ M) (hK : ∀ k w, |W k w| ≤ K)
    {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) :
    μ.real {w | ε ≤ |(∑ k ∈ Finset.range n, X k w*W k w)/(n : ℝ)|} ≤
      (M*K)^2/((n : ℝ)*ε^2) := by
  let Z k w := X k w*W k w
  have hZm (k : ℕ) : Measurable[F (k+1)] (Z k) :=
    (hX k).mul ((hW k).mono (hF k.le_succ) le_rfl)
  have hZb (k : ℕ) (w : Ω) : |Z k w| ≤ M*K := by
    change |X k w*W k w| ≤ M*K
    rw [abs_mul]
    exact mul_le_mul (hM k w) (hK k w) (abs_nonneg _) ((abs_nonneg _).trans (hM k w))
  have hZi (k : ℕ) : Integrable (Z k) μ := (integrable_const (M*K)).mono'
    ((hZm k).mono (hFm _) le_rfl).aestronglyMeasurable (Eventually.of_forall fun w => hZb k w)
  have hXi (k : ℕ) : Integrable (X k) μ := (integrable_const M).mono'
    ((hX k).mono (hFm _) le_rfl).aestronglyMeasurable (Eventually.of_forall fun w => hM k w)
  have hZ0 (k : ℕ) : μ[Z k | F k] =ᵐ[μ] fun _ => (0 : ℝ) := by
    have hp := condExp_mul_of_stronglyMeasurable_right (hW k).stronglyMeasurable (hZi k) (hXi k)
    filter_upwards [hp,hZero k] with w hw hz
    change _ = _ * W k w at hw
    simpa only [Z,Pi.mul_def,hz,zero_mul] using hw
  obtain ⟨hi,hMoment⟩ := boundedInnovation_sum_moment μ F hF hFm Z hZm hZ0 hZb n
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let S (w : Ω) := ∑ k ∈ Finset.range n, Z k w
  have hTail := mul_meas_ge_le_integral_of_nonneg
    (f := fun w => S w^2) (Eventually.of_forall fun w => sq_nonneg _) hi ((ε*n)^2)
  calc
    _ ≤ μ.real {w | (ε*n)^2 ≤ S w^2} := by
      apply measureReal_mono _ (measure_ne_top _ _)
      intro w hw
      change ε ≤ |S w/(n : ℝ)| at hw
      rw [abs_div,abs_of_pos hn'] at hw
      change (ε*n)^2 ≤ S w^2
      rw [← sq_abs (S w)]
      exact pow_le_pow_left₀ (mul_nonneg hε.le hn'.le) ((le_div_iff₀ hn').1 hw) 2
    _ ≤ ((n : ℝ)*(M*K)^2)/(ε*n)^2 := by
      apply (le_div_iff₀ (sq_pos_of_pos (mul_pos hε hn'))).2
      simpa only [mul_comm ((ε*(n : ℝ))^2)] using hTail.trans hMoment
    _ = _ := by field_simp

/-- The finite-sample inequality applies when the sample law and dimension vary with n. -/
theorem boundedInnovation_weightedAverage_tendsto
    {Ω : ℕ → Type*} [m : ∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (F : ∀ n, ℕ → MeasurableSpace (Ω n)) (hF : ∀ n, Monotone (F n))
    (hFm : ∀ n k, F n k ≤ m n) (X W : ∀ n, ℕ → Ω n → ℝ)
    (hX : ∀ n k, Measurable[F n (k+1)] (X n k)) (hW : ∀ n k, Measurable[F n k] (W n k))
    (hZero : ∀ n k, (μ n)[X n k | F n k] =ᵐ[μ n] fun _ => (0 : ℝ))
    {M K : ℝ} (hM : ∀ n k w, |X n k w| ≤ M) (hK : ∀ n k w, |W n k w| ≤ K)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {w | ε ≤ |(∑ k ∈ Finset.range n, X n k w*W n k w)/(n : ℝ)|})
      atTop (𝓝 0) := by
  have hLim : Tendsto (fun n : ℕ => (M*K)^2/((n : ℝ)*ε^2)) atTop (𝓝 0) := by
    simpa only [div_div,zero_div] using (tendsto_const_div_atTop_nhds_zero_nat ((M*K)^2)).div_const (ε^2)
  refine squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg) ?_ hLim
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact boundedInnovation_weightedAverage_tail (μ n) (F n) (hF n) (hFm n) (X n) (W n)
    (hX n) (hW n) (hZero n) (hM n) (hK n) hn hε

end

end PoetFormal.DCC
