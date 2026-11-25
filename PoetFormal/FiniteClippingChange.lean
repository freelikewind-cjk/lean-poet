import PoetFormal.FiniteTimeEmbedding
import PoetFormal.ClippedLaplace

/-! # Actual finite-time clipping sums and the random change-of-level block

The difference is a centered random variable, not merely a difference of
log-Laplace transforms. Its own exponential moment can enter a dependent
sum decomposition.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

def clippedFiniteSum (X : ℤ → Ω → ℝ) (M : ℝ) (s : Finset ℤ) (ω : Ω) : ℝ :=
  ∑ z ∈ s, centeredClippedProcess μ X M z ω

def clippedFiniteChange (X : ℤ → Ω → ℝ) (M N : ℝ) (s : Finset ℤ) (ω : Ω) : ℝ :=
  clippedFiniteSum μ X M s ω - clippedFiniteSum μ X N s ω

omit [IsProbabilityMeasure μ] in
theorem clippedFiniteSum_asBlock (X : ℤ → Ω → ℝ) (M : ℝ) (s : Finset ℤ) :
    clippedFiniteSum μ X M s = processBlock (centeredClippedProcess μ X M)
      (fun i : Fin s.card => finiteTimeEmbedding s (i : ℕ)) := by
  funext ω
  exact (finiteTimeEmbedding_sum s (fun z => centeredClippedProcess μ X M z ω)).symm

omit [IsProbabilityMeasure μ] in
theorem clippedFiniteSum_measurable {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) (M : ℝ) (s : Finset ℤ) :
    Measurable (clippedFiniteSum μ X M s) :=
  Finset.measurable_fun_sum s (fun z _ => centeredClip_measurable μ (hX z) M)

theorem clippedFiniteSum_abs_le (X : ℤ → Ω → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (s : Finset ℤ) (ω : Ω) : |clippedFiniteSum μ X M s ω| ≤ s.card * (2 * M) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := Finset.sum_le_sum (fun z (_ : z ∈ s) => centeredClip_abs_le μ (X := X z) hM ω)
  simpa only [Finset.sum_const, nsmul_eq_mul, centeredClippedProcess] using h

theorem clippedFiniteSum_integrable {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {M : ℝ} (hM : 0 ≤ M) (s : Finset ℤ) :
    Integrable (clippedFiniteSum μ X M s) μ :=
  (bounded_memLp μ (clippedFiniteSum_measurable μ hX M s)
    (.of_forall (clippedFiniteSum_abs_le μ X hM s)) 1).integrable le_rfl

theorem clippedFiniteSum_integral_zero {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {M : ℝ} (hM : 0 ≤ M) (s : Finset ℤ) :
    (∫ ω, clippedFiniteSum μ X M s ω ∂μ) = 0 := by
  unfold clippedFiniteSum centeredClippedProcess
  rw [integral_finsetSum _ (fun z _ => (bounded_memLp μ (centeredClip_measurable μ (hX z) M)
    (.of_forall (centeredClip_abs_le μ (X := X z) hM)) 1).integrable le_rfl)]
  apply Finset.sum_eq_zero
  intro z _
  exact centeredClip_integral_zero μ (hX z) hM

omit [IsProbabilityMeasure μ] in
theorem clippedFiniteChange_measurable {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) (M N : ℝ) (s : Finset ℤ) :
    Measurable (clippedFiniteChange μ X M N s) :=
  (clippedFiniteSum_measurable μ hX M s).sub (clippedFiniteSum_measurable μ hX N s)

theorem clippedFiniteChange_abs_le (X : ℤ → Ω → ℝ) {M N : ℝ}
    (hN : 0 ≤ N) (hNM : N ≤ M) (s : Finset ℤ) (ω : Ω) :
    |clippedFiniteChange μ X M N s ω| ≤ 4 * s.card * M := by
  have hm := clippedFiniteSum_abs_le μ X (hN.trans hNM) s ω
  have hn := clippedFiniteSum_abs_le μ X hN s ω
  have h := (abs_sub _ _).trans (add_le_add hm hn)
  have hNM' := mul_le_mul_of_nonneg_left hNM (Nat.cast_nonneg (α := ℝ) s.card)
  change |clippedFiniteChange μ X M N s ω| ≤ _ at h
  nlinarith only [h, hNM']

theorem clippedFiniteChange_integral_zero {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {M N : ℝ} (hN : 0 ≤ N) (hNM : N ≤ M) (s : Finset ℤ) :
    (∫ ω, clippedFiniteChange μ X M N s ω ∂μ) = 0 := by
  unfold clippedFiniteChange
  rw [integral_sub (clippedFiniteSum_integrable μ hX (hN.trans hNM) s)
    (clippedFiniteSum_integrable μ hX hN s),
    clippedFiniteSum_integral_zero μ hX (hN.trans hNM), clippedFiniteSum_integral_zero μ hX hN, sub_self]

theorem clippedFiniteChange_L1 {X : ℤ → Ω → ℝ} (hX : ∀ z, Measurable (X z))
    {c r M N : ℝ} (hc : 0 < c) (hr : 0 < r) (hN : 0 < N) (hNM : N ≤ M)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-c * x ^ r)))
    (s : Finset ℤ) :
    (∫ ω, |clippedFiniteChange μ X M N s ω| ∂μ) ≤
      s.card * (4 * tailL4Budget c r * Real.exp (-c * N ^ r / 2)) := by
  simp only [clippedFiniteChange, clippedFiniteSum_asBlock]
  exact centeredClippedBlock_change_L1 hX hc hr hN hNM htail _

theorem clippedFiniteChange_logLaplace {X : ℤ → Ω → ℝ} (hX : ∀ z, Measurable (X z))
    {c r M N t : ℝ} (hc : 0 < c) (hr : 0 < r) (hN : 0 < N) (hNM : N ≤ M)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-c * x ^ r)))
    (s : Finset ℤ) :
    blockLogLaplace μ (clippedFiniteChange μ X M N s) t ≤
      16 * t ^ 2 * (s.card : ℝ) ^ 2 * M * tailL4Budget c r *
        Real.exp (4 * |t| * s.card * M - c * N ^ r / 2) := by
  have hB : 0 ≤ 4 * (s.card : ℝ) * M := by have := hN.le.trans hNM; positivity
  have h := centered_block_logLaplace_change_bound μ
    (clippedFiniteChange_measurable μ hX M N s) measurable_const
    (.of_forall (clippedFiniteChange_abs_le μ X hN.le hNM s))
    (.of_forall (fun _ => (by simpa only [abs_zero] using hB : |(0 : ℝ)| ≤ 4 * s.card * M)))
    (clippedFiniteChange_integral_zero μ hX hN.le hNM s) (by simp) t
  have hzero : blockLogLaplace μ (fun _ : Ω => (0 : ℝ)) t = 0 := by
    simp [blockLogLaplace, blockLaplace]
  rw [hzero, sub_zero] at h
  simp only [sub_zero] at h
  have h' := (le_abs_self _).trans (h.trans (mul_le_mul_of_nonneg_left
    (clippedFiniteChange_L1 μ hX hc hr hN hNM htail s) (by positivity)))
  convert h' using 1
  rw [show -c * N ^ r / 2 = -(c * N ^ r / 2) by ring,
    sub_eq_add_neg, Real.exp_add]
  rw [show |t| * (4 * (s.card : ℝ) * M) = 4 * |t| * s.card * M by ring]
  ring

theorem clippedFiniteChange_logLaplace_absorbed {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {c r M N t : ℝ}
    (hc : 0 < c) (hr : 0 < r) (hN : 0 < N) (hNM : N ≤ M)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-c * x ^ r)))
    (s : Finset ℤ) (ht : 4 * |t| * s.card * M ≤ c * N ^ r / 4) :
    blockLogLaplace μ (clippedFiniteChange μ X M N s) t ≤
      16 * t ^ 2 * (s.card : ℝ) ^ 2 * M * tailL4Budget c r * Real.exp (-c * N ^ r / 4) := by
  apply (clippedFiniteChange_logLaplace μ hX hc hr hN hNM htail s).trans
  apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith))
  have hM := hN.le.trans hNM
  exact mul_nonneg (by positivity) (tailL4Budget_nonneg c r)

end
end PoetFormal
