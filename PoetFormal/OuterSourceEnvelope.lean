import PoetFormal.OuterSourceTail

/-! # Explicit outer envelopes without division remainders or clipping schedules -/

open MeasureTheory
namespace PoetFormal
noncomputable section

def outerClipCoefficient (q r rt : ℝ) : ℝ := (1 + 2 * cantorGapScale q) ^ (r / rt)

theorem outerClipCoefficient_pos {q : ℝ} (hq : q < 1) (r rt : ℝ) :
    0 < outerClipCoefficient q r rt := by
  have hρ := cantorGapScale_pos hq
  exact Real.rpow_pos_of_pos (by positivity) _

theorem outerSource_scale_constant_nonneg {q c r ct rt : ℝ}
    (hq0 : 0 < q) (hq1 : q < 1) (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hp : 0 < 1 + r / rt - r) : 0 ≤ cantorScaleRateConstant q c r ct rt := by
  simpa using outerSource_scale_nonneg hq0 hq1 hc hr hct hrt hp (A := 1) (by norm_num)

theorem outerSourceClipLevel_power_upper {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (c ct : ℝ) (hr : 0 < r) (hrt : 0 < rt) {A : ℕ} (hA : 0 < A) :
    outerSourceClipLevel hq0 hq1 c r ct rt A ≤ outerClipCoefficient q r rt * (A : ℝ) ^ (r / rt) := by
  have hρ := cantorGapScale_pos hq1
  have hA' : (1 : ℝ) ≤ A := by exact_mod_cast hA
  apply (outerSourceClipLevel_upper hq0 hq1 c ct hr hrt A).trans
  calc
    _ ≤ ((1 + 2 * cantorGapScale q) * A) ^ (r / rt) := by
      apply Real.rpow_le_rpow (by positivity) _ (div_pos hr hrt).le
      nlinarith only [hA']
    _ = _ := Real.mul_rpow (by positivity) (Nat.cast_nonneg A)

theorem outerSourceClipLevel_decay_lower {q r rt : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (c ct : ℝ) (hr : 0 < r) (hrt : 0 < rt) (A : ℕ) :
    cantorGapScale q ^ r * (A : ℝ) ^ r ≤ (outerSourceClipLevel hq0 hq1 c r ct rt A) ^ rt := by
  have hρ := cantorGapScale_pos hq1
  apply le_trans _ (outerSourceClipLevel_tail_lower hq0 hq1 c ct hr hrt A)
  rw [← Real.mul_rpow hρ.le (Nat.cast_nonneg A)]
  exact Real.rpow_le_rpow (by positivity) (by linarith) hr.le

theorem outer_block_count_bounds {A N : ℕ} (hA : 0 < A) :
    ((N / (2 * A) : ℕ) : ℝ) ≤ N ∧
    2 * ((N / (2 * A) : ℕ) : ℝ) * A ≤ N ∧
    ((N % (2 * A) : ℕ) : ℝ) ≤ 2 * A := by
  constructor
  · exact_mod_cast Nat.div_le_self N (2 * A)
  constructor
  · have h := Nat.div_mul_le_self N (2 * A)
    have h' : (N / (2 * A)) * 2 * A ≤ N := by nlinarith only [h]
    exact_mod_cast (show 2 * (N / (2 * A)) * A ≤ N by nlinarith only [h'])
  · exact_mod_cast (Nat.mod_lt N (by omega : 0 < 2 * A)).le

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem outerSource_envelope_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {q c r ct rt : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2) (hp : 0 < 1 + r / rt - r)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 2 * A ≤ N) {x : ℝ} (hx : 0 < x) :
    let K := outerClipCoefficient q r rt
    let d := ct * cantorGapScale q ^ r
    μ {ω | 2 * x + 4 * K * (A : ℝ) ^ (1 + r / rt) +
      N * (2 * tailL4Budget ct rt * Real.exp (-d * (A : ℝ) ^ r / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} ≤
      ENNReal.ofReal (4 * Real.exp (-x ^ 2 /
        (8 * cantorAmplitudeRateConstant q c r ct rt ^ 2 * N +
        4 * cantorScaleRateConstant q c r ct rt * (A : ℝ) ^ (1 + r / rt - r) * x)) +
        (32 * K * (N : ℝ) ^ 2 * (A : ℝ) ^ (1 + r / rt) / x + 8 * N) *
          Real.exp (-c * (A : ℝ) ^ r)) +
        N * ENNReal.ofReal (Real.exp (-d * (A : ℝ) ^ r)) := by
  let M := outerSourceClipLevel hq0.le hq1 c r ct rt A
  let K := outerClipCoefficient q r rt
  let n := N / (2 * A)
  let R := N % (2 * A)
  have hM : 0 < M := outerSourceClipLevel_pos hq0.le hq1 c r ct rt A
  have hK : 0 < K := outerClipCoefficient_pos hq1 r rt
  have hm : M ≤ K * (A : ℝ) ^ (r / rt) := outerSourceClipLevel_power_upper hq0.le hq1 c ct hr hrt hA
  have hpow : (A : ℝ) ^ (1 + r / rt) = A * (A : ℝ) ^ (r / rt) := by
    rw [Real.rpow_add (by exact_mod_cast hA), Real.rpow_one]
  obtain ⟨hn, hna, hR⟩ := outer_block_count_bounds (N := N) hA
  have hrem : (R : ℝ) * (2 * M) ≤ 4 * K * (A : ℝ) ^ (1 + r / rt) := by
    have h := mul_le_mul hR (mul_le_mul_of_nonneg_left hm (by norm_num : (0 : ℝ) ≤ 2))
      (by positivity) (by positivity : (0 : ℝ) ≤ 2 * A)
    rw [hpow]
    nlinarith only [h]
  have hdec := mul_le_mul_of_nonneg_left (outerSourceClipLevel_decay_lower hq0.le hq1 c ct hr hrt A) hct.le
  have hexp : Real.exp (-ct * M ^ rt) ≤ Real.exp (-(ct * cantorGapScale q ^ r) * (A : ℝ) ^ r) := by
    apply Real.exp_le_exp.mpr
    change ct * (cantorGapScale q ^ r * (A : ℝ) ^ r) ≤ ct * M ^ rt at hdec
    nlinarith only [hdec]
  have hexp2 : Real.exp (-ct * M ^ rt / 2) ≤
      Real.exp (-(ct * cantorGapScale q ^ r) * (A : ℝ) ^ r / 2) := by
    apply Real.exp_le_exp.mpr
    change ct * (cantorGapScale q ^ r * (A : ℝ) ^ r) ≤ ct * M ^ rt at hdec
    nlinarith only [hdec]
  have hbias := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hexp2 (show 0 ≤ 2 * tailL4Budget ct rt by
      have := tailL4Budget_nonneg ct rt; positivity)) (Nat.cast_nonneg N)
  have hsub : {ω | 2 * x + 4 * K * (A : ℝ) ^ (1 + r / rt) +
      N * (2 * tailL4Budget ct rt * Real.exp (-(ct * cantorGapScale q ^ r) * (A : ℝ) ^ r / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} ⊆
      {ω | 2 * x + R * (2 * M) + N * (2 * tailL4Budget ct rt * Real.exp (-ct * M ^ rt / 2)) <
      |∑ k ∈ Finset.range N, X k ω|} := by
    intro ω hω
    change _ < |∑ k ∈ Finset.range N, X k ω| at hω ⊢
    linarith only [hω, hrem, hbias]
  apply (measure_mono hsub).trans
  apply (outerSource_original_tail μ hs hX hzero hq0 hq1 hc hr hct hrt he hp htail hmix hA hN hx).trans
  apply add_le_add _ (mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hexp) (by positivity))
  apply ENNReal.ofReal_le_ofReal
  apply add_le_add
  · have hn0 : 0 < (n : ℝ) := by exact_mod_cast Nat.div_pos hN (by omega : 0 < 2 * A)
    have hV : 0 < 4 * (n : ℝ) * (cantorAmplitudeRateConstant q c r ct rt ^ 2 * A) := by
      have hσ := cantorAmplitudeRateConstant_pos (c := c) (ct := ct) hq1 hr hrt
      have hA' : (0 : ℝ) < A := by exact_mod_cast hA
      positivity
    have hC := outerSource_scale_nonneg hq0 hq1 hc hr hct hrt hp hA
    have hvm : 4 * (n : ℝ) * (cantorAmplitudeRateConstant q c r ct rt ^ 2 * A) ≤
        2 * cantorAmplitudeRateConstant q c r ct rt ^ 2 * N := by
      have h := mul_le_mul_of_nonneg_left hna (sq_nonneg (cantorAmplitudeRateConstant q c r ct rt))
      change 2 * (n : ℝ) * A ≤ N at hna
      nlinarith only [h]
    have h := bernstein_exp_mono hV (by positivity : 0 ≤ 2 *
      (cantorScaleRateConstant q c r ct rt * (A : ℝ) ^ (1 + r / rt - r))) hx.le hvm le_rfl
    have h' := mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 4)
    convert h' using 1 <;> congr 3 <;> ring
  · apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    apply add_le_add _ (mul_le_mul_of_nonneg_left hn (by norm_num : (0 : ℝ) ≤ 8))
    apply div_le_div_of_nonneg_right _ hx.le
    have hns : (n : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 := by
      exact pow_le_pow_left₀ (Nat.cast_nonneg n) hn 2
    have h := mul_le_mul hns hm hM.le (sq_nonneg (N : ℝ))
    have h' := mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ 32 * A by positivity)
    rw [hpow]
    nlinarith only [h']

end
end PoetFormal
