import PoetFormal.StoppedCantorClipping

/-! # Source bounds for actual correction and terminal blocks

The correction uses adjacent remainder sizes, rather than the initial
sample-size envelope. No independent-block or supplied recovery assumption.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem stoppedCantorChange_logLaplace {X : ℤ → Ω → ℝ}
    (hX : ∀ z, Measurable (X z)) {q r rt ct t : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt) (hct : 0 < ct)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    {j : ℕ} (hj : j < scaledCantorStop hq0 hq1 s hB)
    (ht : let n : ℝ := (scaledCantorRemainder s q B (by omega) (j + 1)).card
      16 * |t| * n * (1 + 4 * n) ^ (r / rt) ≤ ct * (1 + cantorGapScale q * n) ^ r) :
    let n : ℝ := (scaledCantorRemainder s q B (by omega) (j + 1)).card
    blockLogLaplace μ
      (adaptiveCantorChange μ X s q (scaledCantorDepths s q B (by omega))
        (stoppedCantorClipLevel hq0 hq1 s hB r rt) j) t ≤
      16 * t ^ 2 * n ^ 2 * (1 + 4 * n) ^ (r / rt) * tailL4Budget ct rt *
        Real.exp (-ct * (1 + cantorGapScale q * n) ^ r / 4) := by
  let R := scaledCantorRemainder s q B (by omega) (j + 1)
  let M := stoppedCantorClipLevel hq0 hq1 s hB r rt j
  let N := stoppedCantorClipLevel hq0 hq1 s hB r rt (j + 1)
  have hM : M ≤ (1 + 4 * (R.card : ℝ)) ^ (r / rt) :=
    stoppedCantorClipLevel_previous_bound hq0 hq1 s hB hr hrt hscale hj
  have hN : (1 + cantorGapScale q * R.card) ^ r ≤ N ^ rt :=
    stoppedCantorClipLevel_tail_lower hq0 hq1 s hB hr hrt (by omega)
  have hNp : 0 < N := stoppedCantorClipLevel_pos hq0 hq1 s hB r rt _
  have hNM : N ≤ M := stoppedCantorClipLevel_antitone hq0 hq1 s hB hr hrt (by omega)
  have hwindow : 4 * |t| * R.card * M ≤ ct * N ^ rt / 4 := by
    have hm := mul_le_mul_of_nonneg_left hM (show 0 ≤ 16 * |t| * R.card by positivity)
    have hn := mul_le_mul_of_nonneg_left hN hct.le
    change 16 * |t| * R.card * (1 + 4 * (R.card : ℝ)) ^ (r / rt) ≤
      ct * (1 + cantorGapScale q * R.card) ^ r at ht
    nlinarith only [hm, hn, ht]
  have h := clippedFiniteChange_logLaplace_absorbed μ hX hct hrt hNp hNM htail R hwindow
  have hbound : blockLogLaplace μ (clippedFiniteChange μ X M N R) t ≤
      16 * t ^ 2 * (R.card : ℝ) ^ 2 * (1 + 4 * (R.card : ℝ)) ^ (r / rt) * tailL4Budget ct rt *
        Real.exp (-ct * (1 + cantorGapScale q * R.card) ^ r / 4) := by
    apply h.trans
    apply mul_le_mul
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM (by positivity))
        (tailL4Budget_nonneg ct rt)
    · apply Real.exp_le_exp.mpr
      have hn := mul_le_mul_of_nonneg_left hN hct.le
      linarith
    · exact (Real.exp_pos _).le
    · exact mul_nonneg (by positivity) (tailL4Budget_nonneg ct rt)
  simpa only [adaptiveCantorChange, ← scaledCantorRemainder_eq, R, M, N] using hbound

theorem stoppedCantorTerminal_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt t : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B)
    (ht : |t| * (B * (2 * (1 + 2 * cantorGapScale q * B) ^ (r / rt))) ≤ 1) :
    let k := scaledCantorStop hq0 hq1 s hB
    blockLogLaplace μ
      (adaptiveCantorTerminal μ X s q (scaledCantorDepths s q B (by omega))
        (stoppedCantorClipLevel hq0 hq1 s hB r rt) k) t ≤
      t ^ 2 * ((scaledCantorRemainder s q B (by omega) k).card *
        ∑' z : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r z) := by
  let k := scaledCantorStop hq0 hq1 s hB
  let R := scaledCantorRemainder s q B (by omega) k
  let M := stoppedCantorClipLevel hq0 hq1 s hB r rt k
  have hM : 0 ≤ M := (stoppedCantorClipLevel_pos hq0 hq1 s hB r rt k).le
  have hMu : M ≤ (1 + 2 * cantorGapScale q * B) ^ (r / rt) :=
    stoppedCantorClipLevel_terminal_bound hq0 hq1 s hB hr hrt
  have hR : (R.card : ℝ) ≤ B := by exact_mod_cast scaledCantorStop_spec hq0 hq1 s hB
  have henv : (R.card : ℝ) * (2 * M) ≤ B * (2 * (1 + 2 * cantorGapScale q * B) ^ (r / rt)) :=
    mul_le_mul hR (mul_le_mul_of_nonneg_left hMu (by norm_num)) (by positivity) (by positivity)
  have hwindow : |t| * (R.card * (2 * M)) ≤ 1 :=
    (mul_le_mul_of_nonneg_left henv (abs_nonneg t)).trans ht
  have hinj : Function.Injective (fun i : Fin R.card => finiteTimeEmbedding R (i : ℕ)) := by
    intro i j hij
    have h := (finiteTimeEmbedding_strictMono R).injective hij
    apply Fin.ext
    exact_mod_cast h
  have h := clipped_leaf_logLaplace_of_exp_tails hs hX hc hr hct hrt hM htail hmix
    (fun i : Fin R.card => finiteTimeEmbedding R (i : ℕ)) hinj hwindow
  rw [← clippedFiniteSum_asBlock] at h
  simpa only [adaptiveCantorTerminal, ← scaledCantorRemainder_eq, k, R, M] using h

end
end PoetFormal
