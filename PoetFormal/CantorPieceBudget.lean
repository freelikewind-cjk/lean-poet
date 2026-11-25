import PoetFormal.CantorScaleBudgets
import PoetFormal.StoppedCantorSource

/-! # Source-derived numerical budget for each extracted piece

The depth is the constructed minimal depth; the decay exponent uses the
common terminal scale. The polynomial remainder is retained explicitly.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def cantorRootEnvelope (q r rt : ℝ) (A : ℕ) : ℝ :=
  (1 + 2 * cantorGapScale q * A) ^ (r / rt)

theorem cantorRootEnvelope_pos {q : ℝ} (hq : q < 1) (r rt : ℝ) (A : ℕ) :
    0 < cantorRootEnvelope q r rt A := by
  have hs := (cantorGapScale_pos hq).le
  unfold cantorRootEnvelope
  apply Real.rpow_pos_of_pos
  positivity

theorem geometricCantorClipLevel_le_rootEnvelope {q r rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt) (A d : ℕ) :
    geometricCantorClipLevel q r rt A d 0 ≤ cantorRootEnvelope q r rt A := by
  apply Real.rpow_le_rpow
  · linarith [cantorGapTarget_nonneg hq0 hq1 A d 0]
  · exact add_le_add (le_refl _) (cantorGapTarget_root_bounds hq1 A d).2
  · exact (div_pos hr hrt).le

def cantorSourceVariance (c r ct rt : ℝ) : ℝ :=
  ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k

theorem cantorSourceVariance_nonneg (c r ct rt : ℝ) : 0 ≤ cantorSourceVariance c r ct rt :=
  tsum_nonneg (fun k => Mixing.covarianceEnvelope_nonneg _ _ _ k)

def cantorPieceVariance (q c r ct rt : ℝ) (A B : ℕ) : ℝ :=
  A * cantorSourceVariance c r ct rt +
    8 * (A : ℝ) ^ 2 * (cantorRootEnvelope q r rt A * tailL4Budget ct rt +
      (cantorRootEnvelope q r rt A) ^ 2) * Real.exp (-cantorScaleDecay q c r ct B)

theorem cantorPieceVariance_nonneg {q : ℝ} (hq : q < 1) (c r ct rt : ℝ) (A B : ℕ) :
    0 ≤ cantorPieceVariance q c r ct rt A B := by
  have hV := cantorSourceVariance_nonneg c r ct rt
  have hD := tailL4Budget_nonneg ct rt
  have hU := (cantorRootEnvelope_pos hq r rt A).le
  unfold cantorPieceVariance
  positivity

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]

theorem finiteCantorSubset_scaled_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {B : ℕ} (hB : 0 < B) (hA : B < s.card)
    (hscale : 4 ≤ cantorGapScale q * B)
    (ht : |t| ≤ cantorScaleParameter q c r ct rt s.card B) :
    let d := cantorDepthAtScale s.card B hB
    blockLogLaplace μ (clippedFiniteSum μ X (geometricCantorClipLevel q r rt s.card d 0)
      (finiteCantorSubset s q d)) t ≤ t ^ 2 * cantorPieceVariance q c r ct rt s.card B := by
  let d := cantorDepthAtScale s.card B hB
  let S := finiteCantorSubset s q d
  let M := geometricCantorClipLevel q r rt s.card d 0
  have hsize : 0 < s.card := by omega
  have hparam := ht.trans (cantorDepthAtScale_parameter hq1 hr hrt c ct hsize hB)
  have hbase := cantorDepthAtScale_baseline hq1 hB hA hscale
  have hsource : blockLogLaplace μ (clippedFiniteSum μ X M S) t ≤
      t ^ 2 * (S.card * cantorSourceVariance c r ct rt) +
      8 * t ^ 2 * (S.card : ℝ) ^ 2 * (M * tailL4Budget ct rt + M ^ 2) *
        Real.exp (-cantorDecayExponent q c r ct s.card d) := by
    change blockLogLaplace μ (fun ω => ∑ z ∈ finiteCantorSubset s q d, centeredClippedProcess μ X M z ω) t ≤ _
    rw [finiteCantorSubset_processBlock]
    dsimp only [S]
    rw [finiteCantorSubset_card]
    exact mapped_geometricCantor_absorbed_logLaplace hs hX hq0 hq1 hc hr hct hrt htail hmix
      (finiteTimeEmbedding s) (finiteTimeEmbedding_strictMono s) hsize hbase he hparam 0
  have hN : (S.card : ℝ) ≤ s.card := by
    exact_mod_cast Finset.card_le_card (finiteCantorSubset_subset hq0.le hq1 s d)
  have hM : 0 ≤ M := (geometricCantorClipLevel_pos hq0.le hq1 r rt s.card d 0).le
  have hU : M ≤ cantorRootEnvelope q r rt s.card :=
    geometricCantorClipLevel_le_rootEnvelope hq0.le hq1 hr hrt s.card d
  have hD := tailL4Budget_nonneg ct rt
  have hV := cantorSourceVariance_nonneg c r ct rt
  have hRoot := (cantorRootEnvelope_pos hq1 r rt s.card).le
  have hdecay := cantorDepthAtScale_decay hq1 hc hr hct hB hA
  apply hsource.trans
  change _ ≤ t ^ 2 * cantorPieceVariance q c r ct rt s.card B
  unfold cantorPieceVariance
  calc
    _ ≤ t ^ 2 * (s.card * cantorSourceVariance c r ct rt) +
        8 * t ^ 2 * (s.card : ℝ) ^ 2 * (cantorRootEnvelope q r rt s.card * tailL4Budget ct rt +
          (cantorRootEnvelope q r rt s.card) ^ 2) * Real.exp (-cantorScaleDecay q c r ct B) := by
      gcongr
    _ = _ := by ring

theorem stoppedCantorPiece_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {q c r ct rt t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (he : (q / 2) ^ (r / rt - r) ≤ 2)
    (htail : ∀ z x, 0 < x → μ {ω | x < |X z ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {B : ℕ} (hB : 8 ≤ B) (hscale : 4 ≤ cantorGapScale q * B)
    {j : ℕ} (hj : j < scaledCantorStop hq0.le hq1 s hB)
    (ht : |t| ≤ cantorScaleParameter q c r ct rt (scaledCantorRemainder s q B (by omega) j).card B) :
    blockLogLaplace μ (adaptiveCantorPiece μ X s q (scaledCantorDepths s q B (by omega))
      (stoppedCantorClipLevel hq0.le hq1 s hB r rt) j) t ≤
      t ^ 2 * cantorPieceVariance q c r ct rt (scaledCantorRemainder s q B (by omega) j).card B := by
  have h := finiteCantorSubset_scaled_logLaplace μ hs hX hq0 hq1 hc hr hct hrt he htail hmix
    (scaledCantorRemainder s q B (by omega) j) (by omega)
    (scaledCantorStop_before hq0.le hq1 s hB hj) hscale ht
  simpa only [adaptiveCantorPiece, cantorPiece, ← scaledCantorRemainder_eq,
    stoppedCantorClipLevel_eq hq0.le hq1 s hB r rt hj.le, scaledCantorDepths] using h

end
end PoetFormal
