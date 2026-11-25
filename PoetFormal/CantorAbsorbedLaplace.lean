import PoetFormal.CantorScheduleAbsorption
import PoetFormal.CantorLeafWindow
import PoetFormal.CantorSubsequence

/-! # Actual half-sample Laplace bound with absorbed tree errors

The admissible interval is explicit and positive. It combines the root and
terminal scales, retaining their harmonic exponents. This is still a
half-sample bound; it does not assert coverage or concentration of all data.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def cantorAdmissibleParameter (q c r ct rt : ℝ) (A depth : ℕ) : ℝ :=
  min ((cantorWindowCoefficient q c r ct / cantorWindowConstant q r rt) *
    (A : ℝ) ^ (r - 1 - r / rt))
    ((cantorLeafWindowConstant q r rt)⁻¹ * ((2 : ℝ) ^ depth / A) ^ (1 + r / rt))

theorem cantorAdmissibleParameter_pos {q c ct : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hct : 0 < ct) (r rt : ℝ) {A : ℕ} (hA : 0 < A) (depth : ℕ) :
    0 < cantorAdmissibleParameter q c r ct rt A depth := by
  have hAr : (0 : ℝ) < A := by exact_mod_cast hA
  have hC := cantorWindowCoefficient_pos hq0 hc hct r
  have hK := cantorWindowConstant_pos hq1 r rt
  have hL := cantorLeafWindowConstant_pos hq1 r rt
  unfold cantorAdmissibleParameter
  apply lt_min <;> positivity

theorem cantorAdmissibleParameter_harmonic {γ r rt : ℝ} (hγ : γ ≠ 0)
    (hr : r = γ * (1 + r / rt)) (c ct : ℝ) (A depth : ℕ) :
    cantorAdmissibleParameter (cantorGeometricRatio γ) c r ct rt A depth =
      min ((cantorWindowCoefficient (cantorGeometricRatio γ) c r ct /
        cantorWindowConstant (cantorGeometricRatio γ) r rt) * (A : ℝ) ^ (r * (γ - 1) / γ))
        ((cantorLeafWindowConstant (cantorGeometricRatio γ) r rt)⁻¹ *
          ((2 : ℝ) ^ depth / A) ^ (r / γ)) := by
  unfold cantorAdmissibleParameter
  rw [harmonic_window_exponent hγ hr, harmonic_leaf_exponent hγ hr]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mapped_geometricCantor_absorbed_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {q c r ct rt t : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (φ : ℤ → ℤ) (hφ : StrictMono φ) {A depth : ℕ} (hA : 0 < A)
    (hbase : 2 ≤ cantorGapScale q * A / (2 : ℝ) ^ depth)
    (he : (q / 2) ^ (r / rt - r) ≤ 2)
    (ht : |t| ≤ cantorAdmissibleParameter q c r ct rt A depth) (start : ℤ) :
    let gap := geometricCantorGap q A depth
    let leaf := cantorLeafSize A gap depth
    let M := geometricCantorClipLevel q r rt A depth
    blockLogLaplace μ (processBlock (centeredClippedProcess μ X (M 0))
      (fun i => φ (cantorTimes leaf gap depth start i))) t ≤
      t ^ 2 * (cantorCount leaf depth *
        ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k) +
      8 * t ^ 2 * (cantorCount leaf depth : ℝ) ^ 2 *
        (M 0 * tailL4Budget ct rt + M 0 ^ 2) * Real.exp (-cantorDecayExponent q c r ct A depth) := by
  dsimp only
  have htroot := cantor_root_window hq1 hA (ht.trans (min_le_left _ _))
  have htleaf := geometricCantor_leaf_window hq0.le hq1 hr hrt hA (by linarith)
    (ht.trans (min_le_right _ _))
  have hb := mapped_cantor_block_logLaplace_le hs hX hc hr hct hrt htail hmix φ hφ
    (cantorLeafSize A (geometricCantorGap q A depth) depth) depth
    (geometricCantorGap q A depth) (geometricCantorClipLevel q r rt A depth)
    (geometricCantorClipLevel_pos hq0.le hq1 r rt A depth)
    (geometricCantorClipLevel_antitone hq0.le hq1 hr hrt A depth) htleaf start
  exact hb.trans (add_le_add (le_refl _)
    (geometricCantor_accumulated_absorbed hq0 hq1 hc hr hct hrt hA hbase he htroot))

theorem geometricCantor_absorbed_half_sample {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {γ c r ct rt t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hharm : r = γ * (1 + r / rt))
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    {A depth : ℕ} (hdepth : 4 * 2 ^ depth ≤ A)
    (hbase : 2 ≤ cantorGapScale (cantorGeometricRatio γ) * A / (2 : ℝ) ^ depth)
    (ht : |t| ≤ cantorAdmissibleParameter (cantorGeometricRatio γ) c r ct rt A depth)
    (start : ℤ) :
    let q := cantorGeometricRatio γ
    let gap := geometricCantorGap q A depth
    let leaf := cantorLeafSize A gap depth
    let M := geometricCantorClipLevel q r rt A depth
    (cantorSet leaf gap depth ⊆ Finset.range A) ∧
    (A ≤ 2 * (cantorSet leaf gap depth).card) ∧
    blockLogLaplace μ (processBlock (centeredClippedProcess μ X (M 0))
      (cantorTimes leaf gap depth start)) t ≤
      t ^ 2 * (cantorCount leaf depth *
        ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k) +
      8 * t ^ 2 * (cantorCount leaf depth : ℝ) ^ 2 *
        (M 0 * tailL4Budget ct rt + M 0 ^ 2) * Real.exp (-cantorDecayExponent q c r ct A depth) := by
  dsimp only
  have hq := cantorGeometricRatio_mem hγ0 hγ1
  have hset := geometricCantor_set_spec hq.1.le hq.2 hdepth
  refine ⟨hset.1, hset.2, ?_⟩
  have hA : 0 < A := lt_of_lt_of_le (by positivity : 0 < 4 * 2 ^ depth) hdepth
  exact mapped_geometricCantor_absorbed_logLaplace hs hX hq.1 hq.2 hc hr hct hrt htail hmix
    id strictMono_id hA hbase (harmonic_geometric_power_le hγ0 hγ1 (div_pos hr hrt).le hharm) ht start

end
end PoetFormal
