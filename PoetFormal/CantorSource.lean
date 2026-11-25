import PoetFormal.CantorGapSchedule
import PoetFormal.CantorLaplace

/-! # A concrete half-sample block and adaptive clipping schedule

The gaps, retained set and clipping levels are constructed, not supplied as
recovery or concentration hypotheses. The accumulated error is still explicit;
its absorption and the coverage of discarded observations remain separate.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def cantorGeometricRatio (γ : ℝ) : ℝ := (2 : ℝ) ^ (1 - 1 / γ)

theorem cantorGeometricRatio_mem {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    0 < cantorGeometricRatio γ ∧ cantorGeometricRatio γ < 1 := by
  constructor
  · exact Real.rpow_pos_of_pos (by norm_num) _
  · apply Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
    have h : (1 : ℝ) < 1 / γ := (lt_div_iff₀ hγ0).mpr (by simpa using hγ1)
    linarith

theorem cantorGeometricRatio_power (γ : ℝ) (j : ℕ) :
    (cantorGeometricRatio γ / 2) ^ j = (2 : ℝ) ^ (-(j : ℝ) / γ) := by
  have hratio : cantorGeometricRatio γ / 2 = (2 : ℝ) ^ (-1 / γ) := by
    unfold cantorGeometricRatio
    rw [show 1 - 1 / γ = 1 + (-1 / γ) by ring, Real.rpow_add (by norm_num), Real.rpow_one]
    ring
  rw [hratio, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  ring

def geometricCantorClipLevel (q r rt : ℝ) (A depth j : ℕ) : ℝ :=
  (1 + cantorGapTarget q A depth j) ^ (r / rt)

theorem geometricCantorClipLevel_pos {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (r rt : ℝ) (A depth j : ℕ) : 0 < geometricCantorClipLevel q r rt A depth j := by
  apply Real.rpow_pos_of_pos
  linarith [cantorGapTarget_nonneg hq0 hq1 A depth j]

theorem geometricCantorClipLevel_antitone {q r rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hr : 0 < r) (hrt : 0 < rt) (A depth : ℕ) :
    Antitone (geometricCantorClipLevel q r rt A depth) := by
  intro i j hij
  apply Real.rpow_le_rpow
  · linarith [cantorGapTarget_nonneg hq0 hq1 A depth j]
  · exact add_le_add (le_refl _) (cantorGapTarget_antitone hq0 hq1 A depth hij)
  · exact (div_pos hr hrt).le

theorem geometricCantorClipLevel_tail_power {q rt : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hrt : 0 < rt) (r : ℝ) (A depth j : ℕ) :
    (geometricCantorClipLevel q r rt A depth j) ^ rt = (1 + cantorGapTarget q A depth j) ^ r := by
  unfold geometricCantorClipLevel
  rw [← Real.rpow_mul (by linarith [cantorGapTarget_nonneg hq0 hq1 A depth j] :
    0 ≤ 1 + cantorGapTarget q A depth j)]
  rw [div_mul_cancel₀ r hrt.ne']

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem geometricCantor_logLaplace_bound {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {q c r ct rt t : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (A depth : ℕ) (hdepth : 4 * 2 ^ depth ≤ A)
    (ht : |t| * (cantorLeafSize A (geometricCantorGap q A depth) depth *
      (2 * geometricCantorClipLevel q r rt A depth depth)) ≤ 1) (start : ℤ) :
    let gap := geometricCantorGap q A depth
    let leaf := cantorLeafSize A gap depth
    let M := geometricCantorClipLevel q r rt A depth
    (cantorSet leaf gap depth ⊆ Finset.range A) ∧
    (A ≤ 2 * (cantorSet leaf gap depth).card) ∧
    blockLogLaplace μ (processBlock (centeredClippedProcess μ X (M 0))
      (cantorTimes leaf gap depth start)) t ≤
      t ^ 2 * (cantorCount leaf depth *
        ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k) +
      ∑ j ∈ Finset.range depth, (2 : ℝ) ^ j * cantorNodeError leaf gap M c r ct rt t depth j := by
  dsimp only
  have hset := geometricCantor_set_spec hq0 hq1 hdepth
  refine ⟨hset.1, hset.2, ?_⟩
  have h := cantor_block_logLaplace_le hs hX hc hr hct hrt htail hmix
    (cantorLeafSize A (geometricCantorGap q A depth) depth) depth
    (geometricCantorGap q A depth) (geometricCantorClipLevel q r rt A depth)
    (geometricCantorClipLevel_pos hq0 hq1 r rt A depth)
    (geometricCantorClipLevel_antitone hq0 hq1 hr hrt A depth) ht start
  rwa [cantorAccumulatedError_eq_sum] at h

end
end PoetFormal
