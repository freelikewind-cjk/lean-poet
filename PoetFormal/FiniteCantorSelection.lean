import PoetFormal.FiniteTimeEmbedding
import PoetFormal.CantorAbsorbedLaplace

/-! # Cantor extraction from an arbitrary finite set of original times

The subset and its complement live in the original time domain. Their sum
decomposition is exact, and a valid geometric budget removes at least half.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

def finiteCantorTimes (s : Finset ℤ) (q : ℝ) (depth : ℕ) :
    Fin (cantorCount (cantorLeafSize s.card (geometricCantorGap q s.card depth) depth) depth) → ℤ :=
  fun i => finiteTimeEmbedding s
    (cantorTimes (cantorLeafSize s.card (geometricCantorGap q s.card depth) depth)
      (geometricCantorGap q s.card depth) depth 0 i)

def finiteCantorSubset (s : Finset ℤ) (q : ℝ) (depth : ℕ) : Finset ℤ :=
  Finset.univ.image (finiteCantorTimes s q depth)

theorem finiteCantorTimes_injective (s : Finset ℤ) (q : ℝ) (depth : ℕ) :
    Function.Injective (finiteCantorTimes s q depth) :=
  (finiteTimeEmbedding_strictMono s).injective.comp (cantorTimes_injective _ _ _ _)

theorem finiteCantorSubset_card (s : Finset ℤ) (q : ℝ) (depth : ℕ) :
    (finiteCantorSubset s q depth).card =
      cantorCount (cantorLeafSize s.card (geometricCantorGap q s.card depth) depth) depth := by
  rw [finiteCantorSubset, Finset.card_image_of_injective _ (finiteCantorTimes_injective s q depth)]
  simp only [Finset.card_univ, Fintype.card_fin]

theorem finiteCantorSubset_subset {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) (depth : ℕ) : finiteCantorSubset s q depth ⊆ s := by
  intro z hz
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
  have hi := cantorIndex_lt_span
    (cantorLeafSize s.card (geometricCantorGap q s.card depth) depth)
    (geometricCantorGap q s.card depth) depth i
  have hspan := geometricCantor_span_le hq0 hq1 s.card depth
  have hidx : cantorIndex (cantorLeafSize s.card (geometricCantorGap q s.card depth) depth)
      (geometricCantorGap q s.card depth) depth i < s.card := hi.trans_le hspan
  simpa only [finiteCantorTimes, cantorTimes, zero_add] using
    finiteTimeEmbedding_mem s ⟨_, hidx⟩

theorem finiteCantorSubset_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {depth : ℕ} (hdepth : 4 * 2 ^ depth ≤ s.card) :
    s.card ≤ 2 * (finiteCantorSubset s q depth).card := by
  rw [finiteCantorSubset_card]
  exact geometricCantor_retained_half hq0 hq1 hdepth

theorem finiteCantorSubset_complement_half {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1)
    (s : Finset ℤ) {depth : ℕ} (hdepth : 4 * 2 ^ depth ≤ s.card) :
    (s \ finiteCantorSubset s q depth).card ≤ s.card / 2 := by
  have hhalf := finiteCantorSubset_half hq0 hq1 s hdepth
  have hsum := Finset.card_sdiff_add_card_eq_card (finiteCantorSubset_subset hq0 hq1 s depth)
  omega

theorem finiteCantorSubset_sum {M : Type*} [AddCommMonoid M]
    (s : Finset ℤ) (q : ℝ) (depth : ℕ) (f : ℤ → M) :
    ∑ z ∈ finiteCantorSubset s q depth, f z = ∑ i, f (finiteCantorTimes s q depth i) := by
  rw [finiteCantorSubset, Finset.sum_image]
  exact fun _ _ _ _ h => finiteCantorTimes_injective s q depth h

theorem finiteCantorSubset_sum_split {M : Type*} [AddCommMonoid M]
    {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (s : Finset ℤ) (depth : ℕ) (f : ℤ → M) :
    ∑ z ∈ s, f z = (∑ z ∈ finiteCantorSubset s q depth, f z) +
      ∑ z ∈ s \ finiteCantorSubset s q depth, f z := by
  have h := Finset.sum_sdiff (finiteCantorSubset_subset hq0 hq1 s depth) (f := f)
  simpa only [add_comm] using h.symm

theorem finiteCantorSubset_processBlock {Ω : Type*} (X : ℤ → Ω → ℝ)
    (s : Finset ℤ) (q : ℝ) (depth : ℕ) :
    (fun ω => ∑ z ∈ finiteCantorSubset s q depth, X z ω) =
      processBlock X (finiteCantorTimes s q depth) := by
  funext ω
  exact finiteCantorSubset_sum s q depth (fun z => X z ω)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem finiteCantorSubset_logLaplace {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {γ c r ct rt t : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (hharm : r = γ * (1 + r / rt))
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (s : Finset ℤ) {depth : ℕ} (hsize : 0 < s.card)
    (hbase : 2 ≤ cantorGapScale (cantorGeometricRatio γ) * s.card / (2 : ℝ) ^ depth)
    (ht : |t| ≤ cantorAdmissibleParameter (cantorGeometricRatio γ) c r ct rt s.card depth) :
    let q := cantorGeometricRatio γ
    let S := finiteCantorSubset s q depth
    let M := geometricCantorClipLevel q r rt s.card depth 0
    blockLogLaplace μ (fun ω => ∑ z ∈ S, centeredClippedProcess μ X M z ω) t ≤
      t ^ 2 * (S.card * ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k) +
      8 * t ^ 2 * (S.card : ℝ) ^ 2 * (M * tailL4Budget ct rt + M ^ 2) *
        Real.exp (-cantorDecayExponent q c r ct s.card depth) := by
  dsimp only
  rw [finiteCantorSubset_processBlock, finiteCantorSubset_card]
  have hq := cantorGeometricRatio_mem hγ0 hγ1
  exact mapped_geometricCantor_absorbed_logLaplace hs hX hq.1 hq.2 hc hr hct hrt htail hmix
    (finiteTimeEmbedding s) (finiteTimeEmbedding_strictMono s) hsize hbase
    (harmonic_geometric_power_le hγ0 hγ1 (div_pos hr hrt).le hharm) ht 0

end
end PoetFormal
