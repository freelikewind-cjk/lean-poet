import PoetFormal.EndogenousSpotEncoder
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Measure.Tight
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # A countable compact cover for a random continuous price path

The compact sets depend only on the path law and the closed range constraint.
They cover the realized path almost surely, simultaneously for all sampling
windows. Tightness provides this cover without a prescribed modulus of continuity.
-/

namespace PoetFormal.EndogenousSpot

open Set Filter MeasureTheory
open scoped ENNReal

/-- A random element of a Polish space in an almost surely valid nonempty
closed set has a countable almost sure cover by nonempty compact subsets of
that set. -/
theorem exists_compact_cover_ae_within
    {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X] [CompleteSpace X]
    [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {Z : Ω → X} (hZ : AEMeasurable Z μ)
    {S : Set X} (hS : IsClosed S) (hne : S.Nonempty)
    (hsupp : ∀ᵐ ω ∂μ, Z ω ∈ S) :
    ∃ H : ℕ → Set X, (∀ k, IsCompact (H k)) ∧ (∀ k, (H k).Nonempty) ∧
      (∀ k, H k ⊆ S) ∧ ∀ᵐ ω ∂μ, ∃ k, Z ω ∈ H k := by
  classical
  let ν := μ.map Z
  obtain ⟨u, _, hu, hlim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one' ℝ≥0∞)
  have tight : IsTightMeasureSet {ν} := isTightMeasureSet_singleton
  obtain ⟨K, hK, hmass⟩ : ∃ K : ℕ → Set X, (∀ k, IsCompact (K k)) ∧
      ∀ k, ν (K k)ᶜ ≤ u k := by
    have each (k : ℕ) : ∃ A : Set X, IsCompact A ∧ ν Aᶜ ≤ u k := by
      obtain ⟨A, hc, hA⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.mp
        tight (u k) (hu k).1
      exact ⟨A, hc, hA ν (mem_singleton _)⟩
    choose K hc hm using each
    exact ⟨K, hc, hm⟩
  have full : ∀ᵐ x ∂ν, x ∈ ⋃ k, K k := by
    apply ae_iff.mpr
    change ν (⋃ k, K k)ᶜ = 0
    exact le_antisymm (ge_of_tendsto' hlim (fun k =>
      (measure_mono (compl_subset_compl.mpr (subset_iUnion K k))).trans (hmass k))) bot_le
  obtain ⟨x₀, hx₀⟩ := hne
  refine ⟨fun k => insert x₀ (K k ∩ S), fun k => ((hK k).inter_right hS).insert _,
    fun _ => ⟨x₀, mem_insert _ _⟩, ?_, ?_⟩
  · intro k x hx
    rcases hx with rfl | hx
    · exact hx₀
    · exact hx.2
  · filter_upwards [ae_of_ae_map hZ full, hsupp] with ω hω hs
    obtain ⟨k, hk⟩ := mem_iUnion.mp hω
    exact ⟨k, Or.inr ⟨hk, hs⟩⟩

/-- Bounded continuous intraday paths admit an almost sure compact cover
inside their price bands. Every function in every compact class obeys the
same band at every time. -/
theorem exists_intraday_compact_cover_ae
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → C(unitInterval, ℝ)} (hZ : AEMeasurable Z μ)
    {lo hi : ℝ} (hband : lo ≤ hi)
    (hsupp : ∀ᵐ ω ∂μ, ∀ t, Z ω t ∈ Icc lo hi) :
    ∃ H : ℕ → Set C(unitInterval, ℝ), (∀ k, IsCompact (H k)) ∧
      (∀ k, (H k).Nonempty) ∧ (∀ k f, f ∈ H k → ∀ t, f t ∈ Icc lo hi) ∧
      ∀ᵐ ω ∂μ, ∃ k, Z ω ∈ H k := by
  let S : Set C(unitInterval, ℝ) := {f | ∀ t, f t ∈ Icc lo hi}
  have hS : IsClosed S := by
    simp only [S, ofPred_forall]
    exact isClosed_iInter fun t => isClosed_Icc.preimage (continuous_eval_const t)
  have hne : S.Nonempty := ⟨ContinuousMap.const _ lo, fun _ => ⟨le_rfl, hband⟩⟩
  obtain ⟨H, hc, hn, hsub, ha⟩ := exists_compact_cover_ae_within μ hZ hS hne hsupp
  exact ⟨H, hc, hn, fun k _ hf => hsub k hf, ha⟩

/-- For a continuous process the ambient measurability of every deterministic
time coordinate suffices. This is the coordinate measurability supplied by
adaptedness. -/
theorem exists_intraday_compact_cover_ae_of_measurable_eval
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    {Z : Ω → C(unitInterval, ℝ)} (hZ : ∀ t, Measurable fun ω => Z ω t)
    {lo hi : ℝ} (hband : lo ≤ hi)
    (hsupp : ∀ᵐ ω ∂μ, ∀ t, Z ω t ∈ Icc lo hi) :
    ∃ H : ℕ → Set C(unitInterval, ℝ), (∀ k, IsCompact (H k)) ∧
      (∀ k, (H k).Nonempty) ∧ (∀ k f, f ∈ H k → ∀ t, f t ∈ Icc lo hi) ∧
      ∀ᵐ ω ∂μ, ∃ k, Z ω ∈ H k :=
  exists_intraday_compact_cover_ae μ (ContinuousMap.measurable_iff_eval.mpr hZ).aemeasurable
    hband hsupp

end PoetFormal.EndogenousSpot
