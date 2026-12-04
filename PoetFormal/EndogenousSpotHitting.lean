import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Probability.Process.Stopping
import Mathlib.Topology.Order.Compact

/-! # First agreement of an adapted continuous path and a compact-time curve

The curve only lives on the specified compact set of real times. The filtration
need not be right-continuous. The empty hit set gives the time infinity.
-/

open Set MeasureTheory
open scoped ENNReal

namespace PoetFormal.EndogenousSpotHitting

variable {Ω : Type*}

/-- Real times of agreement, preserving the curve's domain. -/
def hitTimes (K : Set ℝ) (r : K → ℝ) (Z : ℝ → Ω → ℝ) (ω : Ω) : Set ℝ :=
  Subtype.val '' {s : K | Z s ω = r s}

theorem hitTimes_isCompact {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    (hK : IsCompact K) (hr : Continuous r)
    (hpath : ∀ ω, Continuous fun s => Z s ω) (ω : Ω) :
    IsCompact (hitTimes K r Z ω) := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  exact (isClosed_eq ((hpath ω).comp continuous_subtype_val) hr).isCompact.image
    continuous_subtype_val

/-- First time in the compact schedule at which the path equals the curve. -/
noncomputable def firstHit (K : Set ℝ) (r : K → ℝ) (Z : ℝ → Ω → ℝ) (ω : Ω) :
    WithTop ℝ := by
  classical
  exact if (hitTimes K r Z ω).Nonempty then ↑(sInf (hitTimes K r Z ω)) else ⊤

theorem firstHit_eq_top_of_no_hit {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    {ω : Ω} (h : ¬ ∃ s : K, Z s ω = r s) : firstHit K r Z ω = ⊤ := by
  classical
  have hn : ¬ (hitTimes K r Z ω).Nonempty := by
    rintro ⟨_, s, hs, rfl⟩
    exact h ⟨s, hs⟩
  simp [firstHit, hn]

/-- Nonempty hit sets attain their first agreement, including an endpoint. -/
theorem firstHit_attained {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    (hK : IsCompact K) (hr : Continuous r)
    (hpath : ∀ ω, Continuous fun s => Z s ω) {ω : Ω}
    (h : ∃ s : K, Z s ω = r s) :
    ∃ s : K, Z s ω = r s ∧ firstHit K r Z ω = ↑(s : ℝ) ∧
      ∀ q : K, Z q ω = r q → (s : ℝ) ≤ q := by
  classical
  obtain ⟨q, hq⟩ := h
  have hn : (hitTimes K r Z ω).Nonempty := ⟨q, q, hq, rfl⟩
  have hl := (hitTimes_isCompact hK hr hpath ω).isLeast_sInf hn
  obtain ⟨s, hs, he⟩ := hl.1
  refine ⟨s, hs, ?_, ?_⟩
  · simp [firstHit, hn, he]
  · intro v hv
    exact he ▸ hl.2 (show (v : ℝ) ∈ hitTimes K r Z ω from ⟨v, hv, rfl⟩)

private theorem compact_iInf_edist_eq_zero {ι : Type*} [TopologicalSpace ι] [CompactSpace ι]
    {f g : ι → ℝ} (hf : Continuous f) (hg : Continuous g) :
    (⨅ i, edist (f i) (g i)) = 0 ↔ ∃ i, f i = g i := by
  classical
  cases isEmpty_or_nonempty ι with
  | inl h =>
    let : IsEmpty ι := h
    simp
  | inr h =>
    let : Nonempty ι := h
    obtain ⟨x, _, hx⟩ := isCompact_univ.exists_isMinOn univ_nonempty (hf.edist hg).continuousOn
    constructor
    · intro hz
      have hle : edist (f x) (g x) ≤ ⨅ i, edist (f i) (g i) :=
        le_iInf fun i => (isMinOn_iff.mp hx) i (mem_univ i)
      rw [hz] at hle
      exact ⟨x, edist_eq_zero.mp (le_antisymm hle bot_le)⟩
    · rintro ⟨i, hi⟩
      exact le_antisymm ((iInf_le _ i).trans (edist_eq_zero.mpr hi).le) bot_le

/-- The truncated agreement event belongs to the information available at t.
The measurable-infimum lemma uses a deterministic countable dense subset of
the truncated compact schedule. Compactness turns zero distance into a hit. -/
theorem measurableSet_hit_by {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hZ : Adapted ℱ Z)
    (hpath : ∀ ω, Continuous fun s => Z s ω) (t : ℝ) :
    MeasurableSet[ℱ t] {ω | ∃ s : K, (s : ℝ) ≤ t ∧ Z s ω = r s} := by
  classical
  let J := K ∩ Iic t
  let : CompactSpace J := isCompact_iff_compactSpace.mp (hK.inter_right isClosed_Iic)
  let intoK : J → K := fun s => ⟨s, s.property.1⟩
  have hc : Continuous intoK := continuous_subtype_val.subtype_mk _
  let d : J → Ω → ℝ≥0∞ := fun s ω => edist (Z s ω) (r (intoK s))
  have hm : Measurable[ℱ t] (⨅ s : J, d s) := by
    let : MeasurableSpace Ω := ℱ t
    exact measurable_iInf_of_upperSemicontinuous (mδ := ℱ t) (f := d)
      (fun s => (hZ.measurable_le s.property.2).edist measurable_const)
      (fun ω => (((hpath ω).comp continuous_subtype_val).edist (hr.comp hc)).upperSemicontinuous)
  have hset : {ω | ∃ s : K, (s : ℝ) ≤ t ∧ Z s ω = r s} =
      {ω | (⨅ s : J, d s) ω = 0} := by
    ext ω
    simp only [mem_ofPred_eq, iInf_apply]
    change (∃ s : K, (s : ℝ) ≤ t ∧ Z s ω = r s) ↔
      (⨅ s : J, edist (Z s ω) (r (intoK s))) = 0
    rw [compact_iInf_edist_eq_zero (f := fun s : J => Z s ω) (g := fun s : J => r (intoK s))
      ((hpath ω).comp continuous_subtype_val) (hr.comp hc)]
    constructor
    · rintro ⟨s, hst, he⟩
      exact ⟨⟨s, s.property, hst⟩, he⟩
    · rintro ⟨s, he⟩
      exact ⟨intoK s, s.property.2, he⟩
  rw [hset]
  exact measurableSet_eq_fun hm measurable_const

theorem firstHit_le_iff {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    (hK : IsCompact K) (hr : Continuous r)
    (hpath : ∀ ω, Continuous fun s => Z s ω) (ω : Ω) (t : ℝ) :
    firstHit K r Z ω ≤ ↑t ↔ ∃ s : K, (s : ℝ) ≤ t ∧ Z s ω = r s := by
  classical
  by_cases h : ∃ s : K, Z s ω = r s
  · obtain ⟨s, hs, he, hmin⟩ := firstHit_attained hK hr hpath h
    rw [he, WithTop.coe_le_coe]
    exact ⟨fun hst => ⟨s, hst, hs⟩, fun ⟨q, hqt, hq⟩ => (hmin q hq).trans hqt⟩
  · rw [firstHit_eq_top_of_no_hit h]
    constructor
    · simp
    · rintro ⟨s, _, hs⟩
      exact (h ⟨s, hs⟩).elim

/-- First agreement on an arbitrary compact real-time schedule is a stopping time. -/
theorem isStoppingTime_firstHit {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hZ : Adapted ℱ Z)
    (hpath : ∀ ω, Continuous fun s => Z s ω) :
    IsStoppingTime ℱ (firstHit K r Z) := by
  intro t
  simp only [firstHit_le_iff hK hr hpath]
  exact measurableSet_hit_by hK hr hZ hpath t

/-- A deterministic late fallback covers paths with no hit. -/
theorem isStoppingTime_firstHit_capped {m : MeasurableSpace Ω} {ℱ : Filtration ℝ m}
    {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hZ : Adapted ℱ Z)
    (hpath : ∀ ω, Continuous fun s => Z s ω) (b : ℝ) :
    IsStoppingTime ℱ (fun ω => min (firstHit K r Z ω) ↑b) :=
  (isStoppingTime_firstHit hK hr hZ hpath).min_const b

theorem firstHit_capped_of_no_hit {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    {ω : Ω} (h : ¬ ∃ s : K, Z s ω = r s) (b : ℝ) :
    min (firstHit K r Z ω) ↑b = ↑b := by
  simp [firstHit_eq_top_of_no_hit h]

/-- If the entire schedule precedes the fallback, capping preserves the first hit. -/
theorem firstHit_capped_attained {K : Set ℝ} {r : K → ℝ} {Z : ℝ → Ω → ℝ}
    (hK : IsCompact K) (hr : Continuous r) (hpath : ∀ ω, Continuous fun s => Z s ω)
    {b : ℝ} (hKb : K ⊆ Iic b) {ω : Ω} (h : ∃ s : K, Z s ω = r s) :
    ∃ s : K, Z s ω = r s ∧ min (firstHit K r Z ω) ↑b = ↑(s : ℝ) ∧
      ∀ q : K, Z q ω = r q → (s : ℝ) ≤ q := by
  obtain ⟨s, hs, he, hmin⟩ := firstHit_attained hK hr hpath h
  refine ⟨s, hs, ?_, hmin⟩
  rw [he]
  exact min_eq_left (WithTop.coe_le_coe.mpr (show (s : ℝ) ≤ b from hKb s.property))

end PoetFormal.EndogenousSpotHitting
