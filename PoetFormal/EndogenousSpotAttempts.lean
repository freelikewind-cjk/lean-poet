import Mathlib.Probability.Process.Stopping

/-! Choose the first successful one of countably many time-ordered attempts.
This keeps the stopping-time property without taking a possibly unattained infimum
over times at which a merely Borel function takes a prescribed value. -/

open MeasureTheory Set

namespace PoetFormal.EndogenousSpotClock

noncomputable section

/-- Attempts have value `⊤` if they fail. The selected time is attained whenever
at least one attempt succeeds. -/
def firstSuccessful {Ω : Type*} (times : ℕ → Ω → WithTop ℝ) (ω : Ω) : WithTop ℝ := by
  classical
  exact if h : ∃ k, times k ω ≠ ⊤ then times (Nat.find h) ω else ⊤

theorem firstSuccessful_attained {Ω : Type*} (times : ℕ → Ω → WithTop ℝ) (ω : Ω)
    (h : ∃ k, times k ω ≠ ⊤) :
    ∃ k, firstSuccessful times ω = times k ω ∧ times k ω ≠ ⊤ := by
  classical
  exact ⟨Nat.find h, by simp [firstSuccessful, h], Nat.find_spec h⟩

theorem firstSuccessful_le_iff {Ω : Type*} (times : ℕ → Ω → WithTop ℝ)
    (ordered : ∀ ω i j, i ≤ j → times i ω ≠ ⊤ → times j ω ≠ ⊤ →
      times i ω ≤ times j ω) (ω : Ω) (t : ℝ) :
    firstSuccessful times ω ≤ t ↔ ∃ k, times k ω ≤ t := by
  classical
  by_cases h : ∃ k, times k ω ≠ ⊤
  · simp only [firstSuccessful, h, ↓reduceDIte]
    constructor
    · exact fun ht => ⟨_, ht⟩
    · rintro ⟨k, hk⟩
      have hfinite : times k ω ≠ ⊤ := ne_top_of_le_ne_top WithTop.coe_ne_top hk
      exact (ordered ω _ k (Nat.find_min' h hfinite) (Nat.find_spec h) hfinite).trans hk
  · simp only [firstSuccessful, h, ↓reduceDIte]
    constructor
    · simp
    · rintro ⟨k, hk⟩
      exact (h ⟨k, ne_top_of_le_ne_top WithTop.coe_ne_top hk⟩).elim

theorem firstSuccessful_isStoppingTime {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℝ m) (times : ℕ → Ω → WithTop ℝ)
    (ht : ∀ k, IsStoppingTime ℱ (times k))
    (ordered : ∀ ω i j, i ≤ j → times i ω ≠ ⊤ → times j ω ≠ ⊤ →
      times i ω ≤ times j ω) :
    IsStoppingTime ℱ (firstSuccessful times) := by
  intro t
  have events : {ω | firstSuccessful times ω ≤ t} =
      ⋃ k, {ω | times k ω ≤ t} := by
    ext ω
    simpa only [Set.mem_ofPred_eq, Set.mem_iUnion] using
      firstSuccessful_le_iff times ordered ω t
  rw [events]
  exact MeasurableSet.iUnion fun k => ht k t

/-- Pick the sign's clock knowing the sign at an earlier calendar time. -/
theorem earlier_sign_selects_stopping_time {Ω : Type*} {m : MeasurableSpace Ω}
    (ℱ : Filtration ℝ m) (a : ℝ) (s : Set Ω) [DecidablePred (· ∈ s)]
    (hs : MeasurableSet[ℱ a] s) (τ₁ τ₂ : Ω → WithTop ℝ)
    (h₁ : IsStoppingTime ℱ τ₁) (h₂ : IsStoppingTime ℱ τ₂)
    (ha₁ : ∀ ω, (a : WithTop ℝ) ≤ τ₁ ω) (ha₂ : ∀ ω, (a : WithTop ℝ) ≤ τ₂ ω) :
    IsStoppingTime ℱ (s.piecewise τ₁ τ₂) := by
  intro t
  by_cases hat : a ≤ t
  · have hm : MeasurableSet[ℱ t] s := ℱ.mono hat s hs
    have events : {ω | s.piecewise τ₁ τ₂ ω ≤ t} =
        (s ∩ {ω | τ₁ ω ≤ t}) ∪ (sᶜ ∩ {ω | τ₂ ω ≤ t}) := by
      ext ω
      by_cases hω : ω ∈ s <;> simp [Set.piecewise, hω]
    rw [events]
    exact (hm.inter (h₁ t)).union (hm.compl.inter (h₂ t))
  · have empty : {ω | s.piecewise τ₁ τ₂ ω ≤ t} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω h
      change s.piecewise τ₁ τ₂ ω ≤ t at h
      by_cases hω : ω ∈ s
      · rw [Set.piecewise_eq_of_mem _ _ _ hω] at h
        exact hat (WithTop.coe_le_coe.mp ((ha₁ ω).trans h))
      · rw [Set.piecewise_eq_of_notMem _ _ _ hω] at h
        exact hat (WithTop.coe_le_coe.mp ((ha₂ ω).trans h))
    rw [empty]
    exact @MeasurableSet.empty Ω (ℱ t)

end
end PoetFormal.EndogenousSpotClock
