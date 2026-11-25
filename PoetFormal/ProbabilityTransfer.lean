import PoetFormal.Consistency

/-! # Transfer of recovery rates off a vanishing exceptional event -/
open MeasureTheory Filter
open scoped Topology
namespace PoetFormal

theorem event_transfer_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (bad : Set Ω) (A B : Ω → Prop) (h : ∀ ω, ω ∉ bad → A ω → B ω) :
    μ.real {ω | A ω} ≤ μ.real bad + μ.real {ω | B ω} := by
  apply (measureReal_mono (μ := μ) (s₂ := bad ∪ {ω | B ω}) ?_).trans (measureReal_union_le _ _)
  intro ω hω
  by_cases hb : ω ∈ bad
  · exact Or.inl hb
  · exact Or.inr (h ω hb hω)

theorem isBigOInProbability_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (bad : ∀ n, Set (Ω n)) (X Y : ∀ n, Ω n → ℝ) (rate : ℕ → ℝ)
    (heq : ∀ n ω, ω ∉ bad n → Y n ω = X n ω)
    (hbad : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0))
    (hX : IsBigOInProbability μ X rate) : IsBigOInProbability μ Y rate := by
  intro δ hδ
  obtain ⟨C,hC,ht⟩ := hX (δ / 2) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,hbad.eventually_le_const (show 0 < δ / 2 by positivity)] with n hn hb
  have h := event_transfer_bound (μ n) (bad n)
    (fun ω => C * rate n < |Y n ω|) (fun ω => C * rate n < |X n ω|)
    (fun ω hω hY => by rwa [heq n ω hω] at hY)
  linarith

theorem uniform_tail_transfer {Ω ι : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    (bad : ∀ n, Set (Ω n)) (X Y : ∀ n, Ω n → ι n → ℝ) (rate : ℕ → ℝ)
    (heq : ∀ n ω, ω ∉ bad n → ∀ i, Y n ω i = X n ω i)
    (hbad : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0))
    (hX : ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (μ n).real {ω | ∃ i, C * rate n < X n ω i} ≤ δ) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      (μ n).real {ω | ∃ i, C * rate n < Y n ω i} ≤ δ := by
  intro δ hδ
  obtain ⟨C,hC,ht⟩ := hX (δ / 2) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,hbad.eventually_le_const (show 0 < δ / 2 by positivity)] with n hn hb
  have h := event_transfer_bound (μ n) (bad n)
    (fun ω => ∃ i, C * rate n < Y n ω i) (fun ω => ∃ i, C * rate n < X n ω i)
    (fun ω hω ⟨i,hi⟩ => ⟨i,by rwa [heq n ω hω i] at hi⟩)
  linarith

end PoetFormal
