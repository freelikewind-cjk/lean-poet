import PoetFormal.SourceProductRates
import PoetFormal.ProbabilityTransfer

/-! # Transfer and consistency for uniform matrix-entry probability bounds -/
open MeasureTheory Filter
open scoped Topology
namespace PoetFormal

theorem uniformEntryBigO_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {a b : ℕ → ℕ} (bad : ∀ n, Set (Ω n))
    (X Y : ∀ n, Ω n → Matrix (Fin (a n)) (Fin (b n)) ℝ) (rate : ℕ → ℝ)
    (heq : ∀ n ω, ω ∉ bad n → Y n ω = X n ω)
    (hbad : Tendsto (fun n => (μ n).real (bad n)) atTop (𝓝 0))
    (hX : UniformEntryBigO μ X rate) : UniformEntryBigO μ Y rate := by
  intro δ hδ
  obtain ⟨C,hC,ht⟩ := hX (δ / 2) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [ht,hbad.eventually_le_const (show 0 < δ / 2 by positivity)] with n hn hb
  have h := event_transfer_bound (μ n) (bad n)
    (fun ω => ∃ i j, C * rate n < |Y n ω i j|)
    (fun ω => ∃ i j, C * rate n < |X n ω i j|)
    (fun ω hω hY => by rwa [heq n ω hω] at hY)
  linarith

theorem uniformEntryBigO_tendsto_zero {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsFiniteMeasure (μ n)]
    {a b : ℕ → ℕ} (X : ∀ n, Ω n → Matrix (Fin (a n)) (Fin (b n)) ℝ) (rate : ℕ → ℝ)
    (hX : UniformEntryBigO μ X rate) (hr : Tendsto rate atTop (𝓝 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (μ n).real {ω | ∃ i j, ε < |X n ω i j|}) atTop (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    exact Eventually.of_forall fun _ => ha.trans_le measureReal_nonneg
  · intro δ hδ
    obtain ⟨C,hC,ht⟩ := hX (δ / 2) (by positivity)
    have hz : Tendsto (fun n => C * rate n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hr.const_mul C
    filter_upwards [ht,hz.eventually_le_const hε] with n hn hc
    have hsub : {ω | ∃ i j, ε < |X n ω i j|} ⊆
        {ω | ∃ i j, C * rate n < |X n ω i j|} := by
      rintro ω ⟨i,j,hij⟩
      exact ⟨i,j,hc.trans_lt hij⟩
    have h : (μ n).real {ω | ∃ i j, ε < |X n ω i j|} ≤ δ / 2 :=
      (measureReal_mono (μ := μ n) hsub).trans hn
    linarith

end PoetFormal
