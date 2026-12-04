import PoetFormal.EndogenousSpotDay
import PoetFormal.EndogenousSpotGrid
import PoetFormal.EndogenousSpotClock

/-! # Two complete quote panels on an endogenous observation schedule

The labels may enumerate assets, sampling frequencies and trade numbers jointly.
Only the trade number and its frequency fix the nominal observation time.
The first and last prints are at the two prescribed endpoints. -/

open Set Filter MeasureTheory
open PoetFormal.EndogenousSpot PoetFormal.EndogenousSpotClock PoetFormal.EndogenousSpotSampling

namespace PoetFormal.EndogenousSpotIdentification

noncomputable section

/-- In the second market the efficient price has the additional common component
`w(t) z(t)`. The time-dependent noise amplitudes carry opposite adjustments.
Both markets use exactly the same event signs. -/
def marketPanels {Ω : Type*} (time : ℕ → Ω → ℝ) (base : ℕ → ℝ → Ω → ℝ)
    (z : Ω → C(unitInterval, ℝ)) (S : ℕ → Set Ω) (g : ℝ → ℝ) :
    (Ω → ℕ → ℝ × ℝ) × (Ω → ℕ → ℝ × ℝ) :=
  let t ω j := time j ω
  let price ω j := base j (t ω j) ω
  let mark ω j := knownSign (S j) ω
  (sampledQuotes t price (fun u => 2 + intradayWeight u * g u / 2) mark,
   sampledQuotes t (fun ω j => price ω j + intradayWeight (t ω j) * intradayPrice (z ω) (t ω j))
     (fun u => 2 - intradayWeight u * g u / 2) mark)

private theorem risk_of_equal_panels {Ω D : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {left right : Ω → D}
    (heq : left =ᵐ[μ] right) (stat : D → ℝ) (v : ℝ) :
    (1/2 : ENNReal) ≤ max (μ {ω | (1/4 : ℝ) < |stat (left ω) - (v + 1)|})
      (μ {ω | (1/4 : ℝ) < |stat (right ω) - (v + 25/16)|}) := by
  let a := μ {ω | (1/4 : ℝ) < |stat (left ω) - (v + 1)|}
  let b := μ {ω | (1/4 : ℝ) < |stat (right ω) - (v + 25/16)|}
  have hr : 1 ≤ a + b := by
    have hmove : b = μ {ω | (1/4 : ℝ) < |stat (left ω) - (v + 25/16)|} := by
      apply measure_congr
      filter_upwards [heq] with ω hω
      simp only [hω]
    rw [hmove]
    exact indistinguishable_covariance_risk μ (fun ω => stat (left ω)) v
  apply ENNReal.div_le_of_le_mul
  rw [mul_two]
  exact hr.trans (add_le_add (le_max_left a b) (le_max_right a b))

/-- On a compact trading day, a continuous bounded adapted shift can be hidden
on a single nearly regular array of stopping times. The full timestamps and
quotes agree simultaneously. Hence every statistic at the two separated
common-factor targets has maximum error probability at least one half.

The price shift in the concrete factor models and the identification of their
two covariance targets are given in the research note. -/
theorem exists_indistinguishable_market_panels
    {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ m) (z : Ω → C(unitInterval, ℝ))
    (hadapt : Adapted ℱ (fun t ω => intradayPrice (z ω) t))
    (hband : ∀ᵐ ω ∂μ, ∀ t, z ω t ∈ Icc (1 : ℝ) 3)
    (n slot : ℕ → ℕ) (hn : ∀ j, 0 < n j) (hslot : ∀ j, slot j ≤ n j)
    (S : ℕ → Set Ω) (hS : ∀ j, MeasurableSet[ℱ (nominalTime (n j) (slot j))] (S j)) :
    ∃ (g : ℝ → ℝ) (time : ℕ → Ω → ℝ), Measurable g ∧ (∀ t, |g t| ≤ 3) ∧
      (∀ t ∈ Icc (0 : ℝ) 1,
        (2 + intradayWeight t * g t / 2) ∈ Icc (1/2 : ℝ) (7/2) ∧
        (2 - intradayWeight t * g t / 2) ∈ Icc (1/2 : ℝ) (7/2)) ∧
      (∀ j, IsStoppingTime ℱ (fun ω => ↑(time j ω))) ∧
      (∀ j ω, (slot j = 0 ∨ slot j = n j) → time j ω = nominalTime (n j) (slot j)) ∧
      (∀ j ω, 0 < slot j → slot j < n j → time j ω ∈ tradeWindow (n j) (slot j)) ∧
      (∀ j ω, time j ω ∈ Icc (nominalTime (n j) (slot j))
        (nominalTime (n j) (slot j) + jitter (n j))) ∧
      (∀ j ω, time j ω ∈ Icc (0 : ℝ) 1) ∧
      ∀ base : ℕ → ℝ → Ω → ℝ,
        let data := marketPanels time base z S g
        (data.1 =ᵐ[μ] data.2) ∧ ∀ (stat : (ℕ → ℝ × ℝ) → ℝ) (v : ℝ),
        (1/2 : ENNReal) ≤ max (μ {ω | (1/4 : ℝ) < |stat (data.1 ω) - (v + 1)|})
          (μ {ω | (1/4 : ℝ) < |stat (data.2 ω) - (v + 25/16)|}) := by
  classical
  let a j := nominalTime (n j) (slot j)
  obtain ⟨g, τ, hg, hgb, hstop, hwin, hhit⟩ :=
    PoetFormal.EndogenousSpotDay.exists_intraday_encoded_stopping_schedule μ ℱ z hadapt hband
      a (fun j => a j + jitter (n j)) (fun j => lt_add_of_pos_right _ (jitter_pos (hn j))) S hS
  let time (j : ℕ) (ω : Ω) := if slot j = 0 ∨ slot j = n j then a j else τ j ω
  have hends (j : ℕ) (he : slot j = 0 ∨ slot j = n j) : intradayWeight (a j) = 0 := by
    have hnr : (n j : ℝ) ≠ 0 := by exact_mod_cast (hn j).ne'
    rcases he with h | h <;> simp [a, nominalTime, intradayWeight, h, hnr]
  refine ⟨g, time, hg, hgb, fun t ht => positive_scale_envelopes ht (hgb t), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j
    by_cases he : slot j = 0 ∨ slot j = n j
    · simpa [time, he] using isStoppingTime_const ℱ (a j)
    · simpa [time, he] using hstop j
  · intro j ω he
    simp [time, he, a]
  · intro j ω hpos hlt
    have he : ¬(slot j = 0 ∨ slot j = n j) := not_or.mpr ⟨hpos.ne', hlt.ne⟩
    simpa [time, he, a, tradeWindow] using hwin j ω
  · intro j ω
    by_cases he : slot j = 0 ∨ slot j = n j
    · simpa [time, he, a] using (jitter_pos (hn j)).le
    · simpa only [time, ite_eq_right he, a] using
        (show τ j ω ∈ Icc (a j) (a j + jitter (n j)) from ⟨(hwin j ω).1.le, (hwin j ω).2.le⟩)
  · intro j ω
    by_cases he : slot j = 0 ∨ slot j = n j
    · simpa only [time, ite_eq_left he, a] using nominalTime_in_day (hn j) (hslot j)
    · apply tradeWindow_in_day (hn j) (lt_of_le_of_ne (hslot j) (fun e => he (Or.inr e)))
      simpa only [time, ite_eq_right he, tradeWindow] using hwin j ω
  · intro base data
    have heq : data.1 =ᵐ[μ] data.2 := by
      filter_upwards [hhit] with ω hω
      funext j
      apply Prod.ext
      · rfl
      · change base j (time j ω) ω + (2 + intradayWeight (time j ω) * g (time j ω) / 2) *
            knownSign (S j) ω = (base j (time j ω) ω + intradayWeight (time j ω) *
            intradayPrice (z ω) (time j ω)) +
            (2 - intradayWeight (time j ω) * g (time j ω) / 2) * knownSign (S j) ω
        by_cases he : slot j = 0 ∨ slot j = n j
        · simp [time, he, hends j he]
        · simpa only [time, ite_eq_right he] using (exact_positive_scale_quotes
            (base j (τ j ω) ω) (intradayWeight (τ j ω)) 2 (g (τ j ω))
            (intradayPrice (z ω) (τ j ω)) (knownSign (S j) ω) (hω j)).symm
    exact ⟨heq, fun stat v => risk_of_equal_panels μ heq stat v⟩

end
end PoetFormal.EndogenousSpotIdentification
