import PoetFormal.EndogenousSpotSampling
import PoetFormal.EndogenousSpotTight

/-! # Stopping schedules for bounded continuous intraday prices

Tightness of the path law supplies the compact classes used by the encoder.
The path is required to be adapted only through its price evaluations.
-/

open Set MeasureTheory
open PoetFormal.EndogenousSpot PoetFormal.EndogenousSpotSampling

namespace PoetFormal.EndogenousSpotDay

/-- An adapted continuous price with values between one and three almost
surely admits a single Borel encoder and a real stopping time in each
prescribed open window. All signed-price agreements hold on the same
full-measure event. Outside the trading day evaluation uses the nearest endpoint. -/
theorem exists_intraday_encoded_stopping_schedule
    {Ω : Type*} [m : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℝ m) (path : Ω → C(unitInterval, ℝ))
    (hadapt : Adapted ℱ (fun t ω => intradayPrice (path ω) t))
    (hsupp : ∀ᵐ ω ∂μ, ∀ t, path ω t ∈ Icc (1 : ℝ) 3)
    (a b : ℕ → ℝ) (hab : ∀ j, a j < b j)
    (S : ℕ → Set Ω) (hS : ∀ j, MeasurableSet[ℱ (a j)] (S j)) :
    ∃ (g : ℝ → ℝ) (τ : ℕ → Ω → ℝ), Measurable g ∧ (∀ t, |g t| ≤ 3) ∧
      (∀ j, IsStoppingTime ℱ (fun ω => ↑(τ j ω))) ∧
      (∀ j ω, τ j ω ∈ Ioo (a j) (b j)) ∧
      ∀ᵐ ω ∂μ, ∀ j, g (τ j ω) * knownSign (S j) ω = intradayPrice (path ω) (τ j ω) := by
  have heval (t : unitInterval) : Measurable fun ω => path ω t := by
    have hm := hadapt.measurable (i := (t : ℝ))
    simpa only [intradayPrice, projIcc_of_mem zero_le_one t.property] using hm
  obtain ⟨H, hc, hn, hband, hfull⟩ :=
    exists_intraday_compact_cover_ae_of_measurable_eval μ heval (by norm_num) hsupp
  have hbound (k : ℕ) (f : C(unitInterval, ℝ)) (hf : f ∈ H k) (t : ℝ) :
      |intradayPrice f t| ≤ 3 := by
    have hx := hband k f hf (projIcc 0 1 zero_le_one t)
    change |f (projIcc 0 1 zero_le_one t)| ≤ 3
    rw [abs_of_nonneg (zero_le_one.trans hx.1)]
    exact hx.2
  exact exists_encoded_stopping_schedule μ ℱ path intradayPrice continuous_intradayPrice
    hadapt H hc hn hfull 3 (by norm_num) hbound a b hab S hS

end PoetFormal.EndogenousSpotDay
