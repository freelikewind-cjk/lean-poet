import PoetFormal.EndogenousSpotDay
import PoetFormal.EndogenousSpotGrid
import PoetFormal.EndogenousSpotLocalVariance

/-! A Brownian market with two identical full quote panels. The stopping schedule
is constructed from a continuous adapted version of the Brownian path and
pre-window signs. The statistic can use the entire countable time/quote array
and any other observations shared by the two coupled models. -/

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory Topology
open PoetFormal.EndogenousSpot PoetFormal.EndogenousSpotSampling PoetFormal.EndogenousSpotClock
open PoetFormal.EndogenousSpotGaussian PoetFormal.EndogenousSpotLocalVariance

namespace PoetFormal.EndogenousSpotBrownianPanels

noncomputable section

private def shiftState (x : ℝ) : ℝ := 2 + Real.tanh x / 4

private theorem shiftState_continuous : Continuous shiftState := by
  have ht : Continuous Real.tanh := by
    rw [show Real.tanh = Real.sinh / Real.cosh from funext Real.tanh_eq_sinh_div_cosh]
    exact Real.continuous_sinh.div Real.continuous_cosh (fun u ↦ (Real.cosh_pos u).ne')
  exact continuous_const.add (ht.div_const 4)

private def shiftPath (p : C(unitInterval, ℝ)) : C(unitInterval, ℝ) :=
  (⟨shiftState, shiftState_continuous⟩ : C(ℝ, ℝ)).comp p

def amplitudeA (w g : ℝ → ℝ) (t : ℝ) : ℝ := 2 + w t * g t / 2
def amplitudeB (w g : ℝ → ℝ) (t : ℝ) : ℝ := 2 - w t * g t / 2

variable {Ω : Type*}

/-- The two panels read their efficient prices from the Brownian coordinate
itself. They share the time array and the observed-noise innovations. -/
def panels (B : ℝ≥0 → Ω → ℝ) (time : ℕ → Ω → ℝ) (S : ℕ → Set Ω) (w g : ℝ → ℝ) :
    (Ω → ℕ → ℝ × ℝ) × (Ω → ℕ → ℝ × ℝ) :=
  let t ω j := time j ω
  let price ω j := B (t ω j).toNNReal ω
  let sign ω j := knownSign (S j) ω
  (sampledQuotes t price (amplitudeA w g) sign,
   sampledQuotes t (fun ω j ↦ bumpedPrice w (t ω j).toNNReal (price ω j)) (amplitudeB w g) sign)

variable [m : MeasurableSpace Ω]

/-- A candidate spot variance verified via conditional second moments along
every deterministic sequence of positive price scales tending to zero. -/
def HasConditionalSpotVariance (P : Measure Ω) (B X : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (v : Ω → ℝ) : Prop :=
  ∀ s : ℕ → ℝ, (∀ n, 0 < s n) → Tendsto s atTop (𝓝 0) →
    ∀ᵐ ω ∂P, Tendsto
      (fun n ↦ (P[fun a ↦ ((X (t + timeStep (s n)) a - X t a) / s n) ^ 2 |
        (inferInstance : MeasurableSpace (Iic t → ℝ)).comap (priceHistory B t)]) ω)
      atTop (𝓝 (v ω))

/-- Window locations, a Brownian path and filtration, signs known at the
nominal times, and a smooth bump are primitive model inputs. A single
measurable encoder and an endogenous stopping schedule are produced for all
labels. The endpoints are deterministic, both noise amplitudes are strictly
positive, and the two genuine local second-moment targets obey the risk bound. -/
theorem exists_brownian_panels_with_spot_risk
    (P : Measure Ω) (B : ℝ≥0 → Ω → ℝ) (hB : IsBrownianReal B P)
    (ℱ : Filtration ℝ m) (path : Ω → C(unitInterval, ℝ))
    (hadapt : Adapted ℱ (fun t ω ↦ intradayPrice (path ω) t))
    (hpath : ∀ᵐ ω ∂P, ∀ u : unitInterval, path ω u = B (u : ℝ).toNNReal ω)
    (hm : ∀ u ≤ (1 / 2 : ℝ≥0), Measurable (B u))
    (w : ℝ → ℝ) (hw : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) w) (hwbound : ∀ t, |w t| ≤ 1)
    (w0 : w 0 = 0) (w1 : w 1 = 0) (wflat : ∀ᶠ r in 𝓝 (1 / 2 : ℝ), w r = 1)
    (n slot : ℕ → ℕ) (hn : ∀ j, 0 < n j) (hslot : ∀ j, slot j ≤ n j)
    (S : ℕ → Set Ω) (hS : ∀ j, MeasurableSet[ℱ (nominalTime (n j) (slot j))] (S j)) :
    ∃ (g : ℝ → ℝ) (time : ℕ → Ω → ℝ),
      Measurable g ∧ (∀ t, |g t| ≤ 3) ∧
      Measurable (amplitudeA w g) ∧ Measurable (amplitudeB w g) ∧
      (∀ t, amplitudeA w g t ∈ Icc (1 / 2 : ℝ) (7 / 2) ∧
        amplitudeB w g t ∈ Icc (1 / 2 : ℝ) (7 / 2)) ∧
      (∀ j, IsStoppingTime ℱ (fun ω ↦ ↑(time j ω))) ∧
      (∀ j ω, (slot j = 0 ∨ slot j = n j) → time j ω = nominalTime (n j) (slot j)) ∧
      (∀ j ω, 0 < slot j → slot j < n j → time j ω ∈ tradeWindow (n j) (slot j)) ∧
      (∀ j ω, time j ω ∈ Icc (0 : ℝ) 1) ∧
      HasConditionalSpotVariance P B B (1 / 2) (fun _ ↦ 1) ∧
      HasConditionalSpotVariance P B (fun t ω ↦ bumpedPrice w t (B t ω)) (1 / 2)
        (fun ω ↦ transformedVariance (B (1 / 2) ω)) ∧
      let data := panels B time S w g
      (data.1 =ᵐ[P] data.2) ∧ ∀ (Aux : Type) (shared : Ω → Aux)
        (stat : (ℕ → ℝ × ℝ) × Aux → ℝ),
        halfWindowMass / 2 ≤ max
          (P {ω | (1 / 16 : ℝ) < |stat (data.1 ω, shared ω) - 1|})
          (P {ω | (1 / 16 : ℝ) < |stat (data.2 ω, shared ω) - transformedVariance (B (1 / 2) ω)|}) := by
  classical
  let _ : IsProbabilityMeasure P := hB.toIsPreBrownianReal.isGaussianProcess.isProbabilityMeasure
  let z ω := shiftPath (path ω)
  have hz : Adapted ℱ (fun t ω ↦ intradayPrice (z ω) t) :=
    fun t ↦ shiftState_continuous.measurable.comp (hadapt t)
  have hband : ∀ᵐ ω ∂P, ∀ t, z ω t ∈ Icc (1 : ℝ) 3 := by
    refine ae_of_all _ fun ω t ↦ ?_
    change 1 ≤ 2 + Real.tanh (path ω t) / 4 ∧ 2 + Real.tanh (path ω t) / 4 ≤ 3
    exact ⟨by linarith [Real.neg_one_lt_tanh (path ω t)], by linarith [Real.tanh_lt_one (path ω t)]⟩
  let a j := nominalTime (n j) (slot j)
  obtain ⟨g, τ, hg, hgb, hstop, hwin, hhit⟩ :=
    EndogenousSpotDay.exists_intraday_encoded_stopping_schedule P ℱ z hz hband a
      (fun j ↦ a j + jitter (n j)) (fun j ↦ lt_add_of_pos_right _ (jitter_pos (hn j))) S hS
  let time j (ω : Ω) := if slot j = 0 ∨ slot j = n j then a j else τ j ω
  have hends (j : ℕ) (he : slot j = 0 ∨ slot j = n j) : w (a j) = 0 := by
    have hnr : (n j : ℝ) ≠ 0 := by exact_mod_cast (hn j).ne'
    rcases he with h | h <;> simp [a, nominalTime, h, hnr, w0, w1]
  have intwin (j) (ω : Ω) (hl : 0 < slot j) (hr : slot j < n j) :
      time j ω ∈ tradeWindow (n j) (slot j) := by
    have he : ¬(slot j = 0 ∨ slot j = n j) := not_or.mpr ⟨hl.ne', hr.ne⟩
    simpa [time, he, a, tradeWindow] using hwin j ω
  have hday (j) (ω : Ω) : time j ω ∈ Icc (0 : ℝ) 1 := by
    by_cases he : slot j = 0 ∨ slot j = n j
    · simpa [time, he, a] using nominalTime_in_day (hn j) (hslot j)
    · obtain ⟨hz', he'⟩ := not_or.mp he
      exact tradeWindow_in_day (hn j) (lt_of_le_of_ne (hslot j) he')
        (intwin j ω (Nat.pos_of_ne_zero hz') (lt_of_le_of_ne (hslot j) he'))
  have hwmeas := hw.continuous.measurable
  refine ⟨g, time, hg, hgb, ?_, ?_, ?_, ?_, ?_, intwin, hday, ?_, ?_, ?_⟩
  · unfold amplitudeA
    fun_prop
  · unfold amplitudeB
    fun_prop
  · intro t
    have hp : |w t * g t| ≤ 3 := by
      rw [abs_mul]
      exact (mul_le_mul (hwbound t) (hgb t) (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
    obtain ⟨lo, hi⟩ := abs_le.mp hp
    unfold amplitudeA amplitudeB
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · intro j
    by_cases he : slot j = 0 ∨ slot j = n j
    · simpa [time, he] using isStoppingTime_const ℱ (a j)
    · simpa [time, he] using hstop j
  · intro j ω he
    simp [time, he, a]
  · intro s hs _
    have ha := ae_all_iff.2 fun n ↦ brownian_identity_conditional_second_moment hB (1/2) hm (hs n)
    filter_upwards [ha] with ω hω
    exact (tendsto_const_nhds (x := (1 : ℝ))).congr' (.of_forall fun n ↦ (hω n).symm)
  · intro s hs hzero
    apply brownian_bumped_local_variance hB (1/2) hm w _ s hs hzero
    simpa using wflat
  · intro data
    have heq : data.1 =ᵐ[P] data.2 := by
      filter_upwards [hhit, hpath] with ω hω hp
      funext j
      apply Prod.ext
      · rfl
      · let t := time j ω
        have ht : t ∈ Icc (0 : ℝ) 1 := hday j ω
        have hc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1
        change B t.toNNReal ω + (2 + w t * g t / 2) * knownSign (S j) ω =
          (B t.toNNReal ω + w (t.toNNReal : ℝ) * (2 + Real.tanh (B t.toNNReal ω) / 4)) +
          (2 - w t * g t / 2) * knownSign (S j) ω
        rw [hc]
        by_cases he : slot j = 0 ∨ slot j = n j
        · have wt : w t = 0 := by simpa only [t, time, ite_eq_left he] using hends j he
          simp [wt]
        · have tt : t = τ j ω := ite_eq_right he
          have hz' : intradayPrice (z ω) t = shiftState (B t.toNNReal ω) := by
            rw [intradayPrice_of_mem (z ω) ht]
            exact congrArg shiftState (hp ⟨t, ht⟩)
          have hh : g t * knownSign (S j) ω = shiftState (B t.toNNReal ω) := by
            rw [← hz', tt]
            exact hω j
          exact (exact_positive_scale_quotes _ _ _ _ _ _ hh).symm
    refine ⟨heq, ?_⟩
    intro Aux shared stat
    have hf : (fun ω ↦ (data.1 ω, shared ω)) =ᵐ[P] (fun ω ↦ (data.2 ω, shared ω)) := by
      filter_upwards [heq] with ω hω
      rw [hω]
    exact identical_panels_max_risk hB _ _ hf stat

end

end PoetFormal.EndogenousSpotBrownianPanels
