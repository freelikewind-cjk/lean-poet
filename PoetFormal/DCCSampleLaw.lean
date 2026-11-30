import PoetFormal.DCCSeedLikelihood

/-! The observable sign sample is close to a fixed function of finitely many
independent seeds. Combine this approximation with the seed likelihood bound. -/

open MeasureTheory
open scoped ENNReal MeasureTheory

namespace PoetFormal.DCC

noncomputable section

def copySample {N : ℕ} (T : ℕ) (ω : SeedPath N) : Fin T → SignState N :=
  fun k => copyPath ((k.val : ℤ)+1) ω

theorem copySample_measurable {N : ℕ} (T : ℕ) : Measurable (copySample (N := N) T) :=
  measurable_pi_iff.mpr fun k => copyPath_measurable ((k.val : ℤ)+1)

def stationaryCopySampleLaw (N T : ℕ) (a : CopyParameter) : Measure (Fin T → SignState N) :=
  (stationaryCopyLaw N a).map (copySample T)

private def seedBlock {N : ℕ} (T B : ℕ) (ω : SeedPath N) : Fin (T+B+1) → CopySeed N :=
  fun k => ω ((k.val : ℤ)-(B : ℤ))

private theorem seedBlock_measurable {N : ℕ} (T B : ℕ) : Measurable (seedBlock (N := N) T B) :=
  measurable_pi_iff.mpr fun k => measurable_pi_apply ((k.val : ℤ)-(B : ℤ))

private theorem seedBlock_map {N : ℕ} (a : CopyParameter) (T B : ℕ) :
    (stationaryCopyLaw N a).map (seedBlock T B) = copyBlockMeasure N (T+B+1) a := by
  have hinj : Function.Injective (fun k : Fin (T+B+1) => (k.val : ℤ)-(B : ℤ)) := by
    intro i j h
    apply Fin.ext
    dsimp only at h
    omega
  change (Measure.infinitePi fun _ : ℤ => copySeedMeasure N a).map
    (fun (ω : SeedPath N) (k : Fin (T+B+1)) => ω ((k.val : ℤ)-(B : ℤ))) = _
  rw [Measure.map_infinitePi_infinitePi_of_inj hinj, Measure.infinitePi_eq_pi]
  rfl

private def extendBlock {N T B : ℕ} (base : CopySeed N) (s : Fin (T+B+1) → CopySeed N)
    (t : ℤ) : CopySeed N :=
  if h : -(B : ℤ) ≤ t ∧ t ≤ T then s ⟨(t + (B : ℤ)).toNat, by omega⟩ else base

private theorem extendBlock_agrees_with_restart {N T B : ℕ} (base : CopySeed N) (ω : SeedPath N)
    (t : ℤ) (ht : t ≤ T) :
    extendBlock base (seedBlock T B ω) t = restartBefore (-(B : ℤ)) base ω t := by
  by_cases h : -(B : ℤ) ≤ t
  · have hh : -(B : ℤ) ≤ t ∧ t ≤ T := ⟨h, ht⟩
    simp only [extendBlock, dite_eq_left hh, restartBefore, ite_eq_left h, seedBlock]
    congr 1
    omega
  · simp [extendBlock, restartBefore, h]

private def sampleFromBlock {N T B : ℕ} (base : CopySeed N)
    (s : Fin (T+B+1) → CopySeed N) : Fin T → SignState N := copySample T (extendBlock base s)

private theorem sampleFromBlock_measurable {N T B : ℕ} (base : CopySeed N) :
    Measurable (sampleFromBlock (T := T) (B := B) base) := measurable_of_countable _

private theorem sampleFromBlock_seedBlock {N : ℕ} (T B : ℕ) (base : CopySeed N) (ω : SeedPath N) :
    sampleFromBlock base (seedBlock T B ω) = copySample T (restartBefore (-(B : ℤ)) base ω) := by
  funext k
  have hk : (k.val : ℤ)+1 ≤ T := by have := k.isLt; omega
  exact copyPath_eq_of_past _ _ _ fun s hs => extendBlock_agrees_with_restart base ω s (hs.trans hk)

theorem stationaryCopySampleLaw_eventGap_le {N T : ℕ} (a₀ a₁ : CopyParameter) (n L : ℕ)
    (base : CopySeed N) {E : Set (Fin T → SignState N)} (hE : MeasurableSet E) :
    |(stationaryCopySampleLaw N T a₁).real E - (stationaryCopySampleLaw N T a₀).real E| ≤
      ((T : ℝ) * ((1/3 : ℝ)^n + (n*L+1 : ℕ) * copyProbability a₁ * (1/4 : ℝ)^L)) +
      Real.sqrt ((1 + (copyProbability a₁ - copyProbability a₀)^2 /
        (copyProbability a₀ * (1 - copyProbability a₀)))^(T+n*L+1) - 1) +
      ((T : ℝ) * ((1/3 : ℝ)^n + (n*L+1 : ℕ) * copyProbability a₀ * (1/4 : ℝ)^L)) := by
  let B := n*L
  let F := sampleFromBlock (T := T) (B := B) base
  let started (a : CopyParameter) := (copyBlockMeasure N (T+B+1) a).map F
  have hF : Measurable F := sampleFromBlock_measurable base
  have hstart (a : CopyParameter) :
      |(stationaryCopySampleLaw N T a).real E - (started a).real E| ≤
        (T : ℝ) * ((1/3 : ℝ)^n + (n*L+1 : ℕ) * copyProbability a * (1/4 : ℝ)^L) := by
    have hm : (stationaryCopyLaw N a).map (copySample T ∘ restartBefore (-(B : ℤ)) base) =
        started a := by
      rw [show copySample T ∘ restartBefore (-(B : ℤ)) base = F ∘ seedBlock T B from
        funext fun ω => (sampleFromBlock_seedBlock T B base ω).symm,
        ← Measure.map_map hF (seedBlock_measurable T B), seedBlock_map]
    have h := mapped_event_gap_le_disagreement (stationaryCopyLaw N a) (copySample_measurable T)
      ((copySample_measurable T).comp (restartBefore_measurable (-(B : ℤ)) base)) hE
    rw [hm] at h
    refine h.trans ?_
    have hdis := stationaryCopyLaw_sample_restart_disagreement a
      (n := n) (L := L) (t₀ := -(B : ℤ)) (fun k : Fin T => (k.val : ℤ)+1)
      (fun k => by dsimp [B]; omega) base
    have hset : {ω : SeedPath N | copySample T ω ≠ (copySample T ∘ restartBefore (-(B : ℤ)) base) ω} =
        {ω : SeedPath N | (fun k : Fin T => copyPath ((k.val : ℤ)+1) (restartBefore (-(B : ℤ)) base ω)) ≠
          (fun k => copyPath ((k.val : ℤ)+1) ω)} := by
      ext ω
      exact ne_comm
    rw [hset, measureReal_def]
    have hnonneg : 0 ≤ copyProbability a * (1/4 : ℝ)^L := by
      have h := (copyProbability_mem_Icc a).1
      exact mul_nonneg (by linarith) (by positivity)
    have hthird : ENNReal.ofReal (1/3 : ℝ) = (1/3 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
      norm_num
    have hb : (T : ℝ≥0∞) * ((1/3 : ℝ≥0∞)^n + (n*L+1 : ℕ) *
        ENNReal.ofReal ((a : ℝ)*(4/3)*(1/4)^L)) = ENNReal.ofReal
          ((T : ℝ) * ((1/3 : ℝ)^n + (n*L+1 : ℕ) * copyProbability a * (1/4 : ℝ)^L)) := by
      rw [mul_assoc ((n*L+1 : ℕ) : ℝ), ENNReal.ofReal_mul (Nat.cast_nonneg T),
        ENNReal.ofReal_add (by positivity) (mul_nonneg (Nat.cast_nonneg _) hnonneg),
        ENNReal.ofReal_pow (by norm_num : (0 : ℝ) ≤ 1/3), hthird,
        ENNReal.ofReal_mul (Nat.cast_nonneg (n*L+1)), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
      rfl
    rw [hb] at hdis
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hdis).trans_eq
      (ENNReal.toReal_ofReal (by rw [mul_assoc ((n*L+1 : ℕ) : ℝ)]; positivity))
  have hmiddle := copyBlockMeasure_eventGap_le a₀ a₁ (hF hE)
  have hm (a : CopyParameter) : (started a).real E = (copyBlockMeasure N (T+B+1) a).real (F ⁻¹' E) := by
    rw [measureReal_def, show started a = _ from rfl, Measure.map_apply hF hE, measureReal_def]
  rw [← hm a₀, ← hm a₁] at hmiddle
  calc
    _ ≤ |(stationaryCopySampleLaw N T a₁).real E - (started a₁).real E| +
        |(started a₁).real E - (started a₀).real E| +
        |(stationaryCopySampleLaw N T a₀).real E - (started a₀).real E| := by
      rw [abs_sub_comm ((stationaryCopySampleLaw N T a₀).real E)]
      calc
        _ ≤ |(stationaryCopySampleLaw N T a₁).real E - (started a₀).real E| +
            |(started a₀).real E - (stationaryCopySampleLaw N T a₀).real E| := abs_sub_le _ _ _
        _ ≤ _ := add_le_add_left (abs_sub_le _ _ _) _
    _ ≤ _ := add_le_add (add_le_add (hstart a₁) hmiddle) (hstart a₀)

end

end PoetFormal.DCC
