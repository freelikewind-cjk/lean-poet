import PoetFormal.DCCJointTransition

/-! The exact transition law of the protected pair in the original
two-sided model driven by independent copy-or-reset packets. -/

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal BigOperators

namespace PoetFormal.DCC

noncomputable section

/-- The state and the two fresh bits determining the original bivariate shock. -/
def biasPairSeed (t : ℤ) (ω : SeedPath 3) : BiasInnovationSeed :=
  (copyPath t ω 0, (ω t).2.2 1, (ω t).2.2 2)

theorem biasPairSeed_measurable_past (t s : ℤ) (hs : s < t) :
    Measurable[seedPast 3 t] (biasPairSeed s) := by
  have hCopy := (measurable_pi_apply (0 : Fin 3)).comp (copyPath_measurable_past (t-1) s (by omega))
  have hEval : Measurable[seedPast 3 t] (fun ω : SeedPath 3 => ω s) :=
    Measurable.of_comap_le <| le_iSup_of_le s
      (le_iSup_of_le (show s ∈ Set.Iic (t-1) from (by change s ≤ t-1; omega)) le_rfl)
  exact hCopy.prodMk (((measurable_pi_apply (1 : Fin 3)).comp hEval.snd.snd).prodMk
    ((measurable_pi_apply (2 : Fin 3)).comp hEval.snd.snd))

theorem biasPairSeed_measurable (t : ℤ) : Measurable (biasPairSeed t) :=
  (biasPairSeed_measurable_past (t+1) t (by omega)).mono (seedPast_le 3 (t+1)) le_rfl

private def freshPairSeed (h : Bool) (s : CopySeed 3) : BiasInnovationSeed :=
  (if s.1 = 0 then s.2.2 0 else h, s.2.2 1, s.2.2 2)

private theorem biasPairSeed_recursion (t : ℤ) :
    biasPairSeed t =ᵐ[biasPathLaw] fun ω => freshPairSeed (biasPairSeed (t-1) ω).1 (ω t) := by
  have hlt : biasSeedLaw (continueEvent 3) < 1 := by
    rw [biasSeedLaw_continues, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).2 (by norm_num)
  have hv : ∀ᵐ ω ∂biasPathLaw, (ω t).1 ≤ 1 ∧ (ω t).2.1 = false := by
    have he : ∀ᵐ (s : CopySeed 3) ∂biasPathLaw.map (fun ω : SeedPath 3 => ω t),
        s.1 ≤ 1 ∧ s.2.1 = false := by
      rw [biasPathLaw, IIDSourceProcess.eval_law]
      exact biasSeedLaw_valid
    exact ae_of_ae_map (measurable_pi_apply t).aemeasurable he
  filter_upwards [traceSeeds_hits_ae biasSeedLaw hlt, hv] with ω hHit hValid
  have h := copyPath_recursion ω hHit t
  by_cases hz : (ω t).1 = 0
  · simp [biasPairSeed, freshPairSeed, h, hz]
  · have hone : (ω t).1 = 1 := by have := hValid.1; omega
    simp [biasPairSeed, freshPairSeed, h, hValid.2, copySign, hone]

private abbrev PacketBits := Bool × Bool × Bool × Bool

private def packet (b : PacketBits) : CopySeed 3 :=
  (if b.1 then 1 else 0, false, ![b.2.1,b.2.2.1,b.2.2.2])

private def packetMass (b : PacketBits) : ℝ :=
  (if b.1 then 175/576 else 401/576) * ((1+10625/22456*biasSign b.2.1)/2) / 4

private theorem packetMass_nonneg (b : PacketBits) : 0 ≤ packetMass b := by
  rcases b with ⟨a,h,u,w⟩
  cases a <;> cases h <;> norm_num [packetMass, biasSign]

private theorem freshPairSeed_integral (h : Bool) (g : BiasInnovationSeed → ℝ) :
    (∫ s, g (freshPairSeed h s) ∂biasSeedLaw) = biasInnovationTransitionMean h g := by
  change (∫ s, g (freshPairSeed h s) ∂(∑ b : PacketBits,
    ENNReal.ofReal (packetMass b) • Measure.dirac (packet b))) = _
  rw [integral_finsetSum_measure]
  · simp only [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (packetMass_nonneg _), smul_eq_mul]
    cases h <;> norm_num [PacketBits, biasInnovationTransitionMean, BiasInnovationSeed,
      Fintype.sum_prod_type, Fintype.sum_bool, packetMass, packet, freshPairSeed,
      biasInnovationTransitionWeight, biasSign] <;> ring
  · intro b _
    exact (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

/-- Given the original past, the full law of the next protected seed is
the same weighted three-bit law as in the high-dimensional transition. -/
theorem biasPairSeed_condMean_seedPast (t : ℤ) (g : BiasInnovationSeed → ℝ) :
    biasPathLaw[fun ω => g (biasPairSeed t ω) | seedPast 3 t] =ᵐ[biasPathLaw]
      fun ω => biasInnovationTransitionMean (biasPairSeed (t-1) ω).1 g := by
  let P := biasPathLaw
  let M := seedPast 3 t
  let A : Set (SeedPath 3) := {ω | (biasPairSeed (t-1) ω).1 = true}
  let f (h : Bool) (ω : SeedPath 3) := g (freshPairSeed h (ω t))
  let K (h : Bool) := biasInnovationTransitionMean h g
  have hA : MeasurableSet[M] A :=
    ((biasPairSeed_measurable_past t (t-1) (by omega)).fst (measurableSet_singleton true))
  let B := ∑ s : BiasInnovationSeed, |g s|
  have hfi (h : Bool) : Integrable (f h) P :=
    Integrable.of_bound ((measurable_of_countable (g ∘ freshPairSeed h)).comp
      (measurable_pi_apply t)).aestronglyMeasurable B <| Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact Finset.single_le_sum (fun s _ => abs_nonneg (g s)) (Finset.mem_univ (freshPairSeed h (ω t)))
  have hRec : (fun ω => g (biasPairSeed t ω)) =ᵐ[P] A.indicator (f true) + Aᶜ.indicator (f false) := by
    filter_upwards [biasPairSeed_recursion t] with ω hω
    rw [hω, Pi.add_apply]
    cases hb : (biasPairSeed (t-1) ω).1 <;> simp [A, f, hb]
  have hc (h : Bool) : P[f h | M] =ᵐ[P] fun _ => K h := by
    have hh := condExp_currentSeed biasSeedLaw t (g ∘ freshPairSeed h)
    simpa only [P, M, biasPathLaw, f, Function.comp_def, freshPairSeed_integral, K] using hh
  refine (condExp_congr_ae hRec).trans ?_
  have hAdd := condExp_add ((hfi true).indicator ((seedPast_le 3 t) _ hA))
    ((hfi false).indicator ((seedPast_le 3 t) _ hA.compl)) M
  refine hAdd.trans ?_
  filter_upwards [condExp_indicator (hfi true) hA, condExp_indicator (hfi false) hA.compl,
    hc true, hc false] with ω h1 h0 hm1 hm0
  rw [Pi.add_apply, h1, h0]
  cases hb : (biasPairSeed (t-1) ω).1 <;> simp [A, hb, hm1, hm0, K]

end
end PoetFormal.DCC
