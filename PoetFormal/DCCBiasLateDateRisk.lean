import PoetFormal.DCCBiasRefitProbability

/-! A separating sample window yields a marginal error bound at a
deterministic date, even when the parameter estimates use that window. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix Matrix.Norms.L2Operator BigOperators

namespace PoetFormal.DCC

noncomputable section

/-- At least one deterministic evaluation date in any prescribed window
of fixed length has an error probability bounded from below. -/
theorem biasDccRefit_full_simplex_some_date_risk_under_map
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (path : Ω → SeedPath 3) (hLaw : MeasurePreserving path μ biasPathLaw)
    (fit : Ω → DCCInputs 2) (F : Ω → ℕ → Matrix (Fin 2) (Fin 2) ℝ) (bad : Set Ω)
    {len warmup : ℕ} (hlen : 0 < len)
    {δ ε gap : ℝ} (hSmall : 6*(999999/1000000 : ℝ)^len+δ ≤ 1/160000000)
    (hGap : ε+gap ≤ 1/4000)
    (hFit : ∀ ω ∉ bad, let d := fit ω; 0 ≤ d.a ∧ 0 ≤ d.b ∧ d.a+d.b ≤ 1 ∧
      ‖d.target-biasDccTarget (425/3208)‖ ≤ δ ∧ ‖d.initial‖ ≤ 3 ∧
      (∀ i, (1/25 : ℝ) ≤ d.initial i i) ∧ (∀ t, d.shock t = biasShockPath t (path ω)))
    (hClose : ∀ ω ∉ bad, ∀ t : ℕ, warmup < t → t ≤ warmup+biasPairedRunStart len 1 →
      ‖F ω t-conditionalCovariance (fun _ => 1) (rawState (fit ω) t)‖ ≤ ε) :
    ∃ t : ℕ, warmup < t ∧ t ≤ warmup+biasPairedRunStart len 1 ∧
      ((biasPairedRunProbability len).toReal-μ.real bad)/(biasPairedRunStart len 1 : ℝ) ≤
        μ.real {ω | gap ≤ ‖F ω t-biasTrueCovariance t (path ω)‖} := by
  let K := biasPairedRunStart len 1
  let G := {ω : Ω | ∀ t : ℕ, warmup < t → t ≤ warmup+K →
    ‖F ω t-biasTrueCovariance t (path ω)‖ < gap}
  let E (i : Fin K) := {ω : Ω | gap ≤
    ‖F ω (warmup+i.val+1)-biasTrueCovariance (warmup+i.val+1 : ℕ) (path ω)‖}
  let p := (biasPairedRunProbability len).toReal
  have hK : 0 < K := by simp [K, biasPairedRunStart]
  have hKr : 0 < (K : ℝ) := by exact_mod_cast hK
  have hG : μ.real G ≤ 1-p+μ.real bad := by
    have h := biasDccRefit_full_simplex_accuracy_bound_under_map μ path hLaw fit F bad hlen
      (show warmup+biasPairedRunStart len 1 ≤ warmup+K from le_rfl) hSmall hGap hFit hClose
    rwa [pow_one, ENNReal.toReal_sub_of_le (biasPairedRunProbability_le_one _)
      (by simp : (1 : ℝ≥0∞) ≠ ∞), ENNReal.toReal_one] at h
  have hCover : G ∪ (⋃ i, E i) = Set.univ := by
    ext ω
    simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hω : ω ∈ G
    · exact Or.inl hω
    refine Or.inr (Set.mem_iUnion.2 ?_)
    have hn : ¬ ∀ t : ℕ, warmup < t → t ≤ warmup+K →
        ‖F ω t-biasTrueCovariance t (path ω)‖ < gap := hω
    push Not at hn
    obtain ⟨t,ht₀,ht₁,he⟩ := hn
    let i : Fin K := ⟨t-warmup-1, by omega⟩
    have ht : warmup+i.val+1 = t := by dsimp [i]; omega
    exact ⟨i, by simpa only [E, Set.mem_ofPred_eq, ht] using he⟩
  have hUnion := measureReal_union_le (μ := μ) G (⋃ i, E i)
  rw [hCover, probReal_univ] at hUnion
  have hSum : p-μ.real bad ≤ ∑ i, μ.real (E i) := by
    linarith only [hG,hUnion,measureReal_iUnion_fintype_le (μ := μ) E]
  let r := (p-μ.real bad)/(K : ℝ)
  have hAvg : ∃ i : Fin K, r ≤ μ.real (E i) := by
    by_contra! h
    let i₀ : Fin K := ⟨0,hK⟩
    have hLt : (∑ i, μ.real (E i)) < ∑ _i : Fin K, r :=
      Finset.sum_lt_sum (fun i _ => (h i).le) ⟨i₀, Finset.mem_univ _, h i₀⟩
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hLt
    have hr : (K : ℝ)*r = p-μ.real bad := by unfold r; field_simp
    rw [hr] at hLt
    exact (not_lt_of_ge hSum) hLt
  obtain ⟨i,hi⟩ := hAvg
  exact ⟨warmup+i.val+1,by omega,by have h := i.isLt; omega,hi⟩

end
end PoetFormal.DCC
