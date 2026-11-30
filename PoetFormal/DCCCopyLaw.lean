import PoetFormal.DCCCopyPath
import Mathlib.Probability.UniformOn

/-! Independent resets, signs, and geometric copy lags with the parameter
domain of the stationary DCC submodel. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal

namespace PoetFormal.DCC

noncomputable section

abbrev CopyParameter := Set.Icc (1/8 : ℝ) (1/4 : ℝ)

def jumpMass (a : CopyParameter) : ℕ → ℝ
  | 0 => 1 - (a : ℝ) * (4/3)
  | k+1 => (a : ℝ) * (1/4)^k

theorem jumpMass_nonneg (a : CopyParameter) (k : ℕ) : 0 ≤ jumpMass a k := by
  have h₀ := a.2.1
  have h₁ := a.2.2
  cases k with
  | zero => change 0 ≤ 1 - (a : ℝ) * (4/3); linarith
  | succ k =>
    change 0 ≤ (a : ℝ) * (1/4)^k
    exact mul_nonneg (by linarith) (pow_nonneg (by norm_num) _)

private theorem jumpMass_hasSum (a : CopyParameter) : HasSum (jumpMass a) 1 := by
  have hg : HasSum (fun n : ℕ => (1/4 : ℝ)^n) (4/3) := by
    convert hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have ht := hg.mul_left (a : ℝ)
  have hts : Summable (fun n : ℕ => jumpMass a (n+1)) := ht.summable
  have hs := (summable_nat_add_iff 1).mp hts
  convert hs.hasSum using 1
  rw [hs.tsum_eq_zero_add, show (∑' n, jumpMass a (n+1)) = (a : ℝ)*(4/3) from ht.tsum_eq]
  simp [jumpMass]

def jumpMeasure (a : CopyParameter) : Measure ℕ :=
  Measure.sum fun k => ENNReal.ofReal (jumpMass a k) • Measure.dirac k

instance (a : CopyParameter) : IsProbabilityMeasure (jumpMeasure a) :=
  (jumpMass_hasSum a).isProbabilityMeasure_sum_dirac (jumpMass_nonneg a)

theorem jumpMeasure_singleton (a : CopyParameter) (k : ℕ) :
    jumpMeasure a {k} = ENNReal.ofReal (jumpMass a k) := by
  rw [jumpMeasure, Measure.sum_smul_dirac_singleton]

theorem jumpMeasure_positive (a : CopyParameter) :
    jumpMeasure a {k | 0 < k} = ENNReal.ofReal ((a : ℝ) * (4/3)) := by
  have he : {k : ℕ | 0 < k} = ({0} : Set ℕ)ᶜ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_singleton_iff]
    omega
  have h : 0 ≤ 1 - (a : ℝ)*(4/3) := jumpMass_nonneg a 0
  rw [he, measure_compl (measurableSet_singleton 0) (measure_ne_top _ _), jumpMeasure_singleton]
  change (jumpMeasure a) Set.univ - ENNReal.ofReal (1 - (a : ℝ)*(4/3)) = _
  rw [measure_univ, ← ENNReal.ofReal_one, ← ENNReal.ofReal_sub 1 h]
  congr 1
  simp

theorem jumpMeasure_tail (a : CopyParameter) (L : ℕ) :
    jumpMeasure a {k | L < k} = ENNReal.ofReal ((a : ℝ)*(4/3)*(1/4)^L) := by
  have he : {k : ℕ | L < k} = ⋃ k : ℕ, ({L + k + 1} : Set ℕ) := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_singleton_iff]
    constructor
    · intro h
      exact ⟨k-L-1, by omega⟩
    · rintro ⟨j,h⟩
      omega
  have hd : Pairwise (fun i j : ℕ => Disjoint ({L+i+1} : Set ℕ) {L+j+1}) := by
    intro i j hij
    simpa using hij
  rw [he, measure_iUnion hd (fun j => measurableSet_singleton (L+j+1))]
  simp_rw [jumpMeasure_singleton, jumpMass, pow_add, ← mul_assoc]
  have hg : HasSum (fun n : ℕ => (1/4 : ℝ)^n) (4/3) := by
    convert hasSum_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num) using 1
    norm_num
  have hs := hg.mul_left ((a : ℝ)*(1/4)^L)
  have hn (k : ℕ) : 0 ≤ ((a : ℝ)*(1/4)^L)*(1/4)^k := by
    have ha : 0 ≤ (a : ℝ) := by linarith [a.2.1]
    positivity
  rw [← ENNReal.ofReal_tsum_of_nonneg hn hs.summable, hs.tsum_eq]
  congr 1
  ring

def copySeedMeasure (N : ℕ) (a : CopyParameter) : Measure (CopySeed N) :=
  (jumpMeasure a).prod ((uniformOn (Set.univ : Set Bool)).prod (uniformOn (Set.univ : Set (SignState N))))

instance (N : ℕ) (a : CopyParameter) : IsProbabilityMeasure (copySeedMeasure N a) := by
  unfold copySeedMeasure
  infer_instance

private theorem seedMeasure_map_jump (N : ℕ) (a : CopyParameter) :
    (copySeedMeasure N a).map Prod.fst = jumpMeasure a := by
  rw [copySeedMeasure, Measure.map_fst_prod, measure_univ, one_smul]

theorem copySeedMeasure_jumpAtom (N : ℕ) (a : CopyParameter) (k : ℕ) :
    copySeedMeasure N a (jumpAtom N k) = ENNReal.ofReal ((a : ℝ)*(1/4)^k) := by
  change copySeedMeasure N a (Prod.fst ⁻¹' ({k+1} : Set ℕ)) = _
  rw [← Measure.map_apply measurable_fst (measurableSet_singleton (k+1)), seedMeasure_map_jump,
    jumpMeasure_singleton]
  rfl

theorem copySeedMeasure_continues (N : ℕ) (a : CopyParameter) :
    copySeedMeasure N a (continueEvent N) = ENNReal.ofReal ((a : ℝ)*(4/3)) := by
  change copySeedMeasure N a (Prod.fst ⁻¹' {k : ℕ | 0 < k}) = _
  have hm : MeasurableSet {k : ℕ | 0 < k} := (Set.to_countable _).measurableSet
  rw [← Measure.map_apply measurable_fst hm, seedMeasure_map_jump, jumpMeasure_positive]

theorem copySeedMeasure_tail (N : ℕ) (a : CopyParameter) (L : ℕ) :
    copySeedMeasure N a {z | L < z.1} = ENNReal.ofReal ((a : ℝ)*(4/3)*(1/4)^L) := by
  change copySeedMeasure N a (Prod.fst ⁻¹' {k : ℕ | L < k}) = _
  have hm : MeasurableSet {k : ℕ | L < k} := (Set.to_countable _).measurableSet
  rw [← Measure.map_apply measurable_fst hm, seedMeasure_map_jump, jumpMeasure_tail]

def stationaryCopyLaw (N : ℕ) (a : CopyParameter) : Measure (SeedPath N) :=
  IIDSourceProcess.law (copySeedMeasure N a)

instance (N : ℕ) (a : CopyParameter) : IsProbabilityMeasure (stationaryCopyLaw N a) := by
  unfold stationaryCopyLaw
  infer_instance

theorem stationaryCopyLaw_traceMiss (N : ℕ) (a : CopyParameter) (n : ℕ) (t : ℤ) :
    stationaryCopyLaw N a (traceMiss n t) ≤ (1/3 : ℝ≥0∞)^n := by
  refine (traceMiss_measure_le (copySeedMeasure N a) n t).trans ?_
  rw [copySeedMeasure_continues]
  have h : ENNReal.ofReal ((a : ℝ)*(4/3)) ≤ (1/3 : ℝ≥0∞) := by
    have hthird : ENNReal.ofReal (1/3 : ℝ) = (1/3 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
      norm_num
    rw [← hthird]
    exact ENNReal.ofReal_le_ofReal (by linarith [a.2.2])
  gcongr

theorem stationaryCopyLaw_aesolution (N : ℕ) (a : CopyParameter) :
    Mixing.IsStrictlyStationary (copyPath (N := N)) (stationaryCopyLaw N a) ∧
    ∀ᵐ ω ∂stationaryCopyLaw N a, ∀ t : ℤ,
      copyPath t ω = if (ω t).1 = 0 then (ω t).2.2 else
        copySign (ω t).2.1 (copyPath (t - (ω t).1) ω) := by
  refine ⟨copyPath_stationary (copySeedMeasure N a), ?_⟩
  have hp : copySeedMeasure N a (continueEvent N) < 1 := by
    rw [copySeedMeasure_continues, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr (by linarith [a.2.2])
  filter_upwards [traceSeeds_hits_ae (copySeedMeasure N a) hp] with ω hω
  exact copyPath_recursion ω hω

theorem stationaryCopyLaw_restart_disagreement {N : ℕ} (a : CopyParameter)
    {n L : ℕ} {t₀ t : ℤ} (ht : t₀ ≤ t - ((n*L : ℕ) : ℤ)) (base : CopySeed N) :
    stationaryCopyLaw N a {ω | copyPath t (restartBefore t₀ base ω) ≠ copyPath t ω} ≤
      (1/3 : ℝ≥0∞)^n + (n*L+1 : ℕ) * ENNReal.ofReal ((a : ℝ)*(4/3)*(1/4)^L) := by
  refine (restartBefore_disagreement_le (copySeedMeasure N a) ht base).trans ?_
  rw [copySeedMeasure_tail, copySeedMeasure_continues]
  have h : ENNReal.ofReal ((a : ℝ)*(4/3)) ≤ (1/3 : ℝ≥0∞) := by
    have hthird : ENNReal.ofReal (1/3 : ℝ) = (1/3 : ℝ≥0∞) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 3)]
      norm_num
    rw [← hthird]
    exact ENNReal.ofReal_le_ofReal (by linarith [a.2.2])
  gcongr

theorem stationaryCopyLaw_sample_restart_disagreement {N T : ℕ} (a : CopyParameter)
    {n L : ℕ} {t₀ : ℤ} (t : Fin T → ℤ) (ht : ∀ i, t₀ ≤ t i - ((n*L : ℕ) : ℤ))
    (base : CopySeed N) :
    stationaryCopyLaw N a
        {ω | (fun i => copyPath (t i) (restartBefore t₀ base ω)) ≠ (fun i => copyPath (t i) ω)} ≤
      T * ((1/3 : ℝ≥0∞)^n + (n*L+1 : ℕ) * ENNReal.ofReal ((a : ℝ)*(4/3)*(1/4)^L)) := by
  let E : Fin T → Set (SeedPath N) := fun i =>
    {ω | copyPath (t i) (restartBefore t₀ base ω) ≠ copyPath (t i) ω}
  have he : {ω | (fun i => copyPath (t i) (restartBefore t₀ base ω)) ≠
      (fun i => copyPath (t i) ω)} = ⋃ i, E i := by
    classical
    ext ω
    simp [E, funext_iff]
  rw [he]
  apply (measure_iUnion_fintype_le _ _).trans
  calc
    _ ≤ ∑ i : Fin T, ((1/3 : ℝ≥0∞)^n +
        (n*L+1 : ℕ) * ENNReal.ofReal ((a : ℝ)*(4/3)*(1/4)^L)) :=
      Finset.sum_le_sum fun i _ => stationaryCopyLaw_restart_disagreement a (ht i) base
    _ = _ := by simp [nsmul_eq_mul, mul_add]

end

end PoetFormal.DCC
