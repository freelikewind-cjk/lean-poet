import PoetFormal.IIDSourceProcess
import PoetFormal.TernaryPairLaw

/-! One common factor and independent residual coordinates, all generated on
one integer-time path space. The observed coordinates will share the factor. -/

open MeasureTheory ProbabilityTheory
open scoped BigOperators
namespace PoetFormal.TernaryFactorProcess
noncomputable section

abbrev State (p : ℕ) := Fin 8 × TernaryVectorLaw.Vector p
abbrev Path (p : ℕ) := ℤ → State p
def stateLaw (p : ℕ) : Measure (State p) := TernarySourceLaw.law.prod (TernaryVectorLaw.law p)
instance (p : ℕ) : IsProbabilityMeasure (stateLaw p) := by unfold stateLaw; infer_instance
def law (p : ℕ) : Measure (Path p) := IIDSourceProcess.law (stateLaw p)
instance (p : ℕ) : IsProbabilityMeasure (law p) := by unfold law; infer_instance

def process (p : ℕ) (t : ℤ) (ω : Path p) : State p := ω t
def factor (p : ℕ) (_ : Fin 1) (x : State p) : ℝ := TernarySourceLaw.value x.1
def residual (p : ℕ) (i : Fin p) (x : State p) : ℝ := TernaryVectorLaw.value i x.2

theorem stationary (p : ℕ) : Mixing.IsStrictlyStationary (process p) (law p) :=
  IIDSourceProcess.stationary (stateLaw p)

theorem mixing_zero (p n : ℕ) (hn : 0 < n) :
    Mixing.alphaMixCoeff (law p) (Mixing.pastSigma (process p) 0)
      (Mixing.futureSigma (process p) n) = 0 := IIDSourceProcess.mixing_zero (stateLaw p) n hn

theorem row_preserving (p : ℕ) (t : ℤ) :
    MeasurePreserving (process p t) (law p) (stateLaw p) :=
  measurePreserving_eval_infinitePi (fun _ : ℤ => stateLaw p) t

theorem residual_row_preserving (p : ℕ) (t : ℤ) :
    MeasurePreserving (fun ω : Path p => (ω t).2) (law p) (TernaryVectorLaw.law p) :=
  measurePreserving_snd.comp (row_preserving p t)

theorem factor_preserving (p : ℕ) (t : ℤ) :
    MeasurePreserving (fun ω : Path p => (ω t).1) (law p) TernarySourceLaw.law :=
  measurePreserving_fst.comp (row_preserving p t)

theorem integral_marginal {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Finite A] [MeasurableSingletonClass A] {μ : Measure Ω} {ν : Measure A}
    {f : Ω → A} (hf : MeasurePreserving f μ ν) (g : A → ℝ) :
    (∫ ω, g (f ω) ∂μ) = ∫ a, g a ∂ν := by
  rw [← hf.map_eq]
  exact (integral_map hf.measurable.aemeasurable
    (measurable_of_countable g).aestronglyMeasurable).symm

theorem factor_mean (p : ℕ) (t : ℤ) (k : Fin 1) :
    (∫ ω, factor p k (process p t ω) ∂law p) = 0 :=
  (integral_marginal (factor_preserving p t) TernarySourceLaw.value).trans TernarySourceLaw.mean_zero

theorem residual_mean (p : ℕ) (t : ℤ) (i : Fin p) :
    (∫ ω, residual p i (process p t ω) ∂law p) = 0 :=
  (integral_marginal (residual_row_preserving p t) (TernaryVectorLaw.value i)).trans
    (TernaryVectorLaw.mean_zero p i)

theorem factor_second (p : ℕ) (t : ℤ) (k l : Fin 1) :
    (∫ ω, factor p k (process p t ω) * factor p l (process p t ω) ∂law p) =
      if k = l then 1 else 0 := by
  have he : k = l := Subsingleton.elim _ _
  rw [ite_eq_left he]
  have h := (integral_marginal (factor_preserving p t)
    (fun a => TernarySourceLaw.value a ^ 2)).trans TernarySourceLaw.second_moment
  simpa only [factor, process, pow_two] using h

theorem residual_second (p : ℕ) (t : ℤ) (i j : Fin p) :
    (∫ ω, residual p i (process p t ω) * residual p j (process p t ω) ∂law p) =
      if i = j then 1 else 0 :=
  (integral_marginal (residual_row_preserving p t)
    (fun x => TernaryVectorLaw.value i x * TernaryVectorLaw.value j x)).trans
      (TernaryVectorLaw.covariance p i j)

theorem factor_residual_second (p : ℕ) (t : ℤ) (k : Fin 1) (i : Fin p) :
    (∫ ω, factor p k (process p t ω) * residual p i (process p t ω) ∂law p) = 0 := by
  rw [integral_marginal (row_preserving p t)
    (fun x => factor p k x * residual p i x)]
  change (∫ x, TernarySourceLaw.value x.1 * TernaryVectorLaw.value i x.2
    ∂TernarySourceLaw.law.prod (TernaryVectorLaw.law p)) = 0
  rw [integral_prod_mul TernarySourceLaw.value (TernaryVectorLaw.value i),
    TernarySourceLaw.mean_zero, zero_mul]

theorem factor_tail (p : ℕ) (t : ℤ) (k : Fin 1) (z : ℝ) (hz : 0 < z) :
    (law p) {ω | z < |factor p k (process p t ω)|} ≤
      ENNReal.ofReal (Real.exp (-(z / 4) ^ (1 : ℝ))) := by
  have hm := factor_preserving p t
  have he := congrArg (fun ν : Measure (Fin 8) => ν {a | z < |TernarySourceLaw.value a|}) hm.map_eq
  rw [Measure.map_apply hm.measurable (Set.to_countable _ |>.measurableSet)] at he
  exact he.trans_le (TernarySourceLaw.tail_bound z hz)

theorem residual_tail (p : ℕ) (t : ℤ) (i : Fin p) (z : ℝ) (hz : 0 < z) :
    (law p) {ω | z < |residual p i (process p t ω)|} ≤
      ENNReal.ofReal (Real.exp (-(z / 4) ^ (1 : ℝ))) := by
  have hm := residual_row_preserving p t
  have he := congrArg (fun ν : Measure (TernaryVectorLaw.Vector p) =>
    ν {x | z < |TernaryVectorLaw.value i x|}) hm.map_eq
  rw [Measure.map_apply hm.measurable (Set.to_countable _ |>.measurableSet)] at he
  exact he.trans_le (TernaryVectorLaw.coordinate_tail p i z hz)

theorem residual_product_variance (p : ℕ) (t : ℤ) (i j : Fin p) :
    variance (fun ω => residual p i (process p t ω) * residual p j (process p t ω)) (law p) =
      if i = j then 3 else 1 := by
  have hm : Measurable (fun ω => residual p i (process p t ω) * residual p j (process p t ω)) :=
    ((measurable_of_countable (residual p i)).comp (row_preserving p t).measurable).mul
      ((measurable_of_countable (residual p j)).comp (row_preserving p t).measurable)
  rw [variance_eq_integral hm.aemeasurable, residual_second]
  dsimp only [residual, process]
  rw [integral_marginal (residual_row_preserving p t)
    (fun x => (TernaryVectorLaw.value i x * TernaryVectorLaw.value j x - (if i = j then 1 else 0)) ^ 2)]
  rw [← TernaryVectorLaw.covariance p i j, ← variance_eq_integral (measurable_of_countable _).aemeasurable]
  exact TernaryVectorLaw.product_variance p i j

theorem residual_pair_preserving (p : ℕ) (s t : ℤ) (hst : s ≠ t) :
    MeasurePreserving (fun ω : Path p => ((ω s).2, (ω t).2)) (law p)
      ((TernaryVectorLaw.law p).prod (TernaryVectorLaw.law p)) := by
  have hi : IndepFun (fun ω : Path p => (ω s).2) (fun ω => (ω t).2) (law p) :=
    ((IIDSourceProcess.independent (stateLaw p)).indepFun hst).comp
      (φ := Prod.snd) (ψ := Prod.snd) measurable_snd measurable_snd
  refine ⟨by fun_prop, ?_⟩
  rw [hi.map_prod_eq_prod_map_map (residual_row_preserving p s).measurable.aemeasurable
      (residual_row_preserving p t).measurable.aemeasurable,
    (residual_row_preserving p s).map_eq, (residual_row_preserving p t).map_eq]

theorem residual_cross_time_second (p : ℕ) (s t : ℤ) (hst : s ≠ t) (i : Fin p) :
    (∫ ω, residual p i (process p s ω) * residual p i (process p t ω) ∂law p) = 0 := by
  dsimp only [residual, process]
  rw [integral_marginal (residual_pair_preserving p s t hst)
    (fun x => TernaryVectorLaw.value i x.1 * TernaryVectorLaw.value i x.2)]
  rw [integral_prod_mul (TernaryVectorLaw.value i) (TernaryVectorLaw.value i),
    TernaryVectorLaw.mean_zero, zero_mul]

end
end PoetFormal.TernaryFactorProcess
