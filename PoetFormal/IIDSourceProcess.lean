import PoetFormal.MixingProcess
import Mathlib.Probability.Independence.InfinitePi

/-! Integer-indexed iid paths: an instance tool, not a restriction on the
general POET source theorems. Stationarity includes repeated observation times. -/

open MeasureTheory ProbabilityTheory
namespace PoetFormal
noncomputable section

namespace IIDSourceProcess
variable {E : Type*} [MeasurableSpace E] (ν : Measure E) [IsProbabilityMeasure ν]

def law : Measure (ℤ → E) := Measure.infinitePi fun _ : ℤ => ν

instance : IsProbabilityMeasure (law ν) := by unfold law; infer_instance

theorem shift_law (k : ℤ) :
    (law ν).map (fun ω t => ω (t + k)) = law ν := by
  exact Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℤ => ν)
    (f := fun t : ℤ => t + k) (fun _ _ h => add_right_cancel h)

theorem stationary : Mixing.IsStrictlyStationary (fun t ω => ω t) (law ν) := by
  intro n t k
  have h := congrArg (Measure.map (fun ω (i : Fin n) => ω (t i))) (shift_law ν k)
  have hm : Measurable (fun (ω : ℤ → E) (i : Fin n) => ω (t i)) := by fun_prop
  have hs : Measurable (fun (ω : ℤ → E) t => ω (t + k)) := by fun_prop
  simpa only [Measure.map_map hm hs, Function.comp_def] using h

theorem independent : iIndepFun (fun t (ω : ℤ → E) => ω t) (law ν) :=
  iIndepFun_infinitePi (X := fun _ x => x) (by fun_prop)

theorem past_future_independent (n : ℕ) (hn : 0 < n) :
    Indep (Mixing.pastSigma (fun t (ω : ℤ → E) => ω t) 0)
      (Mixing.futureSigma (fun t (ω : ℤ → E) => ω t) n) (law ν) := by
  apply indep_iSup_of_disjoint (fun t => (measurable_pi_apply t).comap_le) (independent ν)
  rw [Set.disjoint_left]
  intro t ht hs
  simp only [Set.mem_Iic, Set.mem_Ici] at ht hs
  have : (0 : ℤ) < n := by exact_mod_cast hn
  omega

theorem mixing_zero (n : ℕ) (hn : 0 < n) :
    Mixing.alphaMixCoeff (law ν) (Mixing.pastSigma (fun t (ω : ℤ → E) => ω t) 0)
      (Mixing.futureSigma (fun t (ω : ℤ → E) => ω t) n) = 0 := by
  have hi := past_future_independent ν n hn
  unfold Mixing.alphaMixCoeff
  have he : {r : ℝ | ∃ A B : Set (ℤ → E),
      MeasurableSet[Mixing.pastSigma (fun t (ω : ℤ → E) => ω t) 0] A ∧
      MeasurableSet[Mixing.futureSigma (fun t (ω : ℤ → E) => ω t) n] B ∧
      r = |((law ν) (A ∩ B)).toReal - ((law ν) A).toReal * ((law ν) B).toReal|} = {0} := by
    ext r
    constructor
    · rintro ⟨A, B, hA, hB, rfl⟩
      rw [(hi.indepSet_of_measurableSet hA hB).measure_inter_eq_mul]
      simp
    · rintro rfl
      exact ⟨∅, ∅, @MeasurableSet.empty _ (Mixing.pastSigma (fun t (ω : ℤ → E) => ω t) 0),
        @MeasurableSet.empty _ (Mixing.futureSigma (fun t (ω : ℤ → E) => ω t) n), by simp⟩
  rw [he]
  simp

theorem eval_law (t : ℤ) : (law ν).map (fun ω => ω t) = ν :=
  Measure.infinitePi_map_eval (fun _ : ℤ => ν) t

end IIDSourceProcess
end
end PoetFormal
