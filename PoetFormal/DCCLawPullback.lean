import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.MeasureTheory.Measure.Real

/-! A residual-process law can be kept fixed when additional observed
factors or estimator randomness are added to the sample space. -/

open MeasureTheory Filter
open scoped Topology ENNReal

namespace PoetFormal.DCC

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {μ : Measure Ω} {ν : Measure X} {path : Ω → X}

theorem measureReal_preimage_le [IsFiniteMeasure ν] (hLaw : MeasurePreserving path μ ν)
    (s : Set X) : μ.real (path ⁻¹' s) ≤ ν.real s :=
  ENNReal.toReal_mono (measure_ne_top _ _) (hLaw.measure_preimage_le s)

theorem measureReal_preimage_tendsto_zero [IsFiniteMeasure ν]
    (hLaw : MeasurePreserving path μ ν) (events : ℕ → Set X)
    (h : Tendsto (fun n => ν.real (events n)) atTop (𝓝 0)) :
    Tendsto (fun n => μ.real (path ⁻¹' events n)) atTop (𝓝 0) :=
  squeeze_zero' (Eventually.of_forall fun _ => measureReal_nonneg)
    (Eventually.of_forall fun n => measureReal_preimage_le hLaw (events n)) h

theorem tendstoInMeasure_pullback_zero [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {E : Type*} [SeminormedAddCommGroup E] (hLaw : MeasurePreserving path μ ν)
    (x : ℕ → X → E) (h : TendstoInMeasure ν x atTop (fun _ => 0)) :
    TendstoInMeasure μ (fun n ω => x n (path ω)) atTop (fun _ => 0) := by
  refine tendstoInMeasure_iff_measureReal_norm.mpr fun ε hε => ?_
  exact measureReal_preimage_tendsto_zero hLaw (fun n => {z | ε ≤ ‖x n z-0‖})
    (tendstoInMeasure_iff_measureReal_norm.mp h ε hε)

end PoetFormal.DCC
