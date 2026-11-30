import PoetFormal.DCCRankOneSOFAR
import PoetFormal.DCCBiasSampleGarch
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! A measurable global rank-one SOFAR fit for each finite panel. -/

open MeasureTheory
open scoped Matrix BigOperators

namespace PoetFormal.DCC

noncomputable section
private theorem loadingShrink_continuous {l : ℝ} (hl : 0 ≤ l) : Continuous (softThreshold l) := by
  have h : softThreshold l = fun z => max (z-l) 0-max (-z-l) 0 := by
    funext z
    unfold softThreshold
    split_ifs with hneg hpos
    · rw [max_eq_right (by linarith : z-l ≤ 0),max_eq_left (by linarith : 0 ≤ -z-l)]
      ring
    · rw [max_eq_left (by linarith : 0 ≤ z-l),max_eq_right (by linarith : -z-l ≤ 0),sub_zero]
    · rw [max_eq_right (by linarith [le_of_not_gt hpos] : z-l ≤ 0),
        max_eq_right (by linarith [le_of_not_gt hneg] : -z-l ≤ 0),sub_zero]
  rw [h]
  fun_prop

private theorem scoreSet_compact (T : ℕ) : IsCompact {f : Fin T → ℝ | rankOneScoreNormalized f} := by
  let a := Real.sqrt (T : ℝ)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc : Continuous (fun f : Fin T → ℝ => ∑ i, (f i)^2) := continuous_finsetSum _ fun i _ =>
    (continuous_apply i).pow 2
  have hClosed : IsClosed {f : Fin T → ℝ | rankOneScoreNormalized f} := isClosed_eq hc continuous_const
  have hBox : IsCompact (Set.Icc (fun _ : Fin T => -a) (fun _ : Fin T => a)) := isCompact_Icc
  refine hBox.of_isClosed_subset hClosed ?_
  intro f hf
  have hS : (∑ j, (f j)^2) = T := hf
  have hb (j : Fin T) : |f j| ≤ a := by
    apply (sq_le_sq₀ (abs_nonneg _) ha).mp
    rw [sq_abs,show a^2 = (T : ℝ) from Real.sq_sqrt (Nat.cast_nonneg _),← hS]
    exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
  exact ⟨fun j => (abs_le.mp (hb j)).1,fun j => (abs_le.mp (hb j)).2⟩

set_option maxHeartbeats 500000 in
/-- The normalized finite score space is compact. Profiling the exact
SOFAR loss by its soft-thresholded loading yields a measurable global
minimizer for every input matrix and every nonnegative fixed penalty. -/
theorem exists_measurable_rankOneSofarFit (T N : ℕ) {η : ℝ} (hη : 0 ≤ η) :
    ∃ (b : Matrix (Fin T) (Fin N) ℝ → (Fin N → ℝ)) (f : Matrix (Fin T) (Fin N) ℝ → (Fin T → ℝ)),
      Measurable b ∧ Measurable f ∧ ∀ U, IsRankOneSofarMin U η (b U) (f U) := by
  by_cases hT : T = 0
  · subst T
    refine ⟨fun _ => 0,fun _ => 0,measurable_const,measurable_const,fun U => ?_⟩
    refine ⟨by simp [rankOneScoreNormalized],fun b f _ => ?_⟩
    have hRight : 0 ≤ ∑ i : Fin N, η*|b i| := Finset.sum_nonneg fun i _ => mul_nonneg hη (abs_nonneg _)
    simpa [rankOneSofarLoss] using hRight
  let S := {f : Fin T → ℝ | rankOneScoreNormalized f}
  let : CompactSpace S := isCompact_iff_compactSpace.mp (scoreSet_compact T)
  let : Nonempty S := ⟨⟨fun _ => 1,by simp [S,rankOneScoreNormalized]⟩⟩
  let M := Matrix (Fin T) (Fin N) ℝ
  let J (U : M) (g : S) := rankOneSofarLoss U η (rankOneSofarLoading U η g.val) g.val
  have hu (t : Fin T) (i : Fin N) : Continuous (fun a : M × S => a.1 t i) :=
    continuous_fst.matrix_elem t i
  have hg (t : Fin T) : Continuous (fun a : M × S => a.2.val t) :=
    (continuous_apply t).comp (continuous_subtype_val.comp continuous_snd)
  have hb (i : Fin N) : Continuous (fun a : M × S => rankOneSofarLoading a.1 η a.2.val i) :=
    (loadingShrink_continuous (div_nonneg hη (Nat.cast_nonneg _))).comp
      ((continuous_finsetSum _ fun t _ => (hg t).mul (hu t i)).div_const _)
  have hJ : Continuous (fun a : M × S => J a.1 a.2) := by
    unfold J rankOneSofarLoss
    exact continuous_finsetSum _ fun i _ => (continuous_finsetSum _ fun t _ =>
      (((hu t i).sub ((hg t).mul (hb i))).pow 2).div_const 2).add (continuous_const.mul (hb i).abs)
  obtain ⟨s,hs,hMin⟩ := exists_measurable_compactMinimizer (K := ↥S) (Ω := M) J
    (fun U => Continuous.uncurry_left (f := J) U hJ)
    (fun v => (Continuous.uncurry_right (f := J) v hJ).measurable)
  let b (U : M) := rankOneSofarLoading U η (s U).val
  have hs' : Measurable (fun U : M => (U,s U)) := measurable_id.prodMk hs
  have hB : Measurable b := Measurable.of_eval fun i => by
    have hh := (hb i).measurable.comp hs'
    simpa only [b,Function.comp_def] using hh
  refine ⟨b,fun U => (s U).val,hB,measurable_subtype_coe.comp hs,fun U => ?_⟩
  refine ⟨(s U).property,fun b' g hg' => ?_⟩
  have hL := rankOneSofar_loading_gap (Nat.pos_of_ne_zero hT) U hη b' g hg'
  have hP : 0 ≤ (T : ℝ)/2*∑ i, (b' i-rankOneSofarLoading U η g i)^2 := by positivity
  exact (hMin U ⟨g,hg'⟩).trans (by change rankOneSofarLoss U η (rankOneSofarLoading U η g) g ≤ _; linarith only [hL,hP])

end
end PoetFormal.DCC
