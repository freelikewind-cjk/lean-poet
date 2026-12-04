import PoetFormal.GoldbergAngularReference
import PoetFormal.GoldbergSignedLaw

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal RealInnerProductSpace

namespace PoetFormal.Goldberg
noncomputable section

/-- Both statistics in (23) are unchanged by reversing the sign of the
data-selected first eigenvector. -/
private theorem stats_signed_eq (k : ℕ) :
    (signedJoint k).map (directionStats k) =
      (white (PanelIndex (k+2))).map (panelStats (by omega : 0 < k+2) (trueDirection (k+2))) := by
  rw [signedJoint,pairLaw_map _ (pos_meas k) (neg_meas k) (directionStats_meas k)]
  let F := panelStats (by omega : 0 < k+2) (trueDirection (k+2))
  have hp : directionStats k ∘ positiveSample k = F := rfl
  have hn : directionStats k ∘ negativeSample k = F := by
    funext y
    let z := normalizedBudget (k+2)
    let b := trueDirection (k+2)
    let h := sampleDirection k y
    change (sampleGap k y,⟪-h,z⟫^2,⟪-h,z⟫ * ⟪b,-h⟫) =
      (sampleGap k y,⟪h,z⟫^2,⟪h,z⟫ * ⟪b,h⟫)
    simp
  rw [hp,hn,pairLaw_same]

/-- Derivation of the spectral law from the actual raw Gaussian observations. -/
theorem whiteSpectralLaw_of_six_le (k : ℕ) (hk : 6 ≤ k+2) : WhiteSpectralLaw k := by
  obtain ⟨U,q,hq,hqs,hu,hb⟩ := witness_frame k
  refine ⟨gapLaw k,inferInstance,q,hq,hqs,gapLaw_range k hk,?_⟩
  have hj : signedJoint k = (gapLaw k).prod (referenceSphere k) := by
    simpa only [signed_fst] using joint_sphere_product (signedJoint k) (referenceSphere k)
      (referenceSphere_invariant k) (signed_unit k) (referenceSphere_unit k) (signed_rotate k hk)
  let W := fun v : SphereSeed k => U (unitDirection (refVector k v))
  have hw : MeasurePreserving W (sphereLaw k) (referenceSphere k) := oriented_reference k U
  have hp := (MeasurePreserving.id (gapLaw k)).prod hw
  constructor
  · exact ((directionStats_meas k).comp (pos_meas k)).aemeasurable
  · calc
      _ = (signedJoint k).map (directionStats k) := (stats_signed_eq k).symm
      _ = ((gapLaw k).prod (referenceSphere k)).map (directionStats k) := by rw [hj]
      _ = ((gapLaw k).prod (sphereLaw k)).map (directionStats k ∘ Prod.map id W) := by
        rw [← Measure.map_map (directionStats_meas k) hp.measurable,hp.map_eq]
      _ = _ := by
        congr 1
        funext v
        exact reference_stats k U q hu hb v.1 v.2

theorem whiteSpectralLaw_seven : WhiteSpectralLaw 5 := whiteSpectralLaw_of_six_le 5 (by decide)

theorem gaussianCounterexample : GaussianCounterexample :=
  gaussianCounterexample_of_whiteSpectralLaw fun k hk => whiteSpectralLaw_of_six_le k hk.le

/-- Six observed days, seven stocks, the data-driven correction from the SIAM
paper, and its true one-factor Gaussian observation law. -/
theorem gaussianSecondMoment_seven : gaussianSecondMoment 7 (by decide) = ∞ :=
  gaussianSecondMoment_of_whiteSpectralLaw 5 whiteSpectralLaw_seven

/-- Conjecture (25) fails on an admissible model: even its p = 7 term is infinite. -/
theorem paper_bound_false : ¬ PaperBoundOnWitness :=
  refutes_paper_bound_of_whiteSpectralLaw_seven whiteSpectralLaw_seven

/-- The scale p is inside the expectation, exactly as in the journal's (25). -/
def scaledMeanSquare (p : ℕ) (hp : 0 < p) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((p:ℝ) * (sampleBias hp (trueDirection p) (returns p w))^2) ∂seedLaw

theorem scaledMeanSquare_eq (p : ℕ) (hp : 0 < p) :
    scaledMeanSquare p hp = (p:ℝ≥0∞) * gaussianSecondMoment p hp := by
  unfold scaledMeanSquare gaussianSecondMoment
  rw [← lintegral_const_mul' (p : ℝ≥0∞) _ (by finiteness)]
  apply lintegral_congr
  intro w
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg p), ENNReal.ofReal_natCast]

theorem manuscript25_supremum_infinite :
    (⨆ p : {n : ℕ // 0 < n}, scaledMeanSquare p.val p.property) = ∞ := by
  apply top_unique
  have h7 := le_iSup (fun p : {n : ℕ // 0 < n} => scaledMeanSquare p.val p.property) ⟨7,by decide⟩
  change scaledMeanSquare 7 _ ≤ _ at h7
  simpa only [scaledMeanSquare_eq,gaussianSecondMoment_seven,Nat.cast_ofNat,
    ENNReal.mul_top (by norm_num : (7:ℝ≥0∞) ≠ 0)] using h7

end
end PoetFormal.Goldberg
