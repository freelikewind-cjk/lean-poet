import PoetFormal.DCCIdentifiableFactorPanel
import PoetFormal.DCCRankSelectedOpenRefit
import PoetFormal.DCCAuxInnovationVariation
import PoetFormal.DCCFixedTerminalReference

/-! Actual rank, SOFAR and protected residuals on the coupled DCC noise
path, with independent identifiable observed and weak latent factors. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology MeasureTheory Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

abbrev IdentifiableNoiseSource (d : ℕ) := SeedPath 3 × (ℕ → FullBiasCompactState d)
abbrev IdentifiableFullPanelPath (d : ℕ) := IdentifiableMixedPath (IdentifiableNoiseSource d)
abbrev identifiableFullPanelLaw (d : ℕ) := identifiableMixedLaw (fullBiasCoupledPathLaw d)

theorem identifiableFullPanel_noiseLaw (d : ℕ) :
    MeasurePreserving (fun w : IdentifiableFullPanelPath d => w.1.1.1)
      (identifiableFullPanelLaw d) (fullBiasCoupledPathLaw d) :=
  identifiableMixedNoise_measurePreserving _

theorem identifiableFullPanel_seedLaw (d : ℕ) :
    MeasurePreserving (fun w : IdentifiableFullPanelPath d => w.1.1.1.1)
      (identifiableFullPanelLaw d) biasPathLaw :=
  (fullBiasCoupledPathLaw_fst d).comp (identifiableFullPanel_noiseLaw d)

theorem identifiableFullPanel_stateLaw (d : ℕ) :
    MeasurePreserving (fun w : IdentifiableFullPanelPath d => w.1.1.1.2)
      (identifiableFullPanelLaw d) (fullBiasPathLaw d) :=
  (fullBiasCoupledPathLaw_snd d).comp (identifiableFullPanel_noiseLaw d)

theorem identifiableFullPanel_pairShocks (d : ℕ) :
    ∀ᵐ w ∂identifiableFullPanelLaw d, ∀ (n : ℕ) (i : Fin 2),
      fullBiasCompactShock (w.1.1.1.2 n) (Sum.inl i) = biasShockPath (n : ℤ) w.1.1.1.1 i :=
  (identifiableFullPanel_noiseLaw d).quasiMeasurePreserving.ae (fullBiasCoupledPathLaw_pairShocks d)

def identifiableFullLatentLoading (d m : ℕ) (j : Fin (2+d)) : ℝ :=
  (32*fullBiasMixedNoiseBound)*fullBiasSparseLatentLoading d m j

theorem identifiableFullLatentLoading_energy {d m : ℕ} (hm : m ≤ d) :
    (∑ j, (identifiableFullLatentLoading d m j)^2) = (32*fullBiasMixedNoiseBound)^2*(m : ℝ) := by
  simp only [identifiableFullLatentLoading, mul_pow, ← Finset.mul_sum, fullBiasSparseLatentLoading_energy hm]

theorem identifiableFullLatentLoading_protected (d m : ℕ) (i : Fin 2) :
    identifiableFullLatentLoading d m (fullBiasProtectedRows d i) = 0 := by
  simp [identifiableFullLatentLoading, fullBiasProtectedRows, fullBiasSparseLatentLoading]

theorem identifiableFullLatentLoading_aux {d m : ℕ} (i : Fin d) (hi : m ≤ i.val) :
    identifiableFullLatentLoading d m (finSumFinEquiv (Sum.inr i)) = 0 := by
  simp [identifiableFullLatentLoading, fullBiasSparseLatentLoading, not_lt.mpr hi]

def identifiableFullPanelOLS {d T : ℕ} (m : ℕ) (A : Fin (2+d) → ℝ) (w : IdentifiableFullPanelPath d) :
    Matrix (Fin T) (Fin (2+d)) ℝ :=
  factorRawOLSResidual (identifiableMixedPanel (fullBiasMixedNoisePanel T) A (identifiableFullLatentLoading d m) w)
    (identifiablePanelObserved w)

def identifiableFullPanelExtracted {d T : ℕ} (m : ℕ) (A g : Fin (2+d) → ℝ)
    (f : Fin T → ℝ) (w : IdentifiableFullPanelPath d) (t : Fin T) (j : Fin (2+d)) : ℝ :=
  identifiableFullPanelOLS m A w t j-f t*g j

theorem fullNoise_abs {d T : ℕ} (w : IdentifiableNoiseSource d) (t : Fin T) (i : Fin (2+d)) :
    |fullBiasMixedNoisePanel T w t i| ≤ fullBiasMixedNoiseBound :=
  fullBiasMixedNoisePanel_abs_le ((w, fun _ => false), fun _ => false) t i

theorem fullNoise_measurable {d T : ℕ} (t : Fin T) (i : Fin (2+d)) :
    Measurable (fun w : IdentifiableNoiseSource d => fullBiasMixedNoisePanel T w t i) := by
  unfold fullBiasMixedNoisePanel
  rw [show (fun w : IdentifiableNoiseSource d => (Matrix.of _ : Matrix (Fin T) (Fin (2+d)) ℝ) t i) =
    (fun w => match (finSumFinEquiv.symm i : Fin 2 ⊕ Fin d) with
      | Sum.inl j => biasVaryingReturn ((t.val : ℤ)+1) w.1 j
      | Sum.inr j => fullBiasCompactShock (w.2 (t.val+1)) (Sum.inr j)) from rfl]
  cases finSumFinEquiv.symm i with
  | inl j => exact ((measurable_pi_apply j).comp (biasVaryingReturn_measurable _)).comp measurable_fst
  | inr j => exact ((fullBiasCompactShock_continuous (Sum.inr j)).measurable.comp
      (measurable_pi_apply (X := fun _ : ℕ => FullBiasCompactState d) (t.val+1))).comp measurable_snd

private theorem fullNoise_gram_tail {d T : ℕ} (hT : 0 < T) :
    (fullBiasCoupledPathLaw d).real {w | (12 : ℝ) < ‖dccColumnGram (fullBiasMixedNoisePanel T w)‖} ≤
      (d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ) := by
  let A := {z : ℕ → FullBiasCompactState d | (1:ℝ) ≤
    ‖dccColumnGram (fullBiasStandardizedPanel T z)-fullBiasPopulationGram d‖}
  have hSub : {w : IdentifiableNoiseSource d | (12:ℝ) < ‖dccColumnGram (fullBiasMixedNoisePanel T w)‖}
      ⊆ Prod.snd ⁻¹' A := by
    intro w hw
    by_contra hz
    exact (not_lt_of_ge (fullBiasMixedNoisePanel_gram_norm_le hT w (lt_of_not_ge hz).le)) hw
  have hmap := Measure.le_map_apply (μ := fullBiasCoupledPathLaw d) measurable_snd.aemeasurable A
  rw [(fullBiasCoupledPathLaw_snd d).map_eq] at hmap
  have hP : (fullBiasCoupledPathLaw d).real (Prod.snd ⁻¹' A) ≤ (fullBiasPathLaw d).real A :=
    ENNReal.toReal_mono (measure_ne_top _ _) hmap
  exact (measureReal_mono hSub (measure_ne_top _ _)).trans (hP.trans (by
    simpa only [one_pow, div_one] using fullBiasStandardizedGram_opNorm_tail (d := d) hT (ε := 1) (by norm_num)))

/-- Data-driven edge rank is one and every selected rank-one solution
keeps a genuine latent loading except on this explicit event. -/
theorem identifiableFullPanel_rank_sofar_tail {d T m : ℕ} (hNT : 2+d ≤ T) (hT : 6 ≤ T)
    (hm : 0 < m) (hmd : m ≤ d)
    (hEnergy : 100*(dccRankOneDominance*12) ≤ (32*fullBiasMixedNoiseBound)^2*(m : ℝ))
    (A : Fin (2+d) → ℝ) (g : IdentifiableFullPanelPath d → Fin (2+d) → ℝ)
    (f : IdentifiableFullPanelPath d → Fin T → ℝ)
    (hMin : ∀ w, IsRankOneSofarMin (identifiableFullPanelOLS m A w) ((T:ℝ)*fullBiasMixedNoiseBound) (g w) (f w)) :
    (identifiableFullPanelLaw d).real {w |
      (∃ n, dccEdgeIterations (identifiableFullPanelOLS (T := T) m A w) 2 (n+1) ≠ some 1) ∨ g w = 0} ≤
      (d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ)+524288/(T : ℝ) := by
  have ht : 0 < T := by omega
  let P := identifiableFullPanelLaw d
  let BadRank := {w | ∃ n, dccEdgeIterations (identifiableFullPanelOLS (T := T) m A w) 2 (n+1) ≠ some 1}
  let Over := {w : IdentifiableFullPanelPath d | (1/2 : ℝ) ≤
    |dccScoreOverlap (factorNormalizedScore (identifiablePanelObserved (T := T) w))
      (factorNormalizedScore (identifiablePanelLatent w.1))|}
  have hRank : P.real BadRank ≤ (d+2 : ℝ)^2*fullBiasSampleGramConstant/(T : ℝ)+262144/(T : ℝ) := by
    have h := identifiableMixedPanel_rank_tail (fullBiasCoupledPathLaw d) hNT hT (fullBiasMixedNoisePanel T) A
      (identifiableFullLatentLoading d m) 12 (by rwa [identifiableFullLatentLoading_energy hmd])
    exact h.trans (add_le_add (fullNoise_gram_tail ht) le_rfl)
  have hOver : P.real Over ≤ 262144/(T : ℝ) := identifiableMixedPanel_overlap_tail (fullBiasCoupledPathLaw d) ht
  let j : Fin d := ⟨0, by omega⟩
  let i : Fin (2+d) := finSumFinEquiv (Sum.inr j)
  have hB : 32*fullBiasMixedNoiseBound ≤ identifiableFullLatentLoading d m i := by
    have hj : j.val < m := hm
    simp [i,identifiableFullLatentLoading,fullBiasSparseLatentLoading,hj]
  refine (measureReal_mono (s₂ := BadRank ∪ Over) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans ((add_le_add hRank hOver).trans_eq (by ring)))
  rintro w (h | h)
  · exact Or.inl h
  · apply Or.inr
    by_contra hO
    exact identifiableMixedPanel_sofar_nonzero ht (fullBiasMixedNoisePanel T) A (identifiableFullLatentLoading d m)
      i _ fullBiasMixedNoiseBound_pos (fun z t => fullNoise_abs z t i) hB w (lt_of_not_ge hO).le (hMin w) h

theorem identifiableFullPanel_rank_sofar_tendsto (d m : ℕ → ℕ) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → ℝ)
    (f : ∀ n, IdentifiableFullPanelPath (d n) → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n:ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w))
    (hDim : ∀ᶠ n in atTop, 2+d n ≤ n ∧ 0 < m n ∧ m n ≤ d n ∧
      100*(dccRankOneDominance*12) ≤ (32*fullBiasMixedNoiseBound)^2*(m n : ℝ))
    (hOrder : Tendsto (fun n => (d n+2 : ℝ)^2/(n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => (identifiableFullPanelLaw (d n)).real {w |
      (∃ j, dccEdgeIterations (identifiableFullPanelOLS (T := n) (m n) (A n) w) 2 (j+1) ≠ some 1) ∨ g n w = 0})
      atTop (𝓝 0) := by
  have h0 := hOrder.mul_const fullBiasSampleGramConstant
  simp only [zero_mul] at h0
  have hRate := h0.add (tendsto_const_div_atTop_nhds_zero_nat (524288:ℝ))
  simp only [zero_add] at hRate
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hRate
  filter_upwards [hDim, eventually_ge_atTop 6] with n hn ht
  exact (identifiableFullPanel_rank_sofar_tail hn.1 ht hn.2.1 hn.2.2.1 hn.2.2.2
    (A n) (g n) (f n) (hMin n)).trans_eq (by ring)

private theorem fullPanel_rows_tail {d T m k : ℕ} (hT : 0 < T) (row : Fin k → Fin (2+d))
    (hr : ∀ l, identifiableFullLatentLoading d m (row l) = 0) (A : Fin (2+d) → ℝ)
    (g : IdentifiableFullPanelPath d → Fin (2+d) → ℝ) (f : IdentifiableFullPanelPath d → Fin T → ℝ)
    (hMin : ∀ w, IsRankOneSofarMin (identifiableFullPanelOLS m A w) ((T:ℝ)*fullBiasMixedNoiseBound) (g w) (f w))
    (δ : ℝ) (hδ : 0 < δ) :
    (identifiableFullPanelLaw d).real {w | ∃ (l : Fin k) (j : Fin T), δ ≤
      |identifiableFullPanelExtracted m A (g w) (f w) w j (row l)-fullBiasMixedNoisePanel T w.1.1.1 j (row l)|} ≤
      (k:ℝ)*((100*fullBiasMixedNoiseBound)^2/((T:ℝ)*(δ/2)^2)) := by
  let P := identifiableFullPanelLaw d
  let B (l : Fin k) := {w : IdentifiableFullPanelPath d | ∃ j : Fin T, δ ≤
    |identifiableFullPanelExtracted m A (g w) (f w) w j (row l)-fullBiasMixedNoisePanel T w.1.1.1 j (row l)|}
  have hB (l : Fin k) : P.real (B l) ≤ (100*fullBiasMixedNoiseBound)^2/((T:ℝ)*(δ/2)^2) := by
    have h := identifiableMixedPanel_residual_tail (fullBiasCoupledPathLaw d) hT (fullBiasMixedNoisePanel T)
      A (identifiableFullLatentLoading d m) (row l) (hr l) fullBiasMixedNoiseBound δ
      fullBiasMixedNoiseBound_pos.le (fun w t => fullNoise_abs w t _) (fun t => fullNoise_measurable t _)
      hδ _ le_rfl
    refine (measureReal_mono ?_ (measure_ne_top _ _)).trans h
    rintro w ⟨t,ht⟩
    exact ⟨g w, f w, hMin w, t, ht⟩
  refine (measureReal_mono (s₂ := ⋃ l, B l) ?_ (measure_ne_top _ _)).trans
    ((measureReal_iUnion_fintype_le B).trans ?_)
  · rintro w ⟨l,t,h⟩
    exact Set.mem_iUnion.mpr ⟨l,t,h⟩
  · simpa using Finset.sum_le_sum (s := Finset.univ) fun l _ => hB l

private theorem extractedTailRate (k : ℕ) (δ : ℝ) :
    Tendsto (fun n : ℕ => (k:ℝ)*((100*fullBiasMixedNoiseBound)^2/((n:ℝ)*(δ/2)^2))) atTop (𝓝 0) := by
  have h := (tendsto_const_div_atTop_nhds_zero_nat ((100*fullBiasMixedNoiseBound)^2)).div_const ((δ/2)^2)
  have hk := h.const_mul (k:ℝ)
  simpa only [zero_div, mul_zero, div_div] using hk

theorem identifiableFullPanel_extracted_pair_tendsto (d m : ℕ → ℕ) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → ℝ)
    (f : ∀ n, IdentifiableFullPanelPath (d n) → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n:ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w)) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (identifiableFullPanelLaw (d n)).real {w | ∃ (l : Fin 2) (j : Fin n), δ ≤
      |identifiableFullPanelExtracted (m n) (A n) (g n w) (f n w) w j (fullBiasProtectedRows (d n) l) -
        biasVaryingReturn ((j.val:ℤ)+1) w.1.1.1.1 l|}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (extractedTailRate 2 δ)
  filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
  have h := fullPanel_rows_tail hn (fullBiasProtectedRows (d n)) (identifiableFullLatentLoading_protected _ _)
    (A n) (g n) (f n) (hMin n) δ hδ
  have he (w : IdentifiableFullPanelPath (d n)) (j : Fin n) (l : Fin 2) :
      fullBiasMixedNoisePanel n w.1.1.1 j (fullBiasProtectedRows (d n) l) =
        biasVaryingReturn ((j.val:ℤ)+1) w.1.1.1.1 l := by
    change fullBiasMixedNoisePanel n w.1.1.1 j (finSumFinEquiv (Sum.inl l)) = _
    simp only [fullBiasMixedNoisePanel, Matrix.of_apply, Equiv.symm_apply_apply]
  simpa only [he] using h

theorem identifiableFullPanel_extracted_aux_tendsto (d m : ℕ → ℕ) (i : ∀ n, Fin (d n))
    (hi : ∀ᶠ n in atTop, m n ≤ (i n).val) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → ℝ)
    (f : ∀ n, IdentifiableFullPanelPath (d n) → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n:ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w)) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (identifiableFullPanelLaw (d n)).real {w | ∃ j : Fin n, δ ≤
      |identifiableFullPanelExtracted (m n) (A n) (g n w) (f n w) w j (finSumFinEquiv (Sum.inr (i n))) -
        fullBiasAuxSampleShock (i n) j.val w.1.1.1.2|}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (extractedTailRate 1 δ)
  filter_upwards [hi,eventually_gt_atTop (0:ℕ)] with n hin hn
  have h := fullPanel_rows_tail hn (fun _ : Fin 1 => finSumFinEquiv (Sum.inr (i n)))
    (fun _ => identifiableFullLatentLoading_aux (i n) hin) (A n) (g n) (f n) (hMin n) δ hδ
  simpa only [fullBiasMixedNoisePanel, Matrix.of_apply, Equiv.symm_apply_apply, fullBiasAuxSampleShock,
    exists_const] using h

theorem identifiableFullPanel_extracted_three_tendsto (d m : ℕ → ℕ) (i : ∀ n, Fin (d n))
    (hi : ∀ᶠ n in atTop, m n ≤ (i n).val) (A : ∀ n, Fin (2+d n) → ℝ)
    (g : ∀ n, IdentifiableFullPanelPath (d n) → Fin (2+d n) → ℝ)
    (f : ∀ n, IdentifiableFullPanelPath (d n) → Fin n → ℝ)
    (hMin : ∀ n w, IsRankOneSofarMin (identifiableFullPanelOLS (m n) (A n) w)
      ((n:ℝ)*fullBiasMixedNoiseBound) (g n w) (f n w)) (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun n => (identifiableFullPanelLaw (d n)).real {w | ∃ (l : Fin 3) (j : Fin n), δ ≤
      |identifiableFullPanelExtracted (m n) (A n) (g n w) (f n w) w j (terminalRows (i n) l) -
        fullBiasMixedNoisePanel n w.1.1.1 j (terminalRows (i n) l)|}) atTop (𝓝 0) := by
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ (extractedTailRate 3 δ)
  filter_upwards [hi,eventually_gt_atTop (0:ℕ)] with n hin hn
  apply fullPanel_rows_tail hn (terminalRows (i n)) _ (A n) (g n) (f n) (hMin n) δ hδ
  intro j
  fin_cases j
  · exact identifiableFullLatentLoading_protected _ _ 0
  · exact identifiableFullLatentLoading_protected _ _ 1
  · exact identifiableFullLatentLoading_aux _ hin

end
end PoetFormal.DCC
