import PoetFormal.FactorTailBounds

/-! # POET C.7: average squared PCA contributions

Unlike C.8's maximum-over-time bounds, these averages have no T^(1/2)
penalty. All PCA factors are data-derived and may depend on every input.
Probability statements use outer measure pending measurable PCA selection.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

theorem finite_square_average_tail {ι : Type*} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hn : 0 < Fintype.card ι)
    (Z : ι → Ω → ℝ) {M a : ℝ} (ha : 0 < a)
    (hi : ∀ i, Integrable (fun ω => Z i ω ^ 4) μ)
    (hm : ∀ i, ∫ ω, Z i ω ^ 4 ∂μ ≤ M) :
    μ.real {ω | a < (∑ i, Z i ω ^ 2) / (Fintype.card ι : ℝ)} ≤ M / a ^ 2 := by
  let e := (Fintype.equivFin ι).symm
  have h := column_square_average_tail μ hn (m := 1) (fun s _ ω => Z (e s) ω)
    (fun s _ => hi (e s)) ha (fun s _ => hm (e s))
  have hsum (ω : Ω) : (∑ s : Fin (Fintype.card ι), Z (e s) ω ^ 2) = ∑ i, Z i ω ^ 2 :=
    e.sum_comp (fun i => Z i ω ^ 2)
  simpa only [hsum, exists_const, Nat.cast_one, one_mul] using h

def pcaMeanSquare (Y : Matrix (Fin p) (Fin T) ℝ) (hK : K ≤ T)
    (z : Fin T → Fin T → ℝ) : ℝ :=
  (∑ t, ‖pcaWeightedColumn Y hK (fun s => z s t)‖ ^ 2) / (T : ℝ)

theorem pca_mean_square_le_grid (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) (z : Fin T → Fin T → ℝ) :
    pcaMeanSquare Y hK z ≤ (K : ℝ) * ((∑ t, ∑ s, z s t ^ 2) / (T : ℝ) ^ 2) := by
  unfold pcaMeanSquare
  calc
    _ ≤ (∑ t, (K : ℝ) * ((∑ s, z s t ^ 2) / (T : ℝ))) / (T : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
      exact Finset.sum_le_sum fun t _ => pcaWeightedColumn_norm_sq_le Y hK hT _
    _ = _ := by rw [← Finset.mul_sum, ← Finset.sum_div]; ring

/-- C.7(ii), using only the source fourth moment of the centered residual
inner product. Averaging both time indices avoids a maximum/union penalty. -/
theorem pca_residual_mean_square_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y U : Ω → Matrix (Fin p) (Fin T) ℝ) (hp : 0 < p) (hT : 0 < T)
    (hK : K ≤ T) {M C : ℝ} (hC : 0 < C)
    (hint : ∀ s t, Integrable
      (fun ω => (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4) μ)
    (hmoment : ∀ s t,
      (∫ ω, (residualGramFluctuation μ U s t ω / Real.sqrt p) ^ 4 ∂μ) ≤ M) :
    μ.real {ω | (K : ℝ) * C / (p : ℝ) <
      pcaMeanSquare (Y ω) hK (fun s t => residualZeta μ U s t ω)} ≤ M / C ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hz := fun s t => residualZeta_fourth_moment μ U hp s t (hint s t) (hmoment s t)
  have hcard : 0 < Fintype.card (Fin T × Fin T) := by simpa using Nat.mul_pos hT hT
  have htail := finite_square_average_tail μ hcard
    (fun st : Fin T × Fin T => residualZeta μ U st.2 st.1)
    (show 0 < C / (p : ℝ) by positivity)
    (fun st => (hz st.2 st.1).1) (fun st => (hz st.2 st.1).2)
  have hid : (M / (p : ℝ) ^ 2) / (C / (p : ℝ)) ^ 2 = M / C ^ 2 := by
    field_simp
  simp only [Fintype.card_prod, Fintype.card_fin, Nat.cast_mul, Fintype.sum_prod_type,
    hid] at htail
  apply le_trans (measureReal_mono (μ := μ) ?_) htail
  intro ω hω
  by_contra hbad
  change ¬ C / (p : ℝ) < (∑ t, ∑ s, residualZeta μ U s t ω ^ 2) / ((T : ℝ) * T) at hbad
  have hgrid' := le_of_not_gt hbad
  have hgrid : (∑ t, ∑ s, residualZeta μ U s t ω ^ 2) / (T : ℝ) ^ 2 ≤ C / (p : ℝ) :=
    by simpa only [pow_two] using hgrid'
  have h := (pca_mean_square_le_grid (Y ω) hK hT _).trans
    (mul_le_mul_of_nonneg_left hgrid (Nat.cast_nonneg K))
  have hbound : pcaMeanSquare (Y ω) hK (fun s t => residualZeta μ U s t ω) ≤
      (K : ℝ) * C / (p : ℝ) := by simpa only [← mul_div_assoc] using h
  exact (not_lt_of_ge hbound) hω

theorem vectorMeanSquare_nonneg (F : Fin T → EuclideanSpace ℝ (Fin K)) :
    0 ≤ vectorMeanSquare F := by
  exact div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg T)

theorem pca_cross_mean_square_le (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) (hp : 0 < p)
    (F W : Fin T → EuclideanSpace ℝ (Fin K)) :
    pcaMeanSquare Y hK (fun s t => inner ℝ (F s) (W t) / Real.sqrt p) ≤
      (K : ℝ) * (vectorMeanSquare F * vectorMeanSquare W) / (p : ℝ) := by
  unfold pcaMeanSquare
  calc
    _ ≤ (∑ t, (K : ℝ) * (vectorMeanSquare F * ‖W t‖ ^ 2) / (p : ℝ)) / (T : ℝ) := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
      exact Finset.sum_le_sum fun t _ => pca_cross_column_sq_le Y hK hT hp F (W t)
    _ = (∑ t, ((K : ℝ) * vectorMeanSquare F / (p : ℝ)) * ‖W t‖ ^ 2) / (T : ℝ) := by
      congr 1
      apply Finset.sum_congr rfl
      intro t _
      ring
    _ = _ := by rw [← Finset.mul_sum]; unfold vectorMeanSquare; ring

/-- C.7(iii): both primitive energies are averaged over time. -/
theorem pca_cross_eta_mean_square_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Matrix (Fin p) (Fin T) ℝ)
    (F W : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (hT : 0 < T) (hp : 0 < p) (hK : K ≤ T)
    {MF MW A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hiF : ∀ t, Integrable (fun ω => ‖F t ω‖ ^ 4) μ)
    (hiW : ∀ t, Integrable (fun ω => ‖W t ω‖ ^ 4) μ)
    (hmF : ∀ t, ∫ ω, ‖F t ω‖ ^ 4 ∂μ ≤ MF)
    (hmW : ∀ t, ∫ ω, ‖W t ω‖ ^ 4 ∂μ ≤ MW) :
    μ.real {ω | (K : ℝ) * (A * B) / (p : ℝ) <
      pcaMeanSquare (Y ω) hK (fun s t => inner ℝ (F s ω) (W t ω) / Real.sqrt p)} ≤
      MF / A ^ 2 + MW / B ^ 2 := by
  have hf := norm_square_average_tail μ hT F hA hiF hmF
  have hw := norm_square_average_tail μ hT W hB hiW hmW
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | A < vectorMeanSquare (fun s => F s ω)} ∪
    {ω | B < vectorMeanSquare (fun s => W s ω)}) ?_) ?_
  · intro ω hω
    by_contra hbad
    have hmeanF : vectorMeanSquare (fun s => F s ω) ≤ A :=
      le_of_not_gt fun h => hbad (Or.inl h)
    have hmeanW : vectorMeanSquare (fun s => W s ω) ≤ B :=
      le_of_not_gt fun h => hbad (Or.inr h)
    have hc := pca_cross_mean_square_le (Y ω) hK hT hp (fun s => F s ω) (fun s => W s ω)
    have hab := mul_le_mul hmeanF hmeanW (vectorMeanSquare_nonneg _) hA.le
    have hbound := hc.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hab (Nat.cast_nonneg K)) (Nat.cast_nonneg p))
    exact (not_lt_of_ge hbound) hω
  · exact (measureReal_union_le _ _).trans (add_le_add hf hw)

/-- C.7(iv), interchanging the two averaged primitive energies. -/
theorem pca_cross_xi_mean_square_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Matrix (Fin p) (Fin T) ℝ)
    (F W : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (hT : 0 < T) (hp : 0 < p) (hK : K ≤ T)
    {MF MW A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hiF : ∀ t, Integrable (fun ω => ‖F t ω‖ ^ 4) μ)
    (hiW : ∀ t, Integrable (fun ω => ‖W t ω‖ ^ 4) μ)
    (hmF : ∀ t, ∫ ω, ‖F t ω‖ ^ 4 ∂μ ≤ MF)
    (hmW : ∀ t, ∫ ω, ‖W t ω‖ ^ 4 ∂μ ≤ MW) :
    μ.real {ω | (K : ℝ) * (A * B) / (p : ℝ) <
      pcaMeanSquare (Y ω) hK (fun s t => inner ℝ (F t ω) (W s ω) / Real.sqrt p)} ≤
      MF / A ^ 2 + MW / B ^ 2 := by
  have h := pca_cross_eta_mean_square_tail μ Y W F hT hp hK hB hA hiW hiF hmW hmF
  simpa only [real_inner_comm, mul_comm B A, add_comm (MW / B ^ 2)] using h

theorem pca_mean_square_le_of_columns (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) (z : Fin T → Fin T → ℝ) {R : ℝ}
    (hcol : ∀ t, ‖pcaWeightedColumn Y hK (fun s => z s t)‖ ^ 2 ≤ R) :
    pcaMeanSquare Y hK z ≤ R := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  apply (div_le_iff₀ ht).mpr
  calc
    _ ≤ ∑ _t : Fin T, R := Finset.sum_le_sum fun t _ => hcol t
    _ = _ := by simp [mul_comm]

/-- The coordinatewise quantities printed in C.7 are dominated by our
vector mean-square bound, for every selected PCA coordinate. -/
theorem pca_coordinate_mean_square_le (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (z : Fin T → Fin T → ℝ) (k : Fin K) :
    (∑ t, ((∑ s, pcaFactors Y hK s k * z s t) / (T : ℝ)) ^ 2) / (T : ℝ) ≤
      pcaMeanSquare Y hK z := by
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg T)
  apply Finset.sum_le_sum
  intro t _
  rw [EuclideanSpace.real_norm_sq_eq]
  exact Finset.single_le_sum
    (f := fun j : Fin K => (pcaWeightedColumn Y hK (fun s => z s t) j) ^ 2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ k)

end
end PoetFormal
