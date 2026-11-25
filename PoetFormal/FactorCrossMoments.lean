import PoetFormal.FactorFluctuation

/-! # POET C.8(iii) and (iv): factor/noise cross terms

Fourth moments of primitive factors and scaled loading-weighted noise control
both cross terms, even when estimated factors depend on all the observations.
The bounds below use outer measure until measurable PCA selection is supplied.
-/

open MeasureTheory
open scoped BigOperators Matrix
namespace PoetFormal
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {p T K : ℕ}

theorem norm_square_average_tail {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hT : 0 < T)
    (X : Fin T → Ω → E) {M a : ℝ} (ha : 0 < a)
    (hi : ∀ t, Integrable (fun ω => ‖X t ω‖ ^ 4) μ)
    (hm : ∀ t, ∫ ω, ‖X t ω‖ ^ 4 ∂μ ≤ M) :
    μ.real {ω | a < (∑ t, ‖X t ω‖ ^ 2) / (T : ℝ)} ≤ M / a ^ 2 := by
  have h := column_square_average_tail μ hT (m := 1) (fun s _ ω => ‖X s ω‖)
    (fun s _ => hi s) ha (fun s _ => hm s)
  simpa using h

theorem norm_square_max_tail {E : Type*} [NormedAddCommGroup E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hT : 0 < T)
    (X : Fin T → Ω → E) {M a : ℝ} (ha : 0 < a)
    (hi : ∀ t, Integrable (fun ω => ‖X t ω‖ ^ 4) μ)
    (hm : ∀ t, ∫ ω, ‖X t ω‖ ^ 4 ∂μ ≤ M) :
    μ.real {ω | ∃ t, a * Real.sqrt T < ‖X t ω‖ ^ 2} ≤ M / a ^ 2 := by
  have h := column_square_average_scaled_tail μ (n := 1) (p := 1) (by omega) hT
    (by omega) (fun _ t ω => ‖X t ω‖) (fun _ t => hi t) ha
    (fun _ t => by simpa using hm t)
  simpa using h

def vectorMeanSquare (F : Fin T → EuclideanSpace ℝ (Fin K)) : ℝ :=
  (∑ s, ‖F s‖ ^ 2) / (T : ℝ)

theorem mean_inner_sq_le (_hT : 0 < T)
    (F : Fin T → EuclideanSpace ℝ (Fin K)) (w : EuclideanSpace ℝ (Fin K)) :
    (∑ s, (inner ℝ (F s) w) ^ 2) / (T : ℝ) ≤ vectorMeanSquare F * ‖w‖ ^ 2 := by
  have ht : (0 : ℝ) ≤ T := Nat.cast_nonneg _
  calc
    _ ≤ (∑ s, ‖F s‖ ^ 2 * ‖w‖ ^ 2) / (T : ℝ) := by
      apply div_le_div_of_nonneg_right _ ht
      apply Finset.sum_le_sum
      intro s _
      have h := abs_real_inner_le_norm (F s) w
      have hh := pow_le_pow_left₀ (abs_nonneg _) h 2
      simpa only [sq_abs, mul_pow] using hh
    _ = _ := by rw [← Finset.sum_mul]; unfold vectorMeanSquare; ring

/-- p^{-1/2} inner products with a normalized primitive noise vector. -/
theorem pca_cross_column_sq_le (Y : Matrix (Fin p) (Fin T) ℝ)
    (hK : K ≤ T) (hT : 0 < T) (hp : 0 < p)
    (F : Fin T → EuclideanSpace ℝ (Fin K)) (w : EuclideanSpace ℝ (Fin K)) :
    ‖pcaWeightedColumn Y hK (fun s => inner ℝ (F s) w / Real.sqrt p)‖ ^ 2 ≤
      (K : ℝ) * (vectorMeanSquare F * ‖w‖ ^ 2) / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have h := pcaWeightedColumn_norm_sq_le Y hK hT
    (fun s => inner ℝ (F s) w / Real.sqrt p)
  simp only [div_pow, Real.sq_sqrt hpR.le, ← Finset.sum_div] at h
  have hc := mean_inner_sq_le hT F w
  calc
    _ ≤ (K : ℝ) * (((∑ s, (inner ℝ (F s) w) ^ 2) / (T : ℝ)) / (p : ℝ)) := by
      convert h using 1; ring
    _ ≤ (K : ℝ) * ((vectorMeanSquare F * ‖w‖ ^ 2) / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hc hpR.le) (Nat.cast_nonneg K)
    _ = _ := by ring

/-- C.8(iii) for primitive factors F and normalized weighted noise W.
Both random inputs may depend on the same data as Y. -/
theorem pca_cross_eta_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Matrix (Fin p) (Fin T) ℝ)
    (F W : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (hT : 0 < T) (hp : 0 < p) (hK : K ≤ T)
    {MF MW A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hiF : ∀ t, Integrable (fun ω => ‖F t ω‖ ^ 4) μ)
    (hiW : ∀ t, Integrable (fun ω => ‖W t ω‖ ^ 4) μ)
    (hmF : ∀ t, ∫ ω, ‖F t ω‖ ^ 4 ∂μ ≤ MF)
    (hmW : ∀ t, ∫ ω, ‖W t ω‖ ^ 4 ∂μ ≤ MW) :
    μ.real {ω | ∃ t, Real.sqrt ((K : ℝ) * (A * B * Real.sqrt T) / (p : ℝ)) <
      ‖pcaWeightedColumn (Y ω) hK (fun s => inner ℝ (F s ω) (W t ω) / Real.sqrt p)‖} ≤
      MF / A ^ 2 + MW / B ^ 2 := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hf := norm_square_average_tail μ hT F hA hiF hmF
  have hw := norm_square_max_tail μ hT W hB hiW hmW
  apply le_trans (measureReal_mono (μ := μ) (s₂ :=
    {ω | A < vectorMeanSquare (fun s => F s ω)} ∪
    {ω | ∃ t, B * Real.sqrt T < ‖W t ω‖ ^ 2}) ?_) ?_
  · intro ω hω
    by_contra hbad
    have hmean : vectorMeanSquare (fun s => F s ω) ≤ A := by
      exact le_of_not_gt fun hh => hbad (Or.inl hh)
    have hmax (t : Fin T) : ‖W t ω‖ ^ 2 ≤ B * Real.sqrt T := by
      exact le_of_not_gt fun hh => hbad (Or.inr ⟨t, hh⟩)
    obtain ⟨t, ht⟩ := hω
    have hc := pca_cross_column_sq_le (Y ω) hK hT hp (fun s => F s ω) (W t ω)
    have hab := mul_le_mul hmean (hmax t) (sq_nonneg _) hA.le
    have hbound : ‖pcaWeightedColumn (Y ω) hK
        (fun s => inner ℝ (F s ω) (W t ω) / Real.sqrt p)‖ ^ 2 ≤
        (K : ℝ) * (A * B * Real.sqrt T) / (p : ℝ) := by
      apply hc.trans
      apply div_le_div_of_nonneg_right _ hpR.le
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg K)
      simpa only [mul_assoc] using hab
    have hrad : 0 ≤ (K : ℝ) * (A * B * Real.sqrt T) / (p : ℝ) := by positivity
    have hle : ‖pcaWeightedColumn (Y ω) hK
        (fun s => inner ℝ (F s ω) (W t ω) / Real.sqrt p)‖ ≤
        Real.sqrt ((K : ℝ) * (A * B * Real.sqrt T) / (p : ℝ)) := by
      apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
      simpa only [Real.sq_sqrt hrad] using hbound
    exact (not_lt_of_ge hle) ht
  · exact (measureReal_union_le _ _).trans (add_le_add hf hw)

/-- C.8(iv), with mean and maximum interchanged. -/
theorem pca_cross_xi_tail
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y : Ω → Matrix (Fin p) (Fin T) ℝ)
    (F W : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (hT : 0 < T) (hp : 0 < p) (hK : K ≤ T)
    {MF MW A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hiF : ∀ t, Integrable (fun ω => ‖F t ω‖ ^ 4) μ)
    (hiW : ∀ t, Integrable (fun ω => ‖W t ω‖ ^ 4) μ)
    (hmF : ∀ t, ∫ ω, ‖F t ω‖ ^ 4 ∂μ ≤ MF)
    (hmW : ∀ t, ∫ ω, ‖W t ω‖ ^ 4 ∂μ ≤ MW) :
    μ.real {ω | ∃ t, Real.sqrt ((K : ℝ) * (A * B * Real.sqrt T) / (p : ℝ)) <
      ‖pcaWeightedColumn (Y ω) hK (fun s => inner ℝ (F t ω) (W s ω) / Real.sqrt p)‖} ≤
      MF / A ^ 2 + MW / B ^ 2 := by
  have h := pca_cross_eta_tail μ Y W F hT hp hK hB hA hiW hiF hmW hmF
  simpa only [real_inner_comm, mul_comm B A, add_comm (MW / B ^ 2)] using h

/-- The actual weighted primitive residual vector Bᵀ u_t. -/
def loadingNoise (B : Matrix (Fin p) (Fin K) ℝ)
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (t : Fin T) (ω : Ω) :
    EuclideanSpace ℝ (Fin K) := WithLp.toLp 2 (fun k => ∑ i, B i k * U ω i t)

/-- The vector whose fourth moment is bounded in Assumption 3.4(iii). -/
def normalizedLoadingNoise (B : Matrix (Fin p) (Fin K) ℝ)
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (t : Fin T) (ω : Ω) :
    EuclideanSpace ℝ (Fin K) := (Real.sqrt p)⁻¹ • loadingNoise B U t ω

theorem loading_noise_inner (hp : 0 < p) (B : Matrix (Fin p) (Fin K) ℝ)
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (t : Fin T) (ω : Ω)
    (f : EuclideanSpace ℝ (Fin K)) :
    inner ℝ f (normalizedLoadingNoise B U t ω) / Real.sqrt p =
      inner ℝ f (loadingNoise B U t ω) / (p : ℝ) := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  have hs := Real.sq_sqrt hpR.le
  have hn : Real.sqrt (p : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpR)
  simp only [normalizedLoadingNoise, inner_smul_right]
  field_simp
  rw [hs]
  ring

def factorEta (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (s t : Fin T) (ω : Ω) : ℝ :=
  inner ℝ (F s ω) (loadingNoise B U t ω) / (p : ℝ)

def factorXi (B : Matrix (Fin p) (Fin K) ℝ)
    (F : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (U : Ω → Matrix (Fin p) (Fin T) ℝ) (s t : Fin T) (ω : Ω) : ℝ :=
  inner ℝ (F t ω) (loadingNoise B U s ω) / (p : ℝ)

/-- Both original cross terms, with W constructed from B and the actual U.
No estimator error, orthogonality, or independence appears among the inputs. -/
theorem pca_factor_cross_tails
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (Y U : Ω → Matrix (Fin p) (Fin T) ℝ)
    (B : Matrix (Fin p) (Fin K) ℝ) (F : Fin T → Ω → EuclideanSpace ℝ (Fin K))
    (hT : 0 < T) (hp : 0 < p) (hK : K ≤ T)
    {MF MW a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hiF : ∀ t, Integrable (fun ω => ‖F t ω‖ ^ 4) μ)
    (hiW : ∀ t, Integrable (fun ω => ‖normalizedLoadingNoise B U t ω‖ ^ 4) μ)
    (hmF : ∀ t, ∫ ω, ‖F t ω‖ ^ 4 ∂μ ≤ MF)
    (hmW : ∀ t, ∫ ω, ‖normalizedLoadingNoise B U t ω‖ ^ 4 ∂μ ≤ MW) :
    (μ.real {ω | ∃ t, Real.sqrt ((K : ℝ) * (a * b * Real.sqrt T) / (p : ℝ)) <
      ‖pcaWeightedColumn (Y ω) hK (fun s => factorEta B F U s t ω)‖} ≤
        MF / a ^ 2 + MW / b ^ 2) ∧
    (μ.real {ω | ∃ t, Real.sqrt ((K : ℝ) * (a * b * Real.sqrt T) / (p : ℝ)) <
      ‖pcaWeightedColumn (Y ω) hK (fun s => factorXi B F U s t ω)‖} ≤
        MF / a ^ 2 + MW / b ^ 2) := by
  constructor
  · simpa only [loading_noise_inner hp, factorEta] using
      pca_cross_eta_tail μ Y F (normalizedLoadingNoise B U) hT hp hK ha hb hiF hiW hmF hmW
  · simpa only [loading_noise_inner hp, factorXi] using
      pca_cross_xi_tail μ Y F (normalizedLoadingNoise B U) hT hp hK ha hb hiF hiW hmF hmW

end
end PoetFormal
