import PoetFormal.DCCLatentRank

/-! Actual one-regressor OLS for factor scores with nonconstant squares.
Only the design used to form the projector is normalized. The raw score
and its original coefficient remain the parameters of the mixed model. -/

open MeasureTheory ProbabilityTheory Filter
open scoped BigOperators Topology MeasureTheory Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

variable {T N : ℕ}

def factorScoreRms (x : Fin T → ℝ) : ℝ :=
  Real.sqrt ((∑ t, (x t)^2)/(T : ℝ))

def factorNormalizedScore (x : Fin T → ℝ) (t : Fin T) : ℝ := x t / factorScoreRms x

def factorRawOLS (Y : Matrix (Fin T) (Fin N) ℝ) (x : Fin T → ℝ) (i : Fin N) : ℝ :=
  (∑ t, x t * Y t i) / ∑ t, (x t)^2

def factorRawOLSResidual (Y : Matrix (Fin T) (Fin N) ℝ) (x : Fin T → ℝ) :
    Matrix (Fin T) (Fin N) ℝ := Matrix.of fun t i => Y t i - x t * factorRawOLS Y x i

theorem factorScoreRms_sq (x : Fin T → ℝ) :
    (factorScoreRms x)^2 = (∑ t, (x t)^2)/(T : ℝ) :=
  Real.sq_sqrt (div_nonneg (Finset.sum_nonneg fun _ _ => sq_nonneg _) (Nat.cast_nonneg _))

theorem factorScoreRms_bounds (hT : 0 < T) (x : Fin T → ℝ) {l u : ℝ}
    (h : ∀ t, l ≤ (x t)^2 ∧ (x t)^2 ≤ u) :
    l ≤ (factorScoreRms x)^2 ∧ (factorScoreRms x)^2 ≤ u := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  rw [factorScoreRms_sq]
  constructor
  · apply (le_div_iff₀ ht).2
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm l] using
      (Finset.sum_le_sum (s := Finset.univ) fun (t : Fin T) _ => (h t).1)
  · apply (div_le_iff₀ ht).2
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm u] using
      (Finset.sum_le_sum (s := Finset.univ) fun (t : Fin T) _ => (h t).2)

theorem factorNormalizedScore_normalized (hT : 0 < T) (x : Fin T → ℝ) (h : factorScoreRms x ≠ 0) :
    rankOneScoreNormalized (factorNormalizedScore x) := by
  have ht : (0 : ℝ) < T := by exact_mod_cast hT
  have he := (eq_div_iff ht.ne').mp (factorScoreRms_sq x)
  unfold rankOneScoreNormalized factorNormalizedScore
  simp_rw [div_pow]
  rw [← Finset.sum_div, ← he]
  field_simp

theorem factorRawOLS_as_normalized (hT : 0 < T) (Y : Matrix (Fin T) (Fin N) ℝ)
    (x : Fin T → ℝ) (h : factorScoreRms x ≠ 0) (i : Fin N) :
    scalarFactorOLS Y (factorNormalizedScore x) i = factorScoreRms x * factorRawOLS Y x i := by
  have ht : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have he := (eq_div_iff ht).mp (factorScoreRms_sq x)
  unfold scalarFactorOLS rankOneSofarCross factorNormalizedScore factorRawOLS
  simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
  rw [← he]
  field_simp

theorem factorRawOLSResidual_as_normalized (hT : 0 < T) (Y : Matrix (Fin T) (Fin N) ℝ)
    (x : Fin T → ℝ) (h : factorScoreRms x ≠ 0) :
    factorRawOLSResidual Y x = scalarFactorOLSResidual Y (factorNormalizedScore x) := by
  ext t i
  simp only [factorRawOLSResidual, scalarFactorOLSResidual, Matrix.of_apply,
    factorRawOLS_as_normalized hT Y x h, factorNormalizedScore]
  field_simp

def factorSignedScore (v : Fin T → ℝ) (s : SignState T) (t : Fin T) : ℝ := signVector s t * v t

theorem factorSignedScore_rms (v : Fin T → ℝ) (s : SignState T) :
    factorScoreRms (factorSignedScore v s) = factorScoreRms v := by
  simp only [factorScoreRms, factorSignedScore, mul_pow, signVector_sq, one_mul]

theorem factorRawOLS_signed_error (v e : Fin T → ℝ) (s : SignState T) (hT : 0 < T)
    (hv : factorScoreRms v ≠ 0) (Y : Matrix (Fin T) (Fin N) ℝ) (i : Fin N) (a : ℝ)
    (hY : ∀ t, Y t i = factorSignedScore v s t*a+e t) :
    factorRawOLS Y (factorSignedScore v s) i-a =
      signedFactorAverage (fun t => v t*e t/(factorScoreRms v)^2) s := by
  have ht : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT.ne'
  have he := (eq_div_iff ht).mp (factorScoreRms_sq v)
  have hs (t : Fin T) : (factorSignedScore v s t)^2 = (v t)^2 := by
    simp only [factorSignedScore, mul_pow, signVector_sq, one_mul]
  have hN (t : Fin T) : factorSignedScore v s t * Y t i =
      (v t)^2*a + signVector s t*(v t*e t) := by
    rw [hY]
    calc
      _ = (factorSignedScore v s t)^2*a + factorSignedScore v s t*e t := by ring
      _ = _ := by rw [hs, factorSignedScore]; ring
  have hR (t : Fin T) : signVector s t*(v t*e t/(factorScoreRms v)^2) =
      (signVector s t*(v t*e t))/(factorScoreRms v)^2 := by ring
  unfold factorRawOLS signedFactorAverage
  simp_rw [hN, hs, hR]
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_div, ← he]
  field_simp
  ring

/-- Conditional on the loading-independent amplitude and noise paths,
the actual raw-coefficient error is a weighted sign average. -/
theorem factorRawOLS_tail (hT : 0 < T) (v e : Fin T → ℝ) (M δ : ℝ)
    (hv : ∀ t, (1/50 : ℝ) ≤ (v t)^2 ∧ (v t)^2 ≤ 2)
    (he : ∀ t, |e t| ≤ M) (hδ : 0 < δ)
    (Y : SignState T → Matrix (Fin T) (Fin N) ℝ) (i : Fin N) (a : ℝ)
    (hY : ∀ s t, Y s t i = factorSignedScore v s t*a+e t) :
    uniformReset (fun s => if δ ≤ |factorRawOLS (Y s) (factorSignedScore v s) i-a| then (1:ℝ) else 0)
      ≤ (100*M)^2/((T : ℝ)*δ^2) := by
  have hb := (factorScoreRms_bounds hT v hv).1
  have hpos : 0 < (factorScoreRms v)^2 := (by norm_num : (0:ℝ) < 1/50).trans_le hb
  have hv0 : factorScoreRms v ≠ 0 := by intro h; rw [h] at hpos; norm_num at hpos
  simp_rw [factorRawOLS_signed_error v e _ hT hv0 _ i a (hY _)]
  apply signedFactorAverage_tail hT _ _ hδ
  intro t
  have hM : 0 ≤ M := (abs_nonneg _).trans (he t)
  have hvabs : |v t| ≤ 2 := by
    apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
    rw [sq_abs]
    exact (hv t).2.trans (by norm_num)
  rw [abs_div, abs_mul, abs_of_pos hpos]
  apply (div_le_iff₀ hpos).2
  calc
    _ ≤ 2*M := mul_le_mul hvabs (he t) (abs_nonneg _) (by norm_num)
    _ = (100*M)*(1/50) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)

/-- Every actual SOFAR solution drops a protected column on which the
OLS error has raw noise energy bounded by the penalty. -/
theorem factorRawOLS_sofar_protected (hT : 0 < T) (Y : Matrix (Fin T) (Fin N) ℝ)
    (x e : Fin T → ℝ) (hx : factorScoreRms x ≠ 0) (i : Fin N) (a : ℝ)
    (hY : ∀ t, Y t i = x t*a+e t) {M η : ℝ} (hM : 0 ≤ M)
    (he : ∀ t, |e t| ≤ M) (hη : (T : ℝ)*M ≤ η)
    {b : Fin N → ℝ} {f : Fin T → ℝ} (hMin : IsRankOneSofarMin (factorRawOLSResidual Y x) η b f) :
    b i = 0 ∧ ∀ t, factorRawOLSResidual Y x t i-f t*b i = e t-x t*(factorRawOLS Y x i-a) := by
  rw [factorRawOLSResidual_as_normalized hT Y x hx] at hMin
  have hData (t : Fin T) : Y t i = factorNormalizedScore x t * (factorScoreRms x*a)+e t := by
    rw [hY, factorNormalizedScore]
    field_simp
  have hh := rankOneSofar_ols_residual_protected hT Y (factorNormalizedScore x) e
    (factorNormalizedScore_normalized hT x hx) i _ hData hM he hη hMin
  refine ⟨hh.1, fun t => ?_⟩
  simp only [factorRawOLSResidual, Matrix.of_apply, hh.1, mul_zero, sub_zero, hY]
  ring

/-- Rescaling both factor columns only changes their coefficients. This
identifies the actual calibrated rank for the original, unnormalized data. -/
theorem factorRawOLS_edgeRank (hNT : N ≤ T) (hT : 6 ≤ T) (Z : Matrix (Fin T) (Fin N) ℝ)
    (x f : Fin T → ℝ) (a b : Fin N → ℝ) (hx : factorScoreRms x ≠ 0) (hf : factorScoreRms f ≠ 0)
    (hGap : dccRankOneDominance*‖dccColumnGram Z‖ ≤
      (1-(dccScoreOverlap (factorNormalizedScore x) (factorNormalizedScore f))^2)*
        ((factorScoreRms f)^2*∑ k, (b k)^2)) :
    ∀ n, dccEdgeIterations (factorRawOLSResidual (Z+Matrix.vecMulVec f b+Matrix.vecMulVec x a) x)
      2 (n+1) = some 1 := by
  have ht : 0 < T := by omega
  have hout (u : Fin T → ℝ) (v : Fin N → ℝ) (hu : factorScoreRms u ≠ 0) :
      Matrix.vecMulVec (factorNormalizedScore u) (fun i => factorScoreRms u * v i) = Matrix.vecMulVec u v := by
    ext t i
    simp only [Matrix.vecMulVec_apply, factorNormalizedScore]
    field_simp
  have h := dccEdgeIterations_eq_one_of_observed_latent hNT hT Z (factorNormalizedScore x)
    (factorNormalizedScore f) (fun i => factorScoreRms x*a i) (fun i => factorScoreRms f*b i)
    (factorNormalizedScore_normalized ht x hx) (factorNormalizedScore_normalized ht f hf)
    (by simpa only [mul_pow, ← Finset.mul_sum] using hGap)
  simpa only [hout f b hf, hout x a hx, factorRawOLSResidual_as_normalized ht _ x hx] using h

private theorem normalizedFactor_abs_le (hT : 0 < T) (v : Fin T → ℝ)
    (hv : ∀ t, (1/50 : ℝ) ≤ (v t)^2 ∧ (v t)^2 ≤ 3) (t : Fin T) :
    |factorNormalizedScore v t| ≤ 16 := by
  have hb := (factorScoreRms_bounds hT v hv).1
  have hp : 0 < (factorScoreRms v)^2 := (by norm_num : (0:ℝ) < 1/50).trans_le hb
  apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
  rw [sq_abs, factorNormalizedScore, div_pow, div_le_iff₀ hp]
  nlinarith only [hb, (hv t).2]

private theorem normalizedFactor_measurable {Ω : Type*} [MeasurableSpace Ω] (v : Ω → Fin T → ℝ)
    (hv : ∀ t, Measurable (fun w => v w t)) (t : Fin T) :
    Measurable (fun w => factorNormalizedScore (v w) t) :=
  (hv t).div (((Finset.measurable_fun_sum Finset.univ (fun j _ => (hv j).pow_const 2)).div_const _).sqrt)

private theorem normalizedFactor_signed_overlap (v f : Fin T → ℝ) (s : SignState T) :
    dccScoreOverlap (factorNormalizedScore (factorSignedScore v s)) (factorNormalizedScore f) =
      signedFactorAverage (fun t => factorNormalizedScore v t*factorNormalizedScore f t) s := by
  unfold dccScoreOverlap signedFactorAverage
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [factorNormalizedScore, factorSignedScore_rms]
  simp only [factorSignedScore, factorNormalizedScore]
  ring

theorem factorSignedAverage_product_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hT : 0 < T) (u : Ω → Fin T → ℝ) (M δ : ℝ)
    (hm : ∀ t, Measurable (fun w => u w t)) (hB : ∀ w t, |u w t| ≤ M) (hδ : 0 < δ) :
    (μ.prod (uniformOn (Set.univ : Set (SignState T)))).real {w | δ ≤ |signedFactorAverage (u w.1) w.2|}
      ≤ M^2/((T : ℝ)*δ^2) := by
  let p := μ.prod (uniformOn (Set.univ : Set (SignState T)))
  let q (w : Ω × SignState T) := signedFactorAverage (u w.1) w.2
  have hi : Integrable (fun w => (q w)^2) p := signedFactorAverage_square_integrable μ hT u hm hB
  have hE : (∫ w, (q w)^2 ∂p) ≤ M^2/(T : ℝ) := signedFactorAverage_square_integral_le μ hT u hm hB
  have hS : {w | δ ≤ |q w|} ⊆ {w | δ^2 ≤ (q w)^2} := by
    intro w hw
    change δ^2 ≤ (q w)^2
    simpa only [sq_abs] using pow_le_pow_left₀ hδ.le (show δ ≤ |q w| from hw) 2
  have hh := mul_meas_ge_le_integral_of_nonneg (.of_forall fun w => sq_nonneg (q w)) hi (δ^2)
  refine (measureReal_mono (μ := p) hS (measure_ne_top _ _)).trans ?_
  calc
    _ ≤ (M^2/(T : ℝ))/δ^2 := (le_div_iff₀ (sq_pos_of_pos hδ)).2 (by simpa only [mul_comm] using hh.trans hE)
    _ = _ := by ring

/-- One coefficient, with its genuine varying regressor denominator,
under independent observed signs and an arbitrary bounded joint path. -/
theorem factorRawOLS_product_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hT : 0 < T) (v e : Ω → Fin T → ℝ) (M δ : ℝ)
    (hmv : ∀ t, Measurable (fun w => v w t)) (hme : ∀ t, Measurable (fun w => e w t))
    (hv : ∀ w t, (1/50 : ℝ) ≤ (v w t)^2 ∧ (v w t)^2 ≤ 2)
    (he : ∀ w t, |e w t| ≤ M) (hδ : 0 < δ)
    (Y : Ω × SignState T → Matrix (Fin T) (Fin N) ℝ) (i : Fin N) (a : ℝ)
    (hY : ∀ (w : Ω × SignState T) t, Y w t i = factorSignedScore (v w.1) w.2 t*a+e w.1 t) :
    (μ.prod (uniformOn (Set.univ : Set (SignState T)))).real
      {w | δ ≤ |factorRawOLS (Y w) (factorSignedScore (v w.1) w.2) i-a|}
      ≤ (100*M)^2/((T : ℝ)*δ^2) := by
  let u (w : Ω) (t : Fin T) := v w t*e w t/(factorScoreRms (v w))^2
  have hm (t : Fin T) : Measurable (fun w => u w t) :=
    ((hmv t).mul (hme t)).div
      ((((Finset.measurable_fun_sum Finset.univ (fun j _ => (hmv j).pow_const 2)).div_const _).sqrt).pow_const 2)
  have hB (w : Ω) (t : Fin T) : |u w t| ≤ 100*M := by
    have hb := (factorScoreRms_bounds hT (v w) (hv w)).1
    have hp : 0 < (factorScoreRms (v w))^2 := (by norm_num : (0:ℝ) < 1/50).trans_le hb
    have hM := (abs_nonneg _).trans (he w t)
    have ha : |v w t| ≤ 2 := by
      apply (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp
      rw [sq_abs]
      exact (hv w t).2.trans (by norm_num)
    change |v w t*e w t/(factorScoreRms (v w))^2| ≤ 100*M
    rw [abs_div, abs_mul, abs_of_pos hp]
    apply (div_le_iff₀ hp).2
    calc
      _ ≤ 2*M := mul_le_mul ha (he w t) (abs_nonneg _) (by norm_num)
      _ = (100*M)*(1/50) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb (by positivity)
  have hid (w : Ω × SignState T) : factorRawOLS (Y w) (factorSignedScore (v w.1) w.2) i-a =
      signedFactorAverage (u w.1) w.2 := by
    have hr := (factorScoreRms_bounds hT _ (hv w.1)).1
    apply factorRawOLS_signed_error _ _ _ hT _ _ _ _ (hY w)
    intro hz
    rw [hz] at hr
    norm_num at hr
  simp_rw [hid]
  exact factorSignedAverage_product_tail μ hT u (100*M) δ hm hB hδ

theorem normalizedFactor_overlap_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hT : 0 < T) (v f : Ω → Fin T → ℝ)
    (hmv : ∀ t, Measurable (fun w => v w t)) (hmf : ∀ t, Measurable (fun w => f w t))
    (hv : ∀ w t, (1/50 : ℝ) ≤ (v w t)^2 ∧ (v w t)^2 ≤ 3)
    (hf : ∀ w t, (1/50 : ℝ) ≤ (f w t)^2 ∧ (f w t)^2 ≤ 3) :
    (μ.prod (uniformOn (Set.univ : Set (SignState T)))).real
      {w | (1/2 : ℝ) ≤ |dccScoreOverlap (factorNormalizedScore (factorSignedScore (v w.1) w.2))
        (factorNormalizedScore (f w.1))|} ≤ 262144/(T : ℝ) := by
  let u (w : Ω) (t : Fin T) := factorNormalizedScore (v w) t * factorNormalizedScore (f w) t
  have hm (t : Fin T) : Measurable (fun w => u w t) :=
    (normalizedFactor_measurable v hmv t).mul (normalizedFactor_measurable f hmf t)
  have hB (w : Ω) (t : Fin T) : |u w t| ≤ 256 := by
    change |factorNormalizedScore (v w) t * factorNormalizedScore (f w) t| ≤ 256
    rw [abs_mul]
    exact (mul_le_mul (normalizedFactor_abs_le hT _ (hv w) t) (normalizedFactor_abs_le hT _ (hf w) t)
      (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)
  simp_rw [normalizedFactor_signed_overlap]
  exact (factorSignedAverage_product_tail μ hT u 256 (1/2) hm hB (by norm_num)).trans_eq (by ring)

/-- The noise, both amplitudes, and the entire latent sample can have any
joint law; the observed factor's fresh signs are independent. Raw data
are used throughout. This bound applies to every positive edge iteration. -/
theorem factorRawOLS_rank_failure_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hNT : N ≤ T) (hT : 6 ≤ T)
    (Z : Ω → Matrix (Fin T) (Fin N) ℝ) (v f : Ω → Fin T → ℝ) (a b : Fin N → ℝ)
    (hmv : ∀ t, Measurable (fun w => v w t)) (hmf : ∀ t, Measurable (fun w => f w t))
    (hv : ∀ w t, (1/50 : ℝ) ≤ (v w t)^2 ∧ (v w t)^2 ≤ 3)
    (hf : ∀ w t, (1/50 : ℝ) ≤ (f w t)^2 ∧ (f w t)^2 ≤ 3)
    (K : ℝ) (hb : 100*(dccRankOneDominance*K) ≤ ∑ j, (b j)^2) :
    (μ.prod (uniformOn (Set.univ : Set (SignState T)))).real {w |
      let x := factorSignedScore (v w.1) w.2
      ∃ n, dccEdgeIterations
        (factorRawOLSResidual (Z w.1+Matrix.vecMulVec (f w.1) b+Matrix.vecMulVec x a) x) 2 (n+1) ≠ some 1}
      ≤ μ.real {w | K < ‖dccColumnGram (Z w)‖} + 262144/(T : ℝ) := by
  let ν := uniformOn (Set.univ : Set (SignState T))
  let P := μ.prod ν
  let A := {w | K < ‖dccColumnGram (Z w)‖}
  let B := {w : Ω × SignState T | (1/2 : ℝ) ≤ |dccScoreOverlap
    (factorNormalizedScore (factorSignedScore (v w.1) w.2)) (factorNormalizedScore (f w.1))|}
  have ht : 0 < T := by omega
  have hA : P.real (Prod.fst ⁻¹' A) ≤ μ.real A := by
    have h := Measure.le_map_apply (μ := P) measurable_fst.aemeasurable A
    rw [show P.map Prod.fst = μ from (measurePreserving_fst (μ := μ) (ν := ν)).map_eq] at h
    exact ENNReal.toReal_mono (measure_ne_top _ _) h
  have hB : P.real B ≤ 262144/(T : ℝ) := normalizedFactor_overlap_tail μ ht v f hmv hmf hv hf
  refine (measureReal_mono (s₂ := Prod.fst ⁻¹' A ∪ B) ?_ (measure_ne_top _ _)).trans
    ((measureReal_union_le _ _).trans (add_le_add hA hB))
  rintro w ⟨n, hFail⟩
  by_contra hBad
  let x := factorSignedScore (v w.1) w.2
  let g := f w.1
  let q := dccScoreOverlap (factorNormalizedScore x) (factorNormalizedScore g)
  have hn : ‖dccColumnGram (Z w.1)‖ ≤ K := le_of_not_gt fun h => hBad (Or.inl h)
  have hq : |q| ≤ 1/2 := (lt_of_not_ge fun h => hBad (Or.inr h)).le
  have hq2 := pow_le_pow_left₀ (abs_nonneg q) hq 2
  rw [sq_abs] at hq2
  have hqR : (1/2 : ℝ) ≤ 1-q^2 := by linarith
  have hxR := (factorScoreRms_bounds ht (v w.1) (hv w.1)).1
  have hfR := (factorScoreRms_bounds ht g (hf w.1)).1
  have hx0 : factorScoreRms x ≠ 0 := by
    rw [show x = factorSignedScore (v w.1) w.2 from rfl, factorSignedScore_rms]
    intro hz
    rw [hz] at hxR
    norm_num at hxR
  have hf0 : factorScoreRms g ≠ 0 := by intro hz; rw [hz] at hfR; norm_num at hfR
  have hRet : (1/100 : ℝ) ≤ (1-q^2)*(factorScoreRms g)^2 :=
    (by norm_num : (1/100:ℝ) = (1/2)*(1/50)).le.trans
      (mul_le_mul hqR hfR (by norm_num) ((by norm_num : (0:ℝ) ≤ 1/2).trans hqR))
  have hs : 0 ≤ ∑ j, (b j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  apply hFail
  apply factorRawOLS_edgeRank hNT hT (Z w.1) x g a b hx0 hf0 _ n
  change dccRankOneDominance*‖dccColumnGram (Z w.1)‖ ≤ (1-q^2)*((factorScoreRms g)^2*_)
  calc
    _ ≤ dccRankOneDominance*K := mul_le_mul_of_nonneg_left hn dccRankOneDominance_nonneg
    _ ≤ (1/100)*(∑ j, (b j)^2) := by linarith only [hb]
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hRet hs

private theorem normalizedScore_cross_noise_le (x : Fin T → ℝ) (hx : rankOneScoreNormalized x)
    (z : Fin T → ℝ) {M : ℝ} (hM : 0 ≤ M) (hz : (∑ t, (z t)^2) ≤ (T : ℝ)*M^2) :
    |∑ t, x t*z t| ≤ (T : ℝ)*M := by
  apply (sq_le_sq₀ (abs_nonneg _) (mul_nonneg (Nat.cast_nonneg T) hM)).mp
  rw [sq_abs]
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x z
  rw [show (∑ t, (x t)^2) = (T : ℝ) from hx] at h
  exact (h.trans (mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg T))).trans_eq (by ring)

/-- The fitted latent factor has a nonzero loading at the same penalty
that removes all protected loadings. A fixed (dimension-independent)
true loading on one signal column suffices. -/
theorem factorRawOLS_sofar_nonzero (hT : 0 < T) (Z : Matrix (Fin T) (Fin N) ℝ)
    (x f : Fin T → ℝ) (a b : Fin N → ℝ) (hx : factorScoreRms x ≠ 0) (hf : factorScoreRms f ≠ 0)
    (i : Fin N) (M : ℝ) (hM : 0 < M) (hZ : ∀ t, |Z t i| ≤ M)
    (hb : 4*M ≤ factorScoreRms f*b i)
    (hq : |dccScoreOverlap (factorNormalizedScore x) (factorNormalizedScore f)| ≤ 1/2)
    {bHat : Fin N → ℝ} {fHat : Fin T → ℝ}
    (hMin : IsRankOneSofarMin (factorRawOLSResidual (Z+Matrix.vecMulVec f b+Matrix.vecMulVec x a) x)
      ((T : ℝ)*M) bHat fHat) : bHat ≠ 0 := by
  let X := factorNormalizedScore x
  let F := factorNormalizedScore f
  let A (j : Fin N) := factorScoreRms x*a j
  let B (j : Fin N) := factorScoreRms f*b j
  let E := scalarFactorOLSResidual Z X
  let q := dccScoreOverlap X F
  have ht : (0:ℝ) < T := by exact_mod_cast hT
  have hX : rankOneScoreNormalized X := factorNormalizedScore_normalized hT x hx
  have hF : rankOneScoreNormalized F := factorNormalizedScore_normalized hT f hf
  have hout (u : Fin T → ℝ) (v : Fin N → ℝ) (hu : factorScoreRms u ≠ 0) :
      Matrix.vecMulVec (factorNormalizedScore u) (fun j => factorScoreRms u*v j) = Matrix.vecMulVec u v := by
    ext t j
    simp only [Matrix.vecMulVec_apply, factorNormalizedScore]
    field_simp
  have hPanel : factorRawOLSResidual (Z+Matrix.vecMulVec f b+Matrix.vecMulVec x a) x =
      Matrix.vecMulVec (residualLatentScore X F) B + E := by
    rw [factorRawOLSResidual_as_normalized hT _ x hx, ← hout x a hx, ← hout f b hf]
    exact scalarFactorOLSResidual_add_latent hT Z X F A B hX
  have hE : (∑ t, (E t i)^2) ≤ (T : ℝ)*M^2 := by
    have h := scalarFactorOLSResidual_energy_decomposition hT Z X hX i 0
    simp only [mul_zero, sub_zero] at h
    have hZ2 : (∑ t, (Z t i)^2) ≤ (T : ℝ)*M^2 := calc
      _ ≤ ∑ _ : Fin T, M^2 := Finset.sum_le_sum fun t _ => by
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hZ t) 2
      _ = _ := by simp
    change _ ≤ _ at hZ2
    linarith only [hZ2, h, mul_nonneg ht.le (sq_nonneg (scalarFactorOLS Z X i))]
  have hNoise := (abs_le.mp (normalizedScore_cross_noise_le F hF (fun t => E t i) hM.le hE)).1
  have hFX : (∑ t, F t*X t) = (T : ℝ)*q := by
    unfold q dccScoreOverlap
    simp_rw [mul_comm (F _) (X _)]
    field_simp
  have he (t : Fin T) : F t*((Matrix.vecMulVec (residualLatentScore X F) B+E) t i) =
      B i*(F t)^2-(B i*q)*(F t*X t)+F t*E t i := by
    simp only [Matrix.add_apply, Matrix.vecMulVec_apply, residualLatentScore, q]
    ring
  have hqr : (3/4 : ℝ) ≤ 1-q^2 := by
    have h := pow_le_pow_left₀ (abs_nonneg q) hq 2
    rw [sq_abs] at h
    linarith
  have hTM := mul_pos ht hM
  have hB : 4*M ≤ B i := hb
  have hB₀ := (mul_nonneg (by norm_num : (0:ℝ) ≤ 4) hM.le).trans hB
  have hs : 3*M ≤ B i*(1-q^2) := calc
    _ = (4*M)*(3/4) := by ring
    _ ≤ _ := mul_le_mul hB hqr (by norm_num) hB₀
  refine rankOneSofarMin_loadings_ne_zero_of_witness hT hTM.le hMin F hF i ?_
  rw [hPanel]
  unfold rankOneSofarCross
  simp_rw [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [show (∑ t, (F t)^2) = (T:ℝ) from hF, hFX]
  apply lt_of_lt_of_le _ (le_abs_self _)
  nlinarith only [mul_le_mul_of_nonneg_left hs ht.le, hNoise, hTM]

end
end PoetFormal.DCC
