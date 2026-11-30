import PoetFormal.DCCFullCorrelationLikelihood
import PoetFormal.MeasurableCompactMinimizer
import Mathlib.Analysis.Matrix.MeasurableSpace

/-! Existence of full-dimensional DCC correlation QML fits with a
positive semidefinite target and identity initialization. -/

open MeasureTheory
open scoped Matrix BigOperators

namespace PoetFormal.DCC

noncomputable section

variable {d n : ℕ}

/-- Gaussian correlation loss at dates 1 through n, using the state
updated by the previous date's shock and the current standardized shock. -/
def initializedFullCorrelationLoss (q : DCCInputs d) (n : ℕ) : ℝ :=
  gaussianCorrelationSampleLoss (fun t : Fin n => conditionalCovariance (fun _ => 1)
    (rawState q (t.val+1))) (fun t => q.shock (t.val+1))

theorem fullQmlRawState_posDef (q : DCCInputs d) (ha : 0 ≤ q.a) (hb : 0 < q.b)
    (hs : q.a+q.b ≤ 1) (hS : q.target.PosSemidef) (hI : q.initial.PosDef) :
    ∀ k, (rawState q k).PosDef := by
  intro k
  induction k with
  | zero => exact hI
  | succ k ih =>
    have hz : (Matrix.vecMulVec (q.shock k) (q.shock k)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (q.shock k)
    exact Matrix.PosDef.posSemidef_add
      ((hS.smul (show 0 ≤ 1-q.a-q.b by linarith)).add (hz.smul ha)) (ih.smul hb)

/-- A positive definite target supplies the strictly positive term at
every date, including when the coefficient of the previous state is zero. -/
theorem fullQmlRawState_posDef_of_posDefTarget (q : DCCInputs d) (ha : 0 ≤ q.a) (hb : 0 ≤ q.b)
    (hs : q.a+q.b < 1) (hS : q.target.PosDef) (hI : q.initial.PosDef) :
    ∀ k, (rawState q k).PosDef := by
  intro k
  induction k with
  | zero => exact hI
  | succ k ih =>
    have hz : (Matrix.vecMulVec (q.shock k) (q.shock k)).PosSemidef := by
      simpa using Matrix.posSemidef_vecMulVec_self_star (q.shock k)
    exact ((hS.smul (show 0 < 1-q.a-q.b by linarith)).add_posSemidef
      (hz.smul ha)).add_posSemidef (ih.posSemidef.smul hb)

theorem fullQmlCorrelation_posDef {Q : Matrix (Fin d) (Fin d) ℝ} (hQ : Q.PosDef) :
    (conditionalCovariance (fun _ => 1) Q).PosDef := by
  let D := diagonalScale (fun _ => 1) Q
  have hD : 0 < D.det := by
    unfold D diagonalScale
    rw [Matrix.det_diagonal]
    exact Finset.prod_pos fun i _ => one_div_pos.mpr (Real.sqrt_pos.mpr (hQ.diag_pos (i := i)))
  have hu : IsUnit D := (Matrix.isUnit_iff_isUnit_det D).mpr (isUnit_iff_ne_zero.mpr hD.ne')
  have h := hQ.conjTranspose_mul_mul_same (Matrix.mulVec_injective_iff_isUnit.mpr hu)
  simpa [conditionalCovariance,D,diagonalScale] using h

/-- Joint continuity in the inputs whenever the raw states are positive definite. -/
theorem initializedFullCorrelationLoss_continuous_of_posDef {X : Type*} [TopologicalSpace X]
    (q : X → DCCInputs d) (ha : Continuous (fun x => (q x).a))
    (hb : Continuous (fun x => (q x).b)) (hS : Continuous (fun x => (q x).target))
    (hI : Continuous (fun x => (q x).initial)) (hz : ∀ t, Continuous (fun x => (q x).shock t))
    (hp : ∀ x t, (rawState (q x) t).PosDef) (n : ℕ) :
    Continuous (fun x => initializedFullCorrelationLoss (q x) n) := by
  have hQ (t : ℕ) : Continuous (fun x => rawState (q x) t) := by
    induction t with
    | zero => exact hI
    | succ t ih => exact ((((continuous_const.sub ha).sub hb).smul hS).add
        (ha.smul ((hz t).matrix_vecMulVec (hz t)))).add (hb.smul ih)
  let R (t : ℕ) (x : X) := conditionalCovariance (fun _ => 1) (rawState (q x) t)
  have hR (t : ℕ) : Continuous (R t) := by
    have hD : Continuous (fun x => diagonalScale (fun _ => 1) (rawState (q x) t)) :=
      (continuous_pi fun i => continuous_const.div ((hQ t).matrix_elem i i).sqrt
        (fun x => (Real.sqrt_pos.mpr ((hp x t).diag_pos (i := i))).ne')).matrix_diagonal
    exact (hD.matrix_mul (hQ t)).matrix_mul hD
  have hDet (t : ℕ) (x : X) : (R t x).det ≠ 0 := (fullQmlCorrelation_posDef (hp x t)).det_pos.ne'
  have hInv (t : ℕ) : Continuous (fun x => (R t x)⁻¹) := by
    simp only [Matrix.inv_def,Ring.inverse_eq_inv]
    exact ((hR t).matrix_det.inv₀ (hDet t)).smul (hR t).matrix_adjugate
  unfold initializedFullCorrelationLoss gaussianCorrelationSampleLoss
  apply Continuous.const_mul
  apply continuous_finsetSum
  intro t _
  exact ((hR (t.val+1)).matrix_det.log (hDet _)).add
    ((hz _).dotProduct ((hInv _).matrix_mulVec (hz _)))

/-- A target matrix and the finite shock record from the presample date
zero through date n. -/
abbrev FullCorrelationQmlDataWith (d n : ℕ) (P : Matrix (Fin d) (Fin d) ℝ → Prop) :=
  {S : Matrix (Fin d) (Fin d) ℝ // P S} × (Fin (n+1) → Fin d → ℝ)

abbrev FullCorrelationQmlData (d n : ℕ) := FullCorrelationQmlDataWith d n Matrix.PosSemidef

abbrev PositiveFullCorrelationQmlData (d n : ℕ) := FullCorrelationQmlDataWith d n Matrix.PosDef

def finiteFullCorrelationQmlInputs {P : Matrix (Fin d) (Fin d) ℝ → Prop}
    (y : FullCorrelationQmlDataWith d n P) (p : ℝ × ℝ) : DCCInputs d :=
  ⟨p.1,p.2,y.1.val,fun t => if h : t < n+1 then y.2 ⟨t,h⟩ else 0,1⟩

private theorem exists_fullQmlFit_of_states (d n : ℕ)
    (P : Matrix (Fin d) (Fin d) ℝ → Prop) (K : Set (ℝ × ℝ)) (hK : IsCompact K) (hne : K.Nonempty)
    (hstate : ∀ (y : FullCorrelationQmlDataWith d n P) (p : K) t,
      (rawState (finiteFullCorrelationQmlInputs y p.val) t).PosDef) :
    ∃ fit : FullCorrelationQmlDataWith d n P → K, Measurable fit ∧
      ∀ y (p : K), initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs y (fit y).val) n ≤
        initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs y p.val) n := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  let : Nonempty K := hne.to_subtype
  let Y := FullCorrelationQmlDataWith d n P
  let q (u : Y × K) := finiteFullCorrelationQmlInputs u.1 u.2.val
  have hp : Continuous (fun u : Y × K => u.2.val) := continuous_subtype_val.comp continuous_snd
  have hS : Continuous (fun u : Y × K => u.1.1.val) := continuous_subtype_val.comp continuous_fst.fst
  have hz (t : ℕ) : Continuous (fun u : Y × K => (q u).shock t) := by
    by_cases h : t < n+1
    · have hsample : Continuous (fun u : Y × K => u.1.2) := continuous_fst.snd
      have hh := (continuous_apply (A := fun _ : Fin (n+1) => Fin d → ℝ) ⟨t,h⟩).comp hsample
      simpa only [q,finiteFullCorrelationQmlInputs,dite_eq_left h,Function.comp_def] using hh
    · simp only [q,finiteFullCorrelationQmlInputs,dite_eq_right h]
      exact continuous_const
  have hJ := initializedFullCorrelationLoss_continuous_of_posDef q hp.fst hp.snd hS continuous_const hz
    (fun u => hstate u.1 u.2) n
  let J (y : Y) (p : K) := initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs y p.val) n
  exact exists_measurable_compactMinimizer (K := ↥K) (Ω := Y) J
    (fun y => Continuous.uncurry_left (f := J) y hJ)
    (fun p => (Continuous.uncurry_right (f := J) p hJ).measurable)

/-- A measurable exact minimizer for a possibly singular target, when
persistence is strictly positive on the nonempty compact parameter domain. -/
theorem exists_measurable_fullCorrelationQmlFit (d n : ℕ) (K : Set (ℝ × ℝ))
    (hK : IsCompact K) (hne : K.Nonempty) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hlegal : ∀ p ∈ K, 0 ≤ p.1 ∧ b₀ ≤ p.2 ∧ p.1+p.2 < 1) :
    ∃ fit : FullCorrelationQmlData d n → K, Measurable fit ∧
      ∀ y (p : K), initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs y (fit y).val) n ≤
        initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs y p.val) n := by
  exact exists_fullQmlFit_of_states d n Matrix.PosSemidef K hK hne fun y p =>
    fullQmlRawState_posDef _ (hlegal _ p.property).1 (hb₀.trans_le (hlegal _ p.property).2.1)
      (hlegal _ p.property).2.2.le y.1.property Matrix.PosDef.one

/-- For a positive definite sample target the compact parameter domain
can contain b = 0, including at (7/24,0). -/
theorem exists_measurable_fullCorrelationQmlFit_of_posDefTarget (d n : ℕ) (K : Set (ℝ × ℝ))
    (hK : IsCompact K) (hne : K.Nonempty)
    (hlegal : ∀ p ∈ K, 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1+p.2 < 1) :
    ∃ fit : PositiveFullCorrelationQmlData d n → K, Measurable fit ∧
      ∀ y (p : K), initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs y (fit y).val) n ≤
        initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs y p.val) n := by
  exact exists_fullQmlFit_of_states d n Matrix.PosDef K hK hne fun y p =>
    fullQmlRawState_posDef_of_posDefTarget _ (hlegal _ p.property).1 (hlegal _ p.property).2.1
      (hlegal _ p.property).2.2 y.1.property Matrix.PosDef.one

theorem standardizedShockTarget_posSemidef {p q : ℕ} (g : MarginalGarchInputs d p q) (n : ℕ) :
    (standardizedShockTarget g n).PosSemidef := by
  let V := Matrix.of fun i s => standardizedShockSample g n s i
  have hV : (V*Vᵀ).PosSemidef := by simpa using Matrix.posSemidef_self_mul_conjTranspose V
  exact hV.smul (inv_nonneg.mpr (Nat.cast_nonneg n))

theorem standardizedResidualTarget_zero_multiplier {p q : ℕ}
    (g : MarginalGarchInputs d p q) (n : ℕ) (rate : ℝ) :
    standardizedResidualTarget g n 0 rate = standardizedShockTarget g n := by
  have hz (x : ℝ) : softThreshold 0 x = x := sub_eq_zero.mp <| abs_eq_zero.mp <|
    le_antisymm (softThreshold_rule.deviation (l := 0) (z := x) le_rfl) (abs_nonneg _)
  ext i j
  simp [standardizedResidualTarget,thresholdedResidualTarget,offDiagonalThreshold,residualThresholdLevels,hz]

/-- The finite data for a given fitted marginal path and a positive
semidefinite target. -/
def fullCorrelationQmlDataOfGarch {p q : ℕ} {P : Matrix (Fin d) (Fin d) ℝ → Prop}
    (g : MarginalGarchInputs d p q) (n : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (hS : P S) :
    FullCorrelationQmlDataWith d n P :=
  (⟨S,hS⟩,fun t => standardizedMarginalShock g t.val)

theorem fullCorrelationQmlLoss_ofGarch_eq {p q : ℕ} {P : Matrix (Fin d) (Fin d) ℝ → Prop}
    (g : MarginalGarchInputs d p q) (n : ℕ) (S : Matrix (Fin d) (Fin d) ℝ) (hS : P S) (r : ℝ × ℝ) :
    initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs (fullCorrelationQmlDataOfGarch g n S hS) r) n =
      initializedFullCorrelationLoss (dccBlockFromGarch g r.1 r.2 S 1).inputs n := by
  let A := finiteFullCorrelationQmlInputs (fullCorrelationQmlDataOfGarch g n S hS) r
  let B := (dccBlockFromGarch g r.1 r.2 S 1).inputs
  have hz (j : ℕ) (hj : j ≤ n) : A.shock j = B.shock j := by
    simp only [A,B,finiteFullCorrelationQmlInputs,fullCorrelationQmlDataOfGarch,dccBlockFromGarch,
      dite_eq_left (show j < n+1 by omega)]
  have hQ (j : ℕ) (hj : j ≤ n) : rawState A j = rawState B j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [rawState,rawState,hz j (by omega),ih (by omega)]
      rfl
  have hR : (fun t : Fin n => conditionalCovariance (fun _ => 1) (rawState A (t.val+1))) =
      (fun t : Fin n => conditionalCovariance (fun _ => 1) (rawState B (t.val+1))) := by
    funext t
    rw [hQ (t.val+1) t.isLt]
  have hZ : (fun t : Fin n => A.shock (t.val+1)) = (fun t : Fin n => B.shock (t.val+1)) := by
    funext t
    exact hz (t.val+1) t.isLt
  change initializedFullCorrelationLoss A n = initializedFullCorrelationLoss B n
  unfold initializedFullCorrelationLoss
  rw [hR,hZ]

/-- For the zero-threshold instance of (3.13), the same measurable rule
attains the full correlation likelihood minimum on K for every marginal
input and every sample size. -/
theorem exists_fullCorrelationQmlFit_zero_threshold (d n : ℕ) (K : Set (ℝ × ℝ))
    (hK : IsCompact K) (hne : K.Nonempty) {b₀ : ℝ} (hb₀ : 0 < b₀)
    (hlegal : ∀ r ∈ K, 0 ≤ r.1 ∧ b₀ ≤ r.2 ∧ r.1+r.2 < 1) :
    ∃ fit : FullCorrelationQmlData d n → K, Measurable fit ∧
      ∀ (p q : ℕ) (g : MarginalGarchInputs d p q) (rate : ℝ) (r : K),
      let data := fullCorrelationQmlDataOfGarch g n (standardizedShockTarget g n)
        (standardizedShockTarget_posSemidef g n)
      let loss := fun (v : ℝ × ℝ) => initializedFullCorrelationLoss
        (dccBlockFromGarch g v.1 v.2 (standardizedResidualTarget g n 0 rate) 1).inputs n
      loss (fit data).val ≤ loss r.val := by
  obtain ⟨fit,hm,hMin⟩ := exists_measurable_fullCorrelationQmlFit d n K hK hne hb₀ hlegal
  refine ⟨fit,hm,fun p q g rate r => ?_⟩
  let S := standardizedShockTarget g n
  have hS : S.PosSemidef := standardizedShockTarget_posSemidef g n
  let data := fullCorrelationQmlDataOfGarch g n S hS
  have hh := hMin data r
  change initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs
    (fullCorrelationQmlDataOfGarch g n S hS) (fit data).val) n ≤ initializedFullCorrelationLoss
      (finiteFullCorrelationQmlInputs (fullCorrelationQmlDataOfGarch g n S hS) r.val) n at hh
  rw [fullCorrelationQmlLoss_ofGarch_eq,fullCorrelationQmlLoss_ofGarch_eq] at hh
  simpa only [standardizedResidualTarget_zero_multiplier] using hh

/-- On every data path whose (3.13) thresholded sample target is
positive definite, a single finite-data Borel rule attains the exact
full Gaussian criterion minimum. The domain may include b = 0. -/
theorem exists_fullCorrelationQmlFit_of_positive_threshold_target (d n : ℕ) (K : Set (ℝ × ℝ))
    (hK : IsCompact K) (hne : K.Nonempty)
    (hlegal : ∀ r ∈ K, 0 ≤ r.1 ∧ 0 ≤ r.2 ∧ r.1+r.2 < 1) :
    ∃ fit : PositiveFullCorrelationQmlData d n → K, Measurable fit ∧
      ∀ (p q : ℕ) (g : MarginalGarchInputs d p q) (c rate : ℝ)
        (hS : (standardizedResidualTarget g n c rate).PosDef) (r : K),
      let S := standardizedResidualTarget g n c rate
      let y := fullCorrelationQmlDataOfGarch (P := Matrix.PosDef) g n S hS
      let loss := fun (v : ℝ × ℝ) => initializedFullCorrelationLoss
        (dccBlockFromGarch g v.1 v.2 S 1).inputs n
      loss (fit y).val ≤ loss r.val := by
  obtain ⟨fit,hm,hMin⟩ := exists_measurable_fullCorrelationQmlFit_of_posDefTarget d n K hK hne hlegal
  refine ⟨fit,hm,fun p q g c rate hS r => ?_⟩
  let S := standardizedResidualTarget g n c rate
  let y := fullCorrelationQmlDataOfGarch (P := Matrix.PosDef) g n S hS
  have hh := hMin y r
  change initializedFullCorrelationLoss (finiteFullCorrelationQmlInputs
    (fullCorrelationQmlDataOfGarch (P := Matrix.PosDef) g n S hS) (fit y).val) n ≤ initializedFullCorrelationLoss
      (finiteFullCorrelationQmlInputs (fullCorrelationQmlDataOfGarch (P := Matrix.PosDef) g n S hS) r.val) n at hh
  rwa [fullCorrelationQmlLoss_ofGarch_eq,fullCorrelationQmlLoss_ofGarch_eq] at hh

end
end PoetFormal.DCC
