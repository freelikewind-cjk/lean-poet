import PoetFormal.CanonicalEigenbasis
import PoetFormal.SampleCovarianceSpectrum
import Mathlib.Analysis.SpecialFunctions.NonIntegrable
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.InfinitePi
import PoetFormal.PortfolioAsymptotic
import PoetFormal.GoldbergGaussianTransfer

/-! Goldberg–Papanicolaou–Shkolnik, *The Dispersion Bias* (2022), §4.
The raw-data proposition and the proved analytic statements are distinct declarations.
All divergent expectations use the nonnegative, extended Lebesgue integral. -/

open MeasureTheory ProbabilityTheory Filter Set Asymptotics
open scoped Topology ENNReal Interval Matrix RealInnerProductSpace

namespace PoetFormal.Goldberg
noncomputable section

/-- Equation (21), with s = ψ² and a = ⟪h,z⟫. -/
def tau (s a : ℝ) := (1 - s) * a / (s - a^2)

/-- Equation (17), with u = ⟪b,h⟫ and m = ⟪b,z⟫. -/
def bias (m a u : ℝ) := (m - a*u) / (1 - a^2)

/-- Equation (23). -/
def corrected (m s a u : ℝ) := (m*s - a*u) / (s-a^2)

theorem eq20_eq23 (m s a u : ℝ) (h₁ : 1-a^2 ≠ 0) (h₂ : s-a^2 ≠ 0) :
    bias m a u - tau s a * ((u-m*a)/(1-a^2)) = corrected m s a u := by
  unfold bias tau corrected
  field_simp
  ring

theorem eq23_transverse (m s a u : ℝ) (hs : s-a^2 ≠ 0) :
    corrected m s a u = m-a*(u-m*a)/(s-a^2) := by
  unfold corrected
  field_simp
  ring

/-- Angular mean square when the transverse coordinate has mean zero and the indicated variance. -/
def angularSquare (d : ℕ) (m s a : ℝ) :=
  m^2 + a^2 * (1-a^2) * (1-m^2) / ((d : ℝ)*(s-a^2)^2)

theorem angularSquare_of_moments {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (U : Ω → ℝ) (d : ℕ) (m s a : ℝ)
    (hs : s-a^2 ≠ 0) (hi : Integrable U μ) (hi₂ : Integrable (fun w => U w ^ 2) μ)
    (hmean : ∫ w, U w ∂μ = 0)
    (hvar : ∫ w, U w ^ 2 ∂μ = (1-a^2)*(1-m^2)/(d : ℝ)) :
    ∫ w, (corrected m s a (m*a+U w))^2 ∂μ = angularSquare d m s a := by
  let k := a/(s-a^2)
  have h (w : Ω) : (corrected m s a (m*a+U w))^2 =
      (m^2 + (-2*m*k)*U w) + k^2*(U w)^2 := by
    rw [eq23_transverse _ _ _ _ hs]
    dsimp [k]
    ring
  simp_rw [h]
  have hi₁ : Integrable (fun w => m^2 + (-2*m*k)*U w) μ :=
    (integrable_const (m^2)).add (hi.const_mul (-2*m*k))
  rw [integral_add hi₁ (hi₂.const_mul (k^2)),
      integral_add (integrable_const (m^2)) (hi.const_mul (-2*m*k)), integral_const, integral_const_mul,
      integral_const_mul, hmean, hvar]
  simp [angularSquare,k, div_eq_mul_inv, mul_pow, ← inv_pow]
  ring

/-- A continuous nonvanishing numerator divided by (x-c)² has infinite local integral.
The identity at c itself is deliberately not required. -/
theorem pole_not_intervalIntegrable {F N : ℝ → ℝ} {c l r : ℝ}
    (hN : ContinuousAt N c) (hn : N c ≠ 0)
    (hF : ∀ᶠ x in 𝓝[≠] c, F x = N x / (x-c)^2)
    (hlr : l ≠ r) (hc : c ∈ [[l,r]]) : ¬ IntervalIntegrable F volume l r := by
  apply not_intervalIntegrable_of_sub_inv_isBigO_punctured _ hlr hc
  have hNe : ∀ᶠ x in 𝓝[≠] c, N x ≠ 0 :=
    (hN.eventually_ne hn).filter_mono nhdsWithin_le_nhds
  have hxc : ∀ᶠ x in 𝓝[≠] c, x ≠ c := self_mem_nhdsWithin
  apply isBigO_of_div_tendsto_nhds (c := (0:ℝ))
  · filter_upwards [hF,hNe,hxc] with x hx hNx hcx
    rw [hx]
    exact fun hz => False.elim ((div_ne_zero hNx (pow_ne_zero _ (sub_ne_zero.mpr hcx))) hz)
  · have ht : ContinuousAt (fun x => (x-c)/N x) c :=
      (continuousAt_id.sub continuousAt_const).div hN hn
    have ht' : Tendsto (fun x => (x-c)/N x) (𝓝[≠] c) (𝓝 0) := by
      simpa only [sub_self,zero_div] using ht.tendsto.mono_left (nhdsWithin_le_nhds (s := {c}ᶜ))
    apply ht'.congr'
    filter_upwards [hF,hNe,hxc] with x hx hNx hcx
    change (x-c)/N x = (x-c)⁻¹ / F x
    rw [hx]
    field_simp [sub_ne_zero.mpr hcx]

/-- Any continuous angular density positive at √s gives an infinite angular second moment. -/
theorem angular_not_integrable {d : ℕ} (hd : 0 < d) {m s : ℝ}
    (hm : m^2 < 1) (hs : 0 < s) (hs' : s < 1)
    {w : ℝ → ℝ} (hw : ContinuousAt w (Real.sqrt s)) (hw' : 0 < w (Real.sqrt s)) :
    ¬IntervalIntegrable (fun a => w a * angularSquare d m s a) volume 0 1 := by
  let c := Real.sqrt s
  have hc : 0 < c := Real.sqrt_pos.2 hs
  have hc2 : c^2 = s := Real.sq_sqrt hs.le
  have hc1 : c < 1 := by nlinarith
  let N := fun a : ℝ => w a * (m^2 * (a-c)^2 +
                  a^2*(1-a^2)*(1-m^2)/((d:ℝ)*(a+c)^2))
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hnr : (d:ℝ)*(c+c)^2 ≠ 0 := by positivity
  have hNc : ContinuousAt N c := by
    dsimp [N]
    fun_prop (disch := first | assumption | positivity)
  have hpos : 0 < N c := by
    dsimp [N]
    rw [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add]
    exact mul_pos hw' (div_pos (mul_pos (mul_pos (sq_pos_of_pos hc) (by nlinarith)) (by linarith))
      (by positivity))
  apply pole_not_intervalIntegrable (N := N) hNc hpos.ne' _ (by norm_num)
    (by rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)]; exact ⟨hc.le,hc1.le⟩)
  have hap : ∀ᶠ x in 𝓝[≠] c, x+c ≠ 0 :=
    ((continuousAt_id.add (continuousAt_const (y := c))).eventually_ne (by dsimp; linarith)).filter_mono nhdsWithin_le_nhds
  filter_upwards [hap,self_mem_nhdsWithin] with x hplus hx
  have hn : x-c ≠ 0 := sub_ne_zero.mpr (show x ≠ c from hx)
  have hfac : s-x^2 = -(x-c)*(x+c) := by nlinarith
  unfold angularSquare
  dsimp [N]
  rw [hfac]
  field_simp [hn,hplus,hd'.ne']


abbrev Asset (p : ℕ) := EuclideanSpace ℝ (Fin p)

def unitDirection {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (v : E) : E :=
  ‖v‖⁻¹ • v

/-- Equations (17) and (19), prior to any rational simplification. -/
def directionBias {p : ℕ} (b z h : Asset p) : ℝ :=
  bias ⟪b,z⟫ ⟪h,z⟫ ⟪b,h⟫

def adjustedDirection {p : ℕ} (z h : Asset p) (s : ℝ) : Asset p :=
  unitDirection (h + tau s ⟪h,z⟫ • z)

theorem normalized_shift_bias {p : ℕ} (b z h : Asset p) (hz : ‖z‖ = 1)
    (hh : ‖h‖ = 1) (t : ℝ) (ha : 1-⟪h,z⟫^2 ≠ 0) :
    directionBias b z (unitDirection (h+t • z)) =
      bias ⟪b,z⟫ ⟪h,z⟫ ⟪b,h⟫ - t * ((⟪b,h⟫-⟪b,z⟫*⟪h,z⟫)/(1-⟪h,z⟫^2)) := by
  let a : ℝ := ⟪h,z⟫
  let L : ℝ := ‖h+t • z‖
  have hnorm : L^2 = 1 + 2*t*a + t^2 := by
    dsimp [L,a]
    rw [norm_add_sq_real, hh, norm_smul, hz, real_inner_smul_right, Real.norm_eq_abs]
    simp [sq_abs]
    ring
  have hden : L^2-(a+t)^2 = 1-a^2 := by rw [hnorm]; ring
  have hL : L ≠ 0 := by
    intro he
    have hvec : h+t • z = 0 := norm_eq_zero.mp he
    have hz' := congrArg (fun v : Asset p => ⟪v,z⟫) hvec
    simp only [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq,
      hz,one_pow,mul_one,inner_zero_left] at hz'
    have : a+t=0 := hz'
    exact ha (by rw [he,this] at hden; linarith)
  have hz₁ : ⟪unitDirection (h+t • z),z⟫ = (a+t)/L := by
    simp [unitDirection,L,a,real_inner_smul_left,inner_add_left,hz,
      div_eq_mul_inv,mul_comm]
    ring
  have hb₁ : ⟪b,unitDirection (h+t • z)⟫ = (⟪b,h⟫+t*⟪b,z⟫)/L := by
    simp [unitDirection,L,real_inner_smul_right,inner_add_right,div_eq_mul_inv,mul_comm]
    ring
  unfold directionBias
  rw [hz₁,hb₁]
  change bias _ ((a+t)/L) _ = bias _ a _ - t*((_-_*a)/(1-a^2))
  have hden' : 1-((a+t)/L)^2 = (1-a^2)/L^2 := by
    rw [← hden]
    field_simp [hL]
  unfold bias
  rw [hden']
  field_simp [hL,ha]
  rw [hnorm]
  ring

theorem adjusted_bias_eq23 {p : ℕ} (b z h : Asset p) (hz : ‖z‖ = 1)
    (hh : ‖h‖ = 1) (s : ℝ) (ha : 1-⟪h,z⟫^2 ≠ 0) (hs : s-⟪h,z⟫^2 ≠ 0) :
    directionBias b z (adjustedDirection z h s) = corrected ⟪b,z⟫ s ⟪h,z⟫ ⟪b,h⟫ := by
  unfold adjustedDirection
  rw [normalized_shift_bias b z h hz hh _ ha]
  exact eq20_eq23 _ _ _ _ ha hs

/-- A single probability space for every asset count. The 'none' seed is the market;
'some i' is the idiosyncratic return of security i. -/
abbrev Seeds := (Option ℕ × Fin 6) → ℝ

def seedLaw : Measure Seeds := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure seedLaw := by unfold seedLaw; infer_instance

theorem seeds_independent : iIndepFun (fun j (w : Seeds) => w j) seedLaw :=
  iIndepFun_infinitePi (X := fun _ x => x) (by fun_prop)

theorem seeds_standard_normal (j : Option ℕ × Fin 6) :
    seedLaw.map (fun w => w j) = gaussianReal 0 1 := Measure.infinitePi_map_eval _ j

def loading (i : ℕ) : ℝ := if i % 2 = 0 then 1/2 else 3/2

def returns (p : ℕ) (w : Seeds) : Matrix (Fin p) (Fin 6) ℝ :=
  fun i t => loading i.val * w (none,t) + w (some i.val,t)

def trueDirection (p : ℕ) : Asset p := unitDirection (WithLp.toLp 2 fun i : Fin p => loading i.val)

theorem trueDirection_unit {p : ℕ} (hp : 0 < p) : ‖trueDirection p‖ = 1 := by
  apply norm_smul_inv_norm (𝕜 := ℝ)
  intro h
  have hi := congrArg (fun x : Asset p => x ⟨0,hp⟩) h
  change loading 0 = 0 at hi
  norm_num [loading] at hi

/-- Both loading levels occur for p ≥ 2, so the population direction has a
nonzero projection perpendicular to the budget direction. -/
theorem witness_transverse {p : ℕ} (hp : 1 < p) :
    0 < 1 - ⟪trueDirection p, normalizedBudget p⟫^2 := by
  let v : Asset p := WithLp.toLp 2 fun i : Fin p => loading i.val
  let i : Fin p := ⟨0, by omega⟩
  let j : Fin p := ⟨1, hp⟩
  have hi : v i = 1/2 := by norm_num [v,i,loading]
  have hj : v j = 3/2 := by norm_num [v,j,loading]
  have hv : v ≠ 0 := by
    intro h
    have hi0 := congrArg (fun x : Asset p => x i) h
    change v i = 0 at hi0
    linarith
  have hb : ‖trueDirection p‖ = 1 := norm_smul_inv_norm (𝕜 := ℝ) hv
  have hz := normalizedBudget_norm (show 0 < p by omega)
  let m : ℝ := ⟪trueDirection p,normalizedBudget p⟫
  have hn : trueDirection p - m • normalizedBudget p ≠ 0 := by
    intro h
    have h' := sub_eq_zero.mp h
    have hdiff : (trueDirection p) i = (trueDirection p) j := by
      rw [h']
      rfl
    change ‖v‖⁻¹ * v i = ‖v‖⁻¹ * v j at hdiff
    have h' := mul_left_cancel₀ (inv_ne_zero (norm_ne_zero_iff.mpr hv)) hdiff
    linarith
  have hs := sq_pos_of_pos (norm_pos_iff.mpr hn)
  rw [norm_sub_sq_real, hb, norm_smul, hz, real_inner_smul_right, Real.norm_eq_abs,
    mul_one, sq_abs] at hs
  change 0 < 1-m^2
  change 0 < 1^2-2*(m*m)+m^2 at hs
  nlinarith only [hs]

/-- Equation (11), sorted leading eigenvector, with the paper's sign convention. -/
def leadingDirection {p n : ℕ} (hp : 0 < p) (Y : Matrix (Fin p) (Fin n) ℝ) : Asset p :=
  let S := spatialSampleSecondMoment Y
  let hsym := Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian Y)
  let h := canonicalEigenbasis (Matrix.toEuclideanCLM (𝕜 := ℝ) S) hsym (by simp)
    (EuclideanSpace.basisFun (Fin p) ℝ) (⟨0,hp⟩ : Fin p)
  if 0 ≤ ⟪h,normalizedBudget p⟫ then h else -h

/-- Equation (12). The average excludes zero eigenvalues and the leading index. -/
def relativeGap {p n : ℕ} (hp : 0 < p) (Y : Matrix (Fin p) (Fin n) ℝ) : ℝ := by
  classical
  let ev := orderedMatrixEigenvalues _ (spatialSampleSecondMoment_isHermitian Y)
  let tail := Finset.univ.filter fun i => i ≠ (⟨0,hp⟩ : Fin p) ∧ ev i ≠ 0
  let l := (∑ i ∈ tail, ev i)/(tail.card : ℝ)
  exact (ev ⟨0,hp⟩ - l) / ev ⟨0,hp⟩

def sampleBias {p n : ℕ} (hp : 0 < p) (b : Asset p) (Y : Matrix (Fin p) (Fin n) ℝ) : ℝ :=
  let z := normalizedBudget p
  directionBias b z (adjustedDirection z (leadingDirection hp Y) (relativeGap hp Y))

def gaussianSecondMoment (p : ℕ) (hp : 0 < p) : ℝ≥0∞ :=
  ∫⁻ w, ENNReal.ofReal ((sampleBias hp (trueDirection p) (returns p w))^2) ∂seedLaw

/-- The exact stronger claim made for the six-day Gaussian example. A proposition, not an axiom. -/
def GaussianCounterexample : Prop :=
  ∀ (p : ℕ) (hp : 6 < p), gaussianSecondMoment p (by omega) = ∞

/-- Equation (25) on the stated Gaussian witness, even after omitting p ≤ 6. -/
def GaussianConjectureBound : Prop :=
  (⨆ p : {k : ℕ // 6 < k}, (p.val : ℝ≥0∞) * gaussianSecondMoment p.val (by have := p.property; omega)) < ∞

/-- The literal supremum in (25) for our fixed six-day market, over positive asset counts.
The contradiction below uses only p = 7, where p exceeds the sample size. -/
def PaperBoundOnWitness : Prop :=
  (⨆ p : {k : ℕ // 0 < k}, (p.val : ℝ≥0∞) * gaussianSecondMoment p.val p.property) < ∞

theorem restrict_paper_bound (h : PaperBoundOnWitness) : GaussianConjectureBound := by
  apply lt_of_le_of_lt _ h
  apply iSup_le
  intro p
  exact le_iSup (fun j : {k : ℕ // 0 < k} =>
    (j.val : ℝ≥0∞) * gaussianSecondMoment j.val j.property)
    ⟨p.val, by have := p.property; omega⟩

theorem refutes_bound_of_infinite_at_seven (h : gaussianSecondMoment 7 (by decide) = ∞) :
    ¬ GaussianConjectureBound := by
  unfold GaussianConjectureBound
  intro hf
  have h7 := (le_iSup (fun p : {k : ℕ // 6 < k} =>
    (p.val : ℝ≥0∞) * gaussianSecondMoment p.val (by have := p.property; omega)) ⟨7,by decide⟩).trans_lt hf
  change (7:ℝ≥0∞) * gaussianSecondMoment 7 _ < ∞ at h7
  simp [h] at h7

theorem refutes_bound_of_gaussianCounterexample (h : GaussianCounterexample) : ¬ GaussianConjectureBound :=
  refutes_bound_of_infinite_at_seven (h 7 (by decide))

theorem angular_lintegral_top {d : ℕ} (hd : 0 < d) {m s : ℝ}
    (hm : m^2 < 1) (hs : 0 < s) (hs' : s < 1)
    {w : ℝ → ℝ} (hw : ContinuousAt w (Real.sqrt s)) (hw' : 0 < w (Real.sqrt s))
    (hwm : Measurable w) (hwn : ∀ a ∈ Ioo (0:ℝ) 1, 0 ≤ w a) :
    ∫⁻ a in Ioo (0:ℝ) 1, ENNReal.ofReal (w a * angularSquare d m s a) = ∞ := by
  by_contra hf
  have hnn : ∀ᵐ a ∂volume.restrict (Ioo (0:ℝ) 1), 0 ≤ w a * angularSquare d m s a := by
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with a ha
    have ha₂ : 0 ≤ 1-a^2 := by nlinarith [ha.1,ha.2,mul_nonneg ha.1.le (sub_nonneg.mpr ha.2.le)]
    unfold angularSquare
    exact mul_nonneg (hwn a ha) (add_nonneg (sq_nonneg _) (div_nonneg
      (mul_nonneg (mul_nonneg (sq_nonneg _) ha₂) (by linarith)) (by positivity)))
  have hmeas : Measurable (fun a => w a * angularSquare d m s a) := by unfold angularSquare; fun_prop
  have hi := (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).1 hf
  apply angular_not_integrable hd hm hs hs' hw hw'
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0:ℝ) ≤ 1),
    integrableOn_Ioc_iff_integrableOn_Ioo]
  exact hi

theorem transfer_infinite_moment {Ω : Type*} [MeasurableSpace Ω] {P Q : Measure Ω}
    {c : ℝ≥0∞} (hc : c ≠ 0) (hdom : c • Q ≤ P) (f : Ω → ℝ≥0∞) (hf : ∫⁻ x, f x ∂Q = ∞) :
    ∫⁻ x, f x ∂P = ∞ := by
  apply top_unique
  have h := lintegral_mono' hdom (le_refl f)
  rwa [lintegral_smul_measure, smul_eq_mul,hf,ENNReal.mul_top hc] at h



/-- Polar normalization of (x,g_perp) cancels exactly from (23). R is the
squared norm of g_perp and y its scalar product with b-mz. -/
def coordinateBias (m s R y x : ℝ) := m - x*y/(s*R-(1-s)*x^2)

theorem normalized_coordinate_formula (m s R y x L : ℝ) (hL : L ≠ 0)
    (hL2 : L^2 = x^2+R) (hd : s*R-(1-s)*x^2 ≠ 0) :
    corrected m s (x/L) ((m*x+y)/L) = coordinateBias m s R y x := by
  have hd' : s-(x/L)^2 = (s*R-(1-s)*x^2)/L^2 := by
    field_simp [hL]
    nlinarith [congrArg (fun t : ℝ => s*t) hL2]
  have hdiff : (m*x+y)/L-m*(x/L) = y/L := by ring
  rw [eq23_transverse _ _ _ _ (hd' ▸ div_ne_zero hd (pow_ne_zero _ hL)),hdiff,hd']
  unfold coordinateBias
  congr 1
  rw [div_div_eq_mul_div]
  congr 1
  field_simp [hL]

/-- The exceptional angular contribution is already infinite in a single standard
normal coordinate, without an assumption about a conditional mean or a variance. -/
theorem gaussian_coordinate_infinite (m : ℝ) {s R y : ℝ}
    (hs : 0 < s) (hs' : s < 1) (hR : 0 < R) (hy : y ≠ 0) :
    ∫⁻ x, ENNReal.ofReal ((coordinateBias m s R y x)^2) ∂(gaussianReal 0 1) = ∞ := by
  let c := Real.sqrt (s*R/(1-s))
  have h1 : 0 < 1-s := sub_pos.mpr hs'
  have hc : 0 < c := Real.sqrt_pos.2 (by positivity)
  have hc2 : c^2 = s*R/(1-s) := Real.sq_sqrt (by positivity)
  have hvc : (1-s)*c^2 = s*R := by rw [hc2]; field_simp
  let B := fun x => m*(s*R-(1-s)*x^2)-x*y
  let N := fun x => gaussianPDFReal 0 1 x * (B x/(-(1-s)*(x+c)))^2
  let F := fun x => gaussianPDFReal 0 1 x * (coordinateBias m s R y x)^2
  have hDc : -(1-s)*(c+c) ≠ 0 := mul_ne_zero (neg_ne_zero.mpr h1.ne') (by positivity)
  have hBc : B c ≠ 0 := by dsimp [B]; rw [hvc]; simp [hc.ne',hy]
  have hN : ContinuousAt N c := by
    dsimp [N,B,gaussianPDFReal]
    fun_prop (disch := assumption)
  have hNne : N c ≠ 0 := mul_ne_zero (gaussianPDFReal_pos 0 1 c one_ne_zero).ne'
    (pow_ne_zero _ (div_ne_zero hBc hDc))
  have hn : ¬ IntervalIntegrable F volume c (c+1) := by
    apply pole_not_intervalIntegrable (N := N) hN hNne _ (by linarith)
      (by rw [uIcc_of_le (by linarith)]; exact ⟨le_rfl,by linarith⟩)
    have hxp : ∀ᶠ x in 𝓝[≠] c, x+c ≠ 0 :=
      ((continuousAt_id.add (continuousAt_const (y := c))).eventually_ne (by dsimp; linarith)).filter_mono
        nhdsWithin_le_nhds
    filter_upwards [hxp,self_mem_nhdsWithin] with x hp hx
    have hm' : x-c ≠ 0 := sub_ne_zero.mpr (show x ≠ c from hx)
    have hfac : s*R-(1-s)*x^2 = (-(1-s)*(x+c))*(x-c) := by
      linear_combination -hvc
    dsimp [F,N,B,coordinateBias]
    rw [hfac]
    field_simp [hp,hm',h1.ne']
    ring
  have hfm : Measurable F := by unfold F coordinateBias; fun_prop
  have hnn : ∀ᵐ x ∂volume, 0 ≤ F x :=
    .of_forall fun x => mul_nonneg (gaussianPDFReal_nonneg _ _ _) (sq_nonneg _)
  have ht : ∫⁻ x, ENNReal.ofReal (F x) = ∞ := by
    by_contra h
    exact hn ((lintegral_ofReal_ne_top_iff_integrable hfm.aestronglyMeasurable hnn).1 h).intervalIntegrable
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero, lintegral_withDensity_eq_lintegral_mul _
    (measurable_gaussianPDF 0 1) (by unfold coordinateBias; fun_prop)]
  convert ht using 1
  apply lintegral_congr
  intro x
  exact (ENNReal.ofReal_mul (gaussianPDFReal_nonneg 0 1 x)).symm

/-- The factor X_j is uncorrelated with each noise coordinate; all noise variables
are mutually independent even across observation days. -/
theorem seed_mean (j : Option ℕ × Fin 6) : ∫ w, w j ∂seedLaw = 0 := by
  have he : MeasurePreserving (fun w : Seeds => w j) seedLaw (gaussianReal 0 1) :=
    ⟨measurable_pi_apply j,seeds_standard_normal j⟩
  exact he.hasLaw.integral_eq.trans
    (integral_id_gaussianReal (μ := 0) (v := 1))

theorem distinct_seed_cross (i j : Option ℕ × Fin 6) (hne : i ≠ j) :
    ∫ w, w i * w j ∂seedLaw = 0 := by
  rw [(seeds_independent.indepFun hne).integral_fun_mul_eq_mul_integral
    (measurable_pi_apply i).aestronglyMeasurable (measurable_pi_apply j).aestronglyMeasurable,seed_mean,zero_mul]

theorem seed_abs_moment (j : Option ℕ × Fin 6) (k : ℕ) :
    Integrable (fun w => |w j| ^ k) seedLaw := by
  have h : MemLp id k (seedLaw.map (fun w => w j)) := by
    rw [seeds_standard_normal]
    exact memLp_id_gaussianReal' k (by finiteness)
  have hLp := h.comp_of_map (measurable_pi_apply j).aemeasurable
  simpa [Function.comp_def,Real.norm_eq_abs] using hLp.integrable_norm_pow'



/-- A normalized independent Gaussian vector. The first coordinate is along z and
the next is along the component of b perpendicular to z. -/
def gaussianSphereBias {k : ℕ} (m q s : ℝ) (v : (Fin (k+1) → ℝ) × ℝ) : ℝ :=
  let L := Real.sqrt (v.2^2 + ∑ i, v.1 i ^ 2)
  corrected m s (v.2/L) ((m*v.2+q*v.1 0)/L)

private theorem normal_ae_ne (r : ℝ) : ∀ᵐ x ∂gaussianReal 0 1, x ≠ r := by
  have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
  exact compl_mem_ae_iff.mpr (measure_singleton r)

theorem gaussianSphereBias_infinite (k : ℕ) (m : ℝ) {q s : ℝ}
    (hq : q ≠ 0) (hs : 0 < s) (hs' : s < 1) :
    ∫⁻ v, ENNReal.ofReal ((gaussianSphereBias (k := k) m q s v)^2)
      ∂(Measure.pi (fun _ : Fin (k+1) => gaussianReal 0 1)).prod (gaussianReal 0 1) = ∞ := by
  let P := Measure.pi (fun _ : Fin (k+1) => gaussianReal 0 1)
  have ha : ∀ᵐ g : Fin (k+1) → ℝ ∂P, g 0 ≠ 0 := by
    have hpr := measurePreserving_eval (fun _ : Fin (k+1) => gaussianReal 0 1) 0
    have h0 := normal_ae_ne 0
    exact hpr.quasiMeasurePreserving.ae h0
  have hmeas : Measurable (fun v => ENNReal.ofReal ((gaussianSphereBias (k := k) m q s v)^2)) := by
    unfold gaussianSphereBias corrected
    fun_prop
  rw [lintegral_prod _ hmeas.aemeasurable]
  change ∫⁻ g, ∫⁻ x, _ ∂(gaussianReal 0 1) ∂P = ∞
  have he : ∀ᵐ g : Fin (k+1) → ℝ ∂P, (∫⁻ x, ENNReal.ofReal
      ((gaussianSphereBias m q s (g,x))^2) ∂(gaussianReal 0 1)) = ∞ := by
    filter_upwards [ha] with g hg
    let R := ∑ i, g i ^ 2
    have hR : 0 < R := lt_of_lt_of_le (sq_pos_of_ne_zero hg)
      (Finset.single_le_sum (f := fun i => g i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
    let c := Real.sqrt (s*R/(1-s))
    have hc : c^2 = s*R/(1-s) := Real.sq_sqrt (by positivity)
    have h1 : 0 < 1-s := by linarith
    rw [← gaussian_coordinate_infinite m hs hs' hR (mul_ne_zero hq hg)]
    apply lintegral_congr_ae
    filter_upwards [normal_ae_ne c,normal_ae_ne (-c)] with x hxc hneg
    have hD : s*R-(1-s)*x^2 ≠ 0 := by
      intro heq
      have hc' := (eq_div_iff h1.ne').mp hc
      have hsq : x^2 = c^2 := by apply mul_left_cancel₀ h1.ne'; nlinarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he|he
      · exact hxc he
      · exact hneg he
    have hL : 0 < x^2+R := by positivity
    exact congrArg (fun r : ℝ => ENNReal.ofReal (r^2)) (normalized_coordinate_formula
      m s R (q*g 0) x (Real.sqrt (x^2+R)) (Real.sqrt_pos.2 hL).ne' (Real.sq_sqrt hL.le) hD)
  rw [lintegral_congr_ae he]
  simp [P]


private theorem normal_reciprocal_coordinate :
    Integrable (fun x : ℝ => |x| ^ (-(2/3):ℝ)) (gaussianReal 0 1) := by
  let r : ℝ := -(2/3)
  let g := fun x : ℝ => |x|^r * Real.exp (-(1/2:ℝ)*x^2)
  have hpos : IntegrableOn g (Ioi 0) := by
    apply (integrableOn_rpow_mul_exp_neg_mul_sq (b := (1/2:ℝ)) (by norm_num)
      (s := r) (by dsimp [r]; norm_num)).congr_fun _ measurableSet_Ioi
    intro x hx
    simp [g,abs_of_pos (show 0 < x from hx)]
  have hg : Integrable g := by
    rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0:ℝ),integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_,hpos⟩
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding]
    simpa [Function.comp_def,g,neg_preimage] using hpos
  rw [gaussianReal_of_var_ne_zero 0 one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (.of_forall fun _ => gaussianPDF_lt_top)]
  apply (hg.const_mul (Real.sqrt (2*Real.pi))⁻¹).congr
  filter_upwards with x
  simp [g,r,gaussianPDFReal,div_eq_mul_inv]
  ring_nf

def market (w : Seeds) : Asset 6 := WithLp.toLp 2 fun t => w (none,t)

theorem six_day_inverse_fourth : Integrable (fun w => ‖market w‖ ^ (-4:ℝ)) seedLaw := by
  let P := Measure.pi (fun _ : Fin 6 => gaussianReal 0 1)
  let e := fun (w : Seeds) (t : Fin 6) => w (none,t)
  have hm : Measurable e := by dsimp [e]; fun_prop
  have hlaw : seedLaw.map e = P :=
    (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Option ℕ × Fin 6 => gaussianReal 0 1)
      (show Function.Injective (fun t : Fin 6 => ((none : Option ℕ),t)) from fun _ _ h => congrArg Prod.snd h)).trans
      (Measure.infinitePi_eq_pi _)
  have hp : Integrable (fun (x : Fin 6 → ℝ) => ∏ i, |x i| ^ (-(2/3):ℝ)) P :=
    Integrable.fintype_prod fun _ => normal_reciprocal_coordinate
  have hpi : Integrable (fun w : Seeds => ∏ i : Fin 6, |w (none,i)| ^ (-(2/3):ℝ)) seedLaw :=
    (show HasLaw e P seedLaw from ⟨hm.aemeasurable,hlaw⟩).integrable_comp hp
  have hmm : Measurable market := (WithLp.measurable_toLp 2 _).comp hm
  apply hpi.mono' ((hmm.norm.pow measurable_const).aestronglyMeasurable)
  have hne : ∀ᵐ w ∂seedLaw, ∀ i : Fin 6, w (none,i) ≠ 0 := by
    apply ae_all_iff.2
    intro i
    have h : MeasurePreserving (fun w : Seeds => w (none,i)) seedLaw (gaussianReal 0 1) :=
      ⟨measurable_pi_apply _,seeds_standard_normal _⟩
    exact h.quasiMeasurePreserving.ae (normal_ae_ne 0)
  filter_upwards [hne] with w hw
  rw [Real.norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  calc
    _ = ∏ _ : Fin 6, ‖market w‖ ^ (-(2/3):ℝ) := by
      simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin]
      rw [← Real.rpow_mul_natCast (norm_nonneg _)]
      norm_num
    _ ≤ _ := by
      apply Finset.prod_le_prod₀ (fun _ _ => Real.rpow_nonneg (norm_nonneg _) _)
      intro i _
      apply Real.rpow_le_rpow_of_nonpos (abs_pos.mpr (hw i)) _ (by norm_num)
      have hi := Finset.single_le_sum (s := Finset.univ) (f := fun t : Fin 6 => (market w t)^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [← EuclideanSpace.real_norm_sq_eq] at hi
      apply le_of_sq_le_sq _ (norm_nonneg _)
      simpa [sq_abs, market] using hi

theorem six_day_fourth : Integrable (fun w => ‖market w‖^4) seedLaw := by
  have h (i j : Fin 6) : Integrable (fun w : Seeds => (w (none,i))^2 * (w (none,j))^2) seedLaw := by
    have hi := seed_abs_moment (none,i) 4
    have hj := seed_abs_moment (none,j) 4
    apply (hi.add hj).mono' (by fun_prop)
    filter_upwards with w
    simp only [Real.norm_eq_abs,abs_mul,abs_pow,Pi.add_apply]
    nlinarith [sq_nonneg (|w (none,i)|^2-|w (none,j)|^2),sq_nonneg (|w (none,i)|^2),
      sq_nonneg (|w (none,j)|^2)]
  have hi := integrable_finsetSum Finset.univ (fun (i : Fin 6) _ =>
    integrable_finsetSum Finset.univ fun (j : Fin 6) _ => h i j)
  apply hi.congr
  filter_upwards with w
  change (∑ i : Fin 6, ∑ j : Fin 6, (w (none,i))^2*(w (none,j))^2) = ‖market w‖^4
  rw [show (4:ℕ) = 2*2 from rfl,pow_mul,EuclideanSpace.real_norm_sq_eq,pow_two,Finset.sum_mul]
  simp only [Finset.mul_sum,market,PiLp.toLp_apply]


def exposureMean (p : ℕ) := (∑ i ∈ Finset.range p, loading i)/(p:ℝ)
def exposureSecond (p : ℕ) := (∑ i ∈ Finset.range p, (loading i)^2)/(p:ℝ)
def dispersion (p : ℕ) := Real.sqrt ((∑ i ∈ Finset.range p,
    (loading i / exposureMean p - 1)^2)/(p:ℝ))

private theorem exposure_sums (p : ℕ) :
    (∑ i ∈ Finset.range p, loading i) = p - ((p%2:ℕ):ℝ)/2 ∧
    (∑ i ∈ Finset.range p, (loading i)^2) = 5/4*(p:ℝ) - ((p%2:ℕ):ℝ) := by
  induction p with
  | zero => norm_num
  | succ p ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,ih.1,ih.2]
    rcases (show p%2 = 0 ∨ p%2 = 1 by omega) with h|h
    · have h' : (p+1)%2 = 1 := by omega
      simp [loading,h,h']; constructor <;> ring
    · have h' : (p+1)%2 = 0 := by omega
      simp [loading,h,h']; constructor <;> ring

theorem exposure_mean_limit : Tendsto exposureMean atTop (𝓝 1) := by
  have hb := (tendsto_mod_div_atTop_nhds_zero_nat (m := 2) (by decide)).div_const 2
  have ht := (tendsto_const_nhds (x := (1:ℝ)) (f := atTop (α := ℕ))).sub hb
  apply (show Tendsto _ atTop (𝓝 (1:ℝ)) from by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
  dsimp [exposureMean]
  rw [(exposure_sums p).1]
  field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast hp.ne']

theorem exposure_second_limit : Tendsto exposureSecond atTop (𝓝 (5/4)) := by
  have hb := tendsto_mod_div_atTop_nhds_zero_nat (m := 2) (by decide)
  have ht := (tendsto_const_nhds (x := (5/4:ℝ)) (f := atTop (α := ℕ))).sub hb
  apply (show Tendsto _ atTop (𝓝 (5/4:ℝ)) from by simpa using ht).congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with p hp
  dsimp [exposureSecond]
  rw [(exposure_sums p).2]
  field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast hp.ne']

theorem exposure_dispersion_limit : Tendsto dispersion atTop (𝓝 (1/2)) := by
  have hlim := ((exposure_second_limit.div (exposure_mean_limit.pow 2) (by norm_num)).sub_const 1).sqrt
  have hsq : Real.sqrt (5/4/1^2-1) = (1/2:ℝ) :=
    (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).mpr (by norm_num)
  rw [hsq] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ),exposure_mean_limit.eventually_ne (by norm_num : (1:ℝ) ≠ 0)]
    with p hp hμ
  unfold dispersion
  congr 1
  have he (i : ℕ) : (loading i/exposureMean p-1)^2 =
      ((loading i)^2/(exposureMean p)^2-2*loading i/exposureMean p)+1 := by ring
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.sum_div,← Finset.mul_sum]
  have hsum : (∑ i ∈ Finset.range p, loading i) = exposureMean p * p := by
    unfold exposureMean
    field_simp [show (p:ℝ) ≠ 0 by exact_mod_cast hp.ne']
  rw [hsum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_one,Pi.div_apply,exposureSecond]
  field_simp [hμ,show (p:ℝ) ≠ 0 by exact_mod_cast hp.ne']
  ring


theorem seed_variance (j : Option ℕ × Fin 6) :
    Var[fun w : Seeds => w j; seedLaw] = 1 := by
  change Var[id ∘ (fun w : Seeds => w j); seedLaw] = 1
  rw [← variance_map (X := (id : ℝ → ℝ)) measurable_id.aemeasurable
    (show AEMeasurable (fun w : Seeds => w j) seedLaw from (measurable_pi_apply j).aemeasurable)]
  rw [seeds_standard_normal]
  simp

theorem uniform_eighth : ∃ C : ℝ, ∀ (i : ℕ) (t : Fin 6),
    Integrable (fun w : Seeds => (w (some i,t))^8) seedLaw ∧
    ∫ w : Seeds, (w (some i,t))^8 ∂seedLaw ≤ C := by
  use ∫ x : ℝ, x^8 ∂gaussianReal 0 1
  intro i t
  have h : HasLaw (fun w : Seeds => w (some i,t)) (gaussianReal 0 1) seedLaw :=
    ⟨(measurable_pi_apply _).aemeasurable,seeds_standard_normal _⟩
  constructor
  · simpa only [← sq_abs,show (8:ℕ) = 2*4 from rfl,pow_mul, sq_abs] using seed_abs_moment (some i,t) 8
  · exact (h.integral_comp (f := fun x : ℝ => x^8) (by fun_prop)).le

theorem market_coordinate_nonzero (t : Fin 6) : ∀ᵐ w ∂seedLaw, w (none,t) ≠ 0 :=
  (show MeasurePreserving (fun w : Seeds => w (none,t)) seedLaw (gaussianReal 0 1) from
    ⟨measurable_pi_apply _,seeds_standard_normal _⟩).quasiMeasurePreserving.ae (normal_ae_ne 0)

theorem leading_unit {p n : ℕ} (hp : 0 < p) (Y : Matrix (Fin p) (Fin n) ℝ) :
    ‖leadingDirection hp Y‖ = 1 := by
  unfold leadingDirection
  dsimp only
  split <;> simp [OrthonormalBasis.norm_eq_one]

theorem leading_sign {p n : ℕ} (hp : 0 < p) (Y : Matrix (Fin p) (Fin n) ℝ) :
    0 ≤ ⟪leadingDirection hp Y, normalizedBudget p⟫ := by
  unfold leadingDirection
  dsimp only
  split
  · assumption
  · rw [inner_neg_left]; linarith

theorem leading_eq {p n : ℕ} (hp : 0 < p) (Y : Matrix (Fin p) (Fin n) ℝ) :
    let S := spatialSampleSecondMoment Y
    Matrix.toEuclideanCLM (𝕜 := ℝ) S (leadingDirection hp Y) =
      orderedMatrixEigenvalues S (spatialSampleSecondMoment_isHermitian Y) ⟨0,hp⟩ • leadingDirection hp Y := by
  let S := spatialSampleSecondMoment Y
  let H := Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian Y)
  have he := canonicalEigenbasis_eigen (Matrix.toEuclideanCLM (𝕜 := ℝ) S) H (by simp)
    (EuclideanSpace.basisFun (Fin p) ℝ) (⟨0,hp⟩ : Fin p)
  unfold leadingDirection
  dsimp only
  split
  · exact he
  · rw [map_neg,smul_neg,he]; rfl

theorem leading_maximal {p n : ℕ} (hp : 0 < p) (Y : Matrix (Fin p) (Fin n) ℝ) (i : Fin p) :
    orderedMatrixEigenvalues _ (spatialSampleSecondMoment_isHermitian Y) i ≤
      orderedMatrixEigenvalues _ (spatialSampleSecondMoment_isHermitian Y) ⟨0,hp⟩ :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian Y)).eigenvalues_antitone
    (by simp) (show (⟨0,hp⟩ : Fin p) ≤ i from Nat.zero_le _)

theorem sampleBias_eq23 {p n : ℕ} (hp : 0 < p) (b : Asset p) (Y : Matrix (Fin p) (Fin n) ℝ)
    (ha : 1-⟪leadingDirection hp Y,normalizedBudget p⟫^2 ≠ 0)
    (hs : relativeGap hp Y-⟪leadingDirection hp Y,normalizedBudget p⟫^2 ≠ 0) :
    sampleBias hp b Y = corrected ⟪b,normalizedBudget p⟫ (relativeGap hp Y)
      ⟪leadingDirection hp Y,normalizedBudget p⟫ ⟪b,leadingDirection hp Y⟫ :=
  adjusted_bias_eq23 b _ _ (normalizedBudget_norm hp) (leading_unit hp Y) _ ha hs


abbrev Flat (p : ℕ) := (Fin p × Fin 6) → ℝ
def toPanel {p : ℕ} (x : Flat p) : Matrix (Fin p) (Fin 6) ℝ := fun i t => x (i,t)

private def seedIndex (p : ℕ) : Fin 6 ⊕ (Fin p × Fin 6) → Option ℕ × Fin 6
  | .inl t => (none,t)
  | .inr (i,t) => (some i.val,t)

private theorem seedIndex_inj (p : ℕ) : Function.Injective (seedIndex p) := by
  rintro (i|⟨i,t⟩) (j|⟨j,u⟩) h <;> simp_all [seedIndex,Fin.ext_iff]

theorem finitePanelLaw (p : ℕ) :
    MeasurePreserving (fun w : Seeds =>
      ((fun t : Fin 6 => w (none,t)), (fun j : Fin p × Fin 6 => w (some j.1.val,j.2))))
      seedLaw ((white (Fin 6)).prod (white (Fin p × Fin 6))) := by
  let idx := seedIndex p
  have h : MeasurePreserving (fun (w : Seeds) j => w (idx j)) seedLaw
      (white (Fin 6 ⊕ (Fin p × Fin 6))) := by
    refine ⟨by fun_prop,?_⟩
    exact (Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : Option ℕ × Fin 6 => gaussianReal 0 1)
      (seedIndex_inj p)).trans (Measure.infinitePi_eq_pi _)
  exact (measurePreserving_sumPiEquivProdPi (fun _ : Fin 6 ⊕ (Fin p × Fin 6) => gaussianReal 0 1)).comp h

/-- Infinite second moments for white *raw returns*, with exactly the same statistic,
transfer to the actual market-plus-noise returns. -/
theorem gaussian_returns_transfer (p : ℕ) (F : Flat p → ℝ≥0∞) (hm : Measurable F)
    (hf : ∫⁻ y, F y ∂white (Fin p × Fin 6) = ∞) :
    ∫⁻ w, F (fun j => returns p w j.1 j.2) ∂seedLaw = ∞ := by
  let D := fun (x : Fin 6 → ℝ) (j : Fin p × Fin 6) => loading j.1.val * x j.2
  have hD : Measurable D := by dsimp [D]; fun_prop
  have ho (x : Fin 6 → ℝ) : D (-x) = -D x := by ext j; simp [D]
  have hfm : Measurable (fun v : (Fin 6 → ℝ) × Flat p => F (v.2+D v.1)) :=
    hm.comp (measurable_snd.add (hD.comp measurable_fst))
  calc
    _ = ∫⁻ w, F ((fun j => w (some j.1.val,j.2))+D (fun t => w (none,t))) ∂seedLaw := by
      apply lintegral_congr
      intro w
      congr 1
      ext j
      exact add_comm _ _
    _ = _ := ((finitePanelLaw p).hasLaw.lintegral_comp (f := fun v => F (v.2+D v.1))
      hfm.aemeasurable).trans (white_to_factor D hD ho F hm hf)

open scoped Matrix.Norms.Elementwise
local instance {p n : ℕ} : MeasurableSpace (Matrix (Fin p) (Fin n) ℝ) := MeasurableSpace.pi
local instance {p n : ℕ} : BorelSpace (Matrix (Fin p) (Fin n) ℝ) :=
  inferInstanceAs (BorelSpace (Fin p → Fin n → ℝ))

private theorem spatialOperator_continuous (p n : ℕ) :
    Continuous fun Y : Matrix (Fin p) (Fin n) ℝ =>
      Matrix.toEuclideanCLM (𝕜 := ℝ) (spatialSampleSecondMoment Y) := by
  have hi : Continuous (fun Y : Matrix (Fin p) (Fin n) ℝ => Y) := continuous_id
  have hG : Continuous (spatialSampleSecondMoment (p := p) (T := n)) :=
    (hi.matrix_mul hi.matrix_transpose).const_smul ((n : ℝ)⁻¹)
  exact (Matrix.toEuclideanCLM (n := Fin p) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional.comp hG

private theorem spatialEV_continuous {p n : ℕ} (j : Fin p) :
    Continuous fun Y : Matrix (Fin p) (Fin n) ℝ =>
      orderedMatrixEigenvalues _ (spatialSampleSecondMoment_isHermitian Y) j := by
  apply continuous_iff_continuousAt.mpr
  intro U
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ,hδ,hclose⟩ := Metric.continuousAt_iff.mp
    ((spatialOperator_continuous p n).continuousAt (x := U)) ε hε
  refine ⟨δ,hδ,fun V hV => lt_of_le_of_lt ?_ (hclose hV)⟩
  have hVU := orderedMatrixEigenvalues_sub_le_norm _ _
    (spatialSampleSecondMoment_isHermitian V) (spatialSampleSecondMoment_isHermitian U) j
  have hUV := orderedMatrixEigenvalues_sub_le_norm _ _
    (spatialSampleSecondMoment_isHermitian U) (spatialSampleSecondMoment_isHermitian V) j
  rw [map_sub] at hVU
  rw [map_sub,norm_sub_rev] at hUV
  rw [Real.dist_eq,dist_eq_norm]
  exact abs_le.mpr ⟨by linarith only [hUV],hVU⟩

theorem leading_measurable {p n : ℕ} (hp : 0 < p) :
    Measurable (leadingDirection (n := n) hp) := by
  let H := fun Y : Matrix (Fin p) (Fin n) ℝ =>
    Matrix.isSymmetric_toEuclideanLin_iff.mpr (spatialSampleSecondMoment_isHermitian Y)
  have he := canonicalEigenbasis_measurable _ H (show Module.finrank ℝ (Asset p) = p by simp [Asset])
    (spatialOperator_continuous p n).measurable (fun j => (spatialEV_continuous j).measurable)
    (EuclideanSpace.basisFun (Fin p) ℝ) ⟨0,hp⟩
  unfold leadingDirection
  exact he.ite (measurableSet_le measurable_const (he.inner measurable_const)) he.neg

theorem gap_measurable {p n : ℕ} (hp : 0 < p) :
    Measurable (relativeGap (n := n) hp) := by
  classical
  let ev := fun (Y : Matrix (Fin p) (Fin n) ℝ) => orderedMatrixEigenvalues _
    (spatialSampleSecondMoment_isHermitian Y)
  let A := fun (i : Fin p) (Y : Matrix (Fin p) (Fin n) ℝ) => i ≠ ⟨0,hp⟩ ∧ ev Y i ≠ 0
  have hA (i : Fin p) : MeasurableSet {Y | A i Y} := by
    by_cases h : i = ⟨0,hp⟩
    · simp [A,h]
    · have he : {Y | A i Y} = {Y | ev Y i = 0}ᶜ := by
        ext Y
        exact ⟨fun hY => hY.2, fun hY => ⟨h,hY⟩⟩
      rw [he]
      exact (measurableSet_eq_fun (spatialEV_continuous (n := n) i).measurable
        (measurable_const (a := (0:ℝ)))).compl
  have num : Measurable fun Y => ∑ i, if A i Y then ev Y i else 0 :=
    Finset.measurable_sum _ fun i _ => (spatialEV_continuous i).measurable.ite (hA i) measurable_const
  have den : Measurable fun Y => (∑ i : Fin p, if A i Y then (1:ℕ) else 0 : ℕ) :=
    Finset.measurable_sum _ fun i _ => measurable_const.ite (hA i) measurable_const
  unfold relativeGap
  simp only [Finset.sum_filter,Finset.card_filter]
  exact ((spatialEV_continuous ⟨0,hp⟩).measurable.sub (num.div ((measurable_of_countable
    (fun k : ℕ => (k : ℝ))).comp den))).div
    (spatialEV_continuous ⟨0,hp⟩).measurable

theorem raw_loss_measurable {p : ℕ} (hp : 0 < p) (b : Asset p) :
    Measurable (fun y : Flat p => ENNReal.ofReal ((sampleBias hp b (toPanel y))^2)) := by
  have hY : Measurable (toPanel (p := p)) :=
    measurable_pi_iff.mpr fun i => measurable_pi_iff.mpr fun t => measurable_pi_apply (i,t)
  have hh := (leading_measurable (n := 6) hp).comp hY
  have hs := (gap_measurable (n := 6) hp).comp hY
  unfold sampleBias adjustedDirection tau directionBias bias unitDirection
  fun_prop

theorem gaussianSecondMoment_of_white_panel {p : ℕ} (hp : 0 < p)
    (hw : ∫⁻ y : Flat p, ENNReal.ofReal ((sampleBias hp (trueDirection p) (toPanel y))^2)
      ∂white (Fin p × Fin 6) = ∞) : gaussianSecondMoment p hp = ∞ :=
  gaussian_returns_transfer p _ (raw_loss_measurable hp (trueDirection p)) hw


/-- Sign-invariant sufficient statistics for (23): spectral gap, squared cosine
with z, and the product of the two cosines. -/
abbrev SpectralStats := ℝ × ℝ × ℝ

def panelStats {p : ℕ} (hp : 0 < p) (b : Asset p) (y : Flat p) : SpectralStats :=
  let h := leadingDirection hp (toPanel y)
  let a := ⟪h,normalizedBudget p⟫
  (relativeGap hp (toPanel y), a^2, a*⟪b,h⟫)

def statLoss (m : ℝ) (v : SpectralStats) : ℝ≥0∞ :=
  if v.2.1 = 1 then 0 else ENNReal.ofReal (((m*v.1-v.2.2)/(v.1-v.2.1))^2)

theorem statLoss_measurable (m : ℝ) : Measurable (statLoss m) := by
  unfold statLoss
  exact measurable_const.ite (measurableSet_eq_fun (measurable_fst.comp measurable_snd)
    measurable_const) (by fun_prop)

theorem statLoss_le_actual {p : ℕ} (hp : 0 < p) (b : Asset p) (y : Flat p) :
    statLoss ⟪b,normalizedBudget p⟫ (panelStats hp b y) ≤
      ENNReal.ofReal ((sampleBias hp b (toPanel y))^2) := by
  let a := ⟪leadingDirection hp (toPanel y),normalizedBudget p⟫
  let s := relativeGap hp (toPanel y)
  let u := ⟪b,leadingDirection hp (toPanel y)⟫
  let m := ⟪b,normalizedBudget p⟫
  change (if a^2 = 1 then 0 else ENNReal.ofReal (((m*s-a*u)/(s-a^2))^2)) ≤ _
  by_cases ha : a^2 = 1
  · rw [ite_eq_left ha]
    exact bot_le
  · rw [ite_eq_right ha]
    by_cases hd : s-a^2 = 0
    · simp [hd]
    · have hA : 1-a^2 ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
      rw [sampleBias_eq23 hp b _ hA hd]
      exact le_rfl

abbrev SphereSeed (k : ℕ) := (Fin (k+1) → ℝ) × ℝ
def sphereLaw (k : ℕ) := (white (Fin (k+1))).prod (gaussianReal 0 1)
instance (k : ℕ) : IsProbabilityMeasure (sphereLaw k) := by unfold sphereLaw; infer_instance

def sphereStats {k : ℕ} (m q : ℝ) (x : ℝ × SphereSeed k) : SpectralStats :=
  let L := Real.sqrt (x.2.2^2 + ∑ i, x.2.1 i ^ 2)
  let a := x.2.2/L
  (x.1, a^2, a*((m*x.2.2+q*x.2.1 0)/L))

private theorem sphereStats_measurable {k : ℕ} (m q : ℝ) :
    Measurable (sphereStats (k := k) m q) := by unfold sphereStats; fun_prop

private theorem sphereStatLoss_infinite (k : ℕ) (m : ℝ) {q s : ℝ} (hq : q ≠ 0)
    (hs : 0 < s) (hs' : s < 1) :
    ∫⁻ v, statLoss m (sphereStats (k := k) m q (s,v)) ∂sphereLaw k = ∞ := by
  rw [← gaussianSphereBias_infinite k m hq hs hs']
  apply lintegral_congr_ae
  have h0 : ∀ᵐ g : Fin (k+1) → ℝ ∂white (Fin (k+1)), g 0 ≠ 0 :=
    (measurePreserving_eval (fun _ : Fin (k+1) => gaussianReal 0 1) 0).quasiMeasurePreserving.ae (normal_ae_ne 0)
  have hh : ∀ᵐ v ∂sphereLaw k, v.1 0 ≠ 0 :=
    (measurePreserving_fst (μ := white (Fin (k+1))) (ν := gaussianReal 0 1)).quasiMeasurePreserving.ae h0
  filter_upwards [hh] with v hv
  let R := ∑ i, v.1 i ^ 2
  have hR : 0 < R := lt_of_lt_of_le (sq_pos_of_ne_zero hv)
    (Finset.single_le_sum (f := fun i => v.1 i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ 0))
  have hL : 0 < v.2^2+R := by positivity
  have ha : (v.2/Real.sqrt (v.2^2+R))^2 ≠ 1 := by
    rw [div_pow,Real.sq_sqrt hL.le]
    intro he
    have := (div_eq_iff hL.ne').mp he
    linarith
  unfold statLoss
  rw [ite_eq_right (show (sphereStats m q (s,v)).2.1 ≠ 1 from ha)]
  rfl

/-- Joint spectral law used by the analytic argument, proved from raw observations
in GoldbergCounterexample. The statistics are invariant under reversing the eigenvector. -/
def WhiteSpectralLaw (k : ℕ) : Prop :=
  let p := k+2
  let hp : 0 < p := by dsimp [p]; omega
  let b := trueDirection p
  let m : ℝ := ⟪b,normalizedBudget p⟫
  ∃ (ν : Measure ℝ) (_ : IsProbabilityMeasure ν) (q : ℝ), q ≠ 0 ∧ q^2 = 1-m^2 ∧
    (∀ᵐ s ∂ν, s ∈ Ioo (0:ℝ) 1) ∧
    HasLaw (panelStats hp b) ((ν.prod (sphereLaw k)).map (sphereStats m q)) (white (Fin p × Fin 6))

/-- A nonnegative loss may use any values on the zero denominators of (23). -/
theorem white_loss_of_spectralLaw (k : ℕ) (h : WhiteSpectralLaw k) (F : Flat (k+2) → ℝ≥0∞)
    (hF : ∀ y, statLoss ⟪trueDirection (k+2),normalizedBudget (k+2)⟫
      (panelStats (by omega) (trueDirection (k+2)) y) ≤ F y) :
    ∫⁻ y, F y ∂white (Fin (k+2) × Fin 6) = ∞ := by
  let p := k+2
  let b := trueDirection p
  let m : ℝ := ⟪b,normalizedBudget p⟫
  have hp : 0 < p := by dsimp [p]; omega
  obtain ⟨ν,hν,q,hq,_,hs,hlaw⟩ := h
  let _ : IsProbabilityMeasure ν := hν
  apply top_unique
  calc
    ∞ = ∫⁻ v, statLoss m (panelStats hp b v) ∂white (Fin p × Fin 6) := by
      rw [hlaw.lintegral_comp (statLoss_measurable m).aemeasurable,
        lintegral_map (statLoss_measurable m) (sphereStats_measurable m q),
        lintegral_prod]
      · symm
        calc
          _ = ∫⁻ _ : ℝ, ∞ ∂ν := by
            apply lintegral_congr_ae
            filter_upwards [hs] with s hS
            exact sphereStatLoss_infinite k m hq hS.1 hS.2
          _ = ∞ := by simp
      · exact ((statLoss_measurable m).comp (sphereStats_measurable m q)).aemeasurable
    _ ≤ _ := lintegral_mono hF

theorem gaussianSecondMoment_of_whiteSpectralLaw (k : ℕ) (h : WhiteSpectralLaw k) :
    gaussianSecondMoment (k+2) (by omega) = ∞ :=
  gaussianSecondMoment_of_white_panel _ (white_loss_of_spectralLaw k h _ (statLoss_le_actual _ _))

theorem divergent_for_every_extension (k : ℕ) (h : WhiteSpectralLaw k)
    (F : Flat (k+2) → ℝ≥0∞) (hm : Measurable F)
    (hreg : ∀ y, let v := panelStats (by omega) (trueDirection (k+2)) y
      v.2.1 ≠ 1 → v.1-v.2.1 ≠ 0 → F y =
        ENNReal.ofReal ((sampleBias (by omega) (trueDirection (k+2)) (toPanel y))^2)) :
    ∫⁻ w, F (fun j => returns (k+2) w j.1 j.2) ∂seedLaw = ∞ := by
  apply gaussian_returns_transfer _ F hm (white_loss_of_spectralLaw k h F _)
  intro y
  let v := panelStats (by omega) (trueDirection (k+2)) y
  by_cases hv : v.2.1 = 1
  · change statLoss _ v ≤ _
    simp only [statLoss,ite_eq_left hv]
    exact bot_le
  · by_cases hd : v.1-v.2.1 = 0
    · change statLoss _ v ≤ _
      simp [statLoss,hv,hd]
    · rw [hreg y hv hd]
      exact statLoss_le_actual _ _ _

theorem gaussianCounterexample_of_whiteSpectralLaw (h : ∀ k, 6 < k+2 → WhiteSpectralLaw k) :
    GaussianCounterexample := by
  intro p hp
  obtain ⟨k,rfl⟩ : ∃ k, p = k+2 := ⟨p-2,by omega⟩
  exact gaussianSecondMoment_of_whiteSpectralLaw k (h k hp)

/-- A single explicitly dimensioned random-matrix identity suffices to contradict (25). -/
theorem refutes_bound_of_whiteSpectralLaw_seven (h : WhiteSpectralLaw 5) :
    ¬ GaussianConjectureBound :=
  refutes_bound_of_infinite_at_seven (gaussianSecondMoment_of_whiteSpectralLaw 5 h)

theorem refutes_paper_bound_of_whiteSpectralLaw_seven (h : WhiteSpectralLaw 5) :
    ¬ PaperBoundOnWitness :=
  fun hbound => refutes_bound_of_whiteSpectralLaw_seven h (restrict_paper_bound hbound)

end
end PoetFormal.Goldberg
