import PoetFormal.PortfolioAsymptotic

/-! # Caner–Capponi–Sun–Tan, Appendix A, spectral-norm variant

Stocks are indexed in the common-block ordering of equations (A.1)–(A.2).
The smaller and larger baskets are initial segments of that ordering. All
sums below use one compatible matrix on the union, as in those equations.
-/
open MeasureTheory Filter
open scoped Topology BigOperators Matrix.Norms.L2Operator RealInnerProductSpace

namespace PoetFormal.ScreenedSharpe
noncomputable section

/-- The unscaled contraction of the budget vector, precision matrix and returns.
With constant input one this is the denominator of the squared Sharpe ratio. -/
def total (a : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (d : ℕ) : ℝ :=
  ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range d, a i j * v j

def block (a : ℕ → ℕ → ℝ) (d : ℕ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => a i j

private def vec (v : ℕ → ℝ) (d : ℕ) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => v i)

private theorem total_inner (a : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (d : ℕ) :
    total a v d = ⟪vec (fun _ => 1) d, matrixOperator (block a d) (vec v d)⟫ := by
  simp [total, matrixOperator, EuclideanSpace.inner_eq_star_dotProduct, Matrix.mulVec, dotProduct,
    vec, block, ← Fin.sum_univ_eq_sum_range]

private theorem vec_norm {v : ℕ → ℝ} {d : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ j < d, |v j| ≤ M) : ‖vec v d‖ ≤ Real.sqrt d * M := by
  have hb : ‖vec v d‖ ^ 2 ≤ (d : ℝ) * M ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin d, M ^ 2 := Finset.sum_le_sum fun i _ => by
        change v i ^ 2 ≤ M ^ 2
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hv i i.isLt) 2
      _ = _ := by simp
  have hs := Real.sq_sqrt (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
  have hsq : (Real.sqrt (d : ℝ) * M)^2 = (d : ℝ) * M^2 := by rw [mul_pow, hs]
  nlinarith [mul_nonneg (Real.sqrt_nonneg (d : ℝ)) hM]

/-- Spectral estimate for both contractions used by the authors. -/
theorem total_spectral_error (a g : ℕ → ℕ → ℝ) (v : ℕ → ℝ) (d : ℕ)
    {M : ℝ} (hM : 0 ≤ M) (hv : ∀ j < d, |v j| ≤ M) :
    |total a v d - total g v d| ≤ d * ‖block a d - block g d‖ * M := by
  rw [total_inner, total_inner, ← inner_sub_right]
  have ho := vec_norm (v := fun _ => 1) (d := d) zero_le_one (fun _ _ => by norm_num)
  rw [mul_one] at ho
  calc
    _ ≤ _ := abs_real_inner_le_norm _ _
    _ ≤ Real.sqrt d * (‖block a d - block g d‖ * (Real.sqrt d * M)) :=
      mul_le_mul ho ((matrixOperator_sub_apply_le _ _ _).trans
        (mul_le_mul_of_nonneg_left (vec_norm hM hv) (norm_nonneg _))) (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = (Real.sqrt d)^2 * ‖block a d - block g d‖ * M := by ring
    _ = _ := by rw [Real.sq_sqrt (Nat.cast_nonneg d)]

/-- Row and column pieces touching the excess indices. Each whole fringe
row has at most twice the bound in Condition A.1, by symmetry. -/
def Fringe (a : ℕ → ℕ → ℝ) (k l : ℕ) (C : ℝ) : Prop :=
  ∀ i ∈ Finset.range l \ Finset.range k,
    (∑ j ∈ Finset.range l, |a i j|) ≤ C ∧ (∑ j ∈ Finset.range k, |a j i|) ≤ C

/-- Condition A.1 bounds the excess-to-common and excess-to-excess
blocks separately. Symmetry covers the common-to-excess term. -/
theorem fringe_of_blocks {a : ℕ → ℕ → ℝ} {k l : ℕ} (hkl : k ≤ l) {C : ℝ}
    (hC : 0 ≤ C) (hsym : ∀ i j, a i j = a j i)
    (hcommon : ∀ i ∈ Finset.range l \ Finset.range k, ∑ j ∈ Finset.range k, |a i j| ≤ C)
    (hextra : ∀ i ∈ Finset.range l \ Finset.range k,
      ∑ j ∈ Finset.range l \ Finset.range k, |a i j| ≤ C) : Fringe a k l (2*C) := by
  intro i hi
  have h1 := hcommon i hi
  have h2 := hextra i hi
  rw [Finset.sum_sdiff_eq_sub (Finset.range_mono hkl)] at h2
  constructor
  · linarith
  · simpa only [← hsym i] using (h1.trans (by linarith : C ≤ 2*C))

private theorem weighted_sum_bound {s : Finset ℕ} {f v : ℕ → ℝ} {C M : ℝ}
    (hf : ∑ i ∈ s, |f i| ≤ C) (hv : ∀ i ∈ s, |v i| ≤ M) (hM : 0 ≤ M) :
    |∑ i ∈ s, f i * v i| ≤ C * M := by
  calc
    _ ≤ ∑ i ∈ s, |f i * v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, |f i| * M := Finset.sum_le_sum fun i hi => by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hv i hi) (abs_nonneg _)
    _ = _ := (Finset.sum_mul ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hf hM

private theorem total_nested {a : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {k l : ℕ} (hkl : k ≤ l)
    {C M : ℝ} (hM : 0 ≤ M) (hv : ∀ j < l, |v j| ≤ M) (hf : Fringe a k l C) :
    |total a v l - total a v k| ≤ (l-k : ℕ) * (2*C*M) := by
  let s := Finset.range k
  let u := Finset.range l
  let e := u \ s
  have hsu : s ⊆ u := Finset.range_mono hkl
  have hc : e.card = l-k := by simp [e, Finset.card_sdiff_of_subset hsu, s, u]
  let f := fun i j => a i j * v j
  have hsplit : total a v l - total a v k =
      (∑ i ∈ e, ∑ j ∈ u, f i j) + (∑ j ∈ e, ∑ i ∈ s, f i j) := by
    change (∑ i ∈ u, ∑ j ∈ u, f i j) - (∑ i ∈ s, ∑ j ∈ s, f i j) = _
    rw [show (∑ i ∈ e, ∑ j ∈ u, f i j) =
      (∑ i ∈ u, ∑ j ∈ u, f i j) - (∑ i ∈ s, ∑ j ∈ u, f i j) from Finset.sum_sdiff_eq_sub hsu]
    rw [Finset.sum_comm (s := e) (t := s)]
    simp_rw [show ∀ i, (∑ j ∈ e, f i j) = (∑ j ∈ u, f i j) - ∑ j ∈ s, f i j from
      fun i => Finset.sum_sdiff_eq_sub hsu]
    rw [Finset.sum_sub_distrib]; ring
  have bound (z : ℕ → ℝ) (hz : ∀ i ∈ e, |z i| ≤ C*M) :
      |∑ i ∈ e, z i| ≤ (l-k : ℕ) * (C*M) := by
    exact (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hz).trans_eq (by simp [hc]))
  rw [hsplit]
  apply (abs_add_le ..).trans
  have hr := bound (fun i => ∑ j ∈ u, f i j) (fun i hi =>
    weighted_sum_bound (hf i hi).1 (fun j hj => hv j (Finset.mem_range.mp hj)) hM)
  have hcol := bound (fun j => ∑ i ∈ s, f i j) (fun j hj =>
    weighted_sum_bound (hf j hj).2 (v := fun _ => v j)
      (fun _ _ => hv j (Finset.mem_range.mp (Finset.mem_sdiff.mp hj).1)) hM)
  linarith only [hr, hcol]

private theorem total_screen_error {a : ℕ → ℕ → ℝ} {v : ℕ → ℝ} {d h : ℕ} {C M : ℝ}
    (hM : 0 ≤ M) (hv : ∀ j < max d h, |v j| ≤ M)
    (hf : Fringe a (min d h) (max d h) C) :
    |total a v h - total a v d| ≤ (max d h - min d h : ℕ) * (2*C*M) := by
  rcases le_total d h with hh | hh
  · simp only [min_eq_left hh, max_eq_right hh] at *
    exact total_nested hh hM hv hf
  · simp only [min_eq_right hh, max_eq_left hh] at *
    rw [abs_sub_comm]
    exact total_nested hh hM hv hf

private theorem mean_error {g : ℕ → ℕ → ℝ} {v w : ℕ → ℝ} {d : ℕ} {K e : ℝ}
    (hg : ∀ i < d, ∑ j ∈ Finset.range d, |g i j| ≤ K)
    (he : 0 ≤ e) (hv : ∀ j < d, |v j - w j| ≤ e) :
    |total g v d - total g w d| ≤ d * (K * e) := by
  unfold total
  simp_rw [← Finset.sum_sub_distrib, ← mul_sub]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  exact (Finset.sum_le_sum (fun i hi => weighted_sum_bound (hg i (Finset.mem_range.mp hi))
    (fun j hj => hv j (Finset.mem_range.mp hj)) he)).trans_eq (by simp)

/-- One observation in the common-block representation. The underlying
stock labels may be reordered for each observation. The dimensions may
over- or undershoot. The population quantities are evaluated on targetSize. -/
structure Observation where
  targetSize : ℕ
  screenedSize : ℕ
  precision : ℕ → ℕ → ℝ
  estimated : ℕ → ℕ → ℝ
  mean : ℕ → ℝ
  estimatedMean : ℕ → ℝ

namespace Observation
def countError (x : Observation) : ℝ :=
  ((max x.targetSize x.screenedSize - min x.targetSize x.screenedSize : ℕ) : ℝ) / x.targetSize
def spectralError (x : Observation) : ℝ :=
  ‖block x.estimated x.targetSize - block x.precision x.targetSize‖
def budget (x : Observation) : ℝ := total x.precision (fun _ => 1) x.targetSize
def fittedBudget (x : Observation) : ℝ := total x.estimated (fun _ => 1) x.screenedSize
def returnSum (x : Observation) : ℝ := total x.precision x.mean x.targetSize
def fittedReturn (x : Observation) : ℝ := total x.estimated x.estimatedMean x.screenedSize
def sharpeSq (x : Observation) : ℝ := (x.returnSum / Real.sqrt x.budget) ^ 2
def fittedSharpeSq (x : Observation) : ℝ := (x.fittedReturn / Real.sqrt x.fittedBudget) ^ 2
end Observation

/-- Uniform bounds on the blocks, means and denominators that enter the
Appendix A proof. The budget-direction lower bound follows from A.5(ii);
it need not hold in every direction. The event can depend on the data. -/
structure Controls (x : Observation) (C M c e : ℝ) : Prop where
  size_pos : 0 < x.targetSize
  fringe : Fringe x.estimated (min x.targetSize x.screenedSize) (max x.targetSize x.screenedSize) C
  targetRows : ∀ i < x.targetSize, ∑ j ∈ Finset.range x.targetSize, |x.precision i j| ≤ C
  fittedMean : ∀ j < max x.targetSize x.screenedSize, |x.estimatedMean j| ≤ M
  meanError : ∀ j < x.targetSize, |x.estimatedMean j - x.mean j| ≤ e
  budget_lower : c * x.targetSize ≤ x.budget
  return_lower : c * x.targetSize ≤ |x.returnSum|

/-- Applying A.5(ii) only to the all-ones budget vector gives the
budget lower bound used in Controls. -/
theorem budget_lower_of_coercive (x : Observation) (c : ℝ)
    (h : Coercive (block x.precision x.targetSize) c) : c * x.targetSize ≤ x.budget := by
  have hh := h (vec (fun _ => 1) x.targetSize)
  have hn : ‖vec (fun _ => 1) x.targetSize‖ ^ 2 = (x.targetSize : ℝ) := by
    simp [EuclideanSpace.real_norm_sq_eq, vec]
  rw [hn, ← total_inner] at hh
  exact hh

private theorem contractions (x : Observation) {C M c e : ℝ} (hc : 0 < c)
    (hM : 0 ≤ M) (he : 0 ≤ e) (h : Controls x C M c e) :
    |x.fittedBudget / x.budget - 1| ≤ (x.countError*(2*C) + x.spectralError) / c ∧
    |x.fittedReturn / x.returnSum - 1| ≤
      (x.countError*(2*C*M) + x.spectralError*M + C*e) / c := by
  have hd : 0 < (x.targetSize : ℝ) := by exact_mod_cast h.size_pos
  let k : ℝ := ((max x.targetSize x.screenedSize - min x.targetSize x.screenedSize : ℕ) : ℝ)
  have scale {u v a b : ℝ} (h1 : |u-v| ≤ k*a + x.targetSize*b)
      (h2 : c*x.targetSize ≤ |v|) :
      |u/v-1| ≤ (x.countError*a+b)/c := by
    have hv := (mul_pos hc hd).trans_le h2
    have hn : v ≠ 0 := abs_pos.mp hv
    rw [show u/v-1 = (u-v)/v by field_simp, abs_div]
    calc
      _ ≤ |u-v| / (c*x.targetSize) := div_le_div_of_nonneg_left (abs_nonneg _) (mul_pos hc hd) h2
      _ ≤ (k*a + x.targetSize*b)/(c*x.targetSize) := div_le_div_of_nonneg_right h1 (mul_pos hc hd).le
      _ = _ := by change _ = (k / x.targetSize * a + b)/c; field_simp
  constructor
  · apply scale _ (h.budget_lower.trans (le_abs_self _))
    have hs := total_screen_error (v := fun _ => 1) zero_le_one
      (fun _ _ => by norm_num) h.fringe
    have ht := total_spectral_error x.estimated x.precision (fun _ => 1) x.targetSize
      zero_le_one (fun _ _ => by norm_num)
    have ha := abs_sub_le (total x.estimated (fun _ => 1) x.screenedSize)
      (total x.estimated (fun _ => 1) x.targetSize) (total x.precision (fun _ => 1) x.targetSize)
    unfold Observation.fittedBudget Observation.budget
    dsimp [k, Observation.spectralError] at *
    linarith
  · have hs := total_screen_error hM h.fittedMean h.fringe
    have ht := total_spectral_error x.estimated x.precision x.estimatedMean x.targetSize hM
      (fun j hj => h.fittedMean j (lt_of_lt_of_le hj (le_max_left _ _)))
    have hm := mean_error h.targetRows he h.meanError
    have h1 := abs_sub_le (total x.estimated x.estimatedMean x.screenedSize)
      (total x.estimated x.estimatedMean x.targetSize) (total x.precision x.mean x.targetSize)
    have h2 := abs_sub_le (total x.estimated x.estimatedMean x.targetSize)
      (total x.precision x.estimatedMean x.targetSize) (total x.precision x.mean x.targetSize)
    have h3 := scale (a := 2*C*M) (b := x.spectralError*M+C*e) (u := x.fittedReturn)
      (v := x.returnSum) (by
        unfold Observation.fittedReturn Observation.returnSum
        dsimp [k, Observation.spectralError] at *
        nlinarith only [hs, ht, hm, h1, h2]) h.return_lower
    simpa only [add_assoc] using h3

/-- Events whose failure probability tends to zero on a triangular array.
Outer measure suffices for the event bounds used here. -/
private def probable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] : Filter (Σ n, Ω n) where
  sets := {s | Tendsto (fun n => (μ n).real {w | (⟨n,w⟩ : Σ n, Ω n) ∉ s}) atTop (𝓝 0)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs hst
    apply squeeze_zero (fun _ => measureReal_nonneg) _ hs
    intro n
    exact measureReal_mono (fun _ hw hs' => hw (hst hs'))
  inter_sets := by
    intro s t hs ht
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (by simpa using hs.add ht)
    intro n
    apply (measureReal_mono (s₂ := {w | (⟨n,w⟩ : Σ n, Ω n) ∉ s} ∪
      {w | (⟨n,w⟩ : Σ n, Ω n) ∉ t}) ?_).trans (measureReal_union_le _ _)
    intro w hw
    by_cases h : (⟨n,w⟩ : Σ n, Ω n) ∈ s
    · exact Or.inr (fun h' => hw ⟨h,h'⟩)
    · exact Or.inl h

private theorem probable_zero_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)] (f : (Σ n, Ω n) → ℝ) :
    Tendsto f (probable μ) (𝓝 0) ↔ ConvergesToZeroInProbability μ (fun n w => f ⟨n,w⟩) := by
  rw [Metric.tendsto_nhds]
  constructor
  · intro h e he
    have H := h e he
    change Tendsto (fun n => (μ n).real {w | ¬ dist (f ⟨n,w⟩) 0 < e}) atTop (𝓝 0) at H
    apply squeeze_zero (fun _ => measureReal_nonneg) _ H
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    simpa [Real.dist_eq] using (not_lt.mpr (le_of_lt (show e < |f ⟨n,w⟩| from hw)))
  · intro h e he
    change Tendsto (fun n => (μ n).real {w | ¬ dist (f ⟨n,w⟩) 0 < e}) atTop (𝓝 0)
    apply squeeze_zero (fun _ => measureReal_nonneg) _ (h (e/2) (by positivity))
    intro n
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro w hw
    have hh : e ≤ |f ⟨n,w⟩| := by simpa [Real.dist_eq] using hw
    exact lt_of_lt_of_le (by linarith : e / 2 < e) hh

/-- Theorem A.1 with A.2 replaced by spectral consistency. Controls may
fail on a vanishing-probability event. No independence of screens, returns,
or precision estimates is used. -/
theorem screened_sharpe_spectral {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (x : ∀ n, Ω n → Observation) (e : ∀ n, Ω n → ℝ)
    {C M c : ℝ} (hc : 0 < c) (hM : 0 ≤ M) (he : ∀ n w, 0 ≤ e n w)
    (control : Tendsto (fun n => (μ n).real {w | ¬ Controls (x n w) C M c (e n w)})
      atTop (𝓝 0))
    (screen : ConvergesToZeroInProbability μ (fun n w => (x n w).countError))
    (spectral : ConvergesToZeroInProbability μ (fun n w => (x n w).spectralError))
    (means : ConvergesToZeroInProbability μ e) :
    ConvergesToZeroInProbability μ (fun n w => (x n w).fittedSharpeSq / (x n w).sharpeSq - 1) := by
  let X := fun z : Σ n, Ω n => x z.1 z.2
  let E := fun z : Σ n, Ω n => e z.1 z.2
  let F := probable μ
  have hcount := (probable_zero_iff μ (fun z => (X z).countError)).2 screen
  have hspec := (probable_zero_iff μ (fun z => (X z).spectralError)).2 spectral
  have hmean := (probable_zero_iff μ E).2 means
  have hgood : ∀ᶠ z in F, Controls (X z) C M c (E z) := control
  have toOne {f g : (Σ n, Ω n) → ℝ} (hg : Tendsto g F (𝓝 0))
      (hb : ∀ᶠ z in F, |f z-1| ≤ g z) : Tendsto f F (𝓝 1) := by
    rw [Metric.tendsto_nhds] at hg ⊢
    intro ε hε
    filter_upwards [hb, hg ε hε] with z hz hz'
    rw [Real.dist_eq] at hz' ⊢
    exact hz.trans_lt ((le_abs_self _).trans_lt (by simpa using hz'))
  have hB : Tendsto (fun z => (X z).fittedBudget / (X z).budget) F (𝓝 1) := by
    apply toOne (g := fun z => ((X z).countError*(2*C)+(X z).spectralError)/c)
    · simpa using ((hcount.mul_const (2*C)).add hspec).div_const c
    · filter_upwards [hgood] with z hz
      exact (contractions (X z) hc hM (he _ _) hz).1
  have hR : Tendsto (fun z => (X z).fittedReturn / (X z).returnSum) F (𝓝 1) := by
    apply toOne (g := fun z => ((X z).countError*(2*C*M)+(X z).spectralError*M+C*E z)/c)
    · simpa using (((hcount.mul_const (2*C*M)).add (hspec.mul_const M)).add
        (hmean.const_mul C)).div_const c
    · filter_upwards [hgood] with z hz
      exact (contractions (X z) hc hM (he _ _) hz).2
  apply (probable_zero_iff μ (fun z => (X z).fittedSharpeSq / (X z).sharpeSq - 1)).1
  have hh := (((hR.pow 2).div hB one_ne_zero).sub_const 1)
  have hlimit : Tendsto (fun z => ((X z).fittedReturn / (X z).returnSum)^2 /
      ((X z).fittedBudget / (X z).budget) - 1) F (𝓝 0) := by simpa using hh
  apply hlimit.congr'
  filter_upwards [hgood, hB.eventually (lt_mem_nhds zero_lt_one)] with z hz hratio
  have hpos : 0 < (X z).budget := (mul_pos hc (by exact_mod_cast hz.size_pos)).trans_le hz.budget_lower
  have hr : 0 < (X z).fittedBudget / (X z).budget := hratio
  have hf : 0 < (X z).fittedBudget := (div_pos_iff_of_pos_right hpos).mp hr
  change ((X z).fittedReturn / (X z).returnSum)^2 / ((X z).fittedBudget / (X z).budget) - 1 =
    (((X z).fittedReturn / Real.sqrt (X z).fittedBudget)^2 /
      ((X z).returnSum / Real.sqrt (X z).budget)^2) - 1
  simp only [div_pow, Real.sq_sqrt hf.le, Real.sq_sqrt hpos.le]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end
end PoetFormal.ScreenedSharpe
