import PoetFormal.MatrixNorm
import Mathlib.Topology.MetricSpace.Lipschitz

/-! # Threshold decisions from successively refined hedge covariances

A strict certificate determines LLZ's hard-threshold branch even when the
entry equals the threshold. The branch and the numerical approximation used
for its retained weight can have different orders.
-/

open Filter
open scoped Topology BigOperators NNReal Matrix.Norms.L2Operator

namespace PoetFormal.EndogenousSpotHedgeCertificate

/-- At some permitted order, the entire error interval lies outside the threshold. -/
def edgeCertificate (g err : ℕ → ℝ) (ρ : ℝ) (K : ℕ) : Prop :=
  ∃ k ≥ K, ρ + err k < |g k|

/-- An exact limit entry is retained exactly when some tail order certifies it. -/
theorem strict_threshold_iff_certificate (g err : ℕ → ℝ) (ρ d : ℝ) (K : ℕ)
    (hb : ∀ k ≥ K, |g k - d| ≤ err k)
    (hzero : Tendsto err atTop (𝓝 0)) :
    ρ < |d| ↔ edgeCertificate g err ρ K := by
  constructor
  · intro hd
    have hsmall : ∀ᶠ k in atTop, err k < (|d| - ρ) / 2 :=
      hzero.eventually (Iio_mem_nhds (by linarith))
    obtain ⟨k, hk, he⟩ := ((eventually_ge_atTop K).and hsmall).exists
    refine ⟨k, hk, ?_⟩
    have h := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (g k) d).trans (hb k hk))
    linarith [h.1]
  · rintro ⟨k, hk, hcert⟩
    have h := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (g k) d).trans (hb k hk))
    linarith [h.2]

/-- Soundness at or below the threshold holds even before proving convergence. -/
theorem no_certificate_of_abs_le (g err : ℕ → ℝ) {ρ d : ℝ} {K : ℕ}
    (hb : ∀ k ≥ K, |g k - d| ≤ err k) (hd : |d| ≤ ρ) :
    ¬ edgeCertificate g err ρ K := by
  rintro ⟨k, hk, hcert⟩
  have h := abs_le.mp ((abs_abs_sub_abs_le_abs_sub (g k) d).trans (hb k hk))
  linarith [h.2]

/-- Exact atoms at either boundary never generate a retaining certificate. -/
theorem no_certificate_at_equality (g err : ℕ → ℝ) {ρ d : ℝ} {K : ℕ}
    (hb : ∀ k ≥ K, |g k - d| ≤ err k) (hd : |d| = ρ) :
    ¬ edgeCertificate g err ρ K :=
  no_certificate_of_abs_le g err hb hd.le

/-- Combine the exact branch with any separately computed finite-order weight. -/
noncomputable def certifiedWeight (g err : ℕ → ℝ) (ρ : ℝ) (K : ℕ) (weight : ℝ) : ℝ := by
  classical
  exact if edgeCertificate g err ρ K then weight else 0

/-- Only the numerical weight error remains when the branch is certified. -/
theorem certified_weight_error (g err : ℕ → ℝ) (ρ d weight : ℝ) (K : ℕ)
    (hb : ∀ k ≥ K, |g k - d| ≤ err k)
    (hzero : Tendsto err atTop (𝓝 0)) :
    |certifiedWeight g err ρ K weight - hardThreshold ρ d| ≤ |weight - d| := by
  classical
  have hiff := strict_threshold_iff_certificate g err ρ d K hb hzero
  by_cases h : ρ < |d|
  · simp [certifiedWeight, hardThreshold, hiff.mp h, not_le.mpr h]
  · simp [certifiedWeight, hardThreshold, mt hiff.mpr h, le_of_not_gt h]

/-- A finite-order hard decision can disagree only inside its error band. -/
theorem hard_error_with_critical_band {ρ d g ε : ℝ} (hρ : 0 ≤ ρ)
    (he : |g - d| ≤ ε) :
    |hardThreshold ρ g - hardThreshold ρ d| ≤
      ε + (if |(|g| - ρ)| ≤ ε then ρ else 0) := by
  have hε := (abs_nonneg (g-d)).trans he
  have h := abs_le.mp ((abs_abs_sub_abs_le_abs_sub g d).trans he)
  have hn : 0 ≤ (if |(|g| - ρ)| ≤ ε then ρ else 0) := by
    split_ifs <;> positivity
  by_cases hg : |g| ≤ ρ <;> by_cases hd : |d| ≤ ρ
  · simp only [hardThreshold, ite_eq_left hg, ite_eq_left hd, sub_self, abs_zero]
    linarith
  · have hband : |(|g| - ρ)| ≤ ε := abs_le.mpr ⟨by linarith [h.1], by linarith⟩
    simp only [hardThreshold, ite_eq_left hg, ite_eq_right hd, zero_sub, abs_neg, ite_eq_left hband]
    linarith [h.1]
  · have hband : |(|g| - ρ)| ≤ ε := abs_le.mpr ⟨by linarith, by linarith [h.2]⟩
    simp only [hardThreshold, ite_eq_right hg, ite_eq_left hd, sub_zero, ite_eq_left hband]
    linarith [h.2]
  · simp only [hardThreshold, ite_eq_right hg, ite_eq_right hd]
    linarith

/-- The same statement handles a first-order error scale or any higher-order scale. -/
theorem lipschitz_shrink_error {L : ℝ≥0} {s : ℝ → ℝ} (hs : LipschitzWith L s)
    {g d ε : ℝ} (he : |g-d| ≤ ε) : |s g - s d| ≤ (L : ℝ) * ε := by
  simpa only [Real.dist_eq] using hs.dist_le_mul_of_le (by simpa only [Real.dist_eq] using he)

/-- A uniform entrywise approximation transfers to the Euclidean operator norm. -/
theorem opNorm_sub_le_card_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (he : ∀ i j, |A i j - B i j| ≤ ε) :
    ‖A - B‖ ≤ (Fintype.card ι : ℝ) * ε := by
  apply matrix_opNorm_le_of_row_col_bounds
  · positivity
  · intro i
    calc
      _ ≤ ∑ _j : ι, ε := Finset.sum_le_sum fun j _ => he i j
      _ = _ := by simp
  · intro j
    calc
      _ ≤ ∑ _i : ι, ε := Finset.sum_le_sum fun i _ => he i j
      _ = _ := by simp

/-- Count squared error over any set of ordered edges, including a restricted mask. -/
theorem sum_sq_error_le_card_mul {J : Type*} (edges : Finset J) (a b : J → ℝ)
    {ε : ℝ} (he : ∀ j ∈ edges, |a j - b j| ≤ ε) :
    ∑ j ∈ edges, (a j - b j)^2 ≤ (edges.card : ℝ) * ε^2 := by
  calc
    _ ≤ ∑ _j ∈ edges, ε^2 := Finset.sum_le_sum fun j hj => by
      have hb := he j hj
      have hsq := (sq_le_sq₀ (abs_nonneg (a j-b j)) ((abs_nonneg _).trans hb)).mpr hb
      simpa only [sq_abs] using hsq
    _ = _ := by simp

/-- Entry-dependent levels are allowed. The finite-order weights can be chosen
independently of every refinement used in the strict branch test. -/
theorem certified_weight_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : ι → ι → ℕ → ℝ) (err : ℕ → ℝ) (level d weight : Matrix ι ι ℝ) (K : ℕ)
    (hb : ∀ i j k, K ≤ k → |g i j k - d i j| ≤ err k)
    (hzero : Tendsto err atTop (𝓝 0)) {ε : ℝ} (hε : 0 ≤ ε)
    (hw : ∀ i j, |weight i j - d i j| ≤ ε) :
    ‖(Matrix.of fun i j => certifiedWeight (g i j) err (level i j) K (weight i j))
      - thresholdMatrix hardThreshold level d‖ ≤ (Fintype.card ι : ℝ) * ε := by
  apply opNorm_sub_le_card_mul _ _ hε
  intro i j
  exact (certified_weight_error (g i j) err (level i j) (d i j) (weight i j) K
    (hb i j) hzero).trans (hw i j)

/-- With a first-order hedge error of size C z², sum the squared errors after
Lipschitz shrinkage over the chosen ordered entries. -/
theorem first_order_lipschitz_frobenius_sq {J : Type*} (edges : Finset J)
    (s : J → ℝ → ℝ) (g d : J → ℝ) {L : ℝ≥0} {C z : ℝ}
    (hs : ∀ j ∈ edges, LipschitzWith L (s j))
    (he : ∀ j ∈ edges, |g j - d j| ≤ C * z^2) :
    ∑ j ∈ edges, (s j (g j) - s j (d j))^2 ≤
      (edges.card : ℝ) * ((L : ℝ) * (C * z^2))^2 := by
  apply sum_sq_error_le_card_mul
  exact fun j hj => lipschitz_shrink_error (hs j hj) (he j hj)

/-- For uncertified finite-order hard decisions, only the critical entries
pay the threshold-sized surcharge in squared Frobenius error. -/
theorem hard_critical_frobenius_sq {J : Type*} (edges : Finset J) (g d : J → ℝ)
    {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (he : ∀ j ∈ edges, |g j - d j| ≤ ε) :
    ∑ j ∈ edges, (hardThreshold ρ (g j) - hardThreshold ρ (d j))^2 ≤
      (edges.card : ℝ) * ε^2 +
      ((edges.filter (fun j => |(|g j| - ρ)| ≤ ε)).card : ℝ) * (2 * ε * ρ + ρ^2) := by
  classical
  have hentry (j : J) (hj : j ∈ edges) :
      (hardThreshold ρ (g j) - hardThreshold ρ (d j))^2 ≤
        ε^2 + (if |(|g j| - ρ)| ≤ ε then 2 * ε * ρ + ρ^2 else 0) := by
    have h := hard_error_with_critical_band hρ (he j hj)
    by_cases hband : |(|g j| - ρ)| ≤ ε
    · rw [ite_eq_left hband] at h ⊢
      have hsq := (sq_le_sq₀ (abs_nonneg _) (add_nonneg hε hρ)).mpr h
      rw [sq_abs] at hsq
      nlinarith
    · rw [ite_eq_right hband, add_zero] at h ⊢
      have hsq := (sq_le_sq₀ (abs_nonneg _) hε).mpr h
      simpa only [sq_abs] using hsq
  calc
    _ ≤ ∑ j ∈ edges, (ε^2 + (if |(|g j| - ρ)| ≤ ε then 2*ε*ρ+ρ^2 else 0)) :=
      Finset.sum_le_sum hentry
    _ = _ := by
      rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_filter,
        Finset.sum_const, nsmul_eq_mul]


/-- Domination of absolute entries by a nonnegative matrix also dominates the
Euclidean operator norm, with no symmetry requirement. -/
theorem opNorm_le_of_abs_entrywise {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A B : Matrix ι ι ℝ) (he : ∀ i j, |A i j| ≤ B i j) :
    ‖A‖ ≤ ‖B‖ := by
  rw [Matrix.cstar_norm_def A]
  apply (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).opNorm_le_bound (norm_nonneg B)
  intro x
  let y : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => |WithLp.ofLp x i|)
  have hy : ‖y‖ = ‖x‖ := by
    apply le_antisymm <;> apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <;>
      simp [EuclideanSpace.real_norm_sq_eq, y, sq_abs]
  have hcmp : ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A) x‖ ≤
      ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B) y‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    simp only [EuclideanSpace.real_norm_sq_eq, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec,
      dotProduct]
    apply Finset.sum_le_sum
    intro i _
    change (∑ j, A i j * WithLp.ofLp x j)^2 ≤ (∑ j, B i j * |WithLp.ofLp x j|)^2
    have hrow : |∑ j, A i j * WithLp.ofLp x j| ≤ ∑ j, B i j * |WithLp.ofLp x j| := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (he i j) (abs_nonneg _)
    have hsq := (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans hrow)).mpr hrow
    simpa only [sq_abs] using hsq
  calc
    _ ≤ ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B) y‖ := hcmp
    _ ≤ ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) B)‖ * ‖y‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ = ‖B‖ * ‖x‖ := by rw [← Matrix.cstar_norm_def B, hy]

/-- Adjacency of entries requiring refinement at the specified order. -/
noncomputable def criticalAdjacency {ι : Type*} (G : Matrix ι ι ℝ) (ρ ε : ℝ) :
    Matrix ι ι ℝ :=
  Matrix.of fun i j => if |(|G i j| - ρ)| ≤ ε then 1 else 0

/-- The spectral price of using a finite hard decision is the ordinary
approximation term plus the norm of the critical-edge adjacency. -/
theorem hard_critical_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G D : Matrix ι ι ℝ) {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε)
    (he : ∀ i j, |G i j - D i j| ≤ ε) :
    ‖thresholdMatrix hardThreshold (fun _ _ => ρ) G -
        thresholdMatrix hardThreshold (fun _ _ => ρ) D‖ ≤
      (Fintype.card ι : ℝ) * ε + ρ * ‖criticalAdjacency G ρ ε‖ := by
  let E : Matrix ι ι ℝ := Matrix.of fun _ _ => ε
  have hE : ‖E‖ ≤ (Fintype.card ι : ℝ) * ε := by
    have h := opNorm_sub_le_card_mul E 0 hε
      (fun i j => by simp [E, abs_of_nonneg hε])
    simpa using h
  calc
    _ ≤ ‖E + ρ • criticalAdjacency G ρ ε‖ := by
      apply opNorm_le_of_abs_entrywise
      intro i j
      change |hardThreshold ρ (G i j) - hardThreshold ρ (D i j)| ≤
        ε + ρ * (if |(|G i j| - ρ)| ≤ ε then 1 else 0)
      have h := hard_error_with_critical_band hρ (he i j)
      by_cases hc : |(|G i j| - ρ)| ≤ ε <;> simpa [hc] using h
    _ ≤ ‖E‖ + ‖ρ • criticalAdjacency G ρ ε‖ := norm_add_le _ _
    _ = ‖E‖ + ρ * ‖criticalAdjacency G ρ ε‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hρ]
    _ ≤ _ := add_le_add hE le_rfl


/-- A signed path may revisit a vertex or an edge. The index set is its positions.
After normalising edge magnitudes to at most one, the product error is at most
the sum of the errors at these positions. -/
theorem signed_path_product_error {J : Type*} (x y : J → ℝ)
    (hx : ∀ j, |x j| ≤ 1) (hy : ∀ j, |y j| ≤ 1) (pos : Finset J) :
    |(∏ j ∈ pos, x j) - ∏ j ∈ pos, y j| ≤ ∑ j ∈ pos, |x j-y j| := by
  classical
  have hyprod (s : Finset J) : |∏ j ∈ s, y j| ≤ 1 := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, abs_mul]
      simpa using mul_le_mul (hy j) ih (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  induction pos using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj, Finset.prod_insert hj, Finset.sum_insert hj]
    have hsplit : x j * (∏ i ∈ s, x i) - y j * (∏ i ∈ s, y i) =
        x j * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i) + (x j-y j) * ∏ i ∈ s, y i := by ring
    rw [hsplit]
    calc
      _ ≤ |x j| * |(∏ i ∈ s, x i) - ∏ i ∈ s, y i| +
          |x j-y j| * |∏ i ∈ s, y i| := by
        simpa only [abs_mul] using abs_add_le (x j * ((∏ i ∈ s, x i) - ∏ i ∈ s, y i))
          ((x j-y j) * ∏ i ∈ s, y i)
      _ ≤ 1 * (∑ i ∈ s, |x i-y i|) + |x j-y j| * 1 :=
        add_le_add (mul_le_mul (hx j) ih (abs_nonneg _) (by norm_num))
          (mul_le_mul_of_nonneg_left (hyprod s) (abs_nonneg _))
      _ = _ := by ring

end PoetFormal.EndogenousSpotHedgeCertificate
