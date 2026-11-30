import PoetFormal.DCCBiasFittedMarginal

/-! Error bounds for the original adaptive residual target computed from the
fitted standardized shocks. The initial marginal-filter error averages out. -/

open scoped BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

theorem matrixTwo_opNorm_le (A : Matrix (Fin 2) (Fin 2) ℝ) {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ i j, |A i j| ≤ C) : ‖A‖ ≤ 2*C := by
  apply matrix_opNorm_le_of_row_col_bounds A (mul_nonneg (by norm_num) hC)
  · intro i
    rw [Fin.sum_univ_two]
    linarith only [h i 0,h i 1]
  · intro j
    rw [Fin.sum_univ_two]
    linarith only [h 0 j,h 1 j]

theorem shockOuter_norm_le_of_abs_le_four (x : Fin 2 → ℝ) (h : ∀ i, |x i| ≤ 4) :
    ‖Matrix.vecMulVec x x‖ ≤ 32 := by
  refine (matrixTwo_opNorm_le _ (by norm_num : (0 : ℝ) ≤ 16) ?_).trans_eq (by norm_num)
  intro i j
  rw [Matrix.vecMulVec_apply,abs_mul]
  exact (mul_le_mul (h i) (h j) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem fittedShockProduct_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (t : ℕ) (i j : Fin 2) :
    let f := standardizedMarginalShock (biasSampleFittedGarchInput θ ω) (t : ℤ)
    let x := standardizedMarginalShock (biasVaryingGarchInput ω) (t : ℤ)
    |f i*f j-x i*x j| ≤ 896*((1/2 : ℝ)^t+biasFittedMarginalDistance θ) := by
  dsimp only
  let f := standardizedMarginalShock (biasSampleFittedGarchInput θ ω) (t : ℤ)
  let x := standardizedMarginalShock (biasVaryingGarchInput ω) (t : ℤ)
  let e := (1/2 : ℝ)^t+biasFittedMarginalDistance θ
  change |f i*f j-x i*x j| ≤ 896*e
  rw [show f i*f j-x i*x j = f i*(f j-x j)+(f i-x i)*x j by ring]
  have hi : |f i| ≤ 4 := biasSampleFittedGarchInput_shock_abs_le θ ω t i
  have hj : |x j| ≤ 4 := biasVaryingGarchInput_shock_abs_le ω t j
  have hE (k : Fin 2) : |f k-x k| ≤ 112*e := biasSampleFittedGarchInput_shock_error θ ω t k
  have h₁ := mul_le_mul hi (hE j) (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul (hE i) hj (abs_nonneg _) ((abs_nonneg _).trans (hE i))
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul]
  linarith only [h₁,h₂]

theorem biasSampleFittedGarchInput_outer_error (θ : Fin 2 → MarginalQmlParam)
    (ω : SeedPath 3) (t : ℕ) :
    ‖Matrix.vecMulVec (standardizedMarginalShock (biasSampleFittedGarchInput θ ω) (t : ℤ))
          (standardizedMarginalShock (biasSampleFittedGarchInput θ ω) (t : ℤ)) -
        Matrix.vecMulVec (standardizedMarginalShock (biasVaryingGarchInput ω) (t : ℤ))
          (standardizedMarginalShock (biasVaryingGarchInput ω) (t : ℤ))‖ ≤
      1792*((1/2 : ℝ)^t+biasFittedMarginalDistance θ) := by
  have h (i j : Fin 2) := fittedShockProduct_error θ ω t i j
  refine (matrixTwo_opNorm_le _ ((abs_nonneg _).trans (h 0 0)) ?_).trans_eq (by ring)
  intro i j
  simpa only [Matrix.sub_apply,Matrix.vecMulVec_apply] using h i j

theorem finite_geom_half_sum_le_one (n : ℕ) :
    (∑ s : Fin n, (1/2 : ℝ)^(s.val+1)) ≤ 1 := by
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => (1/2 : ℝ)^(k+1))]
  have h (k : ℕ) : (∑ s ∈ Finset.range k, (1/2 : ℝ)^(s+1))+(1/2 : ℝ)^k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ,pow_succ (1/2 : ℝ) k]
      linarith
  linarith only [h n,show 0 ≤ (1/2 : ℝ)^n by positivity]

private theorem fittedSample_abs_le_four (θ : Fin 2 → MarginalQmlParam)
    (ω : SeedPath 3) (n : ℕ) (s : Fin n) (i : Fin 2) :
    |standardizedShockSample (biasSampleFittedGarchInput θ ω) n s i| ≤ 4 := by
  simpa only [standardizedShockSample,Nat.cast_succ] using
    biasSampleFittedGarchInput_shock_abs_le θ ω (s.val+1) i

private theorem oracleSample_abs_le_four (ω : SeedPath 3) (n : ℕ) (s : Fin n) (i : Fin 2) :
    |standardizedShockSample (biasVaryingGarchInput ω) n s i| ≤ 4 := by
  simpa only [standardizedShockSample,Nat.cast_succ] using
    biasVaryingGarchInput_shock_abs_le ω (s.val+1) i

private theorem sampleProduct_abs_le (g : MarginalGarchInputs 2 1 1) (n : ℕ)
    (h : ∀ (s : Fin n) i, |standardizedShockSample g n s i| ≤ 4)
    (s : Fin n) (i j : Fin 2) : |standardizedShockSample g n s i*standardizedShockSample g n s j| ≤ 16 := by
  rw [abs_mul]
  exact (mul_le_mul (h s i) (h s j) (abs_nonneg _) (by norm_num)).trans_eq (by norm_num)

private theorem shockTarget_entry_abs_le (g : MarginalGarchInputs 2 1 1) (n : ℕ)
    (h : ∀ (s : Fin n) i, |standardizedShockSample g n s i| ≤ 4)
    (i j : Fin 2) : |standardizedShockTarget g n i j| ≤ 16 := by
  cases n with
  | zero => simp [standardizedShockTarget_entry]
  | succ n =>
    rw [standardizedShockTarget_entry,abs_mul,abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg _))]
    have hs : |∑ s : Fin (n+1), standardizedShockSample g (n+1) s i*standardizedShockSample g (n+1) s j| ≤
        (n+1 : ℕ)*(16 : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (s := Finset.univ)
        fun s _ => sampleProduct_abs_le g (n+1) h s i j).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq (by field_simp)

private theorem sampleThreshold_level_le (g : MarginalGarchInputs 2 1 1) (n : ℕ)
    (h : ∀ (s : Fin n) i, |standardizedShockSample g n s i| ≤ 4)
    {c rate : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ rate) (i j : Fin 2) :
    residualThresholdLevels (standardizedShockSample g n) (standardizedShockTarget g n) c rate i j ≤
      32*c*rate := by
  have hV : ((n : ℝ)⁻¹ * ∑ s : Fin n,
      (standardizedShockSample g n s i*standardizedShockSample g n s j-standardizedShockTarget g n i j)^2) ≤
        1024 := by
    cases n with
    | zero => norm_num
    | succ n =>
      have hsum : (∑ s : Fin (n+1),
          (standardizedShockSample g (n+1) s i*standardizedShockSample g (n+1) s j-
            standardizedShockTarget g (n+1) i j)^2) ≤ (n+1 : ℕ)*(1024 : ℝ) := by
        calc
          _ ≤ ∑ _s : Fin (n+1), (1024 : ℝ) := by
            apply Finset.sum_le_sum
            intro s _
            have hle := (abs_sub _ _).trans (add_le_add (sampleProduct_abs_le g (n+1) h s i j)
              (shockTarget_entry_abs_le g (n+1) h i j))
            rw [← sq_abs]
            exact (pow_le_pow_left₀ (abs_nonneg _) hle 2).trans_eq (by norm_num)
          _ = _ := by simp
      exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 (Nat.cast_nonneg _))).trans_eq (by field_simp)
  have hs := Real.sqrt_le_sqrt hV
  rw [show Real.sqrt (1024 : ℝ) = 32 by
    rw [show (1024 : ℝ) = 32^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hs
  change c*rate*Real.sqrt _ ≤ 32*c*rate
  exact (mul_le_mul_of_nonneg_left hs (mul_nonneg hc hr)).trans_eq (by ring)

theorem standardizedResidualTarget_norm_le_of_shocks_abs_le_four (g : MarginalGarchInputs 2 1 1)
    (n : ℕ) (h : ∀ (s : Fin n) i, |standardizedShockSample g n s i| ≤ 4)
    {c rate : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ rate) : ‖standardizedResidualTarget g n c rate‖ ≤ 32 := by
  refine (matrixTwo_opNorm_le _ (by norm_num : (0 : ℝ) ≤ 16) ?_).trans_eq (by norm_num)
  intro i j
  by_cases hij : i=j
  · subst j
    rw [standardizedResidualTarget_diagonal]
    exact shockTarget_entry_abs_le g n h i i
  · let L := residualThresholdLevels (standardizedShockSample g n) (standardizedShockTarget g n) c rate
    change |offDiagonalThreshold softThreshold L (standardizedShockTarget g n) i j| ≤ 16
    simp only [offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij]
    have hL : 0 ≤ L i j := by change 0 ≤ c*rate*Real.sqrt _; positivity
    let z : ℝ := standardizedShockTarget g n i j
    have he : |z-z| ≤ L i j := by rw [sub_self,abs_zero]; exact hL
    have hs := softThreshold_rule.stable (z := z) hL he
    rw [one_mul] at hs
    exact hs.trans (shockTarget_entry_abs_le g n h i j)

theorem residualTarget_threshold_displacement (g : MarginalGarchInputs 2 1 1)
    (n : ℕ) (h : ∀ (s : Fin n) i, |standardizedShockSample g n s i| ≤ 4)
    {c rate : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ rate) :
    ‖standardizedResidualTarget g n c rate-standardizedShockTarget g n‖ ≤ 64*c*rate := by
  refine (matrixTwo_opNorm_le _ (by positivity : 0 ≤ 32*c*rate) ?_).trans_eq (by ring)
  intro i j
  rw [Matrix.sub_apply]
  by_cases hij : i=j
  · subst j
    rw [standardizedResidualTarget_diagonal,sub_self,abs_zero]
    positivity
  · let L := residualThresholdLevels (standardizedShockSample g n) (standardizedShockTarget g n) c rate
    change |offDiagonalThreshold softThreshold L (standardizedShockTarget g n) i j-
      standardizedShockTarget g n i j| ≤ _
    simp only [offDiagonalThreshold,Matrix.of_apply,ite_eq_right hij]
    have hL : 0 ≤ L i j := by change 0 ≤ c*rate*Real.sqrt _; positivity
    exact (softThreshold_rule.deviation hL).trans (sampleThreshold_level_le g n h hc hr i j)

theorem standardizedResidualTarget_diagonal_ge_of_shock_floor (g : MarginalGarchInputs 2 1 1)
    {n : ℕ} (hn : 0 < n) (c rate : ℝ) (i : Fin 2)
    (h : ∀ s : Fin n, (1/200 : ℝ) ≤ (standardizedShockSample g n s i)^2) :
    (1/200 : ℝ) ≤ standardizedResidualTarget g n c rate i i := by
  rw [standardizedResidualTarget_diagonal,standardizedShockTarget_entry]
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hsum : (n : ℝ)*(1/200) ≤ ∑ s : Fin n, standardizedShockSample g n s i*standardizedShockSample g n s i := by
    rw [← show (∑ _ : Fin n, (1/200 : ℝ)) = (n : ℝ)*(1/200) by simp]
    exact Finset.sum_le_sum fun s _ => by simpa only [pow_two] using h s
  calc
    _ = (n : ℝ)⁻¹*((n : ℝ)*(1/200)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hsum (inv_nonneg.2 hnR.le)

private theorem fittedShockTarget_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    {n : ℕ} (hn : 0 < n) :
    ‖standardizedShockTarget (biasSampleFittedGarchInput θ ω) n -
      standardizedShockTarget (biasVaryingGarchInput ω) n‖ ≤
        1792*((n : ℝ)⁻¹+biasFittedMarginalDistance θ) := by
  let f := standardizedShockSample (biasSampleFittedGarchInput θ ω) n
  let x := standardizedShockSample (biasVaryingGarchInput ω) n
  let δ := biasFittedMarginalDistance θ
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hδ : 0 ≤ δ := biasFittedMarginalDistance_nonneg θ
  refine (matrixTwo_opNorm_le _ (by positivity : 0 ≤ 896*((n : ℝ)⁻¹+δ)) ?_).trans_eq (by ring)
  intro i j
  simp only [Matrix.sub_apply,standardizedShockTarget_entry,← mul_sub,← Finset.sum_sub_distrib]
  change |(n : ℝ)⁻¹*∑ s : Fin n, (f s i*f s j-x s i*x s j)| ≤ _
  rw [abs_mul,abs_of_nonneg (inv_nonneg.2 hnR.le)]
  have hs : |∑ s : Fin n, (f s i*f s j-x s i*x s j)| ≤ 896*(1+(n : ℝ)*δ) := calc
    _ ≤ ∑ s : Fin n, 896*((1/2 : ℝ)^(s.val+1)+δ) := by
      apply (Finset.abs_sum_le_sum_abs _ _).trans
      apply Finset.sum_le_sum
      intro s _
      simpa only [f,x,δ,standardizedShockSample,Nat.cast_succ] using
        fittedShockProduct_error θ ω (s.val+1) i j
    _ = 896*((∑ s : Fin n, (1/2 : ℝ)^(s.val+1))+(n : ℝ)*δ) := by
      simp only [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact finite_geom_half_sum_le_one n
  exact (mul_le_mul_of_nonneg_left hs (inv_nonneg.2 hnR.le)).trans_eq (by field_simp)

theorem biasSampleFittedGarchInput_target_error (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    {n : ℕ} (hn : 0 < n) {c rate : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ rate) :
    ‖standardizedResidualTarget (biasSampleFittedGarchInput θ ω) n c rate-
      standardizedResidualTarget (biasVaryingGarchInput ω) n c rate‖ ≤
        1792*((n : ℝ)⁻¹+biasFittedMarginalDistance θ)+128*c*rate := by
  let f := biasSampleFittedGarchInput θ ω
  let x := biasVaryingGarchInput ω
  let E := standardizedResidualTarget f n c rate-standardizedShockTarget f n
  let F := standardizedShockTarget f n-standardizedShockTarget x n
  let G := standardizedShockTarget x n-standardizedResidualTarget x n c rate
  have hE : ‖E‖ ≤ 64*c*rate := residualTarget_threshold_displacement f n (fittedSample_abs_le_four θ ω n) hc hr
  have hF : ‖F‖ ≤ 1792*((n : ℝ)⁻¹+biasFittedMarginalDistance θ) := fittedShockTarget_error θ ω hn
  have hG : ‖G‖ ≤ 64*c*rate := by
    dsimp only [G]
    rw [norm_sub_rev]
    exact residualTarget_threshold_displacement x n (oracleSample_abs_le_four ω n) hc hr
  have hEq : standardizedResidualTarget f n c rate-standardizedResidualTarget x n c rate = E+F+G := by
    dsimp only [E,F,G]
    abel
  rw [hEq]
  exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    (by linarith only [hE,hF,hG])

theorem biasSampleFittedGarchInput_target_norm (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    (n : ℕ) {c rate : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ rate) :
    ‖standardizedResidualTarget (biasSampleFittedGarchInput θ ω) n c rate‖ ≤ 32 :=
  standardizedResidualTarget_norm_le_of_shocks_abs_le_four _ n (fittedSample_abs_le_four θ ω n) hc hr

theorem biasVaryingGarchInput_target_norm (ω : SeedPath 3) (n : ℕ)
    {c rate : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ rate) :
    ‖standardizedResidualTarget (biasVaryingGarchInput ω) n c rate‖ ≤ 32 :=
  standardizedResidualTarget_norm_le_of_shocks_abs_le_four _ n (oracleSample_abs_le_four ω n) hc hr

theorem biasSampleFittedGarchInput_target_floor (θ : Fin 2 → MarginalQmlParam) (ω : SeedPath 3)
    {n : ℕ} (hn : 0 < n) (c rate : ℝ) (i : Fin 2) :
    (1/200 : ℝ) ≤ standardizedResidualTarget (biasSampleFittedGarchInput θ ω) n c rate i i := by
  apply standardizedResidualTarget_diagonal_ge_of_shock_floor _ hn
  intro s
  simpa only [standardizedShockSample,Nat.cast_succ] using
    biasSampleFittedGarchInput_shock_sq_floor θ ω (s.val+1) (by omega) i

theorem biasVaryingGarchInput_target_floor (ω : SeedPath 3) {n : ℕ} (hn : 0 < n)
    (c rate : ℝ) (i : Fin 2) :
    (1/200 : ℝ) ≤ standardizedResidualTarget (biasVaryingGarchInput ω) n c rate i i := by
  apply standardizedResidualTarget_diagonal_ge_of_shock_floor _ hn
  intro s
  simpa only [standardizedShockSample,Nat.cast_succ] using
    biasVaryingGarchInput_shock_sq_floor ω (s.val+1) i

end
end PoetFormal.DCC
