import PoetFormal.DCCConditionalExpectation

/-! The stationary sign process has exactly the conditional moments of the
DCC submodel, given its own infinite history. -/

open MeasureTheory ProbabilityTheory
open scoped ENNReal MeasureTheory BigOperators Matrix Matrix.Norms.L2Operator

namespace PoetFormal.DCC

noncomputable section

def copyCoordinate {N : ℕ} (t : ℤ) (i : Fin N) (ω : SeedPath N) : ℝ :=
  signVector (copyPath t ω) i

abbrev copyPast (N : ℕ) (t : ℤ) : MeasurableSpace (SeedPath N) :=
  Mixing.pastSigma (copyPath (N := N)) (t-1)

theorem copyPast_le_seedPast (N : ℕ) (t : ℤ) : copyPast N t ≤ seedPast N t := by
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  exact (copyPath_measurable_past (N := N) (t-1) s hs).comap_le

private theorem copyCoordinate_measurable_seedPast {N : ℕ} (t s : ℤ) (hs : s < t)
    (i : Fin N) : Measurable[seedPast N t] (copyCoordinate s i) :=
  (measurable_of_countable (fun u : SignState N => signVector u i)).comp
    (copyPath_measurable_past (t-1) s (by omega))

theorem copyCoordinate_measurable_copyPast {N : ℕ} (t s : ℤ) (hs : s < t)
    (i : Fin N) : Measurable[copyPast N t] (copyCoordinate s i) := by
  have h : Measurable[copyPast N t] (copyPath (N := N) s) := by
    apply measurable_iff_comap_le.mpr
    exact le_iSup_of_le s (le_iSup_of_le (show s ∈ Set.Iic (t-1) by simpa using (show s ≤ t-1 by omega)) le_rfl)
  exact (measurable_of_countable (fun u : SignState N => signVector u i)).comp h

theorem signVector_abs {N : ℕ} (u : SignState N) (i : Fin N) : |signVector u i| = 1 := by
  cases h : u i <;> norm_num [signVector, h]

private def flipMultiplier (b : Bool) : ℝ := if b then -1 else 1

private theorem flipMultiplier_abs (b : Bool) : |flipMultiplier b| = 1 := by
  cases b <;> norm_num [flipMultiplier]

private theorem signVector_copySign {N : ℕ} (b : Bool) (u : SignState N) (i : Fin N) :
    signVector (copySign b u) i = flipMultiplier b * signVector u i := by
  cases b <;> simp [copySign, flipMultiplier, signVector_opposite]

private theorem signVector_copyProduct {N : ℕ} (b : Bool) (u : SignState N) (i j : Fin N) :
    signVector (copySign b u) i * signVector (copySign b u) j =
      signVector u i * signVector u j := by
  cases b <;> simp [copySign, signVector_opposite]

theorem stationaryCopy_condMean_seedPast {N : ℕ} (a : CopyParameter) (t : ℤ) (i : Fin N) :
    (stationaryCopyLaw N a)[copyCoordinate t i | seedPast N t] =ᵐ[stationaryCopyLaw N a]
      fun _ => (0 : ℝ) := by
  let h : ℕ → SeedPath N → ℝ := fun k => match k with
    | 0 => fun _ => 1
    | k+1 => copyCoordinate (t-(k+1 : ℕ)) i
  let u : ℕ → CopySeed N → ℝ := fun k s => match k with
    | 0 => signVector s.2.2 i
    | _+1 => flipMultiplier s.2.1
  have hm k : Measurable[seedPast N t] (h k) := by
    cases k with
    | zero => exact measurable_const
    | succ k => exact copyCoordinate_measurable_seedPast t _ (by omega) i
  have hh k ω : |h k ω| ≤ 1 := by
    cases k <;> simp [h, copyCoordinate, signVector_abs]
  have hu k s : |u k s| ≤ 1 := by
    cases k <;> simp [u, signVector_abs, flipMultiplier_abs]
  have hr : copyCoordinate t i =ᵐ[stationaryCopyLaw N a]
      (fun ω : SeedPath N => h (ω t).1 ω * u (ω t).1 (ω t)) := by
    filter_upwards [(stationaryCopyLaw_aesolution N a).2] with ω hω
    unfold copyCoordinate
    rw [hω t]
    cases hj : (ω t).1 with
    | zero => simp [h, u]
    | succ k =>
      simp [h, u, copyCoordinate, signVector_copySign, mul_comm]
  have hz k : (∫ s, jumpSlice k (u k) s ∂copySeedMeasure N a) = 0 := by
    cases k with
    | zero =>
      have hp := copySeedMeasure_slice_integral a 0 (fun _ => 1) (fun v => signVector v i)
      simpa [u, uniformReset_mean] using hp
    | succ k =>
      have hp := copySeedMeasure_slice_integral (N := N) a (k+1) flipMultiplier (fun _ => 1)
      simpa [u, uniformReset_one, flipMultiplier] using hp
  refine (condExp_congr_ae hr).trans ?_
  have hp := condExp_selectedJump (copySeedMeasure N a) t h u hm hh hu
  simpa [stationaryCopyLaw, hz] using hp

def copyMomentEntry {N : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin N) (ω : SeedPath N) : ℝ :=
  jumpMass a 0 * (1 : Matrix (Fin N) (Fin N) ℝ) i j +
    (a : ℝ) * ∑' k : ℕ, (1/4 : ℝ)^k *
      (copyCoordinate (t-(k+1 : ℕ)) i ω * copyCoordinate (t-(k+1 : ℕ)) j ω)

private theorem copyMomentTerm_summable {N : ℕ} (t : ℤ) (i j : Fin N) (ω : SeedPath N) :
    Summable (fun k : ℕ => (1/4 : ℝ)^k *
      (copyCoordinate (t-(k+1 : ℕ)) i ω * copyCoordinate (t-(k+1 : ℕ)) j ω)) := by
  refine .of_norm_bounded (summable_geometric_of_lt_one (r := (1/4 : ℝ))
    (by norm_num) (by norm_num)) fun k => ?_
  simp [Real.norm_eq_abs, copyCoordinate, signVector_abs]

theorem stationaryCopy_condSecond_seedPast {N : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin N) :
    (stationaryCopyLaw N a)[(fun ω => copyCoordinate t i ω * copyCoordinate t j ω) |
      seedPast N t] =ᵐ[stationaryCopyLaw N a] copyMomentEntry a t i j := by
  let h : ℕ → SeedPath N → ℝ := fun k => match k with
    | 0 => fun _ => 1
    | k+1 => fun ω => copyCoordinate (t-(k+1 : ℕ)) i ω * copyCoordinate (t-(k+1 : ℕ)) j ω
  let u : ℕ → CopySeed N → ℝ := fun k s => match k with
    | 0 => signVector s.2.2 i * signVector s.2.2 j
    | _+1 => 1
  have hm k : Measurable[seedPast N t] (h k) := by
    cases k with
    | zero => exact measurable_const
    | succ k =>
      have hk : t-(k+1 : ℕ) < t := by omega
      exact (copyCoordinate_measurable_seedPast t _ hk i).mul
        (copyCoordinate_measurable_seedPast t _ hk j)
  have hh k ω : |h k ω| ≤ 1 := by
    cases k <;> simp [h, copyCoordinate, abs_mul, signVector_abs]
  have hu k s : |u k s| ≤ 1 := by
    cases k <;> simp [u, abs_mul, signVector_abs]
  have hr : (fun ω => copyCoordinate t i ω * copyCoordinate t j ω) =ᵐ[stationaryCopyLaw N a]
      (fun ω : SeedPath N => h (ω t).1 ω * u (ω t).1 (ω t)) := by
    filter_upwards [(stationaryCopyLaw_aesolution N a).2] with ω hω
    unfold copyCoordinate
    rw [hω t]
    cases hj : (ω t).1 with
    | zero => simp [h, u]
    | succ k => simp [h, u, copyCoordinate, signVector_copyProduct]
  have hz : (∫ s, jumpSlice 0 (u 0) s ∂copySeedMeasure N a) =
      jumpMass a 0 * (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
    have hp := copySeedMeasure_slice_integral a 0 (fun _ => 1)
      (fun v => signVector v i * signVector v j)
    simpa [u, uniformReset_second] using hp
  have hs (k : ℕ) : (∫ s, jumpSlice (k+1) (u (k+1)) s ∂copySeedMeasure N a) =
      (a : ℝ) * (1/4 : ℝ)^k := by
    have hp := copySeedMeasure_slice_integral (N := N) a (k+1) (fun _ => 1) (fun _ => 1)
    simpa [u, uniformReset_one, jumpMass] using hp
  refine (condExp_congr_ae hr).trans ?_
  refine (condExp_selectedJump (copySeedMeasure N a) t h u hm hh hu).trans ?_
  filter_upwards with ω
  let c (k : ℕ) := h k ω * ∫ s, jumpSlice k (u k) s ∂copySeedMeasure N a
  have hc (k : ℕ) : c (k+1) = (a : ℝ) * ((1/4 : ℝ)^k *
      (copyCoordinate (t-(k+1 : ℕ)) i ω * copyCoordinate (t-(k+1 : ℕ)) j ω)) := by
    simp only [c, h, hs]
    ring
  have ht : Summable (fun k : ℕ => c (k+1)) := by
    simpa only [hc] using (copyMomentTerm_summable t i j ω).mul_left (a : ℝ)
  change (∑' k, c k) = _
  rw [(summable_nat_add_iff 1).mp ht |>.tsum_eq_zero_add]
  simp only [c, h, one_mul, hz, copyMomentEntry]
  congr 1
  change (∑' k, c (k+1)) = _
  simp_rw [hc, tsum_mul_left]

private theorem copyMomentSeries_measurable {N : ℕ} (t : ℤ) (i j : Fin N) :
    Measurable[copyPast N t] (fun ω => ∑' k : ℕ, (1/4 : ℝ)^k *
      (copyCoordinate (t-(k+1 : ℕ)) i ω * copyCoordinate (t-(k+1 : ℕ)) j ω)) := by
  let _ : MeasurableSpace (SeedPath N) := copyPast N t
  refine measurable_of_tendsto_metrizable
    (f := fun n ω => ∑ k ∈ Finset.range n, (1/4 : ℝ)^k *
      (copyCoordinate (t-(k+1 : ℕ)) i ω * copyCoordinate (t-(k+1 : ℕ)) j ω)) ?_ ?_
  · intro n
    apply Finset.measurable_fun_sum
    intro k _
    have hk : t-(k+1 : ℕ) < t := by omega
    exact measurable_const.mul ((copyCoordinate_measurable_copyPast t _ hk i).mul
      (copyCoordinate_measurable_copyPast t _ hk j))
  · exact tendsto_pi_nhds.mpr fun ω => (copyMomentTerm_summable t i j ω).hasSum.tendsto_sum_nat

theorem copyMomentEntry_measurable {N : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin N) :
    Measurable[copyPast N t] (copyMomentEntry a t i j) :=
  measurable_const.add (measurable_const.mul (copyMomentSeries_measurable t i j))

theorem stationaryCopy_condMean {N : ℕ} (a : CopyParameter) (t : ℤ) (i : Fin N) :
    (stationaryCopyLaw N a)[copyCoordinate t i | copyPast N t] =ᵐ[stationaryCopyLaw N a]
      fun _ => (0 : ℝ) := by
  have ht := condExp_condExp_of_le (μ := stationaryCopyLaw N a) (f := copyCoordinate t i)
    (copyPast_le_seedPast N t) (seedPast_le N t)
  exact ht.symm.trans ((condExp_congr_ae (stationaryCopy_condMean_seedPast a t i)).trans
    (by simp))

theorem stationaryCopy_condSecond {N : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin N) :
    (stationaryCopyLaw N a)[(fun ω => copyCoordinate t i ω * copyCoordinate t j ω) |
      copyPast N t] =ᵐ[stationaryCopyLaw N a] copyMomentEntry a t i j := by
  have ht := condExp_condExp_of_le (μ := stationaryCopyLaw N a)
    (f := fun ω => copyCoordinate t i ω * copyCoordinate t j ω)
    (copyPast_le_seedPast N t) (seedPast_le N t)
  have he := stationaryCopy_condSecond_seedPast a t i j
  have hi : Integrable (copyMomentEntry a t i j) (stationaryCopyLaw N a) :=
    integrable_condExp.congr he
  refine ht.symm.trans ((condExp_congr_ae he).trans ?_)
  rw [condExp_of_stronglyMeasurable ((copyPast_le_seedPast N t).trans (seedPast_le N t))
    (copyMomentEntry_measurable a t i j).stronglyMeasurable hi]

def copyHistory {N : ℕ} (t : ℤ) (ω : SeedPath N) (k : ℕ) (i : Fin N) : ℝ :=
  copyCoordinate (t-(k+1 : ℕ)) i ω

def stationaryCopyForecast {N : ℕ} (a : CopyParameter) (t : ℤ) (ω : SeedPath N) :
    Matrix (Fin N) (Fin N) ℝ :=
  fullHistoryForecast (a : ℝ) (copyHistory t ω)

private theorem quarterPower_sum : (∑' k : ℕ, (1/4 : ℝ)^k) = 4/3 := by
  rw [tsum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/4) (by norm_num)]
  norm_num

theorem stationaryCopyForecast_apply {N : ℕ} (a : CopyParameter) (t : ℤ)
    (ω : SeedPath N) (i j : Fin N) :
    stationaryCopyForecast a t ω i j = copyMomentEntry a t i j ω := by
  have hsq (k : ℕ) (i : Fin N) : copyHistory t ω k i ^ 2 = 1 := signVector_sq _ _
  have hg := summable_geometric_of_lt_one (r := (1/4 : ℝ)) (by norm_num) (by norm_num)
  let d := (1 : Matrix (Fin N) (Fin N) ℝ) i j
  have hc : Summable (fun k : ℕ => (1/4 : ℝ)^k * d) := hg.mul_right d
  unfold stationaryCopyForecast
  rw [fullHistoryForecast_apply _ _ hsq]
  simp only [copyHistory, mul_sub]
  rw [(copyMomentTerm_summable t i j ω).tsum_sub hc, hg.tsum_mul_right, quarterPower_sum]
  unfold copyMomentEntry
  simp only [jumpMass, d]
  ring

theorem stationaryCopyForecast_diagonal {N : ℕ} (a : CopyParameter) (t : ℤ)
    (ω : SeedPath N) (i : Fin N) :
    stationaryCopyForecast a t ω i i = 1 := by
  rw [stationaryCopyForecast_apply]
  have h (k : ℕ) : copyCoordinate (t-(k+1 : ℕ)) i ω *
      copyCoordinate (t-(k+1 : ℕ)) i ω = 1 := by
    simpa only [copyCoordinate, pow_two] using signVector_sq (copyPath (t-(k+1 : ℕ)) ω) i
  simp only [copyMomentEntry, Matrix.one_apply_eq, mul_one, h, quarterPower_sum, jumpMass]
  ring

/-- Equation (2.7) before normalization. The unit diagonal makes the
actual DCC correlation normalization the identity for this submodel. -/
theorem stationaryCopyForecast_recursion {N : ℕ} (a : CopyParameter) (t : ℤ) (ω : SeedPath N) :
    stationaryCopyForecast a t ω =
      (1-(a : ℝ)-1/4) • (1 : Matrix (Fin N) (Fin N) ℝ) +
        (a : ℝ) • Matrix.vecMulVec (fun i => copyCoordinate (t-1) i ω)
          (fun i => copyCoordinate (t-1) i ω) +
        (1/4 : ℝ) • stationaryCopyForecast a (t-1) ω := by
  have hs (k : ℕ) (i : Fin N) : (copyHistory t ω k i)^2 = 1 := signVector_sq _ _
  have he : (fun k => copyHistory t ω (k+1)) = copyHistory (t-1) ω := by
    funext k i
    simp only [copyHistory]
    rw [show t-((k+1+1 : ℕ) : ℤ) = t-1-((k+1 : ℕ) : ℤ) by omega]
  unfold stationaryCopyForecast
  rw [fullHistoryForecast_recursion _ _ hs, he]
  rfl

/-- Given the infinite observation history, the conditional mean is zero
and the conditional covariance is the full DCC forecast matrix. -/
theorem stationaryCopy_condCovariance {N : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin N) :
    (stationaryCopyLaw N a)[(fun ω => copyCoordinate t i ω * copyCoordinate t j ω) |
      copyPast N t] =ᵐ[stationaryCopyLaw N a] fun ω => stationaryCopyForecast a t ω i j := by
  refine (stationaryCopy_condSecond a t i j).trans ?_
  exact Filter.Eventually.of_forall fun ω => (stationaryCopyForecast_apply a t ω i j).symm

theorem copyCoordinate_measurable {N : ℕ} (t : ℤ) (i : Fin N) :
    Measurable (copyCoordinate t i) :=
  (measurable_of_countable (fun u : SignState N => signVector u i)).comp (copyPath_measurable t)

theorem copyPair_integrable {N : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin N) :
    Integrable (fun ω => copyCoordinate t i ω * copyCoordinate t j ω) (stationaryCopyLaw N a) :=
  (integrable_const (1 : ℝ)).mono'
    ((copyCoordinate_measurable t i).mul (copyCoordinate_measurable t j)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => by simp [Real.norm_eq_abs, copyCoordinate, signVector_abs])

theorem stationaryCopy_mean {N : ℕ} (a : CopyParameter) (t : ℤ) (i : Fin N) :
    (∫ ω, copyCoordinate t i ω ∂stationaryCopyLaw N a) = 0 := by
  rw [← integral_condExp ((copyPast_le_seedPast N t).trans (seedPast_le N t)),
    integral_congr_ae (stationaryCopy_condMean a t i), integral_zero]

private theorem copyPair_integral_eq_of_times {N : ℕ} (a : CopyParameter) (s t : ℤ) (i j : Fin N) :
    (∫ ω, copyCoordinate s i ω * copyCoordinate s j ω ∂stationaryCopyLaw N a) =
      ∫ ω, copyCoordinate t i ω * copyCoordinate t j ω ∂stationaryCopyLaw N a := by
  let μ := stationaryCopyLaw N a
  let eval : (Fin 1 → SignState N) → SignState N := fun x => x 0
  have h := congrArg (Measure.map eval)
    ((stationaryCopyLaw_aesolution N a).1 1 (fun _ => t) (s-t))
  have he : Measurable eval := measurable_pi_apply 0
  have hmap : μ.map (copyPath s) = μ.map (copyPath t) := by
    simpa only [Measure.map_map he (Measurable.of_eval fun _ => copyPath_measurable _),
      eval, Function.comp_def, add_sub_cancel, show t+(s-t)=s by omega] using h
  let g : SignState N → ℝ := fun u => signVector u i * signVector u j
  have hg : StronglyMeasurable g := (measurable_of_countable g).stronglyMeasurable
  calc
    _ = ∫ u, g u ∂μ.map (copyPath s) :=
      (integral_map_of_stronglyMeasurable (copyPath_measurable s) hg).symm
    _ = ∫ u, g u ∂μ.map (copyPath t) := by rw [hmap]
    _ = _ := integral_map_of_stronglyMeasurable (copyPath_measurable t) hg

/-- The stationary innovation covariance target is the identity. Thus the
target used in the DCC recursion is also the actual unconditional moment. -/
theorem stationaryCopy_unconditionalSecond {N : ℕ} (a : CopyParameter) (t : ℤ) (i j : Fin N) :
    (∫ ω, copyCoordinate t i ω * copyCoordinate t j ω ∂stationaryCopyLaw N a) =
      (1 : Matrix (Fin N) (Fin N) ℝ) i j := by
  let μ := stationaryCopyLaw N a
  let d := (1 : Matrix (Fin N) (Fin N) ℝ) i j
  let v := ∫ ω, copyCoordinate t i ω * copyCoordinate t j ω ∂μ
  let f (k : ℕ) (ω : SeedPath N) := (1/4 : ℝ)^k *
    (copyCoordinate (t-(k+1 : ℕ)) i ω * copyCoordinate (t-(k+1 : ℕ)) j ω)
  have hnorm k ω : ‖f k ω‖ = (1/4 : ℝ)^k := by simp [f, Real.norm_eq_abs, copyCoordinate, signVector_abs]
  have hnormsum (ω : SeedPath N) : Summable (fun k => ‖f k ω‖) := by
    simp only [hnorm]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hint k : Integrable (f k) μ := (copyPair_integrable a (t-(k+1 : ℕ)) i j).const_mul _
  have hi : Integrable (fun ω => ∑' k, f k ω) μ := by
    apply (integrable_const (4/3 : ℝ)).mono'
    · exact ((copyMomentSeries_measurable t i j).mono
        ((copyPast_le_seedPast N t).trans (seedPast_le N t)) le_rfl).aestronglyMeasurable
    · filter_upwards with ω
      calc
        _ ≤ ∑' k, ‖f k ω‖ := norm_tsum_le_tsum_norm (hnormsum ω)
        _ = _ := by simp only [hnorm, quarterPower_sum]
  have hsi : Summable (fun k => ∫ ω, ‖f k ω‖ ∂μ) := by
    simp only [hnorm, integral_const, probReal_univ, one_smul]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hsum : (∫ ω, ∑' k, f k ω ∂μ) = (4/3 : ℝ)*v := by
    have ht (k : ℕ) : (∫ ω, f k ω ∂μ) = (1/4 : ℝ)^k * v := by
      have hshift := copyPair_integral_eq_of_times a (t-(k+1 : ℕ)) t i j
      change (∫ ω, copyCoordinate (t-(k+1 : ℕ)) i ω *
        copyCoordinate (t-(k+1 : ℕ)) j ω ∂μ) = v at hshift
      unfold f
      rw [integral_const_mul, hshift]
    rw [← integral_tsum_of_summable_integral_norm hint hsi]
    simp_rw [ht]
    rw [tsum_mul_right, quarterPower_sum]
  have he : v = (1-(a : ℝ)*(4/3))*d + (a : ℝ)*((4/3)*v) := by
    have hc := integral_congr_ae (stationaryCopy_condSecond a t i j)
    rw [integral_condExp ((copyPast_le_seedPast N t).trans (seedPast_le N t))] at hc
    change v = ∫ ω, jumpMass a 0 * d + (a : ℝ)*(∑' k, f k ω) ∂μ at hc
    rw [integral_add (integrable_const _) (hi.const_mul _),
      integral_const_mul (μ := μ) (a : ℝ) (fun ω => ∑' k, f k ω),
      integral_const, probReal_univ, one_smul, hsum] at hc
    simpa only [jumpMass] using hc
  have hp : 0 < 1-(a : ℝ)*(4/3) := by linarith [a.2.2]
  have hv : (1-(a : ℝ)*(4/3)) * (v-d) = 0 := by linear_combination he
  exact sub_eq_zero.mp ((mul_eq_zero.mp hv).resolve_left hp.ne')

end

end PoetFormal.DCC
