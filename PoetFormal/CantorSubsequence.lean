import PoetFormal.CantorSource

/-! # Recursive bounds after deleting time indices

A strictly increasing integer time map need not preserve stationarity.
Instead, all mixing and variance estimates below are applied to the original
stationary process at the mapped indices. Integer gaps cannot contract.
-/

open MeasureTheory
namespace PoetFormal
noncomputable section

theorem strictMono_int_gap {φ : ℤ → ℤ} (hφ : StrictMono φ) (a : ℤ) (n : ℕ) :
    φ a + n ≤ φ (a + n) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := hφ (show a + (n : ℤ) < a + (n + 1 : ℕ) by omega)
    omega

theorem mapped_cantor_processBlock_split {Ω : Type*} (X : ℤ → Ω → ℝ) (φ : ℤ → ℤ)
    (leaf : ℕ) (gap : ℕ → ℕ) (d : ℕ) (start : ℤ) :
    processBlock X (fun i => φ (cantorTimes leaf gap (d + 1) start i)) =
      (fun ω => processBlock X (fun i => φ (cantorTimes leaf (fun j => gap (j + 1)) d start i)) ω +
        processBlock X (fun i => φ (cantorTimes leaf (fun j => gap (j + 1)) d
          (start + (cantorSpan leaf (fun j => gap (j + 1)) d + gap 0 : ℕ)) i)) ω) := by
  exact cantor_processBlock_split (fun s => X (φ s)) leaf gap d start

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem mapped_cantor_block_logLaplace_le {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {c r ct rt t : ℝ} (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (φ : ℤ → ℤ) (hφ : StrictMono φ)
    (leaf depth : ℕ) (gap : ℕ → ℕ) (M : ℕ → ℝ)
    (hM : ∀ j, 0 < M j) (hmono : Antitone M)
    (ht : |t| * (leaf * (2 * M depth)) ≤ 1) (start : ℤ) :
    blockLogLaplace μ (processBlock (centeredClippedProcess μ X (M 0))
      (fun i => φ (cantorTimes leaf gap depth start i))) t ≤
      t ^ 2 * (cantorCount leaf depth *
        ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k) +
      cantorAccumulatedError leaf gap M c r ct rt t depth := by
  induction depth generalizing gap M start with
  | zero =>
    simpa only [cantorAccumulatedError, cantorCount, add_zero] using
      clipped_leaf_logLaplace_of_exp_tails hs hX hc hr hct hrt (hM 0).le htail hmix
        (fun i => φ (cantorTimes leaf gap 0 start i))
        (hφ.injective.comp (cantorTimes_injective leaf gap 0 start)) ht
  | succ d ih =>
    let gap' : ℕ → ℕ := fun j => gap (j + 1)
    let M' : ℕ → ℝ := fun j => M (j + 1)
    let span := cantorSpan leaf gap' d
    let rightStart : ℤ := start + (span + gap 0 : ℕ)
    have hM' : ∀ j, 0 < M' j := fun j => hM (j + 1)
    have hmono' : Antitone M' := fun _ _ hij => hmono (Nat.add_le_add_right hij 1)
    have ht' : |t| * (leaf * (2 * M' d)) ≤ 1 := ht
    have hL := ih gap' M' hM' hmono' ht' start
    have hR := ih gap' M' hM' hmono' ht' rightStart
    have hl : ∀ i, φ (cantorTimes leaf gap' d start i) ≤ φ (start + span - 1) := by
      intro i
      apply hφ.monotone
      have h := cantorTimes_lt_end leaf gap' d start i
      change _ < start + (span : ℤ) at h
      omega
    have hr' : ∀ i, φ (start + (span : ℤ) - 1) + (gap 0 + 1 : ℕ) ≤
        φ (cantorTimes leaf gap' d rightStart i) := by
      intro i
      have hg := strictMono_int_gap hφ (start + span - 1) (gap 0 + 1)
      have he : start + (span : ℤ) - 1 + (gap 0 + 1 : ℕ) = rightStart := by
        dsimp [rightStart]
        omega
      rw [he] at hg
      exact hg.trans (hφ.monotone (cantorTimes_ge_start leaf gap' d rightStart i))
    have hsplit := clipped_block_split_logLaplace hs hX hct hrt (hM 1)
      (hmono (by omega : 0 ≤ 1)) htail hmix (by omega : 0 < gap 0 + 1)
      (fun i => φ (cantorTimes leaf gap' d start i))
      (fun i => φ (cantorTimes leaf gap' d rightStart i))
      (φ (start + span - 1)) hl hr' t
    rw [mapped_cantor_processBlock_split]
    simp only [cantorAccumulatedError, cantorCount, Nat.cast_add]
    dsimp only [M'] at hL hR
    dsimp only [rightStart, span, gap'] at hL hR hsplit
    simp only [Nat.cast_add, zero_add] at hL hR hsplit ⊢
    linarith

end
end PoetFormal
