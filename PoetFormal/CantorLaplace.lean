import PoetFormal.CantorBlocks
import PoetFormal.ClippedBlockSplit

/-! # Full recursive block bound with explicit accumulated error

The recursion is applied to the actual Cantor enumeration at every node.
This does not yet absorb the accumulated error into a Bernstein bound.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

def cantorTimes (leaf : ℕ) (gap : ℕ → ℕ) (depth : ℕ) (start : ℤ) :
    Fin (cantorCount leaf depth) → ℤ := fun i => start + cantorIndex leaf gap depth i

theorem cantorTimes_injective (leaf : ℕ) (gap : ℕ → ℕ) (depth : ℕ) (start : ℤ) :
    Function.Injective (cantorTimes leaf gap depth start) := by
  intro i j h
  apply cantorIndex_injective leaf gap depth
  have h' : (cantorIndex leaf gap depth i : ℤ) = cantorIndex leaf gap depth j := by
    exact add_left_cancel h
  exact_mod_cast h'

theorem cantorTimes_lt_end (leaf : ℕ) (gap : ℕ → ℕ) (depth : ℕ) (start : ℤ)
    (i : Fin (cantorCount leaf depth)) :
    cantorTimes leaf gap depth start i < start + cantorSpan leaf gap depth := by
  have h : (cantorIndex leaf gap depth i : ℤ) < cantorSpan leaf gap depth := by
    exact_mod_cast cantorIndex_lt_span leaf gap depth i
  change start + (cantorIndex leaf gap depth i : ℤ) < start + cantorSpan leaf gap depth
  omega

theorem cantorTimes_ge_start (leaf : ℕ) (gap : ℕ → ℕ) (depth : ℕ) (start : ℤ)
    (i : Fin (cantorCount leaf depth)) : start ≤ cantorTimes leaf gap depth start i := by
  unfold cantorTimes
  exact le_add_of_nonneg_right (Int.natCast_nonneg _)

theorem cantor_processBlock_split {Ω : Type*} (X : ℤ → Ω → ℝ)
    (leaf : ℕ) (gap : ℕ → ℕ) (d : ℕ) (start : ℤ) :
    processBlock X (cantorTimes leaf gap (d + 1) start) =
      (fun ω => processBlock X (cantorTimes leaf (fun j => gap (j + 1)) d start) ω +
        processBlock X (cantorTimes leaf (fun j => gap (j + 1)) d
          (start + (cantorSpan leaf (fun j => gap (j + 1)) d + gap 0 : ℕ))) ω) := by
  funext ω
  simpa only [processBlock, cantorTimes, Nat.cast_add, add_assoc] using
    cantor_sum_split (fun k => X (start + (k : ℤ)) ω) leaf gap d

def cantorAccumulatedError (leaf : ℕ) (gap : ℕ → ℕ) (M : ℕ → ℝ)
    (c r ct rt t : ℝ) : ℕ → ℝ
  | 0 => 0
  | d + 1 =>
    2 * cantorAccumulatedError leaf (fun j => gap (j + 1)) (fun j => M (j + 1)) c r ct rt t d +
    2 * clippedLevelError ct rt (M 0) (M 1) (cantorCount leaf d) t +
    clippedSeparationError c r (M 0) (gap 0 + 1) (cantorCount leaf d) (cantorCount leaf d) t

def cantorNodeError (leaf : ℕ) (gap : ℕ → ℕ) (M : ℕ → ℝ)
    (c r ct rt t : ℝ) (depth j : ℕ) : ℝ :=
  2 * clippedLevelError ct rt (M j) (M (j + 1)) (cantorCount leaf (depth - (j + 1))) t +
    clippedSeparationError c r (M j) (gap j + 1)
      (cantorCount leaf (depth - (j + 1))) (cantorCount leaf (depth - (j + 1))) t

theorem cantorAccumulatedError_eq_sum (leaf : ℕ) (gap : ℕ → ℕ) (M : ℕ → ℝ)
    (c r ct rt t : ℝ) (depth : ℕ) :
    cantorAccumulatedError leaf gap M c r ct rt t depth =
      ∑ j ∈ Finset.range depth, (2 : ℝ) ^ j * cantorNodeError leaf gap M c r ct rt t depth j := by
  induction depth generalizing gap M with
  | zero => simp [cantorAccumulatedError]
  | succ d ih =>
    have hj (j : ℕ) : cantorNodeError leaf gap M c r ct rt t (d + 1) (j + 1) =
        cantorNodeError leaf (fun k => gap (k + 1)) (fun k => M (k + 1)) c r ct rt t d j := by
      unfold cantorNodeError
      rw [show d + 1 - (j + 1 + 1) = d - (j + 1) by omega]
    rw [cantorAccumulatedError, ih, Finset.sum_range_succ']
    simp_rw [hj, pow_succ]
    have hsum : (∑ j ∈ Finset.range d, (2 : ℝ) ^ j * 2 *
        cantorNodeError leaf (fun k => gap (k + 1)) (fun k => M (k + 1)) c r ct rt t d j) =
        2 * ∑ j ∈ Finset.range d, (2 : ℝ) ^ j *
          cantorNodeError leaf (fun k => gap (k + 1)) (fun k => M (k + 1)) c r ct rt t d j := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hsum]
    simp only [pow_zero, one_mul, cantorNodeError, zero_add, Nat.add_sub_cancel_right]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem cantor_block_logLaplace_le {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ s, Measurable (X s))
    {c r ct rt t : ℝ} (hc : 0 < c) (hr : 0 < r) (hct : 0 < ct) (hrt : 0 < rt)
    (htail : ∀ s x, 0 < x → μ {ω | x < |X s ω|} ≤ ENNReal.ofReal (Real.exp (-ct * x ^ rt)))
    (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤
        Real.exp (-c * (k : ℝ) ^ r))
    (leaf depth : ℕ) (gap : ℕ → ℕ) (M : ℕ → ℝ)
    (hM : ∀ j, 0 < M j) (hmono : Antitone M)
    (ht : |t| * (leaf * (2 * M depth)) ≤ 1) (start : ℤ) :
    blockLogLaplace μ (processBlock (centeredClippedProcess μ X (M 0))
      (cantorTimes leaf gap depth start)) t ≤
      t ^ 2 * (cantorCount leaf depth *
        ∑' k : ℤ, Mixing.covarianceEnvelope (tailL4Budget ct rt) c r k) +
      cantorAccumulatedError leaf gap M c r ct rt t depth := by
  induction depth generalizing gap M start with
  | zero =>
    simpa only [cantorAccumulatedError, cantorCount, add_zero] using
      clipped_leaf_logLaplace_of_exp_tails hs hX hc hr hct hrt (hM 0).le htail hmix
        (cantorTimes leaf gap 0 start) (cantorTimes_injective leaf gap 0 start) ht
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
    have hl : ∀ i, cantorTimes leaf gap' d start i ≤ start + span - 1 := by
      intro i
      have h := cantorTimes_lt_end leaf gap' d start i
      change _ < start + (span : ℤ) at h
      omega
    have hr' : ∀ i, start + (span : ℤ) - 1 + (gap 0 + 1 : ℕ) ≤
        cantorTimes leaf gap' d rightStart i := by
      intro i
      have h := cantorTimes_ge_start leaf gap' d rightStart i
      dsimp [rightStart] at h ⊢
      omega
    have hsplit := clipped_block_split_logLaplace hs hX hct hrt (hM 1)
      (hmono (by omega : 0 ≤ 1)) htail hmix (by omega : 0 < gap 0 + 1)
      (cantorTimes leaf gap' d start) (cantorTimes leaf gap' d rightStart)
      (start + span - 1) hl hr' t
    rw [cantor_processBlock_split]
    simp only [cantorAccumulatedError, cantorCount, Nat.cast_add]
    dsimp only [M'] at hL hR
    dsimp only [rightStart, span, gap'] at hL hR hsplit
    simp only [Nat.cast_add, zero_add] at hL hR hsplit ⊢
    linarith

end
end PoetFormal
