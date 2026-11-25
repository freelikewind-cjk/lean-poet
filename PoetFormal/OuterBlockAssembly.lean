import PoetFormal.SeparatedProcessBlocks

/-! # Odd/even assembly with the exact terminal remainder

The two separated families cover a prefix of length 2*n*A. The remaining
R observations are retained with deterministic bound R*M.
-/

open MeasureTheory
open scoped BigOperators
namespace PoetFormal
noncomputable section

theorem paired_blocks_sum (f : ℕ → ℝ) (A n : ℕ) :
    (∑ k ∈ Finset.range (2 * n * A), f k) =
      (∑ j ∈ Finset.range n, ∑ k ∈ Finset.range A, f (2 * j * A + k)) +
      ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range A, f (2 * j * A + A + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [show 2 * (n + 1) * A = 2 * n * A + (A + A) by ring,
        Finset.sum_range_add, Finset.sum_range_add (fun k => f (2 * n * A + k)) A A,
        ih, Finset.sum_range_succ, Finset.sum_range_succ]
      simp only [← Nat.add_assoc]
      ring

theorem separatedBlock_as_range {Ω : Type*} (X : ℤ → Ω → ℝ)
    (A : ℕ) (offset : ℤ) (j : ℕ) (ω : Ω) :
    processBlock X (separatedBlockIndex A offset j) ω =
      ∑ k ∈ Finset.range A, X (2 * (j : ℤ) * A + offset + k) ω := by
  exact Fin.sum_univ_eq_sum_range (fun k : ℕ => X (2 * (j : ℤ) * A + offset + k) ω) A

theorem process_paired_blocks_sum {Ω : Type*} (X : ℤ → Ω → ℝ) (A n : ℕ) (ω : Ω) :
    (∑ k ∈ Finset.range (2 * n * A), X k ω) =
      (∑ j ∈ Finset.range n, processBlock X (separatedBlockIndex A 0 j) ω) +
      ∑ j ∈ Finset.range n, processBlock X (separatedBlockIndex A A j) ω := by
  simpa only [separatedBlock_as_range, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, add_zero] using
    paired_blocks_sum (fun k => X k ω) A n

theorem bounded_remainder_sum {Ω : Type*} {X : ℤ → Ω → ℝ} {M : ℝ}
    (hbound : ∀ z ω, |X z ω| ≤ M) (start R : ℕ) (ω : Ω) :
    |∑ k ∈ Finset.range R, X (start + k) ω| ≤ R * M := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have h := Finset.sum_le_sum (s := Finset.range R) (fun k _ => hbound (start + k) ω)
  simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using h

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem outer_blocks_bernstein_tail {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ω, |X z ω| ≤ M)
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {c r : ℝ} (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-c * (k : ℝ) ^ r))
    {A n : ℕ} (hA : 0 < A) (hn : 0 < n) (R : ℕ)
    {V C x : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hx : 0 < x)
    (hL : ∀ t, |t| * C < 1 →
      blockLogLaplace μ (processBlock X (fun k : Fin A => (k : ℤ))) t ≤ V * t ^ 2 / (1 - |t| * C)) :
    μ.real {ω | 2 * x + R * M ≤ |∑ k ∈ Finset.range (2 * n * A + R), X k ω|} ≤
      4 * Real.exp (-x ^ 2 / (16 * (n : ℝ) * V + 4 * C * x)) +
        (16 * (n : ℝ) ^ 2 * A * M / x + 8 * n) * Real.exp (-c * (A : ℝ) ^ r) := by
  let E := fun ω => ∑ j ∈ Finset.range n, processBlock X (separatedBlockIndex A 0 j) ω
  let O := fun ω => ∑ j ∈ Finset.range n, processBlock X (separatedBlockIndex A A j) ω
  have hsub : {ω | 2 * x + R * M ≤ |∑ k ∈ Finset.range (2 * n * A + R), X k ω|} ⊆
      {ω | x ≤ |E ω|} ∪ {ω | x ≤ |O ω|} := by
    intro ω hω
    have hdecomp : (∑ k ∈ Finset.range (2 * n * A + R), X k ω) =
        E ω + O ω + ∑ k ∈ Finset.range R, X (2 * n * A + k) ω := by
      rw [Finset.sum_range_add, process_paired_blocks_sum]
      simp only [Nat.cast_add]
      rfl
    change 2 * x + R * M ≤ |∑ k ∈ Finset.range (2 * n * A + R), X k ω| at hω
    rw [hdecomp] at hω
    have hr := bounded_remainder_sum hbound (2 * n * A) R ω
    have ht := (abs_add_le (E ω + O ω) (∑ k ∈ Finset.range R, X (2 * n * A + k) ω)).trans
      (add_le_add (abs_add_le (E ω) (O ω)) hr)
    by_cases he : x ≤ |E ω|
    · exact Or.inl he
    · exact Or.inr (by change x ≤ |O ω|; linarith)
  have he := separated_blocks_bernstein_tail hs hX hM hbound hzero hmix hA hn 0 hV hC hx hL
  have ho := separated_blocks_bernstein_tail hs hX hM hbound hzero hmix hA hn A hV hC hx hL
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans
    ((add_le_add he ho).trans_eq (by ring))

theorem outer_blocks_tail_for_sample {X : ℤ → Ω → ℝ}
    (hs : Mixing.IsStrictlyStationary X μ) (hX : ∀ z, Measurable (X z))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ z ω, |X z ω| ≤ M)
    (hzero : ∀ z, (∫ ω, X z ω ∂μ) = 0)
    {c r : ℝ} (hmix : ∀ k : ℕ, 0 < k →
      Mixing.alphaMixCoeff μ (Mixing.pastSigma X 0) (Mixing.futureSigma X k) ≤ Real.exp (-c * (k : ℝ) ^ r))
    {A N : ℕ} (hA : 0 < A) (hN : 2 * A ≤ N)
    {V C x : ℝ} (hV : 0 < V) (hC : 0 ≤ C) (hx : 0 < x)
    (hL : ∀ t, |t| * C < 1 →
      blockLogLaplace μ (processBlock X (fun k : Fin A => (k : ℤ))) t ≤ V * t ^ 2 / (1 - |t| * C)) :
    let n := N / (2 * A)
    let R := N % (2 * A)
    μ.real {ω | 2 * x + R * M ≤ |∑ k ∈ Finset.range N, X k ω|} ≤
      4 * Real.exp (-x ^ 2 / (16 * (n : ℝ) * V + 4 * C * x)) +
        (16 * (n : ℝ) ^ 2 * A * M / x + 8 * n) * Real.exp (-c * (A : ℝ) ^ r) := by
  have hn : 0 < N / (2 * A) := Nat.div_pos hN (by omega)
  have h := outer_blocks_bernstein_tail hs hX hM hbound hzero hmix hA hn (N % (2 * A)) hV hC hx hL
  have he : 2 * (N / (2 * A)) * A + N % (2 * A) = N := by
    have hdiv := Nat.div_add_mod N (2 * A)
    nlinarith only [hdiv]
  simpa only [he] using h

end
end PoetFormal
