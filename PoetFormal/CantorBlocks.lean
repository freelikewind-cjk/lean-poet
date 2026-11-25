import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # Actual recursively separated integer blocks

Equal-size children are built upwards from a leaf size, avoiding parity
rounding of gaps. A later budget chooses that leaf size from the available
sample length. The enumeration is injective and stays inside its span.
-/

open scoped BigOperators
namespace PoetFormal

def cantorCount (leaf : ℕ) : ℕ → ℕ
  | 0 => leaf
  | d + 1 => cantorCount leaf d + cantorCount leaf d

def cantorSpan (leaf : ℕ) (gap : ℕ → ℕ) : ℕ → ℕ
  | 0 => leaf
  | d + 1 => 2 * cantorSpan leaf (fun j => gap (j + 1)) d + gap 0

def cantorIndex (leaf : ℕ) (gap : ℕ → ℕ) : (d : ℕ) → Fin (cantorCount leaf d) → ℕ
  | 0 => fun i => i.val
  | d + 1 => Fin.append (cantorIndex leaf (fun j => gap (j + 1)) d)
      (fun i => cantorSpan leaf (fun j => gap (j + 1)) d + gap 0 +
        cantorIndex leaf (fun j => gap (j + 1)) d i)

def cantorGapMass (gap : ℕ → ℕ) (depth : ℕ) : ℕ :=
  ∑ j ∈ Finset.range depth, 2 ^ j * gap j

theorem cantorCount_eq (leaf d : ℕ) : cantorCount leaf d = 2 ^ d * leaf := by
  induction d with
  | zero => simp [cantorCount]
  | succ d ih => rw [cantorCount, ih, pow_succ]; ring

theorem cantorGapMass_succ (gap : ℕ → ℕ) (d : ℕ) :
    cantorGapMass gap (d + 1) = gap 0 + 2 * cantorGapMass (fun j => gap (j + 1)) d := by
  rw [cantorGapMass, Finset.sum_range_succ']
  simp only [pow_zero, one_mul, pow_succ, cantorGapMass, Finset.mul_sum]
  rw [add_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem cantorSpan_eq (leaf : ℕ) (gap : ℕ → ℕ) (d : ℕ) :
    cantorSpan leaf gap d = cantorCount leaf d + cantorGapMass gap d := by
  induction d generalizing gap with
  | zero => simp [cantorSpan, cantorCount, cantorGapMass]
  | succ d ih => rw [cantorSpan, ih, cantorGapMass_succ, cantorCount]; ring

theorem cantorIndex_lt_span (leaf : ℕ) (gap : ℕ → ℕ) (d : ℕ)
    (i : Fin (cantorCount leaf d)) : cantorIndex leaf gap d i < cantorSpan leaf gap d := by
  induction d generalizing gap with
  | zero => exact i.isLt
  | succ d ih =>
    refine Fin.addCases (fun k => ?_) (fun k => ?_) i
    · simp only [cantorIndex, Fin.append_left, cantorSpan]
      have h := ih (fun j => gap (j + 1)) k
      omega
    · simp only [cantorIndex, Fin.append_right, cantorSpan]
      have h := ih (fun j => gap (j + 1)) k
      omega

theorem cantorIndex_injective (leaf : ℕ) (gap : ℕ → ℕ) (d : ℕ) :
    Function.Injective (cantorIndex leaf gap d) := by
  induction d generalizing gap with
  | zero => exact Fin.val_injective
  | succ d ih =>
    intro i j
    refine Fin.addCases (fun a => ?_) (fun a => ?_) i
    · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
      · simp only [cantorIndex, Fin.append_left]
        intro h
        exact congrArg (Fin.castAdd _) (ih _ h)
      · simp only [cantorIndex, Fin.append_left, Fin.append_right]
        intro h
        have ha := cantorIndex_lt_span leaf (fun j => gap (j + 1)) d a
        omega
    · refine Fin.addCases (fun b => ?_) (fun b => ?_) j
      · simp only [cantorIndex, Fin.append_left, Fin.append_right]
        intro h
        have hb := cantorIndex_lt_span leaf (fun j => gap (j + 1)) d b
        omega
      · simp only [cantorIndex, Fin.append_right, Nat.add_left_cancel_iff]
        intro h
        exact congrArg (Fin.natAdd _) (ih _ h)

def cantorSet (leaf : ℕ) (gap : ℕ → ℕ) (depth : ℕ) : Finset ℕ :=
  Finset.univ.image (cantorIndex leaf gap depth)

theorem cantorSet_card (leaf : ℕ) (gap : ℕ → ℕ) (depth : ℕ) :
    (cantorSet leaf gap depth).card = cantorCount leaf depth := by
  rw [cantorSet, Finset.card_image_of_injective _ (cantorIndex_injective leaf gap depth)]
  simp

theorem cantorSet_subset_span (leaf : ℕ) (gap : ℕ → ℕ) (depth : ℕ) :
    cantorSet leaf gap depth ⊆ Finset.range (cantorSpan leaf gap depth) := by
  intro k hk
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
  exact Finset.mem_range.mpr (cantorIndex_lt_span leaf gap depth i)

theorem cantor_sum_split {α : Type*} [AddCommMonoid α] (f : ℕ → α)
    (leaf : ℕ) (gap : ℕ → ℕ) (d : ℕ) :
    (∑ i : Fin (cantorCount leaf (d + 1)), f (cantorIndex leaf gap (d + 1) i)) =
      (∑ i : Fin (cantorCount leaf d), f (cantorIndex leaf (fun j => gap (j + 1)) d i)) +
      ∑ i : Fin (cantorCount leaf d),
        f (cantorSpan leaf (fun j => gap (j + 1)) d + gap 0 +
          cantorIndex leaf (fun j => gap (j + 1)) d i) := by
  change (∑ i : Fin (cantorCount leaf d + cantorCount leaf d),
    f (Fin.append (cantorIndex leaf (fun j => gap (j + 1)) d)
      (fun k => cantorSpan leaf (fun j => gap (j + 1)) d + gap 0 +
        cantorIndex leaf (fun j => gap (j + 1)) d k) i)) = _
  rw [Fin.sum_univ_add]
  simp only [Fin.append_left, Fin.append_right]

def cantorLeafSize (A : ℕ) (gap : ℕ → ℕ) (depth : ℕ) : ℕ :=
  (A - cantorGapMass gap depth) / 2 ^ depth

theorem cantor_budget_identity {A depth : ℕ} {gap : ℕ → ℕ}
    (hmass : cantorGapMass gap depth ≤ A) :
    cantorCount (cantorLeafSize A gap depth) depth + cantorGapMass gap depth +
      (A - cantorGapMass gap depth) % 2 ^ depth = A := by
  rw [cantorCount_eq, cantorLeafSize]
  have h := Nat.mod_add_div (A - cantorGapMass gap depth) (2 ^ depth)
  omega

theorem cantor_retained_at_least_half {A depth : ℕ} {gap : ℕ → ℕ}
    (hbudget : 2 * (cantorGapMass gap depth + 2 ^ depth) ≤ A) :
    A ≤ 2 * cantorCount (cantorLeafSize A gap depth) depth := by
  have hp : 0 < (2 : ℕ) ^ depth := by positivity
  have hm : cantorGapMass gap depth ≤ A := by omega
  have hid := cantor_budget_identity hm
  have hr := Nat.mod_lt (A - cantorGapMass gap depth) (show 0 < 2 ^ depth by positivity)
  omega

theorem cantor_span_le_sample {A depth : ℕ} {gap : ℕ → ℕ}
    (hmass : cantorGapMass gap depth ≤ A) :
    cantorSpan (cantorLeafSize A gap depth) gap depth ≤ A := by
  rw [cantorSpan_eq]
  have h := cantor_budget_identity hmass
  omega

end PoetFormal
