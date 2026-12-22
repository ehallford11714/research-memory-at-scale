import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Counting transcripts of adaptive Boolean queries
kineteq.ai research

Every Boolean input is allowed. For each input, the transcript fixes
exactly the bits read on that input. The read set can vary with the
answers, and an index read more than once contributes just once.
-/

noncomputable section
open scoped Classical
namespace Shade.Adaptive

variable {I A : Type*} {t : (I → Bool) → A} {R : (I → Bool) → Finset I}

/-- Restriction to unread coordinates and extension by the observed bits
give inverse maps, even for an empty read set or an empty complement. -/
def fiberEquiv
    (h : ∀ x y, t y = t x ↔ ∀ j ∈ R x, y j = x j) (x : I → Bool) :
    {y // t y = t x} ≃ ({j // j ∉ R x} → Bool) where
  toFun y j := y.val j.val
  invFun u := ⟨fun j => if hj : j ∈ R x then x j else u ⟨j, hj⟩, by
    apply (h x _).mpr
    intro j hj
    exact dif_pos hj⟩
  left_inv y := by
    apply Subtype.ext
    funext j
    by_cases hj : j ∈ R x
    · exact (dif_pos hj).trans ((h x _).mp y.property j hj).symm
    · exact dif_neg hj
  right_inv u := by
    funext j
    exact dif_neg j.property

variable [Fintype I] [DecidableEq I]

/-- Each transcript leaves one free Boolean choice per unread coordinate. -/
theorem fiber_card
    (h : ∀ x y, t y = t x ↔ ∀ j ∈ R x, y j = x j) (x : I → Bool) :
    Fintype.card {y // t y = t x} = 2 ^ (Fintype.card I - (R x).card) := by
  rw [Fintype.card_congr (fiberEquiv h x), Fintype.card_fun, Fintype.card_bool,
    Fintype.card_subtype_compl (fun j => j ∈ R x), Fintype.card_coe]

/-- Clearing the denominator of the reciprocal fiber size. -/
theorem fiber_weight
    (h : ∀ x y, t y = t x ↔ ∀ j ∈ R x, y j = x j) (x : I → Bool) :
    (Finset.univ.filter fun y => t y = t x).card * 2 ^ (R x).card =
      2 ^ Fintype.card I := by
  rw [← Fintype.card_subtype, fiber_card h x, ← pow_add,
    Nat.sub_add_cancel (Finset.card_le_univ _)]

/-- Each nonempty fiber contributes the same total weight. No assumption
that the number of queries is constant across transcripts is needed. -/
theorem fiber_sum
    (h : ∀ x y, t y = t x ↔ ∀ j ∈ R x, y j = x j) (x : I → Bool) :
    (∑ y with t y = t x, 2 ^ (R y).card) = 2 ^ Fintype.card I := by
  have hp : 0 < (Finset.univ.filter fun y => t y = t x).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  calc
    _ = ∑ _y with t _y = t x, 2 ^ (R x).card := by
      apply Finset.sum_congr rfl
      intro y hy
      apply Nat.eq_of_mul_eq_mul_left hp
      have hw := fiber_weight h y
      rw [(Finset.mem_filter.mp hy).2] at hw
      exact hw.trans (fiber_weight h x).symm
    _ = _ := by
      rw [Finset.sum_const, Nat.nsmul_eq_mul, fiber_weight h x]

/-- The number of realized transcripts is the uniform mean of two to the
number of distinct coordinates read. The equality is stated in naturals. -/
theorem transcript_count
    (h : ∀ x y, t y = t x ↔ ∀ j ∈ R x, y j = x j) :
    Fintype.card (Set.range t) * 2 ^ Fintype.card I =
      ∑ x, 2 ^ (R x).card := by
  rw [← Set.toFinset_card, Set.toFinset_range]
  have hs := Finset.sum_image' (s := Finset.univ) (g := t)
    (f := fun _ => (2 : ℕ) ^ Fintype.card I) (fun x => 2 ^ (R x).card)
    (fun x _ => (fiber_sum h x).symm)
  simpa only [Finset.sum_const, Nat.nsmul_eq_mul] using hs

/-- If every input exposes between `lo` and `hi` distinct bits, the
number of realized transcripts lies between the corresponding powers. -/
theorem transcript_bounds
    (h : ∀ x y, t y = t x ↔ ∀ j ∈ R x, y j = x j) {lo hi : ℕ}
    (hl : ∀ x, lo ≤ (R x).card) (hu : ∀ x, (R x).card ≤ hi) :
    2 ^ lo ≤ Fintype.card (Set.range t) ∧ Fintype.card (Set.range t) ≤ 2 ^ hi := by
  have hp : 0 < (2 : ℕ) ^ Fintype.card I := Nat.pow_pos (by decide)
  have hc (n : ℕ) : 2 ^ n * 2 ^ Fintype.card I = ∑ _x : I → Bool, (2 : ℕ) ^ n := by
    rw [Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Nat.mul_comm]
  constructor
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [hc lo, transcript_count h]
    exact Finset.sum_le_sum fun x _ => Nat.pow_le_pow_right (by decide) (hl x)
  · apply Nat.le_of_mul_le_mul_right _ hp
    rw [hc hi, transcript_count h]
    exact Finset.sum_le_sum fun x _ => Nat.pow_le_pow_right (by decide) (hu x)

/-- Uniform read counts need no common choice of coordinates. -/
theorem transcript_count_constant
    (h : ∀ x y, t y = t x ↔ ∀ j ∈ R x, y j = x j) {r : ℕ}
    (hr : ∀ x, (R x).card = r) :
    Fintype.card (Set.range t) = 2 ^ r := by
  have hb := transcript_bounds h (fun x => (hr x).ge) (fun x => (hr x).le)
  exact Nat.le_antisymm hb.2 hb.1

/-- The fixed-length binary cost is exactly the common number of distinct
reads, even when the locations depend on earlier answers. -/
theorem transcript_bits_constant
    (h : ∀ x y, t y = t x ↔ ∀ j ∈ R x, y j = x j) {r : ℕ}
    (hr : ∀ x, (R x).card = r) :
    Nat.clog 2 (Fintype.card (Set.range t)) = r := by
  rw [transcript_count_constant h hr, Nat.clog_pow _ _ (by decide)]

end Shade.Adaptive
