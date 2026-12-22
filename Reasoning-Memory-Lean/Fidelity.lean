import Index
import Adaptive

/-!
# Whole-row accuracy and fixed-length memory
kineteq.ai research

Each input is counted once and is correct only when its entire response
row is correct. The encoder can inspect the input before receiving a query.
The decoder gets only the code. No finiteness assumption on rows is needed.
-/

noncomputable section
open scoped Classical
namespace Shade.Fidelity
open Shade.Memory

variable {X Y : Type*} [Fintype X]

def rows (t : X → Y) : Finset Y := Finset.univ.image t

def correctCount (f t : X → Y) : ℕ :=
  (Finset.univ.filter fun x => f x = t x).card

def covered (t : X → Y) (s : Finset Y) : ℕ :=
  (Finset.univ.filter fun x => t x ∈ s).card

def size (t : X → Y) (y : Y) : ℕ :=
  (Finset.univ.filter fun x => t x = y).card

def Achievable (t : X → Y) (k h : ℕ) : Prop :=
  ∃ (enc : X → Fin (2^k)) (dec : Fin (2^k) → Y), h ≤ correctCount (dec ∘ enc) t

theorem rows_card (t : X → Y) : (rows t).card = rowCount t := by
  unfold rows rowCount
  rw [← Set.toFinset_range, Set.toFinset_card]
  exact congrArg (@Fintype.card (Set.range t)) (Subsingleton.elim _ _)

theorem covered_sum (t : X → Y) (s : Finset Y) :
    covered t s = ∑ y ∈ s, size t y :=
  (Finset.sum_card_fiberwise_eq_card_filter Finset.univ s t).symm

/-- The chosen rows must be realized target rows. A spare code may
decode to any row, so we assume a nonempty output type. -/
theorem coverage_iff [Nonempty Y] (t : X → Y) (k h : ℕ) :
    Achievable t k h ↔
      ∃ s ⊆ rows t, s.card ≤ 2^k ∧ h ≤ covered t s := by
  constructor
  · rintro ⟨enc, dec, hok⟩
    refine ⟨rows t ∩ rows dec, Finset.inter_subset_left, ?_, hok.trans ?_⟩
    · exact (Finset.card_le_card Finset.inter_subset_right).trans
        (Finset.card_image_le.trans (by rw [Finset.card_univ, Fintype.card_fin]))
    · apply Finset.card_le_card
      intro x hx
      obtain ⟨hu, he⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hu, Finset.mem_inter.mpr
        ⟨Finset.mem_image_of_mem t hu, Finset.mem_image.mpr ⟨enc x, Finset.mem_univ _, he⟩⟩⟩
  · rintro ⟨s, -, hcard, hcov⟩
    have hle : Fintype.card s ≤ Fintype.card (Fin (2^k)) := by
      rwa [Fintype.card_coe, Fintype.card_fin]
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hle
    let enc (x : X) : Fin (2^k) :=
      if hx : t x ∈ s then j ⟨t x, hx⟩ else ⟨0, Nat.pow_pos (by decide)⟩
    let spare : Fin (2^k) → Y := fun _ => Classical.arbitrary Y
    let dec := Function.extend j Subtype.val spare
    refine ⟨enc, dec, hcov.trans (Finset.card_le_card ?_)⟩
    intro x hx
    obtain ⟨hu, hs⟩ := Finset.mem_filter.mp hx
    refine Finset.mem_filter.mpr ⟨hu, ?_⟩
    rw [Function.comp_apply, show enc x = j ⟨t x, hs⟩ from dif_pos hs]
    exact j.injective.extend_apply Subtype.val spare ⟨t x, hs⟩

/-- For equal classes the coverage bound is attained by any set of
as many distinct target rows as the budget permits. -/
theorem equal_classes_iff [Nonempty Y] (t : X → Y) {c : ℕ}
    (hc : ∀ y ∈ rows t, size t y = c) (k h : ℕ) :
    Achievable t k h ↔ h ≤ c * min (2^k) (rowCount t) := by
  have hs (s : Finset Y) (hsub : s ⊆ rows t) : covered t s = c * s.card := by
    rw [covered_sum, Finset.sum_congr rfl (fun y hy => hc y (hsub hy)),
      Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
  rw [coverage_iff, ← rows_card]
  constructor
  · rintro ⟨s, hsub, hle, hcov⟩
    rw [hs s hsub] at hcov
    exact hcov.trans (Nat.mul_le_mul_left _ (le_min hle (Finset.card_le_card hsub)))
  · intro hok
    obtain ⟨s, hsub, he⟩ := Finset.exists_subset_card_eq
      (min_le_right (2^k) (rows t).card)
    exact ⟨s, hsub, he.le.trans (min_le_left _ _), by rw [hs s hsub, he]; exact hok⟩

/-- At most c completely correct inputs can be assigned to each observed row. -/
theorem correct_le_rows (f t : X → Y) {c : ℕ} (hc : ∀ y ∈ rows t, size t y ≤ c) :
    correctCount f t ≤ c * rowCount f := by
  let s := rows t ∩ rows f
  have hcov : correctCount f t ≤ covered t s := by
    apply Finset.card_le_card
    intro x hx
    obtain ⟨hu, he⟩ := Finset.mem_filter.mp hx
    exact Finset.mem_filter.mpr ⟨hu, Finset.mem_inter.mpr
      ⟨Finset.mem_image_of_mem t hu, Finset.mem_image.mpr ⟨x, hu, he⟩⟩⟩
  calc
    _ ≤ covered t s := hcov
    _ = ∑ y ∈ s, size t y := covered_sum _ _
    _ ≤ ∑ _y ∈ s, c := Finset.sum_le_sum (fun y hy => hc y (Finset.mem_inter.mp hy).1)
    _ = c * s.card := by rw [Finset.sum_const, Nat.nsmul_eq_mul, Nat.mul_comm]
    _ ≤ c * rowCount f := Nat.mul_le_mul_left _
      ((Finset.card_le_card Finset.inter_subset_right).trans (rows_card f).le)

/-- A strict majority requires at least r bits whenever no target class
occupies more than a 2^(-r) fraction of the input population. -/
theorem majority_bits (f t : X → Y) {c r : ℕ}
    (hc : ∀ y ∈ rows t, size t y ≤ c) (hsize : c * 2^r ≤ Fintype.card X)
    (hacc : Fintype.card X < 2 * correctCount f t) :
    r ≤ Nat.clog 2 (rowCount f) := by
  by_contra! h
  have hr := Nat.pow_le_pow_right (by decide : (0 : ℕ) < 2) (Nat.succ_le_of_lt h)
  have hrow := Nat.le_pow_clog (by decide : (1 : ℕ) < 2) (rowCount f)
  apply (not_le_of_gt hacc)
  calc
    _ ≤ 2 * (c * 2 ^ Nat.clog 2 (rowCount f)) :=
      Nat.mul_le_mul_left _ ((correct_le_rows f t hc).trans (Nat.mul_le_mul_left _ hrow))
    _ = c * 2 ^ (Nat.clog 2 (rowCount f) + 1) := by
      rw [pow_succ, Nat.mul_comm 2, Nat.mul_assoc]
    _ ≤ c * 2^r := Nat.mul_le_mul_left _ hr
    _ ≤ _ := hsize

variable {I : Type*} [Fintype I] [DecidableEq I]
  {t : (I → Bool) → Y} {R : (I → Bool) → Finset I} {r : ℕ}

/-- The r revealed coordinates may differ from input to input. -/
theorem cube_sizes (ht : ∀ x z, t z = t x ↔ ∀ j ∈ R x, z j = x j)
    (hr : ∀ x, (R x).card = r) :
    ∀ y ∈ rows t, size t y = 2 ^ (Fintype.card I - r) := by
  intro y hy
  obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hy
  rw [size, ← Fintype.card_subtype, Adaptive.fiber_card ht, hr]

theorem cube_iff (ht : ∀ x z, t z = t x ↔ ∀ j ∈ R x, z j = x j)
    (hr : ∀ x, (R x).card = r) (k h : ℕ) :
    Achievable t k h ↔ h ≤ 2 ^ (Fintype.card I - r) * min (2^k) (2^r) := by
  letI : Nonempty Y := ⟨t (fun _ => false)⟩
  have hrows : rowCount t = Fintype.card (Set.range t) := by
    unfold rowCount
    exact congrArg (@Fintype.card (Set.range t)) (Subsingleton.elim _ _)
  rw [equal_classes_iff t (cube_sizes ht hr), hrows, Adaptive.transcript_count_constant ht hr]

theorem cube_majority (f : (I → Bool) → Y)
    (ht : ∀ x z, t z = t x ↔ ∀ j ∈ R x, z j = x j)
    (hr : ∀ x, (R x).card = r) (hacc : 2 ^ Fintype.card I < 2 * correctCount f t) :
    r ≤ Nat.clog 2 (rowCount f) := by
  have hle : r ≤ Fintype.card I := (hr (fun _ => false)).ge.trans (Finset.card_le_univ _)
  apply majority_bits f t (fun y hy => (cube_sizes ht hr y hy).le)
  · rw [← pow_add, Nat.sub_add_cancel hle, Fintype.card_fun, Fintype.card_bool]
  · rwa [Fintype.card_fun, Fintype.card_bool]

/-- Approximate preservation of a model's binary answers still separates
distinct rows when the scalar tolerance is strictly below one half. -/
theorem binary_majority {Q : Type*} (f t : (I → Bool) → Q → Bool)
    (ht : ∀ x z, t z = t x ↔ ∀ j ∈ R x, z j = x j)
    (hr : ∀ x, (R x).card = r) (hacc : 2 ^ Fintype.card I < 2 * correctCount f t)
    {ε : ℝ} (he : 0 ≤ ε) (hsmall : 2 * ε < 1) :
    r ≤ bits (binary f) ε he := by
  rw [bits, binary_cost he hsmall]
  exact cube_majority f ht hr hacc

end Shade.Fidelity
