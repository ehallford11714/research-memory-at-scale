import Index
import Mathlib.Data.Fintype.EquivFin

/-!
# Attainable costs for a family of models
kineteq.ai research

Fix the query interface and allow a family indexed by n variable bits.
Cost here concerns the binary behavior on that interface.
-/
noncomputable section
namespace Shade.Capacity
open Shade.Memory

abbrev Cube (n : ℕ) := Fin n → Bool

theorem cube_card (n : ℕ) : Fintype.card (Cube n) = 2^n := by
  simp [Cube]

variable {n w r : ℕ} {τ : ℝ}

theorem upper (f : Cube n → Cube w) (ht : 0 ≤ τ) :
    bits (binary f) τ ht ≤ min n w := by
  apply le_min
  · apply (bits_iff ht).mp
    rw [symbols_iff ht, ← cube_card n]
    exact chromatic_le_card _ _
  · apply (bits_iff ht).mp
    let e := Fintype.equivFinOfCardEq (cube_card w)
    refine ⟨fun x => e (f x), fun y i => bitScore (e.symm y i), ?_⟩
    intro x i
    simpa [binary] using ht

theorem realize (hr : r ≤ min n w) (ht : 0 ≤ τ) (hs : 2 * τ < 1) :
    ∃ f : Cube n → Cube w, bits (binary f) τ ht = r := by
  obtain ⟨hn,hw⟩ := le_min_iff.mp hr
  have hcard : Fintype.card (Cube r) ≤ Fintype.card (Cube w) := by
    rw [cube_card, cube_card]
    exact Nat.pow_le_pow_right (by decide) hw
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
  let restrict : Cube n → Cube r := fun x => x ∘ Fin.castLE hn
  have onto : Function.Surjective restrict := (Fin.castLE_injective hn).surjective_comp_right
  refine ⟨fun x => e (restrict x), ?_⟩
  have he : ∀ x y, Conflict (binary (fun x => e (restrict x))) τ x y ↔
      restrict x ≠ restrict y := by
    intro x y
    rw [binary_conflict ht hs, ne_eq, e.injective.eq_iff]
  rw [bits, statistic_cost ht restrict onto he, cube_card, Nat.clog_pow _ _ (by decide)]

/-- The allowed range is sharp, even for a fixed interface and fixed precision. -/
theorem spectrum (params precision questions k : ℕ)
    (ht : 0 ≤ τ) (hs : 2 * τ < 1) :
    (∃ f : Cube (params * precision) → Cube questions, bits (binary f) τ ht = k) ↔
      k ≤ min (params * precision) questions := by
  constructor
  · rintro ⟨f, rfl⟩
    exact upper f ht
  · exact fun h => realize h ht hs

theorem ten_trillion (k : ℕ) :
    (∃ f : Cube (10000000000000 * 4) → Cube 40, bits (binary f) 0 le_rfl = k) ↔
      k ≤ 40 := by
  rw [spectrum _ _ _ _ le_rfl (by norm_num), min_eq_right (by decide)]

end Shade.Capacity
