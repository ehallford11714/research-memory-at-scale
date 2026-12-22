import Capacity

/-!
# Payload accounting for one explicitly stored dense KV layout
kineteq.ai research

Each layer, position, head and component has two fields of u bits each.
This counts uncompressed bit positions in a specified layout. It imposes
no information lower bound on a different representation of the cache.
-/
namespace Shade.Residency
open scoped Classical
open Shade.Capacity Shade.Memory

/-- The two Boolean choices select the key and value fields. -/
abbrev Cell (layers heads width u slots : ℕ) :=
  Bool × Fin layers × Fin heads × Fin width × Fin u × Fin slots

def payload (layers heads width u slots : ℕ) :=
  2 * layers * heads * width * u * slots

theorem layout (l h a u s : ℕ) :
    Fintype.card (Cell l h a u s) = payload l h a u s := by
  simp [Cell, payload, mul_assoc]

/-- Lossless bit-index access if every bit pattern is permitted. -/
theorem full_layout (l h a u s : ℕ) :
    bits (binary (fun x : Fin (Fintype.card (Cell l h a u s)) → Bool => x)) 0 le_rfl =
      payload l h a u s := by
  rw [delayed_index _ le_rfl (by norm_num), layout]

/-- Number of edges in a full tree; the root prefix is counted separately. -/
def edges (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | d+1 => edges b d + b^(d+1)

theorem one_path (d : ℕ) : edges 1 d = d := by
  induction d with
  | zero => rfl
  | succ d ih => simp [edges, ih]

theorem more_slots (b d : ℕ) (hb : 0 < b) : d ≤ edges b d := by
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    rw [edges]
    exact Nat.add_le_add ih (Nat.pow_pos hb)

def resident (l h a u t step b d : ℕ) :=
  payload l h a u (t + step * edges b d)

theorem difference (l h a u t step b d : ℕ) :
    resident l h a u t step b (d+1) =
      resident l h a u t step b d + payload l h a u (step * b^(d+1)) := by
  simp only [resident, payload, edges, Nat.mul_add, Nat.add_assoc]

theorem one_path_le_tree (l h a u t step b d : ℕ) (hb : 0 < b) :
    resident l h a u t step 1 d ≤ resident l h a u t step b d := by
  unfold resident payload
  rw [one_path]
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ (more_slots b d hb)) _)

theorem dense_example :
    payload 36 8 128 16 8192 = 8 * 1207959552 ∧
    resident 36 8 128 16 8192 4 1 3 = 8 * 1209729024 ∧
    resident 36 8 128 16 8192 4 3 3 = 8 * 1230962688 := by decide

end Shade.Residency
