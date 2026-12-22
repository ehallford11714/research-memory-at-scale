import Growth

/-!
# Fixed-precision weights and an independent response message
kineteq.ai research

Every q-bit pattern is permitted independently in each of p slots. One
encoder and one shared decoder must work for the whole declared family.
The cost is the fixed length of the message. Decoder description size,
workspace and hardware overhead lie outside this accounting.
-/

noncomputable section
open scoped Classical
namespace Shade.Scale

/-- Exact recovery of every allowed source object from a storage object. -/
def Recoverable (X Y : Type*) : Prop :=
  ∃ (enc : X → Y) (dec : Y → X), Function.LeftInverse dec enc

/-- An array of p independently addressable q-bit words. -/
abbrev Weights (p q : ℕ) := Fin p → Fin (2 ^ q)

/-- A fixed-length binary message has exactly 2^k possible values. -/
def Fits (X : Type*) (k : ℕ) : Prop := Recoverable X (Fin (2 ^ k))

/-- Each physical byte is a complete 8-bit word. -/
def FitsBytes (X : Type*) (n : ℕ) : Prop := Recoverable X (Weights n 8)

def bits (X : Type*) [Fintype X] : ℕ := Nat.clog 2 (Fintype.card X)

def packedBytes (k : ℕ) : ℕ := (k + 7) / 8

def bytes (X : Type*) [Fintype X] : ℕ := packedBytes (bits X)

/-- Necessity uses injectivity. Sufficiency assigns a default to unused codes. -/
theorem recoverable_iff (X Y : Type*) [Fintype X] [Fintype Y] [Nonempty X] :
    Recoverable X Y ↔ Fintype.card X ≤ Fintype.card Y := by
  constructor
  · rintro ⟨enc, _, h⟩
    exact Fintype.card_le_of_injective enc h.injective
  · intro h
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
    exact ⟨e, Function.invFun e, Function.leftInverse_invFun e.injective⟩

theorem fits_iff (X : Type*) [Fintype X] [Nonempty X] (k : ℕ) :
    Fits X k ↔ bits X ≤ k := by
  rw [Fits, recoverable_iff, Fintype.card_fin, bits,
    Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

theorem weights_card (p q : ℕ) : Fintype.card (Weights p q) = 2 ^ (q * p) := by
  unfold Weights
  rw [Fintype.card_pi_const, Fintype.card_fin, Nat.pow_mul]

theorem packed_iff (k n : ℕ) : packedBytes k ≤ n ↔ k ≤ 8 * n := by
  unfold packedBytes
  omega

theorem fitsBytes_iff (X : Type*) [Fintype X] [Nonempty X] (n : ℕ) :
    FitsBytes X n ↔ bytes X ≤ n := by
  rw [FitsBytes, recoverable_iff, weights_card, bytes, packed_iff, bits,
    Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

/-- Lossless universal storage of the raw patterns alone. -/
theorem weights_bits (p q : ℕ) : bits (Weights p q) = q * p := by
  rw [bits, weights_card, Nat.clog_pow _ _ (by decide)]

theorem weights_iff (p q k : ℕ) : Fits (Weights p q) k ↔ q * p ≤ k := by
  rw [fits_iff, weights_bits]

theorem weights_bytes_iff (p q n : ℕ) :
    FitsBytes (Weights p q) n ↔ packedBytes (q * p) ≤ n := by
  rw [fitsBytes_iff, bytes, weights_bits]

/-- The Cartesian product expresses that every response class can occur
alongside every possible array of weights. -/
theorem independent_bits (p q : ℕ) (R : Type*) [Fintype R] [Nonempty R] :
    bits (Weights p q × R) = q * p + bits R := by
  unfold bits
  rw [Fintype.card_prod, weights_card, Nat.mul_comm (2 ^ (q * p)),
    Growth.clog_shift Fintype.card_pos, Nat.add_comm (Nat.clog 2 (Fintype.card R))]

/-- A response alphabet need not have power-of-two cardinality. -/
theorem joint_bits (p q C : ℕ) (hC : 0 < C) :
    bits (Weights p q × Fin C) = q * p + Nat.clog 2 C := by
  letI : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
  rw [independent_bits, bits, Fintype.card_fin]

theorem joint_iff (p q C k : ℕ) (hC : 0 < C) :
    Fits (Weights p q × Fin C) k ↔ q * p + Nat.clog 2 C ≤ k := by
  letI : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
  rw [fits_iff, joint_bits p q C hC]

/-- Byte alignment is applied to the total code once. -/
theorem joint_bytes_iff (p q C n : ℕ) (hC : 0 < C) :
    FitsBytes (Weights p q × Fin C) n ↔ packedBytes (q * p + Nat.clog 2 C) ≤ n := by
  letI : Nonempty (Fin C) := Fin.pos_iff_nonempty.mp hC
  rw [fitsBytes_iff, bytes, joint_bits p q C hC]

/-- The encoder can see a history rather than a precomputed response class.
The decoder must reconstruct the array and the observable response. -/
def JointRead {X Y : Type*} (p q : ℕ) (f : X → Y) (k : ℕ) : Prop :=
  ∃ (enc : Weights p q → X → Fin (2 ^ k)) (dec : Fin (2 ^ k) → Weights p q × Y),
    ∀ w x, dec (enc w x) = (w, f x)

theorem joint_read_iff {X Y : Type*} [Nonempty X] (p q : ℕ) (f : X → Y) (k : ℕ) :
    JointRead p q f k ↔ Fits (Weights p q × Set.range f) k := by
  constructor
  · rintro ⟨enc, dec, h⟩
    letI : Nonempty (Set.range f) := ⟨Set.rangeFactorization f (Classical.choice inferInstance)⟩
    let back : Y → Set.range f := Function.invFun Subtype.val
    have hb (r : Set.range f) : back r.val = r :=
      Function.leftInverse_invFun Subtype.val_injective r
    refine ⟨fun z => enc z.1 z.2.property.choose,
      fun c => ((dec c).1, back (dec c).2), ?_⟩
    rintro ⟨w, r⟩
    change ((dec (enc w r.property.choose)).1, back (dec (enc w r.property.choose)).2) = (w, r)
    rw [h, r.property.choose_spec]
    exact Prod.ext rfl (hb r)
  · rintro ⟨enc, dec, h⟩
    refine ⟨fun w x => enc (w, Set.rangeFactorization f x),
      fun c => ((dec c).1, (dec c).2.val), ?_⟩
    intro w x
    exact congrArg (fun z : Weights p q × Set.range f => (z.1, z.2.val))
      (h (w, Set.rangeFactorization f x))

/-- Independent adaptive Boolean input, all-branches transcript, lossless weights. -/
theorem adaptive_iff {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    (p q : ℕ) (step : I → Bool → A → I) (d : ℕ) (i : I) (k : ℕ) :
    JointRead p q (Trace.trace step d i) k ↔ q * p + Frontier.need step d i ≤ k := by
  letI : Nonempty (Set.range (Trace.trace step d i)) :=
    ⟨Set.rangeFactorization _ (fun _ => false)⟩
  rw [joint_read_iff, fits_iff, independent_bits, bits, Frontier.need,
    ← Frontier.rows_eq_mean, Frontier.rows_card]

/-- If the desired response is a function of the weights alone, the same
reader may compute it from the recovered array with no extra message bits. -/
theorem derived_iff (p q k : ℕ) {Y : Type*} (f : Weights p q → Y) :
    (∃ (enc : Weights p q → Fin (2 ^ k)) (dec : Fin (2 ^ k) → Weights p q × Y),
      ∀ w, dec (enc w) = (w, f w)) ↔ q * p ≤ k := by
  rw [← weights_iff]
  constructor
  · rintro ⟨enc, dec, h⟩
    exact ⟨enc, fun c => (dec c).1, fun w => congrArg Prod.fst (h w)⟩
  · rintro ⟨enc, dec, h⟩
    exact ⟨enc, fun c => (dec c, f (dec c)), fun w =>
      congrArg (fun z => (z, f z)) (h w)⟩

/-- Restricting the family to a single tied value changes the count. -/
def tied (p q : ℕ) (v : Fin (2 ^ q)) : Weights p q := fun _ => v

theorem tied_bits (p q : ℕ) (hp : 0 < p) :
    bits (Set.range (tied p q)) = q := by
  have hi : Function.Injective (tied p q) := fun _ _ h => congrFun h ⟨0, hp⟩
  rw [bits, ← Fintype.card_congr (Equiv.ofInjective (tied p q) hi),
    Fintype.card_fin, Nat.clog_pow _ _ (by decide)]

/-- If the sole allowed pattern is already known to the shared decoder,
it can be returned without any information in the message. -/
theorem fixed_fits_zero {X : Type*} (x : X) : Fits {y : X // y = x} 0 := by
  refine ⟨fun _ => ⟨0, by decide⟩, fun _ => ⟨x, rfl⟩, ?_⟩
  intro y
  exact Subtype.ext y.property.symm

/-- Ten trillion parameter positions. The arithmetic below counts decimal bytes. -/
def tenTrillion : ℕ := 10 ^ 13

theorem tenT_4 : bytes (Weights tenTrillion 4) = 5000000000000 := by
  rw [bytes, weights_bits]
  rfl

theorem tenT_8 : bytes (Weights tenTrillion 8) = 10000000000000 := by
  rw [bytes, weights_bits]
  rfl

theorem tenT_16 : bytes (Weights tenTrillion 16) = 20000000000000 := by
  rw [bytes, weights_bits]
  rfl

theorem tenT_32 : bytes (Weights tenTrillion 32) = 40000000000000 := by
  rw [bytes, weights_bits]
  rfl

theorem clog_36 : Nat.clog 2 36 = 6 := by
  apply Nat.le_antisymm
  · rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
    decide
  · exact (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2) (y := 5)).mpr (by decide)

theorem tenT_16_joint_bits :
    bits (Weights tenTrillion 16 × Fin 36) = 160000000000006 := by
  rw [joint_bits _ _ _ (by decide), clog_36]
  rfl

theorem tenT_16_joint_bytes :
    bytes (Weights tenTrillion 16 × Fin 36) = 20000000000001 := by
  rw [bytes, tenT_16_joint_bits]
  rfl

end Shade.Scale
