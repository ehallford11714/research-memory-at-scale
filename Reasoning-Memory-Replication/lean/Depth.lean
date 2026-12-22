import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Delayed addressing and exact memory at depth d
kineteq.ai research

A fixed encoder sees the whole Boolean memory before the path is known.
The decoder receives the encoder's symbol and then the path. All memories
and paths are admissible. Only the log size of the symbol alphabet is charged.
-/

noncomputable section
open scoped Classical
namespace Shade.Depth

variable {b d M n : ℕ}

/-- The radix index of a length-d word, including leading zero digits. -/
abbrev Word (b d : ℕ) := Fin (b ^ d)

/-- Add a final digit on the right. -/
def append (w : Word b d) (a : Fin b) : Word b (d + 1) :=
  ⟨w.val * b + a.val, by
    rw [pow_succ]
    calc
      _ < (w.val + 1) * b := by
        rw [Nat.add_mul, one_mul]
        exact Nat.add_lt_add_left a.isLt _
      _ ≤ b ^ d * b := Nat.mul_le_mul_right b w.isLt⟩

/-- Removing the last digit is integer division. -/
def dropLast (hb : 0 < b) (w : Word b (d + 1)) : Word b d :=
  ⟨w.val / b, (Nat.div_lt_iff_lt_mul hb).mpr (by
    rw [← pow_succ]
    exact w.isLt)⟩

def lastDigit (hb : 0 < b) (w : Word b (d + 1)) : Fin b :=
  ⟨w.val % b, Nat.mod_lt _ hb⟩

theorem dropLast_append (hb : 0 < b) (w : Word b d) (a : Fin b) :
    dropLast hb (append w a) = w := by
  apply Fin.ext
  change (w.val * b + a.val) / b = w.val
  rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_div_left _ _ hb,
    Nat.div_eq_of_lt a.isLt, zero_add]

theorem lastDigit_append (hb : 0 < b) (w : Word b d) (a : Fin b) :
    lastDigit hb (append w a) = a := by
  apply Fin.ext
  change (w.val * b + a.val) % b = a.val
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt a.isLt]

theorem append_split (hb : 0 < b) (w : Word b (d + 1)) :
    append (dropLast hb w) (lastDigit hb w) = w := by
  apply Fin.ext
  change w.val / b * b + w.val % b = w.val
  rw [Nat.mul_comm, Nat.div_add_mod]

/-- A length-(d+1) path is exactly a length-d path and one extra digit. -/
def radixStep (hb : 0 < b) (d : ℕ) : Word b d × Fin b ≃ Word b (d + 1) where
  toFun p := append p.1 p.2
  invFun w := (dropLast hb w, lastDigit hb w)
  left_inv p := Prod.ext (dropLast_append hb p.1 p.2) (lastDigit_append hb p.1 p.2)
  right_inv := append_split hb

/-- Map a radix index to its terminal address. -/
def slot (hM : 0 < M) (i : Fin n) : Fin M := ⟨i.val % M, Nat.mod_lt _ hM⟩

/-- Reducing modulo M after each digit gives the same terminal address. -/
theorem slot_append (hM : 0 < M) (w : Word b d) (a : Fin b) :
    (slot hM (append w a)).val = ((slot hM w).val * b + a.val) % M := by
  change (w.val * b + a.val) % M = (w.val % M * b + a.val) % M
  rw [← Nat.mod_add_mod (w.val % M * b) M, Nat.mod_mul_mod, Nat.mod_add_mod]

/-- The first preimage of each reached address is the address itself. -/
theorem reached_iff (hM : 0 < M) (j : Fin M) :
    j ∈ Set.range (slot (n := n) hM) ↔ j.val < min M n := by
  constructor
  · rintro ⟨i, rfl⟩
    exact lt_min (Nat.mod_lt _ hM) (lt_of_le_of_lt (Nat.mod_le _ _) i.isLt)
  · intro hj
    exact ⟨⟨j.val, lt_of_lt_of_le hj (min_le_right _ _)⟩, Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩

def reachedEquiv (hM : 0 < M) (n : ℕ) :
    Set.range (slot (n := n) hM) ≃ Fin (min M n) where
  toFun j := ⟨j.val.val, (reached_iff hM j.val).mp j.property⟩
  invFun j :=
    let a : Fin M := ⟨j.val, lt_of_lt_of_le j.isLt (min_le_left _ _)⟩
    ⟨a, (reached_iff hM a).mpr j.isLt⟩
  left_inv _ := Subtype.ext (Fin.ext rfl)
  right_inv _ := Fin.ext rfl

/-- Number of values attained by a map. -/
def imageSize {P A : Type*} [Fintype P] [Fintype A] (f : P → A) : ℕ :=
  Fintype.card (Set.range f)

theorem imageSize_congr {P A C : Type*} [Fintype P] [Fintype A] [Fintype C]
    (f : P → A) (e : Set.range f ≃ C) : imageSize f = Fintype.card C :=
  Fintype.card_congr e

/-- Number of distinct addresses after d steps, counting duplicates only once. -/
theorem reached_count (hM : 0 < M) (b d : ℕ) :
    imageSize (slot (n := b ^ d) hM) = min M (b ^ d) :=
  (imageSize_congr _ (reachedEquiv hM (b ^ d))).trans (Fintype.card_fin _)

variable {A P : Type*}

/-- Any address map may have many different paths reaching the same address. -/
def profile (read : P → A) (x : A → Bool) (p : P) : Bool := x (read p)

/-- Every assignment on the reached addresses extends to a full memory. -/
theorem assignment_realized (read : P → A) (u : Set.range read → Bool) :
    (fun p => u (Set.rangeFactorization read p)) ∈ Set.range (profile read) := by
  refine ⟨fun a => if h : a ∈ Set.range read then u ⟨a, h⟩ else false, ?_⟩
  funext p
  have hp : read p ∈ Set.range read := ⟨p, rfl⟩
  simp only [profile, dif_pos hp, Set.rangeFactorization]

/-- Restricted memories and full response profiles are in bijection. -/
def profileEquiv (read : P → A) :
    (Set.range read → Bool) ≃ Set.range (profile read) := by
  refine Equiv.ofBijective (fun u => ⟨_, assignment_realized read u⟩) ⟨?_, ?_⟩
  · intro u v h
    funext a
    obtain ⟨p, rfl⟩ := Set.rangeFactorization_surjective a
    exact congrFun (congrArg Subtype.val h) p
  · rintro ⟨_, x, rfl⟩
    exact ⟨fun a => x a.val, Subtype.ext rfl⟩

variable [Fintype A] [Fintype P]

/-- Number of distinct response rows across the full Boolean memory family. -/
def profileSize (read : P → A) : ℕ := Fintype.card (Set.range (profile read))

theorem profile_count (read : P → A) :
    profileSize read = 2 ^ imageSize read := by
  unfold profileSize imageSize
  rw [← Fintype.card_congr (profileEquiv read), Fintype.card_fun, Fintype.card_bool]

/-- Exact Boolean decoding from a single k-bit message chosen before p. -/
def Fits (read : P → A) (k : ℕ) : Prop :=
  ∃ (encode : (A → Bool) → Fin (2 ^ k)) (decode : Fin (2 ^ k) → P → Bool),
    ∀ x p, decode (encode x) p = profile read x p

/-- Necessity by injectivity on profile representatives. Sufficiency by encoding
one index per distinct profile. The reader is shared across all memories. -/
theorem fits_iff (read : P → A) (k : ℕ) :
    Fits read k ↔ imageSize read ≤ k := by
  rw [← Nat.pow_le_pow_iff_right (by decide : 1 < (2 : ℕ)), ← profile_count read,
    ← Fintype.card_fin (2 ^ k)]
  unfold profileSize
  let row := Set.rangeFactorization (profile read)
  constructor
  · rintro ⟨encode, decode, h⟩
    have hs : Function.Surjective row := Set.rangeFactorization_surjective
    refine Fintype.card_le_of_injective (fun u => encode (Function.surjInv hs u)) ?_
    have hd (u : Set.range (profile read)) :
        decode (encode (Function.surjInv hs u)) = u.val := by
      exact (funext (h _)).trans (congrArg Subtype.val (Function.surjInv_eq hs u))
    intro u v huv
    exact Subtype.ext ((hd u).symm.trans ((congrArg decode huv).trans (hd v)))
  · intro hk
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hk
    letI : Nonempty (Set.range (profile read)) := ⟨row (fun _ => false)⟩
    refine ⟨fun x => e (row x), fun c => (Function.invFun e c).val, ?_⟩
    intro x p
    change (Function.invFun e (e (row x))).val p = _
    rw [Function.leftInverse_invFun e.injective (row x)]
    rfl

def score (y : Bool) : ℝ := if y then 1 else 0

/-- Scalar outputs with a uniform absolute error tolerance. -/
def FitsWithin (read : P → A) (k : ℕ) (ε : ℝ) : Prop :=
  ∃ (encode : (A → Bool) → Fin (2 ^ k)) (decode : Fin (2 ^ k) → P → ℝ),
    ∀ x p, |decode (encode x) p - score (profile read x p)| ≤ ε

/-- Below half a unit, thresholding a scalar reconstruction recovers the bit. -/
theorem fitsWithin_iff (read : P → A) (k : ℕ) {ε : ℝ} (he : 0 ≤ ε) (hs : ε < 1 / 2) :
    FitsWithin read k ε ↔ imageSize read ≤ k := by
  rw [← fits_iff]
  constructor
  · rintro ⟨encode, decode, h⟩
    refine ⟨encode, fun c p => if 1 / 2 < decode c p then true else false, ?_⟩
    intro x p
    have hp := abs_le.mp (h x p)
    cases hy : profile read x p
    · simp [hy, score] at hp
      exact if_neg (by linarith [hp.2])
    · simp [hy, score] at hp
      exact if_pos (by linarith [hp.1])
  · rintro ⟨encode, decode, h⟩
    refine ⟨encode, fun c p => score (decode c p), ?_⟩
    intro x p
    change |score (decode (encode x) p) - score (profile read x p)| ≤ ε
    rw [h, sub_self, abs_zero]
    exact he

omit [Fintype A] [Fintype P] in
/-- The half-unit endpoint is different. A constant decoder needs no bits. -/
theorem half_unit (read : P → A) {ε : ℝ} (h : 1 / 2 ≤ ε) :
    FitsWithin read 0 ε := by
  refine ⟨fun _ => ⟨0, by decide⟩, fun _ _ => 1 / 2, ?_⟩
  intro x p
  apply le_trans _ h
  cases profile read x p <;> norm_num [score]

theorem depth_profiles (hM : 0 < M) (b d : ℕ) :
    profileSize (slot (n := b ^ d) hM) =
      2 ^ min M (b ^ d) := by
  rw [profile_count, reached_count hM b d]

theorem depth_bits (hM : 0 < M) (b d k : ℕ) :
    Fits (slot (n := b ^ d) hM) k ↔ min M (b ^ d) ≤ k := by
  rw [fits_iff, reached_count hM b d]

theorem depth_bits_within (hM : 0 < M) (b d k : ℕ) {ε : ℝ}
    (he : 0 ≤ ε) (hs : ε < 1 / 2) :
    FitsWithin (slot (n := b ^ d) hM) k ε ↔ min M (b ^ d) ≤ k := by
  rw [fitsWithin_iff _ _ he hs, reached_count hM b d]

theorem before_saturation (hM : 0 < M) (h : b ^ d ≤ M) (k : ℕ) :
    Fits (slot (n := b ^ d) hM) k ↔ b ^ d ≤ k := by
  rw [depth_bits, min_eq_right h]

theorem after_saturation (hM : 0 < M) (h : M ≤ b ^ d) (k : ℕ) :
    Fits (slot (n := b ^ d) hM) k ↔ M ≤ k := by
  rw [depth_bits, min_eq_left h]

end Shade.Depth
