import Depth
import Mathlib.Data.Nat.Log

/-!
# Nominal size bands for an indexed bit-read contract
kineteq.ai research

A source is an arbitrary assignment of q independent Boolean coordinates
to each of P addresses. The shared reader learns a path and a bit position
only after the message is fixed. Calling the addresses parameters is a
choice of application. These are not estimates of inference memory for a
network with P learned weights. No operation enumerates a large cube.
-/

noncomputable section
open scoped Classical
namespace Shade.Band
open Shade.Depth

variable {P q b d : ℕ}

/-- The path selects an address modulo P. The question also selects one
of its q bits. A state is a function from Fin q × Fin P to Bool. -/
def query (hP : 0 < P) (q b d : ℕ) :
    Fin q × Word b d → Fin q × Fin P :=
  fun a => (a.1, slot hP a.2)

/-- Attainable bit/address pairs form a direct product, since every
bit position may be asked at every attainable address. -/
def pairEquiv (hP : 0 < P) (q b d : ℕ) :
    Set.range (query hP q b d) ≃ Fin q × Set.range (slot (n := b ^ d) hP) where
  toFun a := (a.val.1, ⟨a.val.2, by
    obtain ⟨⟨j,w⟩,he⟩ := a.property
    exact ⟨w,congrArg Prod.snd he⟩⟩)
  invFun a := ⟨(a.1, a.2.val), by
    obtain ⟨w, hw⟩ := a.2.property
    exact ⟨(a.1,w), Prod.ext rfl hw⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Per-input fixed-width cost, excluding the common reader. -/
def need (P q b d : ℕ) : ℕ := q * min P (b ^ d)

/-- Packed whole bytes, rounded up once for the entire message. -/
def bytes (P q b d : ℕ) : ℕ := (need P q b d + 7) / 8

theorem pair_count (hP : 0 < P) (q b d : ℕ) :
    imageSize (query hP q b d) = need P q b d := by
  let e := (pairEquiv hP q b d).trans
    (Equiv.prodCongr (Equiv.refl (Fin q)) (reachedEquiv hP (b ^ d)))
  rw [imageSize_congr _ e, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, need]

theorem fits_iff_need (hP : 0 < P) (q b d k : ℕ) :
    Fits (query hP q b d) k ↔ q * min P (b ^ d) ≤ k := by
  rw [fits_iff, pair_count, need]

theorem minimum (hP : 0 < P) (q b d : ℕ) :
    Fits (query hP q b d) (need P q b d) ∧
    ∀ k, Fits (query hP q b d) k → need P q b d ≤ k :=
  ⟨(fits_iff_need hP q b d _).mpr le_rfl, fun k => (fits_iff_need hP q b d k).mp⟩

theorem fits_within (hP : 0 < P) (q b d k : ℕ) {ε : ℝ}
    (he : 0 ≤ ε) (hs : ε < 1/2) :
    FitsWithin (query hP q b d) k ε ↔ need P q b d ≤ k := by
  rw [fitsWithin_iff _ _ he hs, pair_count]

theorem fits_bytes (hP : 0 < P) (q b d B : ℕ) :
    Fits (query hP q b d) (8 * B) ↔ bytes P q b d ≤ B := by
  rw [fits_iff, pair_count, bytes]
  omega

theorem one_bit (hP : 0 < P) (b d k : ℕ) :
    Fits (query hP 1 b d) k ↔ min P (b ^ d) ≤ k := by
  rw [fits_iff_need, one_mul]

/-- Exact threshold for saturation when there is at least one bit per
address and at least two children per node. -/
theorem saturated_iff (P : ℕ) (hq : 0 < q) (hb : 1 < b) (d : ℕ) :
    need P q b d = q * P ↔ Nat.clog b P ≤ d := by
  rw [need, Nat.mul_left_cancel_iff hq, min_eq_left_iff, Nat.clog_le_iff_le_pow hb]

theorem below_iff (P : ℕ) (hq : 0 < q) (hb : 1 < b) (d : ℕ) :
    need P q b d < q * P ↔ d < Nat.clog b P := by
  have hle : need P q b d ≤ q * P :=
    Nat.mul_le_mul_left _ (min_le_left _ _)
  rw [lt_iff_le_and_ne, ne_eq, saturated_iff P hq hb d]
  omega

/-- At radix two each additional step doubles the required bits up to the cap. -/
theorem binary_step (P q d : ℕ) :
    need P q 2 (d+1) = min (q*P) (2 * need P q 2 d) := by
  unfold need
  rw [pow_succ]
  by_cases h : P ≤ 2^d
  · rw [min_eq_left (show P ≤ 2^d * 2 by omega), min_eq_left h]
    omega
  · rw [min_eq_right (le_of_not_ge h)]
    by_cases h' : P ≤ 2^d * 2
    · rw [min_eq_left h', min_eq_left]
      have ha := Nat.mul_le_mul_left q h'
      rw [← Nat.mul_assoc] at ha
      omega
    · rw [min_eq_right (le_of_not_ge h'), min_eq_right]
      · rw [← Nat.mul_assoc, Nat.mul_comm _ 2]
      · have ha := Nat.mul_le_mul_left q (le_of_not_ge h')
        rw [← Nat.mul_assoc] at ha
        omega

/-- Two adjacent powers certify the first saturated depth without
evaluating a ceiling-logarithm recursion on large numbers. -/
theorem age_of_bracket (hb : 1 < b) (hd : 0 < d)
    (left : b^(d-1) < P) (right : P ≤ b^d) :
    Nat.clog b P = d := by
  have hlo := (Nat.lt_clog_iff_pow_lt hb).mpr left
  have hhi := (Nat.clog_le_iff_le_pow hb).mpr right
  omega

/-- Binary, quaternary and decimal first full-coverage depths. -/
def Ages (P u v w : ℕ) : Prop :=
  Nat.clog 2 P = u ∧ Nat.clog 4 P = v ∧ Nat.clog 10 P = w

theorem ages_of_brackets {u v w : ℕ}
    (h₂ : 0 < u ∧ 2^(u-1) < P ∧ P ≤ 2^u)
    (h₄ : 0 < v ∧ 4^(v-1) < P ∧ P ≤ 4^v)
    (h₁₀ : 0 < w ∧ 10^(w-1) < P ∧ P ≤ 10^w) :
    Ages P u v w :=
  ⟨age_of_bracket (by decide) h₂.1 h₂.2.1 h₂.2.2,
   age_of_bracket (by decide) h₄.1 h₄.2.1 h₄.2.2,
   age_of_bracket (by decide) h₁₀.1 h₁₀.2.1 h₁₀.2.2⟩

theorem ages_1B : Ages 1000000000 30 15 9 := by
  apply ages_of_brackets <;> decide

theorem ages_2B : Ages 2000000000 31 16 10 := by
  apply ages_of_brackets <;> decide

theorem ages_4B : Ages 4000000000 32 16 10 := by
  apply ages_of_brackets <;> decide

theorem ages_7B : Ages 7000000000 33 17 10 := by
  apply ages_of_brackets <;> decide

theorem ages_8B : Ages 8000000000 33 17 10 := by
  apply ages_of_brackets <;> decide

theorem ages_70B : Ages 70000000000 37 19 11 := by
  apply ages_of_brackets <;> decide

theorem ages_100B : Ages 100000000000 37 19 11 := by
  apply ages_of_brackets <;> decide

theorem ages_405B : Ages 405000000000 39 20 12 := by
  apply ages_of_brackets <;> decide

theorem ages_1T : Ages 1000000000000 40 20 12 := by
  apply ages_of_brackets <;> decide

theorem ages_10T : Ages 10000000000000 44 22 13 := by
  apply ages_of_brackets <;> decide

/-- All nominal address sizes through 10 trillion are covered by the
three displayed horizons, for any positive width of a queried address. -/
theorem through_10T (hP : 0 < P) (hcap : P ≤ 10000000000000) (hq : 0 < q) :
    Fits (query hP q 2 44) (q * P) ∧
    need P q 2 44 = q*P ∧ need P q 4 22 = q*P ∧ need P q 10 13 = q*P := by
  have h₂ := Nat.clog_mono_right 2 hcap
  have h₄ := Nat.clog_mono_right 4 hcap
  have h₁₀ := Nat.clog_mono_right 10 hcap
  obtain ⟨a,b',c⟩ := ages_10T
  rw [a] at h₂
  rw [b'] at h₄
  rw [c] at h₁₀
  refine ⟨(fits_iff_need hP q 2 44 _).mpr (Nat.mul_le_mul_left _ (min_le_left _ _)), ?_⟩
  exact ⟨(saturated_iff P hq (by decide : 1 < 2) _).mpr h₂,
         (saturated_iff P hq (by decide : 1 < 4) _).mpr h₄,
         (saturated_iff P hq (by decide : 1 < 10) _).mpr h₁₀⟩

theorem binary_boundary_10T :
    need 10000000000000 1 2 43 = 8796093022208 ∧
    bytes 10000000000000 1 2 43 = 1099511627776 ∧
    need 10000000000000 1 2 44 = 10000000000000 ∧
    bytes 10000000000000 1 2 44 = 1250000000000 := by decide

theorem packed_10T :
    bytes 10000000000000 4 2 44 = 5000000000000 ∧
    bytes 10000000000000 8 2 44 = 10000000000000 ∧
    bytes 10000000000000 16 2 44 = 20000000000000 := by decide

end Shade.Band
