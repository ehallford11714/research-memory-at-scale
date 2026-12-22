import Frontier
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# One-step growth of adaptive transcript memory
kineteq.ai research

The next set of queried addresses is already determined by the current
transcript. Within its fiber every pattern on the previously unread part
can occur. This gives one exact growth factor per realized transcript.
-/

noncomputable section
open scoped Classical
namespace Shade.Growth
open Shade.Trace Shade.Memory Shade.Frontier

variable {I A : Type} [Fintype A] [DecidableEq I]
  (step : I → Bool → A → I) (d : ℕ) (i : I)

/-- The distinct coordinates first encountered at depth d+1. -/
def fresh (x : I → Bool) : Finset I :=
  reached step (d + 1) i x \ reached step d i x

theorem reached_subset (x : I → Bool) :
    reached step d i x ⊆ reached step (d + 1) i x := by
  induction d generalizing i with
  | zero =>
    intro j hj
    exact (reached_succ step 0 i j x).mpr (Or.inl (Finset.mem_singleton.mp hj))
  | succ d ih =>
    intro j hj
    rw [reached_succ] at hj ⊢
    rcases hj with h | ⟨a, ha⟩
    · exact Or.inl h
    · exact Or.inr ⟨a, ih _ ha⟩

theorem trace_prefix (x y : I → Bool)
    (h : trace step (d + 1) i y = trace step (d + 1) i x) :
    trace step d i y = trace step d i x := by
  apply (trace_eq_iff step d i x y).mpr
  exact fun j hj => (trace_eq_iff step (d + 1) i x y).mp h j (reached_subset step d i x hj)

/-- A depth-d transcript determines all addresses at the next depth,
although the corresponding new bits may still be unknown. -/
theorem next_reached_eq (x y : I → Bool) (h : trace step d i y = trace step d i x) :
    reached step (d + 1) i y = reached step (d + 1) i x := by
  induction d generalizing i with
  | zero =>
    have hi : y i = x i := by simpa [trace] using h
    simp only [reached, hi]
  | succ d ih =>
    rw [trace, trace, Transcript.node.injEq, funext_iff] at h
    obtain ⟨hi, hsub⟩ := h
    rw [hi] at hsub
    rw [reached, reached, hi]
    have he : (fun a => reached step (d + 1) (step i (x i) a) y) =
        (fun a => reached step (d + 1) (step i (x i) a) x) :=
      funext (fun a => ih _ (hsub a))
    rw [he]

theorem fresh_eq (x y : I → Bool) (h : trace step d i y = trace step d i x) :
    fresh step d i y = fresh step d i x := by
  unfold fresh
  rw [next_reached_eq step d i x y h, reached_eq_of_trace_eq step d i x y h]

theorem next_card (x : I → Bool) :
    (reached step (d + 1) i x).card =
      (reached step d i x).card + (fresh step d i x).card := by
  rw [Nat.add_comm (reached step d i x).card]
  exact (Finset.card_sdiff_add_card_eq_card (reached_subset step d i x)).symm

variable [Fintype I]

/-- The weight at depth d+1 summed over one depth-d fiber. -/
theorem fiber_weight (x : I → Bool) :
    (∑ y with trace step d i y = trace step d i x,
      2 ^ (reached step (d + 1) i y).card) =
      2 ^ Fintype.card I * 2 ^ (fresh step d i x).card := by
  rw [← Adaptive.fiber_sum (trace_eq_iff step d i) x, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y hy
  rw [next_card, pow_add, fresh_eq step d i x y (Finset.mem_filter.mp hy).2]

/-- Count exactly the distinct extensions of the transcript of x. -/
theorem extensions (x : I → Bool) :
    ((Finset.univ.filter fun y => trace step d i y = trace step d i x).image
      (trace step (d + 1) i)).card = 2 ^ (fresh step d i x).card := by
  let s := Finset.univ.filter fun y => trace step d i y = trace step d i x
  have hs (z : I → Bool) (hz : z ∈ s) :
      (s.filter fun y => trace step (d + 1) i y = trace step (d + 1) i z) =
      (Finset.univ.filter fun y => trace step (d + 1) i y = trace step (d + 1) i z) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨And.right, fun h => ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (trace_prefix step d i z y h).trans (Finset.mem_filter.mp hz).2⟩, h⟩⟩
  have hsum := Finset.sum_image' (s := s) (g := trace step (d + 1) i)
    (f := fun _ => (2 : ℕ) ^ Fintype.card I)
    (fun y => 2 ^ (reached step (d + 1) i y).card)
    (fun z hz => by
      rw [hs z hz]
      exact (Adaptive.fiber_sum (trace_eq_iff step (d + 1) i) z).symm)
  rw [Finset.sum_const, Nat.nsmul_eq_mul] at hsum
  apply Nat.eq_of_mul_eq_mul_right (show (0 : ℕ) < 2 ^ Fintype.card I from Nat.pow_pos (by decide))
  exact hsum.trans ((fiber_weight step d i x).trans (Nat.mul_comm _ _))

/-- Sum once per realized depth-d transcript. Any choice of representatives
gives the same result, including in asymmetric adaptive trees. -/
theorem rows_succ (rep : Set.range (trace step d i) → I → Bool)
    (hrep : ∀ r, trace step d i (rep r) = r.val) :
    rowCount (trace step (d + 1) i) =
      ∑ r, 2 ^ (fresh step d i (rep r)).card := by
  apply Nat.eq_of_mul_eq_mul_left (show (0 : ℕ) < 2 ^ Fintype.card I from Nat.pow_pos (by decide))
  rw [Nat.mul_comm _ (rowCount _), rows_times_cube, Finset.mul_sum,
    ← Finset.sum_fiberwise Finset.univ (Set.rangeFactorization (trace step d i))
      (fun x => (2 : ℕ) ^ (reached step (d + 1) i x).card)]
  apply Finset.sum_congr rfl
  intro r _
  have hr : (Finset.univ.filter fun x => Set.rangeFactorization (trace step d i) x = r) =
      (Finset.univ.filter fun x => trace step d i x = trace step d i (rep r)) := by
    ext x
    rw [hrep r]
    simp only [Finset.mem_filter, Subtype.ext_iff, Set.rangeFactorization]
  rw [hr, fiber_weight]

/-- A direct budget test from the current profiles and their next addresses. -/
theorem fits_succ (k : ℕ) :
    Fits step (d + 1) i k ↔
      (∑ r : Set.range (trace step d i), 2 ^ (fresh step d i r.property.choose).card) ≤ 2 ^ k := by
  rw [fits_iff_rows, rows_succ step d i (fun r => r.property.choose)
    (fun r => r.property.choose_spec)]

theorem rows_bounds {lo hi : ℕ}
    (hl : ∀ x, lo ≤ (fresh step d i x).card) (hu : ∀ x, (fresh step d i x).card ≤ hi) :
    rowCount (trace step d i) * 2 ^ lo ≤ rowCount (trace step (d + 1) i) ∧
      rowCount (trace step (d + 1) i) ≤ rowCount (trace step d i) * 2 ^ hi := by
  have hs (n : ℕ) :
      rowCount (trace step d i) * 2 ^ n = ∑ _r : Set.range (trace step d i), (2 : ℕ) ^ n := by
    rw [rows_card, Finset.sum_const, Nat.nsmul_eq_mul, Finset.card_univ]
  rw [rows_succ step d i (fun r => r.property.choose) (fun r => r.property.choose_spec),
    hs lo, hs hi]
  exact ⟨Finset.sum_le_sum fun r _ => Nat.pow_le_pow_right (by decide) (hl r.property.choose),
    Finset.sum_le_sum fun r _ => Nat.pow_le_pow_right (by decide) (hu r.property.choose)⟩

/-- Multiplication of a positive alphabet by 2^t adds t whole bits. -/
theorem clog_shift {n : ℕ} (hn : 0 < n) (t : ℕ) :
    Nat.clog 2 (n * 2 ^ t) = Nat.clog 2 n + t := by
  have hb : 1 < (2 : ℕ) := by decide
  have ht : 0 < (2 : ℕ) ^ t := Nat.pow_pos (by decide)
  have hm : t ≤ Nat.clog 2 (n * 2 ^ t) :=
    (Nat.pow_le_pow_iff_right hb).mp
      ((Nat.le_mul_of_pos_left _ hn).trans (Nat.le_pow_clog hb _))
  apply Nat.le_antisymm
  · rw [Nat.clog_le_iff_le_pow hb, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog hb _)
  · apply (Nat.le_sub_iff_add_le hm).mp
    rw [Nat.clog_le_iff_le_pow hb]
    apply Nat.le_of_mul_le_mul_right _ ht
    rw [← pow_add, Nat.sub_add_cancel hm]
    exact Nat.le_pow_clog hb _

theorem need_bounds {lo hi : ℕ}
    (hl : ∀ x, lo ≤ (fresh step d i x).card) (hu : ∀ x, (fresh step d i x).card ≤ hi) :
    need step d i + lo ≤ need step (d + 1) i ∧
      need step (d + 1) i ≤ need step d i + hi := by
  have hp : 0 < rowCount (trace step d i) := by
    rw [rows_card]
    exact Fintype.card_pos_iff.mpr ⟨Set.rangeFactorization _ (fun _ => false)⟩
  obtain ⟨hl', hu'⟩ := rows_bounds step d i hl hu
  unfold need
  rw [← rows_eq_mean, ← rows_eq_mean, ← clog_shift hp lo, ← clog_shift hp hi]
  exact ⟨Nat.clog_mono_right 2 hl', Nat.clog_mono_right 2 hu'⟩

theorem need_increment {t : ℕ} (h : ∀ x, (fresh step d i x).card = t) :
    need step (d + 1) i = need step d i + t := by
  obtain ⟨hl, hu⟩ := need_bounds step d i (fun x => (h x).ge) (fun x => (h x).le)
  exact Nat.le_antisymm hu hl

/-- Equality of the unrounded profile counts forces pointwise equality
of the queried sets, even on an input with very small probability. -/
theorem rows_stable_iff :
    rowCount (trace step (d + 1) i) = rowCount (trace step d i) ↔
      ∀ x, reached step (d + 1) i x = reached step d i x := by
  constructor
  · intro h x
    symm
    apply Finset.eq_of_subset_of_card_le (reached_subset step d i x)
    by_contra! hx
    have hlt : (∑ y, (2 : ℕ) ^ (reached step d i y).card) <
        ∑ y, 2 ^ (reached step (d + 1) i y).card := by
      apply Finset.sum_lt_sum
      · exact fun y _ => Nat.pow_le_pow_right (by decide)
          (Finset.card_le_card (reached_subset step d i y))
      · exact ⟨x, Finset.mem_univ _, Nat.pow_lt_pow_right (by decide) hx⟩
    rw [← rows_times_cube, ← rows_times_cube, h] at hlt
    exact (lt_irrefl _) hlt
  · intro h
    apply Nat.eq_of_mul_eq_mul_right
      (show (0 : ℕ) < 2 ^ Fintype.card I from Nat.pow_pos (by decide))
    rw [rows_times_cube, rows_times_cube]
    exact Finset.sum_congr rfl fun x _ => by rw [h x]

omit [Fintype I] in
/-- Every successor of a visited address is reached within one more step. -/
theorem successor_mem (x : I → Bool) (j : I) (a : A) (hj : j ∈ reached step d i x) :
    step j (x j) a ∈ reached step (d + 1) i x := by
  induction d generalizing i with
  | zero =>
    have hji : j = i := Finset.mem_singleton.mp hj
    subst j
    exact (reached_succ step 0 i _ x).mpr (Or.inr ⟨a, Finset.mem_singleton.mpr rfl⟩)
  | succ d ih =>
    apply (reached_succ step (d + 1) i _ x).mpr
    right
    rcases (reached_succ step d i j x).mp hj with rfl | ⟨b, hb⟩
    · exact ⟨a, (reached_succ step d _ _ x).mpr (Or.inl rfl)⟩
    · exact ⟨b, ih _ hb⟩

omit [Fintype I] in
/-- A set containing the root and closed under all public actions contains
the entire walk, irrespective of its depth. -/
theorem reached_sub_closed (x : I → Bool) (s : Finset I) (hi : i ∈ s)
    (hc : ∀ j ∈ s, ∀ a, step j (x j) a ∈ s) :
    reached step d i x ⊆ s := by
  induction d generalizing i with
  | zero => simpa [reached] using hi
  | succ d ih =>
    intro j hj
    rcases (reached_succ step d i j x).mp hj with rfl | ⟨a, ha⟩
    · exact hi
    · exact ih _ (hc i hi a) ha

omit [Fintype I] in
/-- Since the transition is the same at every depth, a single step
with no new addresses closes this particular memory under all actions. -/
theorem reached_permanent (x : I → Bool)
    (h : reached step (d + 1) i x = reached step d i x) (n : ℕ) :
    reached step (d + n) i x = reached step d i x := by
  have hi : i ∈ reached step d i x := by
    rw [← h]
    exact (reached_succ step d i i x).mpr (Or.inl rfl)
  apply Finset.Subset.antisymm
  · apply reached_sub_closed step (d + n) i x _ hi
    intro j hj a
    rw [← h]
    exact successor_mem step d i x j a hj
  · induction n with
    | zero => exact Finset.Subset.refl _
    | succ n ih => exact Finset.Subset.trans ih (reached_subset step (d + n) i x)

omit [Fintype I] in
/-- Any still-growing walk has gained at least one address on each
preceding step, in addition to the initial root. -/
theorem growth_requires_space (x : I → Bool)
    (h : reached step (d + 1) i x ≠ reached step d i x) :
    d + 2 ≤ (reached step (d + 1) i x).card := by
  have hlt (n : ℕ) (hn : reached step (n + 1) i x ≠ reached step n i x) :
      (reached step n i x).card < (reached step (n + 1) i x).card :=
    lt_of_not_ge fun hle =>
      hn (Finset.eq_of_subset_of_card_le (reached_subset step n i x) hle).symm
  induction d with
  | zero =>
    have h0 := hlt 0 h
    rw [show (reached step 0 i x).card = 1 by simp [reached]] at h0
    exact h0
  | succ d ih =>
    have hprev : reached step (d + 1) i x ≠ reached step d i x :=
      fun e => h ((reached_permanent step d i x e 2).trans e.symm)
    exact Nat.succ_le_of_lt (lt_of_le_of_lt (ih hprev) (hlt _ h))

/-- With M addresses, all walks have stabilized by depth M-1. -/
theorem saturation_deadline (hd : Fintype.card I ≤ d + 1) :
    rowCount (trace step (d + 1) i) = rowCount (trace step d i) := by
  apply (rows_stable_iff step d i).mpr
  intro x
  by_contra h
  have hle := (growth_requires_space step d i x h).trans (Finset.card_le_univ _)
  exact Nat.not_succ_le_self _ (hle.trans hd)

/-- Equality of profile counts at two consecutive depths is permanent. -/
theorem rows_permanent
    (h : rowCount (trace step (d + 1) i) = rowCount (trace step d i)) (n : ℕ) :
    rowCount (trace step (d + n) i) = rowCount (trace step d i) := by
  apply Nat.eq_of_mul_eq_mul_right
    (show (0 : ℕ) < 2 ^ Fintype.card I from Nat.pow_pos (by decide))
  rw [rows_times_cube, rows_times_cube]
  apply Finset.sum_congr rfl
  intro x _
  rw [reached_permanent step d i x ((rows_stable_iff step d i).mp h x) n]

/-- The premise concerns actual counts. Rounded bit costs can hide growth. -/
theorem need_permanent
    (h : rowCount (trace step (d + 1) i) = rowCount (trace step d i)) (n : ℕ) :
    need step (d + n) i = need step d i := by
  unfold need
  rw [← rows_eq_mean, ← rows_eq_mean, rows_permanent step d i h n]

end Shade.Growth
