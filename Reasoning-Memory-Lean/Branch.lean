import Index

/-!
# Memory for noisy terminal responses on branching futures
kineteq.ai research

The encoder sees a history. The public question is a terminal path,
revealed only after the encoder commits. A reader gives one scalar score.
Every preservation claim concerns the response table, with no charge
for the shared reader and no requirement to resume a transformer.
-/

noncomputable section
namespace Shade.Branch
open Shade.Memory

variable {H P S I : Type*} {f : H → P → ℝ} {label : H → S}
  {τ δ : ℝ} {k : ℕ}

/-- A reader can tolerate variation inside a label class. -/
def Narrow (f : H → P → ℝ) (τ : ℝ) (label : H → S) : Prop :=
  ∀ x y, label x = label y → ∀ p, |f x p - f y p| ≤ 2 * τ

/-- Distinct labels have to be distinguished on at least one common path. -/
def Separated (f : H → P → ℝ) (τ : ℝ) (label : H → S) : Prop :=
  ∀ x y, label x ≠ label y → ∃ p, 2 * τ < |f x p - f y p|

theorem conflict_iff (hn : Narrow f τ label) (hs : Separated f τ label)
    (x y : H) : Conflict f τ x y ↔ label x ≠ label y := by
  constructor
  · rintro ⟨p, hp⟩ he
    exact hp.not_ge (hn x y he p)
  · exact hs x y

/-- The label type need not be finite. Only realized labels count. -/
theorem label_cost [Fintype H] (ht : 0 ≤ τ)
    (hn : Narrow f τ label) (hs : Separated f τ label) :
    chromatic f τ ht = rowCount label :=
  row_cost ht label (conflict_iff hn hs)

theorem label_reader_iff [Fintype H] (ht : 0 ≤ τ)
    (hn : Narrow f τ label) (hs : Separated f τ label) :
    Feasible f τ k ↔ rowCount label ≤ k := by
  rw [symbols_iff ht, label_cost ht hn hs]

theorem full_cost [Fintype H] [Fintype S] (ht : 0 ≤ τ)
    (hall : Function.Surjective label)
    (hn : Narrow f τ label) (hs : Separated f τ label) :
    chromatic f τ ht = Fintype.card S :=
  statistic_cost ht label hall (conflict_iff hn hs)

theorem full_reader_iff [Fintype H] [Fintype S] (ht : 0 ≤ τ)
    (hall : Function.Surjective label)
    (hn : Narrow f τ label) (hs : Separated f τ label) :
    Feasible f τ k ↔ Fintype.card S ≤ k := by
  rw [symbols_iff ht, full_cost ht hall hn hs]

variable {g : H → I → Bool}

/-- Each input bit has one witnessing path. Other paths can be
uninformative. Separation is required only at the witnesses. -/
theorem witness_separation (pick : I → P) (low high : I → ℝ)
    (gap : ∀ i, 2 * τ < high i - low i)
    (hlo : ∀ h i, g h i = false → f h (pick i) ≤ low i)
    (hhi : ∀ h i, g h i = true → high i ≤ f h (pick i)) :
    Separated f τ g := by
  intro x y hne
  by_contra h
  apply hne
  funext i
  have hv : |f x (pick i) - f y (pick i)| ≤ 2 * τ :=
    le_of_not_gt fun hgt => h ⟨pick i, hgt⟩
  obtain ⟨h₁,h₂⟩ := abs_le.mp hv
  cases hx : g x i <;> cases hy : g y i
  · rfl
  · exfalso
    linarith [hlo x i hx, hhi y i hy, gap i]
  · exfalso
    linarith [hlo y i hy, hhi x i hx, gap i]
  · rfl

theorem cube_cost [Fintype H] [Fintype I] (ht : 0 ≤ τ)
    (hall : Function.Surjective g) (hn : Narrow f τ g) (hs : Separated f τ g) :
    chromatic f τ ht = 2 ^ Fintype.card I := by
  classical
  rw [full_cost ht hall hn hs, Fintype.card_congr (Equiv.arrowCongr (Fintype.equivFin I) (Equiv.refl Bool)),
    Fintype.card_pi_const, Fintype.card_bool]

theorem cube_bits [Fintype H] [Fintype I] (ht : 0 ≤ τ)
    (hall : Function.Surjective g) (hn : Narrow f τ g) (hs : Separated f τ g) :
    bits f τ ht = Fintype.card I := by
  unfold bits
  rw [cube_cost ht hall hn hs, Nat.clog_pow _ _ (by decide)]

/-- For a cube of reached coordinates the exact bit threshold is certified
by narrow fibers and one discriminating path per bit. -/
theorem witness_reader_iff [Fintype H] [Fintype I] (ht : 0 ≤ τ)
    (hall : Function.Surjective g) (hn : Narrow f τ g)
    (pick : I → P) (low high : I → ℝ)
    (gap : ∀ i, 2 * τ < high i - low i)
    (hlo : ∀ h i, g h i = false → f h (pick i) ≤ low i)
    (hhi : ∀ h i, g h i = true → high i ≤ f h (pick i)) :
    Feasible f τ (2^k) ↔ Fintype.card I ≤ k := by
  rw [bits_iff ht, cube_bits ht hall hn (witness_separation pick low high gap hlo hhi)]

/-- Scores at a particular path may occupy an arbitrary interval for
each ideal bit. The low and high intervals can overlap away from the
chosen witnesses. -/
theorem interval_narrow (idx : P → I) (lo hi : P → Bool → ℝ)
    (bound : ∀ p v, hi p v - lo p v ≤ 2 * τ)
    (range : ∀ h p, lo p (g h (idx p)) ≤ f h p ∧ f h p ≤ hi p (g h (idx p))) :
    Narrow f τ g := by
  intro x y he p
  have hx := range x p
  rw [he] at hx
  have hy := range y p
  have hw := bound p (g y (idx p))
  apply abs_le.mpr
  constructor <;> linarith

theorem interval_bits [Fintype H] [Fintype I] (ht : 0 ≤ τ)
    (hall : Function.Surjective g)
    (idx : P → I) (pick : I → P) (hidx : ∀ i, idx (pick i) = i)
    (lo hi : P → Bool → ℝ)
    (bound : ∀ p v, hi p v - lo p v ≤ 2 * τ)
    (gap : ∀ i, 2 * τ < lo (pick i) true - hi (pick i) false)
    (range : ∀ h p, lo p (g h (idx p)) ≤ f h p ∧ f h p ≤ hi p (g h (idx p))) :
    bits f τ ht = Fintype.card I := by
  apply cube_bits ht hall (interval_narrow idx lo hi bound range)
  apply witness_separation pick (fun i => hi (pick i) false) (fun i => lo (pick i) true) gap
  · intro h i hb
    have hm := (range h (pick i)).2
    rwa [hidx, hb] at hm
  · intro h i hb
    have hm := (range h (pick i)).1
    rwa [hidx, hb] at hm

section Noise
variable {t : H → P → Bool}

/-- A uniform perturbation of Boolean rows preserves every necessary edge
when the ideal gap pays for two perturbations and two reader tolerances. -/
theorem noisy_separation (gap : 2 * τ < 1 - 2 * δ)
    (close : ∀ h p, |f h p - bitScore (t h p)| ≤ δ) :
    Separated f τ t := by
  apply witness_separation id (fun _ => δ) (fun _ => 1 - δ)
  · intro _
    linarith
  · intro h i hb
    have a := (abs_le.mp (close h i)).2
    simpa [hb, bitScore] using a
  · intro h i hb
    have a := (abs_le.mp (close h i)).1
    simp [hb, bitScore] at a
    change 1 - δ ≤ f h i
    linarith

theorem noisy_narrow (small : δ ≤ τ)
    (close : ∀ h p, |f h p - bitScore (t h p)| ≤ δ) :
    Narrow f τ t := by
  intro x y he p
  have hx := abs_le.mp (close x p)
  rw [he] at hx
  have hy := abs_le.mp (close y p)
  apply abs_le.mpr
  constructor <;> linarith

/-- Exact preservation for a noisy scalar table, including ideal tasks
that are repeated or linearly dependent. -/
theorem noisy_cost [Fintype H] (ht : 0 ≤ τ)
    (small : δ ≤ τ) (gap : 2 * τ < 1 - 2 * δ)
    (close : ∀ h p, |f h p - bitScore (t h p)| ≤ δ) :
    chromatic f τ ht = rowCount t :=
  label_cost ht (noisy_narrow small close) (noisy_separation gap close)

/-- For probabilities, the unit interval clips the two error bands.
The required upper bound on the within-label spread improves by two. -/
theorem clipped_narrow (small : δ ≤ 2 * τ)
    (unit : ∀ h p, 0 ≤ f h p ∧ f h p ≤ 1)
    (close : ∀ h p, |f h p - bitScore (t h p)| ≤ δ) :
    Narrow f τ t := by
  intro x y he p
  have hx := abs_le.mp (close x p)
  rw [he] at hx
  have hy := abs_le.mp (close y p)
  have ux := unit x p
  have uy := unit y p
  apply abs_le.mpr
  cases hb : t y p <;> simp [hb, bitScore] at hx hy <;>
    constructor <;> linarith

theorem clipped_cost [Fintype H] (ht : 0 ≤ τ)
    (small : δ ≤ 2 * τ) (gap : 2 * τ < 1 - 2 * δ)
    (unit : ∀ h p, 0 ≤ f h p ∧ f h p ≤ 1)
    (close : ∀ h p, |f h p - bitScore (t h p)| ≤ δ) :
    chromatic f τ ht = rowCount t :=
  label_cost ht (clipped_narrow small unit close) (noisy_separation gap close)

end Noise

/-- Duplicate paths have no effect on the exact bit count under the
probability band hypothesis. The indexed coordinates must all be reached. -/
theorem reached_bits [Fintype H] [Fintype I] (ht : 0 ≤ τ)
    (hall : Function.Surjective g) (idx : P → I) (onto : Function.Surjective idx)
    (small : δ ≤ 2 * τ) (gap : 2 * τ < 1 - 2 * δ)
    (unit : ∀ h p, 0 ≤ f h p ∧ f h p ≤ 1)
    (close : ∀ h p, |f h p - bitScore (g h (idx p))| ≤ δ) :
    bits f τ ht = Fintype.card I := by
  let t : H → P → Bool := fun h p => g h (idx p)
  have hn : Narrow f τ t := clipped_narrow small unit close
  have hs : Separated f τ t := noisy_separation gap close
  apply cube_bits ht hall
  · intro x y he
    apply hn
    funext p
    simp [t, he]
  · intro x y ne
    apply hs
    intro he
    apply ne
    funext i
    obtain ⟨p, rfl⟩ := onto i
    exact congrFun he p

/-- In a full history cube, input coordinates outside the reached subset
can vary arbitrarily. -/
theorem projection_bits {r m : ℕ} {f : (Fin m → Bool) → P → ℝ}
    (ht : 0 ≤ τ) (select : Fin r → Fin m) (distinct : Function.Injective select)
    (idx : P → Fin r) (onto : Function.Surjective idx)
    (small : δ ≤ 2 * τ) (gap : 2 * τ < 1 - 2 * δ)
    (unit : ∀ h p, 0 ≤ f h p ∧ f h p ≤ 1)
    (close : ∀ h p, |f h p - bitScore (h (select (idx p)))| ≤ δ) :
    bits f τ ht = r := by
  simpa using reached_bits (g := fun h : Fin m → Bool => h ∘ select) ht
    distinct.surjective_comp_right idx onto small gap unit close

/-- Exact ties at twice the tolerance allow a midpoint. The two ideal
labels differ, but the noisy table at the gap boundary costs zero bits. -/
theorem gap_boundary :
    let t : Bool → Unit → Bool := fun x _ => x
    let s : Bool → Unit → ℝ := fun x _ => if x then 3/4 else 1/4
    (∀ x p, |s x p - bitScore (t x p)| ≤ 1/4) ∧
    bits s (1/4) (by norm_num) = 0 ∧
    bits (binary t) (1/4) (by norm_num) = 1 := by
  intro t s
  refine ⟨?_, ?_, ?_⟩
  · intro x p
    cases x <;> norm_num [s,t,bitScore,abs_of_nonpos]
  · apply Nat.eq_zero_of_le_zero
    apply (bits_iff _).mp
    rw [pow_zero]
    refine ⟨fun _ => 0, fun _ _ => 1/2, ?_⟩
    intro x p
    cases x <;> norm_num [s,abs_of_nonpos]
  · have hsep : Separated (binary t) (1/4) t :=
      fun x y => (binary_conflict (by norm_num) (by norm_num) t x y).mpr
    have hn : Narrow (binary t) (1/4) t := by
      intro x y he p
      unfold binary
      rw [he]
      norm_num
    have onto : Function.Surjective t := by
      intro a
      exact ⟨a (), by funext q; cases q; rfl⟩
    simpa using cube_bits (by norm_num) onto hn hsep

/-- Identical complete prefix trees can require zero or b^d bits. The
second terminal table exposes an independent Boolean for every path. -/
theorem same_tree (b d : ℕ) (ht : 0 ≤ τ) (small : 2 * τ < 1) :
    let Pth := Fin d → Fin b
    let Hist := Pth → Bool
    bits (fun (_ : Hist) (_ : Pth) => (0 : ℝ)) τ ht = 0 ∧
    bits (binary (fun x : Hist => x)) τ ht = b^d := by
  intro Pth Hist
  constructor
  · apply Nat.eq_zero_of_le_zero
    apply (bits_iff ht).mp
    rw [pow_zero]
    refine ⟨fun _ => 0, fun _ _ => 0, ?_⟩
    simpa using fun (_ : Hist) (_ : Pth) => ht
  · have hn : Narrow (binary (fun x : Hist => x)) τ (fun x : Hist => x) := by
      intro x y h p
      change x = y at h
      rw [h,sub_self,abs_zero]
      linarith
    have hs : Separated (binary (fun x : Hist => x)) τ (fun x : Hist => x) :=
      fun x y => (binary_conflict ht small (fun x : Hist => x) x y).mpr
    have hm := cube_bits ht Function.surjective_id hn hs
    simpa [Pth, Fintype.card_pi_const] using hm

end Shade.Branch
