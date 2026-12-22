import Adaptive
import Trace
import Branch

/-!
# A fixed-length frontier for all adaptive transcripts
kineteq.ai research

The encoder sees all of x once. Its message must support every branch
of the public query tree. The decoder reconstructs the entire transcript,
not the coordinates that were never read. No side channel is available.
-/

noncomputable section
open scoped Classical
namespace Shade.Frontier
open Shade.Trace Shade.Memory

/-- Relate the original row counter to the canonical range instance. -/
theorem rows_card {B D : Type*} [Fintype B] (t : B → D) :
    rowCount t = Fintype.card (Set.range t) := by
  unfold rowCount
  exact congrArg (@Fintype.card (Set.range t)) (Subsingleton.elim _ _)

variable {I A : Type} (step : I → Bool → A → I) (d : ℕ) (i : I)

/-- A k-bit message suffices to recover every branch of the rooted trace. -/
def Fits (k : ℕ) : Prop :=
  ∃ (enc : (I → Bool) → Fin (2^k)) (dec : Fin (2^k) → Transcript A),
    ∀ x, dec (enc x) = trace step d i x

variable [Fintype I] [DecidableEq I]

/-- Index exactly the transcripts that occur, with any default on spare codes. -/
theorem fits_iff_rows (k : ℕ) :
    Fits step d i k ↔ rowCount (trace step d i) ≤ 2^k := by
  let t := trace step d i
  let r := Set.rangeFactorization t
  have hr : Function.Surjective r := Set.rangeFactorization_surjective
  letI := Fintype.ofSurjective r hr
  change Fits step d i k ↔ Fintype.card (Set.range t) ≤ 2^k
  rw [← Fintype.card_fin (2^k)]
  constructor
  · rintro ⟨enc,dec,hdec⟩
    let repr := Function.surjInv hr
    apply Fintype.card_le_of_injective (fun z => enc (repr z))
    intro z w hz
    have hz' : r (repr z) = r (repr w) := by
      apply Subtype.ext
      change trace step d i (repr z) = trace step d i (repr w)
      rw [← hdec, ← hdec]
      exact congrArg dec hz
    exact (Function.surjInv_eq hr z).symm.trans (hz'.trans (Function.surjInv_eq hr w))
  · intro hcard
    obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le hcard
    letI : Nonempty (Set.range t) := ⟨r (fun _ => false)⟩
    refine ⟨fun x => j (r x), fun z => (Function.invFun j z).val, ?_⟩
    intro x
    exact congrArg Subtype.val (Function.leftInverse_invFun j.injective (r x))

variable [Fintype A]

/-- Each transcript contributes a total of 2^M across its fiber.
The count remains exact when the read set depends on earlier answers. -/
theorem rows_times_cube :
    rowCount (trace step d i) * 2 ^ Fintype.card I =
      ∑ x, 2 ^ (reached step d i x).card := by
  rw [rows_card]
  exact Adaptive.transcript_count (trace_eq_iff step d i)

/-- The empirical mean over the full cube is an integer, with no rounding. -/
theorem rows_eq_mean :
    rowCount (trace step d i) =
      (∑ x, 2 ^ (reached step d i x).card) / 2 ^ Fintype.card I := by
  rw [← rows_times_cube, Nat.mul_div_cancel _ (Nat.pow_pos (by decide))]

/-- The sharp message test for noiseless transcript recovery. -/
theorem fits_iff (k : ℕ) :
    Fits step d i k ↔
      (∑ x, 2 ^ (reached step d i x).card) ≤ 2^k * 2 ^ Fintype.card I := by
  rw [fits_iff_rows, ← rows_times_cube]
  exact ⟨fun h => Nat.mul_le_mul_right _ h,
    fun h => Nat.le_of_mul_le_mul_right h (Nat.pow_pos (by decide))⟩

/-- Ceiling base-two logarithm of the full-cube mean. -/
def need : ℕ :=
  Nat.clog 2 ((∑ x, 2 ^ (reached step d i x).card) / 2 ^ Fintype.card I)

theorem fits_iff_need (k : ℕ) : Fits step d i k ↔ need step d i ≤ k := by
  rw [fits_iff_rows, rows_eq_mean, need, Nat.clog_le_iff_le_pow (by decide : 1 < 2)]

theorem minimum :
    Fits step d i (need step d i) ∧ ∀ k, Fits step d i k → need step d i ≤ k :=
  ⟨(fits_iff_need step d i _).mpr le_rfl, fun k => (fits_iff_need step d i k).mp⟩

theorem need_constant {r : ℕ}
    (h : ∀ x, (reached step d i x).card = r) : need step d i = r := by
  unfold need
  rw [← rows_eq_mean, rows_card]
  exact Adaptive.transcript_bits_constant (trace_eq_iff step d i) h

variable {P : Type*} {f : (I → Bool) → P → ℝ} {τ : ℝ}

omit [Fintype A] in
/-- If same-transcript histories have narrow score bands and each distinct
pair is separated by a witness question, approximate scalar reproduction
costs exactly as many bits as full transcript recovery. -/
theorem scalar_iff_fits (ht : 0 ≤ τ)
    (hn : Branch.Narrow f τ (trace step d i))
    (hs : Branch.Separated f τ (trace step d i)) (k : ℕ) :
    Feasible f τ (2^k) ↔ Fits step d i k := by
  rw [Branch.label_reader_iff ht hn hs, fits_iff_rows]

theorem scalar_iff (ht : 0 ≤ τ)
    (hn : Branch.Narrow f τ (trace step d i))
    (hs : Branch.Separated f τ (trace step d i)) (k : ℕ) :
    Feasible f τ (2^k) ↔
      (∑ x, 2 ^ (reached step d i x).card) ≤ 2^k * 2 ^ Fintype.card I :=
  (scalar_iff_fits step d i ht hn hs k).trans (fits_iff step d i k)

theorem scalar_bits (ht : 0 ≤ τ)
    (hn : Branch.Narrow f τ (trace step d i))
    (hs : Branch.Separated f τ (trace step d i)) :
    bits f τ ht = need step d i := by
  rw [bits, Branch.label_cost ht hn hs, rows_eq_mean]
  rfl

end Shade.Frontier
