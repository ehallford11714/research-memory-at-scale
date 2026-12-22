import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Union

/-!
# Adaptive Boolean probes
kineteq.ai research

Each edge is labeled by a public action. The next address depends only
on that action, the current address and its observed bit. Every node,
including the root, contributes a bit to the transcript. At depth d the
transcript thus contains all responses along paths of at most d edges.
-/

namespace Shade.Trace

/-- A transcript stores bits and the publicly indexed branching structure.
The addresses themselves are not required as outputs. -/
inductive Transcript (A : Type) where
  | leaf (bit : Bool)
  | node (bit : Bool) (child : A → Transcript A)

variable {I A : Type} (step : I → Bool → A → I)

/-- The address at a child may depend on the observed parent bit. -/
def trace : ℕ → I → (I → Bool) → Transcript A
  | 0, i, x => .leaf (x i)
  | d + 1, i, x => .node (x i) (fun a => trace d (step i (x i) a) x)

variable [Fintype A] [DecidableEq I]

/-- Distinct addresses visited along at least one branch, at any level. -/
def reached : ℕ → I → (I → Bool) → Finset I
  | 0, i, _ => {i}
  | d + 1, i, x =>
      insert i (Finset.univ.biUnion (fun a => reached d (step i (x i) a) x))

theorem reached_succ (d : ℕ) (i j : I) (x : I → Bool) :
    j ∈ reached step (d + 1) i x ↔
      j = i ∨ ∃ a, j ∈ reached step d (step i (x i) a) x := by
  simp [reached, Finset.mem_biUnion]

/-- A trace fiber fixes precisely the bits read on the reference memory x. -/
theorem trace_eq_iff (d : ℕ) (i : I) (x y : I → Bool) :
    trace step d i y = trace step d i x ↔ ∀ j ∈ reached step d i x, y j = x j := by
  induction d generalizing i with
  | zero => simp [trace, reached]
  | succ d ih =>
    rw [trace, trace, Transcript.node.injEq, funext_iff]
    constructor
    · rintro ⟨hi, hsub⟩ j hj
      rw [hi] at hsub
      rcases (reached_succ step d i j x).mp hj with rfl | ⟨a, ha⟩
      · exact hi
      · exact (ih _).mp (hsub a) j ha
    · intro h
      have hi := h i ((reached_succ step d i i x).mpr (Or.inl rfl))
      refine ⟨hi, ?_⟩
      rw [hi]
      intro a
      apply (ih _).mpr
      intro j hj
      exact h j ((reached_succ step d i j x).mpr (Or.inr ⟨a, hj⟩))

/-- Same trace implies same visited addresses, even when the walk is adaptive. -/
theorem reached_eq_of_trace_eq (d : ℕ) (i : I) (x y : I → Bool)
    (h : trace step d i y = trace step d i x) :
    reached step d i y = reached step d i x := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih =>
    rw [trace, trace, Transcript.node.injEq, funext_iff] at h
    obtain ⟨hi, hsub⟩ := h
    rw [hi] at hsub
    rw [reached, reached, hi]
    have hfun : (fun a => reached step d (step i (x i) a) y) =
        (fun a => reached step d (step i (x i) a) x) :=
      funext (fun a => ih _ (hsub a))
    rw [hfun]

end Shade.Trace
