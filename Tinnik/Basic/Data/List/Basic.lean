module

public import Mathlib.Data.List.Basic

/-!
# An invariant of a left fold

A property kept by each step of a left fold holds at its end, a case of core's `List.foldlRecOn`
with the property's arguments in the order of its uses. The counts of the B-quartet inference
algorithm (`Tinnik.Algorithms.Counts`) prove the invariants of its passes this way.
-/

@[expose] public section

namespace List

/-- An invariant of a fold. -/
theorem foldl_induction {α β : Type*} {f : α → β → α} {P : α → Prop} {l : List β}
    (hf : ∀ a, ∀ b ∈ l, P a → P (f a b)) {a : α} (h : P a) : P (l.foldl f a) :=
  List.foldlRecOn l f h fun a ha b hb => hf a b hb ha

end List
