-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ChartSelection.lean.
import Mathlib

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ChartSelection

open scoped Classical

variable {I K : Type*} {C : K → Type*} (f : I → K)
  (row : ∀ i, C (f i)) (defaultValue : ∀ k, C k)

/-- Use the specified chart on a recorded input and a total chart elsewhere. -/
noncomputable def select (k : K) : C k :=
  if h : k ∈ Set.range f then h.choose_spec ▸ row h.choose else defaultValue k

theorem select_row (h : Function.Injective f) (i : I) : select f row defaultValue (f i) = row i := by
  have hi : f i ∈ Set.range f := ⟨i,rfl⟩
  rw [select,dite_eq_left hi]
  have e : hi.choose = i := h hi.choose_spec
  apply eq_of_heq
  have dep (a b : I) (eq : a = b) : HEq (row a) (row b) := by subst b; rfl
  exact (eqRec_heq _ _).trans (dep _ _ e)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ChartSelection
