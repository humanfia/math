-- Ported from this LOT tree, o254 `hs304_punctured_deck_transport_descent`, commit df25acf3,
-- Submission/Obl/hs304_punctured_deck_transport_descent/DirectedImages.lean; only its module path and namespace were changed.
-- Its own provenance comments follow.
import Mathlib.CategoryTheory.Triangulated.Generators

set_option autoImplicit false
set_option linter.style.haveILetI false

namespace Submission.hs304_concrete_character_measures.Descent

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.ObjectProperty

variable {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C]

/-- Retracts of a triangulated, isomorphism-closed family are again
triangulated. No splitting of ambient idempotents is needed. -/
theorem retractClosure_isTriangulated (P : ObjectProperty C)
    [P.IsTriangulated] [P.IsClosedUnderIsomorphisms] :
    P.retractClosure.IsTriangulated := by
  letI : P.retractClosure.IsStableUnderShift ℤ :=
    { isStableUnderShiftBy := fun n =>
        { le_shift := by
            rintro X ⟨Y, hY, ⟨r⟩⟩
            exact ⟨Y⟦n⟧, P.le_shift n Y hY, ⟨r.map (shiftFunctor C n)⟩⟩ } }
  refine { toIsTriangulatedClosed₂ := .mk' ?_ }
  intro T hT h₁ h₃
  have h := extensionProduct_retractClosure_retractClosure_le P P T.obj₂
    ⟨T.obj₁, T.obj₃, T.mor₁, T.mor₂, T.mor₃, hT, h₁, h₃⟩
  exact monotone_retractClosure
    (extensionProduct_le_of_isTriangulatedClosed₂ (le_refl P) (le_refl P)) _ h

/-- A directed union of triangulated isomorphism-closed families remains
triangulated; each finite triangle calculation takes place in one member. -/
theorem directed_union_isTriangulated {ι : Type*} [Nonempty ι]
    (P : ι → ObjectProperty C) [∀ i, (P i).IsTriangulated]
    (hP : Directed (· ≤ ·) P) :
    ObjectProperty.IsTriangulated (fun X => ∃ i, P i X) := by
  let Q : ObjectProperty C := fun X => ∃ i, P i X
  refine
    { isStableUnderShiftBy := fun n =>
        { le_shift := by
            rintro X ⟨i, hi⟩
            exact ⟨i, (P i).le_shift n X hi⟩ }
      exists_zero := ?_
      ext₂' := ?_ }
  · obtain ⟨i⟩ := ‹Nonempty ι›
    obtain ⟨Z, hZ, hi⟩ := (P i).exists_prop_of_containsZero
    exact ⟨Z, hZ, i, hi⟩
  · intro T hT
    rintro ⟨i, hi⟩ ⟨j, hj⟩
    obtain ⟨k, hik, hjk⟩ := hP i j
    obtain ⟨Y, hY, ⟨e⟩⟩ := (P k).ext_of_isTriangulatedClosed₂' T hT
      (hik _ hi) (hjk _ hj)
    exact ⟨Y, ⟨k, hY⟩, ⟨e⟩⟩

/-- A generator family contained in a directed union of full triangulated
images generates only retracts of objects in that union. This is the
categorical part of enclosing finitely generated test data in one carrier. -/
theorem triangEnvelope_le_directed_retracts {ι : Type*} [Nonempty ι]
    (P : ι → ObjectProperty C) [∀ i, (P i).IsTriangulated]
    [∀ i, (P i).IsClosedUnderIsomorphisms]
    (hP : Directed (· ≤ ·) P) (Q : ObjectProperty C)
    (hQ : Q ≤ fun X => ∃ i, P i X) :
    Q.triangEnvelope ≤ ObjectProperty.retractClosure (fun X => ∃ i, P i X) := by
  let U : ObjectProperty C := fun X => ∃ i, P i X
  letI : U.IsTriangulated := directed_union_isTriangulated P hP
  letI : U.IsClosedUnderIsomorphisms :=
    { of_iso := by
        rintro X Y e ⟨i, hi⟩
        exact ⟨i, (P i).prop_of_iso e hi⟩ }
  letI : U.retractClosure.IsTriangulated := retractClosure_isTriangulated U
  exact (ObjectProperty.triangEnvelope_le_iff _).mpr (hQ.trans (le_retractClosure U))

end Submission.hs304_concrete_character_measures.Descent
