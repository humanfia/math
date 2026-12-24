import Submission.Lib.FixedPriceRankInfrastructure.RelativePresentation
import Submission.Lib.FixedPriceRankInfrastructure.RowSystem
import Mathlib.Algebra.Group.Subgroup.Finite

/-!
# The relative presentation of a row system

Omit exactly the rows contained in the coefficient alphabet.  They are already
true relations of the actual coefficient subgroup.  The remaining quotient is
the original group and its coefficient map is injective.
-/

namespace Submission.Lib.FixedPriceRankInfrastructure

variable {n : ℕ}

/-- The positive relator associated with a row. -/
def rowRelator (c : Fin n → Fin 100 → Fin n) (t : Fin n) : FreeGroup (Fin n) :=
  (List.ofFn (fun i : Fin 100 => FreeGroup.of (c t i))).prod

/-- All row relators, as in the frozen presentation. -/
def rowRelations (c : Fin n → Fin 100 → Fin n) : Set (FreeGroup (Fin n)) :=
  Set.range (rowRelator c)

/-- Retain the rows not wholly contained in the coefficient alphabet. -/
def mixedRowRelations (c : Fin n → Fin 100 → Fin n) (S : Finset (Fin n)) :
    Set (FreeGroup (Fin n)) :=
  {w | ∃ t, ¬ rowColumns c t ⊆ S ∧ rowRelator c t = w}

lemma mixedRowRelations_subset (c : Fin n → Fin 100 → Fin n) (S : Finset (Fin n)) :
    mixedRowRelations c S ⊆ rowRelations c := by
  rintro _ ⟨t, _, rfl⟩
  exact ⟨t, rfl⟩

lemma rowRelator_mem_coefficient_closure (c : Fin n → Fin 100 → Fin n)
    (S : Finset (Fin n)) {t : Fin n} (ht : rowColumns c t ⊆ S) :
    rowRelator c t ∈ Subgroup.closure (FreeGroup.of '' (S : Set (Fin n))) := by
  apply Subgroup.list_prod_mem
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact Subgroup.subset_closure ⟨c t i, ht ((mem_rowColumns c t (c t i)).mpr ⟨i, rfl⟩), rfl⟩

lemma omitted_row_coefficient_word (c : Fin n → Fin 100 → Fin n)
    (S : Finset (Fin n)) (w : FreeGroup (Fin n))
    (hw : w ∈ rowRelations c) (hnot : w ∉ mixedRowRelations c S) :
    w ∈ Subgroup.closure (FreeGroup.of '' (S : Set (Fin n))) := by
  classical
  obtain ⟨t, rfl⟩ := hw
  apply rowRelator_mem_coefficient_closure c S
  by_contra ht
  exact hnot ⟨t, ht, rfl⟩

lemma normalClosure_relative_rowRelations_eq_mixed (c : Fin n → Fin 100 → Fin n)
    (S : Finset (Fin n)) :
    Subgroup.normalClosure (relativeRelations (rowRelations c) (S : Set (Fin n))) =
      Subgroup.normalClosure
        (splitWord (rowRelations c) (S : Set (Fin n)) '' mixedRowRelations c S) := by
  have hset : {w | w ∈ rowRelations c ∧ w ∈ mixedRowRelations c S} =
      mixedRowRelations c S := by
    ext w
    exact ⟨And.right, fun hw => ⟨mixedRowRelations_subset c S hw, hw⟩⟩
  have h := normalClosure_relativeRelations_eq_kept (rowRelations c) (S : Set (Fin n))
    (fun w => w ∈ mixedRowRelations c S) (omitted_row_coefficient_word c S)
  simpa only [hset] using h

/-- Section 7's relative presentation, with every entirely-coefficient row
removed. -/
noncomputable def rowRelativePresentationEquiv (c : Fin n → Fin 100 → Fin n)
    (S : Finset (Fin n)) :
    PresentedGroup (rowRelations c) ≃*
      (relativeFreeProduct (rowRelations c) (S : Set (Fin n)) ⧸
        Subgroup.normalClosure
          (splitWord (rowRelations c) (S : Set (Fin n)) '' mixedRowRelations c S)) :=
  (relativePresentationEquiv (rowRelations c) (S : Set (Fin n))).trans
    (QuotientGroup.quotientMulEquivOfEq (normalClosure_relative_rowRelations_eq_mixed c S))

/-- The coefficient map of the mixed relative presentation is injective. -/
theorem row_relative_coefficient_injective (c : Fin n → Fin 100 → Fin n)
    (S : Finset (Fin n)) : Function.Injective
    (fun h : coefficientGroup (rowRelations c) (S : Set (Fin n)) =>
      QuotientGroup.mk' (Subgroup.normalClosure
        (splitWord (rowRelations c) (S : Set (Fin n)) '' mixedRowRelations c S))
          (Monoid.Coprod.inl h)) := by
  exact relative_coefficient_injective_of_subset (rowRelations c) (S : Set (Fin n))
    (mixedRowRelations c S) (mixedRowRelations_subset c S)

end Submission.Lib.FixedPriceRankInfrastructure
