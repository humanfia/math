/-
Adapted from: here:o002

Original graphing infrastructure developed in this workspace.
-/

import Submission.Lib.GraphingTools.Enumeration

/-! Splitting maps in an action's orbit relation according to displacement. -/

namespace Submission.Lib.GraphingTools

open MeasureTheory Set

namespace GraphingOps

variable {Γ X : Type*} [Group Γ] [Countable Γ]
  [MeasurableSpace X] [MeasurableEq X] [MulAction Γ X] {μ : Measure X}

/-- Refine a graphing inside an orbit relation to restrictions of translations.
The partition uses first occurrences, so no freeness assumption is needed. -/
theorem exists_translation_refinement (hμ : FixedPrice.IsPMPAction Γ μ)
    (E : FixedPrice.Graphing μ) (hE : FixedPrice.Graphing.IsSubOrbit Γ E) :
    ∃ F : FixedPrice.Graphing μ,
      (∀ x y, FixedPrice.Graphing.Step F x y ↔ FixedPrice.Graphing.Step E x y) ∧
      FixedPrice.Graphing.cost F = FixedPrice.Graphing.cost E ∧
      ∀ i, ∃ g : Γ, ∀ x ∈ (F i).dom, (F i).toFun x = g • x := by
  obtain ⟨g, hg⟩ := exists_surjective_nat Γ
  let D : ℕ → ℕ → Set X := fun i k => {x | (E i).toFun x = g k • x}
  have hD : ∀ i k, MeasurableSet (D i k) := fun i k =>
    measurableSet_eq_fun (Partial.measurable (E i)) (hμ (g k)).measurable
  let s : ℕ → ℕ → Set X := fun i => disjointed (D i)
  have hs : ∀ i k, MeasurableSet (s i k) := fun i k => MeasurableSet.disjointed (hD i) k
  have hdisj : ∀ i, Pairwise (fun k l => Disjoint (s i k) (s i l)) :=
    fun i => disjoint_disjointed (D i)
  have hcover : ∀ i, (E i).dom ⊆ ⋃ k, s i k := by
    intro i x hx
    change x ∈ ⋃ k, disjointed (D i) k
    rw [iUnion_disjointed]
    obtain ⟨a, ha⟩ := hE i x hx
    obtain ⟨k, rfl⟩ := hg a
    exact mem_iUnion.mpr ⟨k, ha.symm⟩
  refine ⟨Families.split E s hs, Families.step_split E s hs hcover,
    Families.cost_split E s hs hdisj hcover, ?_⟩
  intro n
  apply Families.forall_ofCountable
    (E := fun p : ℕ × ℕ => Partial.restrict (E p.1) (s p.1 p.2) (hs p.1 p.2))
    (P := fun φ => ∃ a : Γ, ∀ x ∈ φ.dom, φ.toFun x = a • x)
  · rintro ⟨i, k⟩
    refine ⟨g k, ?_⟩
    intro x hx
    exact disjointed_subset (D i) k hx.2
  · exact ⟨1, fun x hx => False.elim hx⟩

end GraphingOps

end Submission.Lib.GraphingTools
