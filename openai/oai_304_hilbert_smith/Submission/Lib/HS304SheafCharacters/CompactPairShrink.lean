-- Adapted from: here:o004
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Sets.Opens

/-!
# Shrinking two neighborhoods with prescribed overlap

If the intersection of two compact sets lies in an open set, their given
neighborhoods can be shrunk so that their entire overlap lies there.
This permits gluing sections that agree near the compact intersection.
-/

namespace Submission.Lib.HS304SheafCharacters

open Set TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [T2Space X]

/-- Shrink neighborhoods of two compact sets until the overlap lies in a
prescribed open neighborhood of their intersection. -/
theorem compact_pair_shrink (C D : Set X) (hC : IsCompact C) (hD : IsCompact D)
    (U V O : Opens X) (hCU : C ⊆ U) (hDV : D ⊆ V) (hCD : C ∩ D ⊆ O) :
    ∃ U' V' : Opens X, U' ≤ U ∧ V' ≤ V ∧ C ⊆ U' ∧ D ⊆ V' ∧ U' ⊓ V' ≤ O := by
  classical
  have hd : Disjoint (C \ (O : Set X)) (D \ (O : Set X)) :=
    disjoint_left.mpr (fun _ hx hy => hx.2 (hCD ⟨hx.1, hy.1⟩))
  obtain ⟨P, Q, hP, hQ, hCP, hDQ, hPQ⟩ :=
    SeparatedNhds.of_isCompact_isCompact (hC.diff O.isOpen) (hD.diff O.isOpen) hd
  refine ⟨⟨(U : Set X) ∩ ((O : Set X) ∪ P), U.isOpen.inter (O.isOpen.union hP)⟩,
    ⟨(V : Set X) ∩ ((O : Set X) ∪ Q), V.isOpen.inter (O.isOpen.union hQ)⟩,
    inter_subset_left, inter_subset_left, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hCU hx, ?_⟩
    by_cases hxo : x ∈ O
    · exact Or.inl hxo
    · exact Or.inr (hCP ⟨hx, hxo⟩)
  · intro x hx
    refine ⟨hDV hx, ?_⟩
    by_cases hxo : x ∈ O
    · exact Or.inl hxo
    · exact Or.inr (hDQ ⟨hx, hxo⟩)
  · rintro x ⟨hx, hy⟩
    rcases hx.2 with hxo | hxp
    · exact hxo
    rcases hy.2 with hxo | hxq
    · exact hxo
    exact False.elim (disjoint_left.mp hPQ hxp hxq)

end Submission.Lib.HS304SheafCharacters
