import Submission.Lib.PolygonRibbon
import Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL.Walk

namespace Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap

open LeanEval.KnotTheory Set Function
open Submission.Obl.Piccirillo__mapTriangleMoveThroughFinitePL
open Submission.Lib.PolygonRibbon

/-- Traverse both closed lists, adding connecting edges between their start points. -/
private theorem joint_walk (P Q : PLKnot) : ∃ W : PLKnot, P.image ∪ Q.image ⊆ W.image := by
  let p := P.vertices.headD 0
  let q := Q.vertices.headD 0
  let v := P.vertices ++ ([p] ++ (Q.vertices ++ [q]))
  let W : PLKnot := ⟨v, by
    have h := P.three_le
    simp only [v, List.length_append, List.length_singleton]
    omega⟩
  refine ⟨W, ?_⟩
  rw [image_eq_trace W]
  change _ ⊆ trace (P.vertices ++ ([p] ++ (Q.vertices ++ [q]))) _
  rw [trace_append P.vertices, trace_append [p], trace_append Q.vertices]
  rintro x (hx | hx)
  · exact Or.inl ((image_eq_trace P) ▸ hx)
  · exact Or.inr (Or.inr (Or.inl ((image_eq_trace Q) ▸ hx)))

/-- The containing walk may have self-intersections. Only its set of points will be used. -/
private theorem enclosing_walk (L : Set PLKnot) (hL : L.Finite) :
    ∃ W : PLKnot, ∀ P ∈ L, P.image ⊆ W.image := by
  induction L, hL using Set.Finite.induction_on with
  | empty =>
    exact ⟨⟨[0, 0, 0], by decide⟩, fun _ h => h.elim⟩
  | @insert P L hP hL ih =>
    obtain ⟨Q, hQ⟩ := ih
    obtain ⟨W, hW⟩ := joint_walk P Q
    refine ⟨W, ?_⟩
    rintro R (rfl | hR)
    · exact subset_union_left.trans hW
    · exact (hQ R hR).trans (subset_union_right.trans hW)

/-- A single short translation embeds the closed strips of a whole finite link
simultaneously. Simplicity is unnecessary for this assertion about their union. -/
theorem exists_link_translation_strip (L : Set PLKnot) (hL : L.Finite) :
    ∃ v : R3, v ≠ 0 ∧ Injective (fun z : (⋃ P ∈ L, P.image) × unitInterval =>
      z.1.val + z.2.val • v) := by
  obtain ⟨W, hW⟩ := enclosing_walk L hL
  obtain ⟨v, hv, hi⟩ := exists_injective_translation_strip W
  have sub : (⋃ P ∈ L, P.image) ⊆ W.image := iUnion₂_subset hW
  refine ⟨v, hv, ?_⟩
  rintro ⟨x, t⟩ ⟨y, u⟩ he
  have e := hi (a₁ := (⟨x.val, sub x.property⟩, t)) (a₂ := (⟨y.val, sub y.property⟩, u)) he
  exact Prod.ext (Subtype.ext (congrArg (fun z : W.image × unitInterval => z.1.val) e))
    (congrArg (fun z : W.image × unitInterval => z.2) e)

end Submission.Obl.Piccirillo__triangleMovesOfFinitePLLinkMap
