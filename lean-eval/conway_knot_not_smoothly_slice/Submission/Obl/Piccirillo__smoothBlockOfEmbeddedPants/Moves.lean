import Submission.Lib.MarkedHandles
import Submission.Lib.PolygonRounding.RoundFamily

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants

open Set Function LeanEval.KnotTheory Submission.Lib.MarkedHandles

/-- The endpoint moves the image of one parameter set to another and fixes the
prescribed closed obstacle. No parametrization of the moving arc is required. -/
def Moves {X : Type*} (f : X → R3) (Q : Set R3) (S T : Set X) : Prop :=
  ∃ H : TopAmbientIsotopy, EqOn (H.H 1) id Q ∧ H.H 1 '' (f '' S) = f '' T

theorem Moves.refl {X : Type*} (f : X → R3) (Q : Set R3) (S : Set X) : Moves f Q S S :=
  ⟨Submission.Lib.PolygonRounding.identityIsotopy,fun _ _ => rfl,image_id _⟩

theorem Moves.symm {X : Type*} {f : X → R3} {Q S T} (h : Moves f Q S T) : Moves f Q T S := by
  obtain ⟨H,hQ,e⟩ := h
  refine ⟨invIsotopy H,fun x hx => ?_,invIsotopy_image H e⟩
  change H.Hinv 1 x = x
  simpa [hQ hx] using H.inv_left 1 x

theorem Moves.trans {X : Type*} {f : X → R3} {Q S T U} (h : Moves f Q S T)
    (k : Moves f Q T U) : Moves f Q S U := by
  obtain ⟨H,hQ,e⟩ := h
  obtain ⟨G,gQ,d⟩ := k
  refine ⟨compIsotopy G H,fun x hx => (congrArg (G.H 1) (hQ hx)).trans (gQ hx),?_⟩
  change (G.H 1 ∘ H.H 1) '' _ = _
  rw [image_comp,e,d]

theorem Moves.frame {X : Type*} {f : X → R3} {Q S T U}
    (h : Moves f (Q ∪ f '' U) S T) : Moves f Q (S ∪ U) (T ∪ U) := by
  obtain ⟨H,hQ,e⟩ := h
  refine ⟨H,hQ.mono subset_union_left,?_⟩
  rw [image_union,image_union,image_union,e,(hQ.mono subset_union_right).image_eq_self]

end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants
