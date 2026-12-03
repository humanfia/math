import Submission.Lib.HS304SimplicialFibreGeometry.StratumHomotopy

set_option autoImplicit false

namespace Submission.Obl.hs304_semialgebraic_generic_simplicial_product

open Set Convexity
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

/-- Every coefficient-face interior is preconnected, including the empty
face. Nonempty faces use the accepted straight contraction. -/
theorem preconnected_coefficientFaceInterior {I : Type} [Fintype I] (s : Finset I) :
    PreconnectedSpace (FaceInterior s) := by
  classical
  by_cases h : Nonempty (FaceInterior s)
  · let : ContractibleSpace (FaceInterior s) :=
      Submission.Lib.HS304SimplicialFibreGeometry.SimplicialTrivialization.faceInterior_contractible
        (Classical.choice h)
    infer_instance
  · let : IsEmpty (FaceInterior s) := not_nonempty_iff.mp h
    infer_instance

/-- The open face with the specified support, in the actual realization. -/
def coefficientOpenFace {I : Type} (K : PreAbstractSimplicialComplex I)
    (s : Finset I) : Set (realization K) := {x | x.val.weights.support = s}

theorem isPreconnected_coefficientOpenFace {I : Type} [Fintype I]
    (K : PreAbstractSimplicialComplex I) (s : Finset I) :
    IsPreconnected (coefficientOpenFace K s) := by
  classical
  by_cases hs : s ∈ K.faces
  · let : PreconnectedSpace (FaceInterior s) := preconnected_coefficientFaceInterior s
    let f : FaceInterior s → realization K := fun x => ⟨x.val, by
      change x.val.weights.support ∈ K.faces
      rw [x.property]
      exact hs⟩
    have hf : Continuous f := continuous_subtype_val.subtype_mk _
    have heq : Set.range f = coefficientOpenFace K s := by
      ext x
      constructor
      · rintro ⟨y, rfl⟩
        exact y.property
      · intro hx
        exact ⟨⟨x.val, hx⟩, rfl⟩
    rw [← heq]
    exact isPreconnected_range hf
  · have heq : coefficientOpenFace K s = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      apply hs
      exact hx ▸ x.property
    rw [heq]
    exact isPreconnected_empty

end

end Submission.Obl.hs304_semialgebraic_generic_simplicial_product
