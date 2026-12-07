import Submission.P2M.Context_757308fbce2f4da980fa80c30c9785de
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_homeomorph_of_invariant
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_involution_geometry
import Submission.Theorems.Thm_Geometry_Equichordal_centeredEndpointMap_square_and_complexification
                                                               
                                                                             
                                                                         
                                                                                        

open LeanEval.Geometry.Equichordal Geometry.Equichordal Set

theorem _root_.P2M_Sol_f61744ffe6b847618e7c76c2563dead3.solution {O : Plane} {C : Set Plane}
    (hC : C ⊆ flipDomain O) (hflip : MapsTo (endpointFlip O) C C)
    (hneg : MapsTo (fun X : Plane => -X) C C) :
    ∃ U : C ≃ₜ C,
      (∀ p : C, (U p : Plane) = centeredEndpointMap O p) ∧
      (∀ p : C, (U.symm p : Plane) = endpointFlip O (-(p : Plane))) ∧
      (∀ p : C, (U (U p) : Plane) = endpointFlip (-O) (endpointFlip O p)) := by
  obtain ⟨F, hF⟩ := endpointFlip_homeomorph_of_invariant hC hflip
  let N : C ≃ₜ C := {
    toFun := fun p => ⟨-(p : Plane), hneg p.property⟩
    invFun := fun p => ⟨-(p : Plane), hneg p.property⟩
    left_inv := fun p => Subtype.ext (neg_neg (p : Plane))
    right_inv := fun p => Subtype.ext (neg_neg (p : Plane))
    continuous_toFun := continuous_subtype_val.neg.subtype_mk _
    continuous_invFun := continuous_subtype_val.neg.subtype_mk _ }
  have hFsymm (p : C) : (F.symm p : Plane) = endpointFlip O p := by
    have hi := (endpointFlip_involution_geometry (hC (F.symm p).property)).2.2
    have h := congrArg (endpointFlip O) (hF (F.symm p))
    simpa only [F.apply_symm_apply, hi] using h.symm
  let U := F.trans N
  have he (p : C) : (U p : Plane) = centeredEndpointMap O p := by
    change -(F p : Plane) = -endpointFlip O p
    rw [hF]
  refine ⟨U, he, ?_, ?_⟩
  · intro p
    change (F.symm (N.symm p) : Plane) = endpointFlip O (-(p : Plane))
    rw [hFsymm]
    rfl
  · intro p
    rw [he, he]
    exact (centeredEndpointMap_square_and_complexification O).1 p

