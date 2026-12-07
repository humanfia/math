import Submission.P2M.Context_e2a947123b7f475aba9f036b7411ecff
import Submission.Definitions.Def_Geometry_Equichordal_CenteredEndpointMap
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_isometry_equivariance
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_neg_equivariance
import Submission.Theorems.Thm_Geometry_Equichordal_complexEndpointFlip_real_compatibility
                                                               
                                                                           
                                                                             
                                                                               

open LeanEval.Geometry.Equichordal Geometry.Equichordal

theorem _root_.P2M_Sol_e23176ff95de4a29ab6fe33950557718.solution (O : Plane) :
    (∀ X : Plane, centeredEndpointMap O (centeredEndpointMap O X) =
      endpointFlip (-O) (endpointFlip O X)) ∧
    (∀ z : AffinePoint, complexCenteredEndpointMap O (complexCenteredEndpointMap O z) =
      complexEndpointFlip (-O) (complexEndpointFlip O z)) ∧
    (∀ X ∈ flipDomain O, complexCenteredEndpointMap O (complexifyPoint X) =
      complexifyPoint (centeredEndpointMap O X)) := by
  have hreal (X : Plane) : endpointFlip O (-X) = -endpointFlip (-O) X := by
    simpa using (endpointFlip_isometry_equivariance
      (LinearIsometryEquiv.neg ℝ : Plane ≃ₗᵢ[ℝ] Plane).toLinearIsometry (-O) X).2
  have hcomplex (z : AffinePoint) : complexEndpointFlip O (-z) =
      -complexEndpointFlip (-O) z := by
    simpa only [neg_neg] using (complexEndpointFlip_neg_equivariance (-O) z).2.1
  refine ⟨?_, ?_, ?_⟩
  · intro X
    simp only [centeredEndpointMap, hreal, neg_neg]
  · intro z
    simp only [complexCenteredEndpointMap, hcomplex, neg_neg]
  · intro X hX
    simp only [complexCenteredEndpointMap, centeredEndpointMap,
      (complexEndpointFlip_real_compatibility hX).2]
    ext <;> simp [complexifyPoint]

