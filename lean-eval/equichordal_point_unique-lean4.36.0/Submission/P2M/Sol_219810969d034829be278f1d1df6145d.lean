import Submission.P2M.Context_6a1dadfefd7f4ae497813208b85bfea3
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_real_target_bound_selects_centeredEndpointMap
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_endpointFlip_boundary
import Submission.Theorems.Thm_Geometry_Equichordal_endpoint_flip_signed_parameters
import Submission.Theorems.Thm_Geometry_Equichordal_affine_parameter_inverse
import Submission.Definitions.Def_Geometry_Equichordal_GeneralizedConfig
                                                                                                       
                                                                          
                                                              
                                                                        
                                                                 
                                                             

open Geometry.Equichordal LeanEval.Geometry.Equichordal Set

theorem _root_.P2M_Sol_219810969d034829be278f1d1df6145d.solution (cfg : GeneralizedConfig) (p q : Plane)
    (hp : p ∈ frontier cfg.K) (hq : q ∈ frontier cfg.K) :
    CartesianProjectiveRelation (cfg.b : ℂ)
      (affineToCP2 (complexifyPoint p)) (affineToCP2 (complexifyPoint q)) ↔
        q = centeredEndpointMap (axisPoint cfg.b) p := by
  rw [(cartesian_projective_affine_chart (cfg.b : ℂ)).2.2]
  constructor
  · intro hrel
    have hbound := (endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_left hq).1.2
    have hneg : axisPoint (-cfg.b) = -axisPoint cfg.b := by
      ext i
      fin_cases i <;> simp [axisPoint]
    rw [hneg, sub_neg_eq_add] at hbound
    exact cartesian_affine_real_target_bound_selects_centeredEndpointMap cfg.b p q hbound hrel
  · rintro rfl
    have hd := (endpointFlip_boundary cfg.compact_K cfg.convex_K cfg.chord_right hp).1
    obtain ⟨w, hw, -⟩ := endpoint_flip_signed_parameters (axisPoint cfg.b) p
      (by simp [axisPoint]) hd
    have heq : affineRelationParam (cfg.b : ℂ) w =
        (complexifyPoint p, complexifyPoint (centeredEndpointMap (axisPoint cfg.b) p)) := by
      simpa [axisPoint, centeredEndpointMap] using hw.2
    have hmem := ((affine_parameter_inverse (cfg.b : ℂ)).1
      (w.1, (w.2 : ℂ)) w.2.ne_zero).1
    change CartesianAffineRelation (cfg.b : ℂ)
      (affineRelationParam (cfg.b : ℂ) w).1 (affineRelationParam (cfg.b : ℂ) w).2 at hmem
    rw [heq] at hmem
    exact hmem

