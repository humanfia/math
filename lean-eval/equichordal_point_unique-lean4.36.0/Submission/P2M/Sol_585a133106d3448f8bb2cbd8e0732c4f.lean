import Submission.P2M.Context_796082e6d970426fa50f056f7966391d
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_iff_homogeneous
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_exists_ramified_branch
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_reversal_iff
import Mathlib.Analysis.Analytic.Constructions
                                                                             
                                                                                  
                                                                                    
                                                                           

                                              

open Geometry.Equichordal Filter Topology

private theorem source_has_target (b : ℂ) (p : CP2) :
    ∃ q : CP2, CartesianProjectiveRelation b p q := by
  obtain ⟨⟨P,hP⟩,rfl⟩ := (complexProjective_homogeneous_coordinates 2).2.1 p
  obtain ⟨Q,hQ,hQ0,hrel⟩ := cartesian_projective_exists_ramified_branch b 0
    (fun _ => P) analyticAt_const hP
  refine ⟨projectivizeVector 2 (Q 0) hQ0,
    (cartesian_projective_iff_homogeneous b P (Q 0) hP hQ0).mpr ?_⟩
  exact hrel.self_of_nhds.2.2

theorem _root_.P2M_Sol_585a133106d3448f8bb2cbd8e0732c4f.solution (b : ℂ) :
    (∀ p : CP2, ∃ q : CP2, CartesianProjectiveRelation b p q) ∧
    (∀ q : CP2, ∃ p : CP2, CartesianProjectiveRelation b p q) := by
  refine ⟨source_has_target b, ?_⟩
  intro q
  obtain ⟨p,hp⟩ := source_has_target (-b) q
  obtain ⟨⟨P,hP⟩,rfl⟩ := (complexProjective_homogeneous_coordinates 2).2.1 p
  obtain ⟨⟨Q,hQ⟩,rfl⟩ := (complexProjective_homogeneous_coordinates 2).2.1 q
  refine ⟨projectivizeVector 2 P hP,
    (cartesian_projective_iff_homogeneous b P Q hP hQ).mpr ?_⟩
  have hh := (cartesian_projective_iff_homogeneous (-b) Q P hQ hP).mp hp
  simpa using (cartesian_homogeneous_reversal_iff (-b) Q P).mp hh

