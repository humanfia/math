import Submission.P2M.Context_6be55d3b42f74a9c8a86a7a056212198
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_iff_homogeneous
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_fiber_ncard_two
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_finite_isotropic_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_infinite_pair_iff
                                       
                               
                                                                          
                                                                             
                                                                                  
                                                                                    
                                                                                     
                                                                                

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_ec954a37334848808a52737cbf994565.solution (b : ℂ) (p : Fin 3 → ℂ) (hp : p ≠ 0)
    (hc : ¬ (p 0 = b * p 2 ∧ p 1 = 0))
    (hi : ¬ (p 2 = 0 ∧ p 0 ^ 2 + p 1 ^ 2 = 0)) :
    {q : CP2 | CartesianProjectiveRelation b (projectivizeVector 2 p hp) q}.Finite ∧
    ({q : CP2 | CartesianProjectiveRelation b (projectivizeVector 2 p hp) q}.ncard = 2 ↔
      p 2 ≠ 0 ∧ (p 0 - b * p 2) ^ 2 + p 1 ^ 2 ≠ 0) ∧
    ({q : CP2 | CartesianProjectiveRelation b (projectivizeVector 2 p hp) q}.ncard = 1 ↔
      p 2 = 0 ∨ (p 0 - b * p 2) ^ 2 + p 1 ^ 2 = 0) := by
  by_cases hz : p 2 = 0
  · have hnorm : p 0 ^ 2 + p 1 ^ 2 ≠ 0 := fun h => hi ⟨hz,h⟩
    have heq : {q : CP2 | CartesianProjectiveRelation b (projectivizeVector 2 p hp) q} =
        {projectivizeVector 2 p hp} := by
      ext q
      obtain ⟨⟨v,hv⟩,rfl⟩ := (complexProjective_homogeneous_coordinates 2).2.1 q
      change CartesianProjectiveRelation b (projectivizeVector 2 p hp)
        (projectivizeVector 2 v hv) ↔ projectivizeVector 2 v hv = projectivizeVector 2 p hp
      rw [cartesian_projective_iff_homogeneous]
      constructor
      · intro h
        have hv2 : v 2 = 0 := by
          have hpv : (p 0 ^ 2 + p 1 ^ 2) * v 2 ^ 2 = 0 := by
            have hh := h.1
            dsimp [cartesianCircleForm] at hh
            rw [hz] at hh
            linear_combination hh
          exact sq_eq_zero_iff.mp ((mul_eq_zero.mp hpv).resolve_left hnorm)
        have hs := (cartesian_homogeneous_infinite_pair_iff b p v hp hv hz hv2).mp h
        exact (((complexProjective_homogeneous_coordinates 2).2.2 p v hp hv).mpr hs).symm
      · intro he
        obtain ⟨c,hc,hcv⟩ :=
          ((complexProjective_homogeneous_coordinates 2).2.2 p v hp hv).mp he.symm
        have hv2 : v 2 = 0 := by simp [hcv,hz]
        exact (cartesian_homogeneous_infinite_pair_iff b p v hp hv hz hv2).mpr ⟨c,hc,hcv⟩
    simp [heq,hz]
  · by_cases hD : (p 0 - b * p 2) ^ 2 + p 1 ^ 2 = 0
    · let w : Fin 3 → ℂ := ![p 0 - b * p 2,p 1,0]
      have hw : w ≠ 0 := by
        intro h
        apply hc
        have h0 := congrFun h 0
        have h1 := congrFun h 1
        exact ⟨sub_eq_zero.mp h0,h1⟩
      have heq : {q : CP2 | CartesianProjectiveRelation b (projectivizeVector 2 p hp) q} =
          {projectivizeVector 2 w hw} := by
        ext q
        obtain ⟨⟨v,hv⟩,rfl⟩ := (complexProjective_homogeneous_coordinates 2).2.1 q
        change CartesianProjectiveRelation b (projectivizeVector 2 p hp)
          (projectivizeVector 2 v hv) ↔ projectivizeVector 2 v hv = projectivizeVector 2 w hw
        rw [cartesian_projective_iff_homogeneous,
          cartesian_homogeneous_finite_isotropic_fiber b p v hz hv hD hc]
        exact (((complexProjective_homogeneous_coordinates 2).2.2 w v hw hv).symm).trans eq_comm
      simp [heq,hD]
    · have hd : (p 0 / p 2 - b) ^ 2 + (p 1 / p 2) ^ 2 ≠ 0 := by
        intro hh
        apply hD
        field_simp [hz] at hh
        linear_combination hh
      have hchart := (cartesian_projective_affine_chart b).2.1 p hp hz
      obtain ⟨-,hfin,hcard⟩ := cartesian_projective_affine_fiber_ncard_two b
        (p 0 / p 2,p 1 / p 2) hd
      rw [hchart]
      exact ⟨hfin,by simp [hcard,hz,hD],by simp [hcard,hz,hD]⟩

