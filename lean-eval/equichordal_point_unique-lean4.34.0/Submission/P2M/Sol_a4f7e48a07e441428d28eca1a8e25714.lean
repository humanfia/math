import Submission.P2M.Context_13dbc39812104c1586171f06aa4962db
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_iff_homogeneous
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_infinite_target_iff
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_affine_fiber_ncard_two
import Mathlib.Tactic.LinearCombination
                                                                                  
                                                                          
                                                                             
                                                                                  
                                                                         
                                       

open Geometry.Equichordal Set

theorem _root_.P2M_Sol_a4f7e48a07e441428d28eca1a8e25714.solution (b : ℂ) (p : ℂ × ℂ)
    (hp : (p.1 - b) ^ 2 + p.2 ^ 2 ≠ 0) :
    {q : CP2 | CartesianProjectiveRelation b (affineToCP2 p) q} =
      affineToCP2 '' {q : ℂ × ℂ | CartesianAffineRelation b p q} ∧
    {q : CP2 | CartesianProjectiveRelation b (affineToCP2 p) q}.Finite ∧
    {q : CP2 | CartesianProjectiveRelation b (affineToCP2 p) q}.ncard = 2 := by
  obtain ⟨hemb, hdehom, haff⟩ := cartesian_projective_affine_chart b
  have heq : {q : CP2 | CartesianProjectiveRelation b (affineToCP2 p) q} =
      affineToCP2 '' {q : ℂ × ℂ | CartesianAffineRelation b p q} := by
    ext q
    constructor
    · intro h
      obtain ⟨⟨v,hv⟩,rfl⟩ := (complexProjective_homogeneous_coordinates 2).2.1 q
      have hvrel : CartesianHomogeneousEquationsOn b ![p.1,p.2,1] v :=
        (cartesian_projective_iff_homogeneous b _ v _ hv).mp h
      have hz : v 2 ≠ 0 := by
        intro hz
        obtain ⟨s,-,hsy,hsp⟩ :=
          (cartesian_homogeneous_infinite_target_iff b ![p.1,p.2,1] v (by simp) hv hz).mp hvrel
        have hs : (isotropicSign s)^2 = -1 := by
          cases s <;> simp [isotropicSign, Complex.I_sq]
        have hh : p.2 = isotropicSign s * (p.1-b) := by simpa using hsp
        apply hp
        rw [hh, mul_pow, hs]
        ring
      refine ⟨(v 0 / v 2, v 1 / v 2), ?_, (hdehom v hv hz).symm⟩
      apply (haff p _).mp
      rwa [← hdehom v hv hz]
    · rintro ⟨q,hq,rfl⟩
      exact (haff p q).mpr hq
  have hc := (cartesian_affine_fiber_ncard_two b).1 p hp
  have hf : {q : ℂ × ℂ | CartesianAffineRelation b p q}.Finite :=
    finite_of_ncard_pos (by rw [hc]; decide)
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]
    exact hf.image _
  · rw [heq, hemb.injective.injOn.ncard_image, hc]

