import Submission.P2M.Context_833c4acb253d4465bdd2f27190f86698
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_affine_analytic_atlas
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_iff_homogeneous
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_homogeneous_iff_affine
import Submission.Theorems.Thm_Geometry_Equichordal_complexProjective_homogeneous_coordinates
                                                                                
                                                                             
                                                                         
                                                                                  

open Geometry.Equichordal Topology Set

theorem _root_.P2M_Sol_481616a5deff48039d61f68aa9ed9cf7.solution (b : ℂ) :
    IsOpenEmbedding affineToCP2 ∧
    (∀ (p : Fin 3 → ℂ) (hp : p ≠ 0), p 2 ≠ 0 →
      projectivizeVector 2 p hp = affineToCP2 (p 0 / p 2, p 1 / p 2)) ∧
    (∀ p q : ℂ × ℂ,
      CartesianProjectiveRelation b (affineToCP2 p) (affineToCP2 q) ↔
        CartesianAffineRelation b p q) := by
  obtain ⟨e, he, -, -, -⟩ := complexProjective_affine_analytic_atlas 2
  constructor
  · have hmap : affineToCP2 = (e 2).symm ∘ (Homeomorph.finTwoArrow (X := ℂ)).symm := by
      funext p
      rw [Function.comp_apply, (he 2).2.2.2]
      have hvec : projectiveAffineInsert 2 2
          ((Homeomorph.finTwoArrow (X := ℂ)).symm p) = ![p.1,p.2,1] := by
        funext i
        fin_cases i <;> rfl
      unfold affineToCP2 projectiveAffinePoint
      simp only [hvec]
    rw [hmap]
    exact ((e 2).symm.isOpenEmbedding (he 2).2.1).comp
      (Homeomorph.finTwoArrow (X := ℂ)).symm.isOpenEmbedding
  · refine ⟨?_, ?_⟩
    · intro p hp hp2
      unfold affineToCP2
      apply ((complexProjective_homogeneous_coordinates 2).2.2 _ _ _ _).mpr
      refine ⟨(p 2)⁻¹, inv_ne_zero hp2, ?_⟩
      funext i
      fin_cases i <;> simp [div_eq_inv_mul, hp2]
    · intro p q
      rw [affineToCP2, affineToCP2, cartesian_projective_iff_homogeneous]
      simpa using cartesian_homogeneous_iff_affine b ![p.1,p.2,1] ![q.1,q.2,1]
        (by simp) (by simp)

