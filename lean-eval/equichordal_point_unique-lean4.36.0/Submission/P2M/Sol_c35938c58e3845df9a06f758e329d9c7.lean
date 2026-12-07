import Submission.P2M.Context_58ab998be0be4f17aa41e914ec366ec4
import Submission.Theorems.Thm_Geometry_Equichordal_affine_target_covering_and_isotropic_fiber
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
                                                                                   
                                                                          

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_c35938c58e3845df9a06f758e329d9c7.solution (b : ℂ) :
    IsLocalHomeomorphOn
      (fun a : CartesianProjectiveArrow b => a.val.2)
      {a | ∃ p q : ℂ × ℂ, a.val = (affineToCP2 p, affineToCP2 q) ∧
        affineDiscriminant (-b) q ≠ 0} := by
  obtain ⟨he, -, hrel⟩ := cartesian_projective_affine_chart b
  let F : affineCartesianSet b → CartesianProjectiveArrow b := fun w =>
    ⟨(affineToCP2 w.val.1, affineToCP2 w.val.2), (hrel _ _).mpr w.property⟩
  have hF : IsOpenEmbedding F := by
    refine ⟨(he.prodMap he).isEmbedding.restrict (s := affineCartesianSet b)
      (t := {pq : CP2 × CP2 | CartesianProjectiveRelation b pq.1 pq.2})
      (fun w hw => (hrel _ _).mpr hw), ?_⟩
    have hrange : range F =
        (Subtype.val : CartesianProjectiveArrow b → CP2 × CP2) ⁻¹'
          range (Prod.map affineToCP2 affineToCP2) := by
      ext a
      constructor
      · rintro ⟨w, rfl⟩
        exact ⟨w.val, rfl⟩
      · rintro ⟨w, hw⟩
        have hh : CartesianAffineRelation b w.1 w.2 := by
          apply (hrel _ _).mp
          have hh := a.property
          change CartesianProjectiveRelation b a.val.1 a.val.2 at hh
          rw [← hw] at hh
          exact hh
        exact ⟨⟨w, hh⟩, Subtype.ext hw⟩
    rw [hrange]
    exact (he.prodMap he).isOpen_range.preimage continuous_subtype_val
  have hcomp : IsLocalHomeomorphOn
      ((fun a : CartesianProjectiveArrow b => a.val.2) ∘ F)
      {w | affineDiscriminant (-b) w.val.2 ≠ 0} :=
    he.isLocalHomeomorph.isLocalHomeomorphOn.comp
      (affine_target_covering_and_isotropic_fiber b).1.isLocalHomeomorphOn
      (fun _ _ => mem_univ _)
  have H := hcomp.of_comp_right hF.isLocalHomeomorph.isLocalHomeomorphOn
  apply H.mono
  rintro a ⟨p, q, hpq, hq⟩
  have hp : CartesianAffineRelation b p q := by
    apply (hrel _ _).mp
    have hh := a.property
    change CartesianProjectiveRelation b a.val.1 a.val.2 at hh
    rw [hpq] at hh
    exact hh
  exact ⟨⟨(p, q), hp⟩, hq, Subtype.ext hpq.symm⟩

