import Submission.P2M.Context_f48ab2b826f943ed89f24789e94c7785
import Submission.Theorems.Thm_Geometry_Equichordal_affine_source_isCoveringMapOn
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_chart
import Submission.Theorems.Thm_Geometry_Equichordal_cartesian_projective_affine_fiber_ncard_two
                                                                      
                                                                          
                                                                                    

open Geometry.Equichordal Set Topology

theorem _root_.P2M_Sol_d4feb8f9280347f1b3865d00f398c8af.solution (b : ℂ) :
    IsLocalHomeomorphOn
      (fun a : CartesianProjectiveArrow b => a.val.1)
      {a | ∃ p : ℂ × ℂ, a.val.1 = affineToCP2 p ∧
        affineDiscriminant b p ≠ 0} := by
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
      ((fun a : CartesianProjectiveArrow b => a.val.1) ∘ F)
      {w | affineDiscriminant b w.val.1 ≠ 0} :=
    he.isLocalHomeomorph.isLocalHomeomorphOn.comp
      (affine_source_isCoveringMapOn b).isLocalHomeomorphOn
      (fun _ _ => mem_univ _)
  have H := hcomp.of_comp_right hF.isLocalHomeomorph.isLocalHomeomorphOn
  apply H.mono
  rintro a ⟨p, hap, hp⟩
  have harrow : CartesianProjectiveRelation b (affineToCP2 p) a.val.2 := by
    rw [← hap]
    exact a.property
  have htargets := (cartesian_projective_affine_fiber_ncard_two b p hp).1
  obtain ⟨q, hq, haq⟩ := htargets.le harrow
  have hpq : a.val = (affineToCP2 p, affineToCP2 q) := Prod.ext hap haq.symm
  exact ⟨⟨(p, q), hq⟩, hp, Subtype.ext hpq.symm⟩

