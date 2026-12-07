-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/FrontierCylinder.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Pyramid

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab

open Set LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion

abbrev Space := ModelPlane × ℝ

/-- A homeomorphism preserving every horizontal layer restricts to a planar
homeomorphism with the same finite-affine property. -/
theorem planar_restriction (G : Space ≃ₜ Space) (hG : AffineCharts G)
    (hz : ∀ p : Space, (G p).2 = p.2) (a : ℝ) :
    ∃ F : ModelPlane ≃ₜ ModelPlane, AffineCharts F ∧ ∀ u, G (u,a) = (F u,a) := by
  let i (u : ModelPlane) := (u,a)
  have hi : Continuous i := continuous_id.prodMk continuous_const
  have hf : Formulas i := Formulas.id.pair (Formulas.const a)
  have hzi (p : Space) : (G.symm p).2 = p.2 := by
    simpa only [G.apply_symm_apply] using (hz (G.symm p)).symm
  let F : ModelPlane ≃ₜ ModelPlane := {
    toFun := fun u => (G (i u)).1
    invFun := fun u => (G.symm (i u)).1
    left_inv := fun u => by
      change (G.symm ((G (u,a)).1,a)).1 = u
      rw [show ((G (u,a)).1,a) = G (u,a) from Prod.ext rfl (hz (u,a)).symm,G.symm_apply_apply]
    right_inv := fun u => by
      change (G ((G.symm (u,a)).1,a)).1 = u
      rw [show ((G.symm (u,a)).1,a) = G.symm (u,a) from Prod.ext rfl (hzi (u,a)).symm,G.apply_symm_apply]
    continuous_toFun := continuous_fst.comp (G.continuous.comp hi)
    continuous_invFun := continuous_fst.comp (G.symm.continuous.comp hi) }
  exact ⟨F,⟨(hG.forward.comp hf).fst,(hG.backward.comp hf).fst⟩,fun u => Prod.ext rfl (hz (u,a))⟩

/-- Make an ambient identification fix its entire bottom plane, retaining its
values on all vertical lines whose base points were already fixed there. -/
theorem fix_bottom_plane (G : Space ≃ₜ Space) (hG : AffineCharts G)
    (hz : ∀ p : Space, (G p).2 = p.2) (a : ℝ) :
    ∃ F : Space ≃ₜ Space, AffineCharts F ∧ (∀ p, (F p).2 = p.2) ∧ (∀ u, F (u,a) = (u,a)) ∧
      ∀ u, G (u,a) = (u,a) → ∀ t : ℝ, F (u,t) = G (u,t) := by
  obtain ⟨f,hf,h⟩ := planar_restriction G hG hz a
  let lift := f.symm.prodCongr (Homeomorph.refl ℝ)
  refine ⟨lift.trans G,hf.symm.prodId.trans hG,fun p => hz (lift p),fun u => ?_,fun u hu t => ?_⟩
  · change G (f.symm u,a) = (u,a)
    rw [h,f.apply_symm_apply]
  · change G (f.symm u,t) = G (u,t)
    have he : f u = u := congrArg Prod.fst ((h u).symm.trans hu)
    rw [f.symm_apply_eq.mpr he.symm]

/-- If a closed solid's frontier is a vertical cylinder throughout a slab,
each vertical segment either lies in the solid or misses it entirely. -/
theorem membership_of_cylindrical_frontier {P : Set Space} (hc : IsClosed P)
    {a b : ℝ} (hab : a ≤ b) (hf : ∀ u t, t ∈ Icc a b →
      ((u,t) ∈ frontier P ↔ (u,a) ∈ frontier P)) :
    ∀ u t, t ∈ Icc a b → ((u,t) ∈ P ↔ (u,a) ∈ P) := by
  intro u t ht
  by_cases hfr : (u,a) ∈ frontier P
  · exact iff_of_true (hc.frontier_subset ((hf _ _ ht).mpr hfr)) (hc.frontier_subset hfr)
  let S := (fun z : ℝ => (u,z)) '' Icc a b
  have hS : IsPreconnected S := isPreconnected_Icc.image _ (continuous_const.prodMk continuous_id).continuousOn
  have hsub : S ⊆ interior P ∪ Pᶜ := by
    rintro _ ⟨z,hz,rfl⟩
    by_cases hp : (u,z) ∈ P
    · exact Or.inl (by by_contra hn; exact hfr ((hf u z hz).mp ⟨subset_closure hp,hn⟩))
    · exact Or.inr hp
  have hD : Disjoint (interior P) Pᶜ := disjoint_compl_right.mono_left interior_subset
  have hma : (u,a) ∈ S := ⟨a,left_mem_Icc.mpr hab,rfl⟩
  have hmt : (u,t) ∈ S := ⟨t,ht,rfl⟩
  rcases hS.subset_or_subset isOpen_interior hc.isOpen_compl hD hsub with hin | hout
  · exact iff_of_true (interior_subset (hin hmt)) (interior_subset (hin hma))
  · exact iff_of_false (hout hmt) (hout hma)

/-- A level-preserving PL chart of the side frontier that fixes the bottom
plane gives exact solid coordinates at every level in the slab. -/
theorem solid_of_frontier_cylinder {P : Set Space} (hc : IsClosed P)
    (G : Space ≃ₜ Space) (hb : ∀ u, G (u,0) = (u,0)) {a : ℝ} (ha : 0 ≤ a)
    (hside : ∀ u t, t ∈ Icc 0 a → (G (u,t) ∈ frontier P ↔ (u,0) ∈ frontier P)) :
    ∀ u t, t ∈ Icc 0 a → (G (u,t) ∈ P ↔ (u,0) ∈ P) := by
  let Q := G ⁻¹' P
  have hQ : IsClosed Q := hc.preimage G.continuous
  have hfr : frontier Q = G ⁻¹' frontier P := (G.preimage_frontier P).symm
  intro u t ht
  have h := membership_of_cylindrical_frontier hQ ha (fun v z hz => by
    rw [hfr]
    change G (v,z) ∈ frontier P ↔ G (v,0) ∈ frontier P
    rw [hb]
    exact hside v z hz) u t ht
  change G (u,t) ∈ P ↔ G (u,0) ∈ P at h
  rwa [hb] at h

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slab
