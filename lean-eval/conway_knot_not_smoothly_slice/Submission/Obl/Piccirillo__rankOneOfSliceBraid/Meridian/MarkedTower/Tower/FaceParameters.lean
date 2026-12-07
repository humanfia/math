-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Tower/FaceParameters.lean.
-- Adapted from o150/x0392 at 715ed45, Tower/FaceParameters.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower.LiftedFaces

open Set Function Geometry Topology LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower

/-- Use a source parametrization of a simplicial disk when the physical
approximation is only continuous on its carrier. -/
def parametrizedFaceCover {X : Type*} [TopologicalSpace X] {K : SimplicialComplex ℝ R3}
    (e : X ≃ₜ K.space) (f : C(X,R3)) (g : R3 → R3) (mark : ∀ x, f x = g (e x).val)
    (good : ∀ s ∈ K.faces, ∃ L : R3 →ᵃ[ℝ] R3, EqOn g L (convexHull ℝ (s : Set R3)) ∧
      InjOn g (convexHull ℝ (s : Set R3))) : ConvexFaceCover K.faces f where
  sheet i := e ⁻¹' (Subtype.val ⁻¹' convexHull ℝ (i.val : Set R3))
  covers x := by
    obtain ⟨s,hs,inside⟩ := K.mem_space_iff.mp (e x).property
    exact ⟨⟨s,hs⟩,inside⟩
  compact i := by
    apply e.isCompact_preimage.mpr
    rw [Subtype.isCompact_iff,image_preimage_eq_of_subset (by
      rw [Subtype.range_coe]; exact K.convexHull_subset_space i.property)]
    exact i.val.finite_toSet.isCompact_convexHull ℝ
  inj i := by
    intro a ha b hb eq
    apply e.injective
    exact Subtype.ext ((good _ i.property).choose_spec.2 ha hb ((mark a).symm.trans (eq.trans (mark b))))
  convex i := by
    obtain ⟨L,eq,_⟩ := good _ i.property
    have image : f '' (e ⁻¹' (Subtype.val ⁻¹' convexHull ℝ (i.val : Set R3))) =
        L '' convexHull ℝ (i.val : Set R3) := by
      ext y
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨(e x).val,hx,(eq hx).symm.trans (mark x).symm⟩
      · rintro ⟨x,hx,rfl⟩
        let u : K.space := ⟨x,K.convexHull_subset_space i.property hx⟩
        have back : (e (e.symm u)).val = x := congrArg Subtype.val (e.apply_symm_apply u)
        refine ⟨e.symm u,?_,?_⟩
        · change (e (e.symm u)).val ∈ convexHull ℝ (i.val : Set R3)
          rwa [back]
        exact (mark _).trans ((congrArg g back).trans (eq hx))
    rw [image]
    exact (convex_convexHull ℝ _).affine_image L

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower
