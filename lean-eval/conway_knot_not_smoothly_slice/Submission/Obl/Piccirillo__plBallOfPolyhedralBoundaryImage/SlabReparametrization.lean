-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/SlabReparametrization.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.SurfaceCylinder

/-! Moving a horizontal plane inside a regular slab while preserving the original mesh. -/

open Set Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing

/-- Lift a change of the height coordinate, fixing the horizontal projection. -/
noncomputable def vertical_map (q : Frame) (e : ℝ ≃ₜ ℝ) : R3 ≃ₜ R3 :=
  let j := q.toContinuousAffineEquiv.toHomeomorph
  (j.trans ((Homeomorph.refl SlicePlane).prodCongr e)).trans j.symm

theorem vertical_map_charts (q : Frame) {e : ℝ ≃ₜ ℝ} (he : AffineCharts e) :
    AffineCharts (vertical_map q e) := by
  let j := q.toContinuousAffineEquiv.toHomeomorph
  have hj : AffineCharts j := ⟨Formulas.affine q.toAffineMap, Formulas.affine q.symm.toAffineMap⟩
  have hp : AffineCharts ((Homeomorph.refl SlicePlane).prodCongr e) :=
    ⟨Formulas.id.fst.pair (he.forward.comp Formulas.id.snd),
      Formulas.id.fst.pair (he.backward.comp Formulas.id.snd)⟩
  exact (hj.trans hp).trans hj.symm

theorem vertical_map_level (q : Frame) (e : ℝ ≃ₜ ℝ) (t : ℝ) (z : SlicePlane) :
    vertical_map q e (level q t z) = level q (e t) z := by
  change q.symm ((q (q.symm (z,t))).1,e (q (q.symm (z,t))).2) = _
  rw [q.apply_symm_apply]
  rfl

theorem height_vertical_map (q : Frame) (e : ℝ ≃ₜ ℝ) (x : R3) :
    height q (vertical_map q e x) = e (height q x) :=
  congrArg Prod.snd (q.apply_symm_apply ((q x).1,e (q x).2))

/-- Conjugating the height change by a product chart moves each plane to the
prescribed plane. The map fixes each point at a fixed height and preserves the
entire mesh, including its part outside the chosen regular slab. -/
theorem reparametrize_regular_slab (B : Mesh) (hb : B.faces.Finite) (hT : SurfaceTriangles B)
    (q : Frame) {a b : ℝ} (hab : a < b) (hv : ∀ v ∈ B.vertices, height q v ∉ Icc a b)
    (e : ℝ ≃ₜ ℝ) (he : AffineCharts e) (hfix : EqOn e id (Ioo a b)ᶜ) :
    ∃ M : R3 ≃ₜ R3, AffineCharts M ∧ M '' B.space = B.space ∧
      (∀ x, height q (M x) = e (height q x)) ∧ ∀ x, e (height q x) = height q x → M x = x := by
  obtain ⟨G,hG,hg,hs⟩ := surface_cylinder B hb hT q hab hv
  let V := vertical_map q e
  let M := (G.trans V).trans G.symm
  have hsym (x : R3) : height q (G.symm x) = height q x := by
    simpa only [G.apply_symm_apply] using (hg (G.symm x)).symm
  have keep (t : ℝ) (ht : t ∈ Ioo a b) : e t ∈ Ioo a b := by
    by_contra h
    exact h ((e.injective (hfix h)).symm ▸ ht)
  have vi (x : R3) (h : e (height q x) = height q x) : V x = x := by
    change q.symm ((q x).1,e (height q x)) = x
    rw [h]
    exact q.symm_apply_apply x
  have member (x : R3) : V x ∈ G '' B.space ↔ x ∈ G '' B.space := by
    by_cases ht : height q x ∈ Ioo a b
    · let t := height q x
      let z := flatten q x
      have hx : level q t z = x := level_flatten q rfl
      rw [← hx,show V (level q t z) = level q (e t) z from vertical_map_level ..]
      exact (hs z (e t) (Ioo_subset_Icc_self (keep t ht))).trans
        (hs z t (Ioo_subset_Icc_self ht)).symm
    · rw [vi x (hfix ht)]
  refine ⟨M,(hG.trans (vertical_map_charts q he)).trans hG.symm,?_,fun x => ?_,fun x hx => ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      exact (G.image_eq_preimage_symm B.space ▸ ((member (G x)).mpr (mem_image_of_mem _ hx)) :
        V (G x) ∈ G.symm ⁻¹' B.space)
    · intro y hy
      refine ⟨M.symm y,?_,M.apply_symm_apply _⟩
      have hh := (member (V.symm (G y))).mp (by rw [V.apply_symm_apply]; exact mem_image_of_mem _ hy)
      exact (G.image_eq_preimage_symm B.space ▸ hh : V.symm (G y) ∈ G.symm ⁻¹' B.space)
  · change height q (G.symm (V (G x))) = _
    rw [hsym,height_vertical_map,hg]
  · change G.symm (V (G x)) = x
    rw [vi (G x) (by rw [hg]; exact hx),G.symm_apply_apply]

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Slicing
