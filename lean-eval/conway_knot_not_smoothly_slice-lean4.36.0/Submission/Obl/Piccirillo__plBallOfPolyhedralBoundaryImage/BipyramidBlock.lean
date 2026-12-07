-- Adapted from o088, Piccirillo__plApproximationOnOpenSet/BipyramidBlock.lean.
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.DoublePyramid
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TetrahedronCore

open Set Filter Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__collarTriangulatedRegion

namespace Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
open FacetRoof ConvexPolytope

/-- Normalize the marked equatorial plane at the same time as the block.
In these coordinates the upper half of its boundary is a single PL graph. -/
theorem HalfspaceBlock.roof_coordinates {P C : Set R3} (h : HalfspaceBlock P C) :
    ∃ (c : AffineBasis (Fin 3) ℝ ModelPlane) (g : RoofSpace ≃ₜ R3), AffineCharts g ∧
      (∀ w, g w ∈ C ↔ w ∈ doublePyramid c) ∧
      ∀ w ∈ doublePyramid c, (g w ∈ P ↔ 0 ≤ w.2) ∧ (g w ∈ frontier P ↔ w.2 = 0) := by
  obtain ⟨b,hb,_⟩ := exists_mem_interior_convexHull_affineBasis (x := (0:ModelPlane)) (s := univ) univ_mem
  let e : Fin (Module.finrank ℝ ModelPlane + 1) ≃ Fin 3 := finCongr (by simp [ModelPlane])
  let c := b.reindex e
  have hc : 0 ∈ interior (convexHull ℝ (range c)) := by
    simpa only [c,AffineBasis.coe_reindex,EquivLike.range_comp] using hb
  obtain ⟨W,hW⟩ := doublePyramid_walls c hc
  let pack := Pyramid.pack.toContinuousLinearEquiv.toHomeomorph
  have hpack : AffineCharts pack := ⟨Formulas.affine Pyramid.pack.toAffineEquiv.toAffineMap,
    Formulas.affine Pyramid.pack.symm.toAffineEquiv.toAffineMap⟩
  have compact : IsCompact (body W) := hW.symm ▸ (compact_doublePyramid c).image pack.continuous
  let l : R3 →ₗ[ℝ] ℝ := (EuclideanSpace.proj (2:Fin 3)).toLinearMap
  have hom (t : ℝ) (ht : 0 ≤ t) (x : R3) : gauge (body W) (t • x) = t * gauge (body W) x := by
    rw [gauge_smul_of_nonneg ht,smul_eq_mul]
  obtain ⟨k,hk,scale,upper,lower⟩ := match_gauge h.basis h.center l
    (continuous_gauge (body_convex W) (body_nhds W)) (body_gauge_formulas W compact) hom
    (fun _ hx => gauge_positive compact (body_nhds W) hx)
  have test (p : R3) : k p ∈ body W ↔ p ∈ solid h.basis := by
    have cb : IsCompact (solid h.basis) := (finite_range h.basis).isCompact_convexHull ℝ
    rw [← compact.isClosed.closure_eq,← gauge_le_one_iff_mem_closure (body_convex W) (body_nhds W),
      ← cb.isClosed.closure_eq,← gauge_le_one_iff_mem_closure (convex_convexHull ℝ _) (mem_interior_iff_mem_nhds.mp h.center),
      scale]
  let g := (pack.trans k.symm).trans h.chart
  have body_test (w : RoofSpace) : k.symm (pack w) ∈ solid h.basis ↔ w ∈ doublePyramid c := by
    rw [← test,k.apply_symm_apply,hW]
    exact Pyramid.pack.injective.mem_set_image
  refine ⟨c,g,(hpack.trans hk.symm).trans h.affine,fun w => (h.block _).trans (body_test w),?_⟩
  intro w hw
  let p := k.symm (pack w)
  have hp : p ∈ solid h.basis := (body_test w).mpr hw
  have hz : l (k p) = w.2 := congrArg l (k.apply_symm_apply (pack w))
  have up : 0 ≤ p 2 ↔ 0 ≤ w.2 := (upper p).symm.trans (hz ▸ Iff.rfl)
  have down : p 2 ≤ 0 ↔ w.2 ≤ 0 := (lower p).symm.trans (hz ▸ Iff.rfl)
  refine ⟨(h.side p hp).trans up,(h.surface p hp).trans ?_⟩
  exact ⟨fun z => le_antisymm (down.mp z.le) (up.mp z.ge),fun z => le_antisymm (down.mpr z.le) (up.mpr z.ge)⟩

end Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.Radial
