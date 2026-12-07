import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.ManifoldMeridian
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.CollarCharts
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.MeridianParameters
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.SphericalRim

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Geometry Topology Metric Function LeanEval.KnotTheory
open Lib.PolyhedralPairs

/-- A prescribed-rim disk on the terminal boundary. Its parametrization
extends over an open plane in that boundary, which identifies its two sides. -/
structure BoundaryCap {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {W : Set A.lift.ambient} (N : TerminalRegion A W) where
  basis : AffineBasis (Fin 3) ℝ DiskPlane
  parameter : convexHull ℝ (range basis) ≃ₜ D
  affine : DiskPlane →ᵃ[ℝ] R3
  affineInjective : Injective affine
  affineParameter : ∀ x, (parameter x).val = affine x.val
  rim : ∀ x : convexHull ℝ (range basis), (parameter x).val ∈ frontier B ↔ x.val ∈ frontier (convexHull ℝ (range basis))
  plane : DiskPlane → frontier N.carrier
  embedding : IsOpenEmbedding plane
  fixed : ∀ x : convexHull ℝ (range basis), x.val ∈ frontier (convexHull ℝ (range basis)) →
    (plane x.val).val = A.lift.disk (parameter x)

/-- Extend the entire rim in its original marking, on the actual component
of the terminal frontier in which the lifted rim lies. -/
theorem cap_of_spherical_frontier {D U : Set R3} (b : AffineBasis (Fin 4) ℝ R3) (h : R3 ≃ₜ R3)
    (A : PreparedMeridian D (solid b) U h) {W : Set A.lift.ambient} (N : TerminalRegion A W)
    (mid : D = convexHull ℝ ({midpoint ℝ (b 0) (b 1),b 2,b 3} : Set R3))
    (spheres : ∀ x : frontier N.carrier, Nonempty (connectedComponent x ≃ₜ sphere (0:R3) 1)) :
    Nonempty (BoundaryCap N) := by
  classical
  let := A.lift.hausdorff
  obtain ⟨a,m,inj,area,bounds⟩ := MeridianParameters.tetrahedron_meridian_chart b b.ind
  let C := convexHull ℝ (range a)
  have cc : IsCompact C := (finite_range a).isCompact_convexHull ℝ
  let := isCompact_iff_compactSpace.mp cc
  have imageD : m '' C = D := area.trans mid.symm
  let k (z : C) : D := ⟨m z.val,imageD.subset (mem_image_of_mem m z.property)⟩
  have onto : Surjective k := by
    intro x
    obtain ⟨z,hz,eq⟩ := imageD.symm.subset x.property
    exact ⟨⟨z,hz⟩,Subtype.ext eq⟩
  let K : C ≃ₜ D := (show Continuous (Equiv.ofBijective k ⟨fun z w he =>
    Subtype.ext (inj (congrArg Subtype.val he)),onto⟩) from
      (m.continuous_of_finiteDimensional.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2
  have side (z : C) : (K z).val ∈ frontier (solid b) ↔ z.val ∈ frontier C := (bounds z.val z.property).2
  let r (z : frontier C) : C := ⟨z.val,cc.isClosed.frontier_subset z.property⟩
  let c : C(frontier C,frontier N.carrier) := {
    toFun := fun z => ⟨A.lift.disk (K (r z)),(N.rim _).mpr ((side _).mpr z.property)⟩
    continuous_toFun := (A.lift.disk.continuous.comp (K.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _ }
  have mark (z : frontier C) : A.lift.projection (c z).val = h (m z.val) :=
    (A.lift.projects _).trans (A.fixed (A.rimInCollar ⟨(K (r z)).property,(side _).mpr z.property⟩))
  have ci : Injective c := fun z w eq => Subtype.ext (inj (h.injective
    ((mark z).symm.trans ((congrArg (fun y : frontier N.carrier => A.lift.projection y.val) eq).trans (mark w)))))
  have jordan := jordan_convex_frontier cc (convex_convexHull ..) ⟨_,a.centroid_mem_interior_convexHull⟩
  let := isConnected_iff_connectedSpace.mp jordan.isConnected
  let z := Classical.arbitrary (frontier C)
  let x := c z
  have inX : range c ⊆ connectedComponent x := (isPreconnected_range c.continuous).subset_connectedComponent (mem_range_self z)
  let c' : C(frontier C,connectedComponent x) := ⟨fun w => ⟨c w,inX (mem_range_self w)⟩,c.continuous.subtype_mk _⟩
  let := (charted_frontier_of_charts N.charts).some
  let : LocallyConnectedSpace (frontier N.carrier) := ChartedSpace.locallyConnectedSpace DiskPlane _
  let : Nonempty (connectedComponent x) := ⟨⟨x,mem_connectedComponent⟩⟩
  let : ChartedSpace (frontier N.carrier) (connectedComponent x) := isOpen_connectedComponent.isOpenEmbedding_subtypeVal.singletonChartedSpace
  let : ChartedSpace DiskPlane (connectedComponent x) := ChartedSpace.comp DiskPlane (frontier N.carrier) _
  obtain ⟨s⟩ := spheres x
  obtain ⟨p,H,read⟩ := spherical_rim_chart s jordan (interior_frontier cc.isClosed) c'
    (fun z w eq => ci (congrArg Subtype.val eq))
  let f (z : DiskPlane) := (H z).val.val
  have emb : IsOpenEmbedding f := isOpen_connectedComponent.isOpenEmbedding_subtypeVal.comp
    (isClosed_singleton.isOpen_compl.isOpenEmbedding_subtypeVal.comp H.isOpenEmbedding)
  refine ⟨⟨a,K,m,inj,fun _ => rfl,side,f,emb,?_⟩⟩
  intro w hw
  exact congrArg (fun v : connectedComponent x => v.val.val) (read ⟨w.val,hw⟩)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
