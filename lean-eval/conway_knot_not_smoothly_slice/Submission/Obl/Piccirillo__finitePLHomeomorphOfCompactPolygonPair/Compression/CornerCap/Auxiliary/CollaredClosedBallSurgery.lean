-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/CornerCap/Auxiliary/CollaredClosedBallSurgery.lean.
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph.JordanDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.PunctureCompactification
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SeparatorShellCollaredGeometry
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceEmptyBigonDetour
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.Auxiliary.SurfaceFillingGraphExtension
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalJordan

noncomputable section

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CollaredClosedBallSurgery
section

open Set Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.Space, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/CellBoundary.lean:9-9, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
abbrev Space := EuclideanSpace ℝ (Fin 3)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.Sphere, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/CellBoundary.lean:11-11, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
abbrev Sphere := sphere (0 : Space) 1

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CollaredClosedBallSurgery

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CollaredClosedBallSurgery
section

open Set Metric Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.Plane, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/PlanarDisk.lean:10-10, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric Topology
abbrev Plane := EuclideanSpace ℝ (Fin 2)

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CollaredClosedBallSurgery

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CollaredClosedBallSurgery
section

open Set Metric

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.finiteExterior, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/ExteriorDisk.lean:11-11, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
def finiteExterior : Set Plane := {z | 1 ≤ ‖z‖}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.closedExterior, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/ExteriorDisk.lean:12-12, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
def closedExterior : Set (OnePoint Plane) := (OnePoint.some '' ball (0 : Plane) 1)ᶜ

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.norm_inversion_one, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/ExteriorDisk.lean:14-17, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
theorem norm_inversion_one (x : Plane) :
    ‖EuclideanGeometry.inversion (0 : Plane) 1 x‖ = 1 / ‖x‖ := by
  simpa only [dist_zero_right, one_pow] using
    EuclideanGeometry.dist_inversion_center (0 : Plane) x 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.Disk, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/PlanarDisk.lean:11-11, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
abbrev Disk := closedBall (0 : Plane) 1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.puncturedDisk, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/ExteriorDisk.lean:10-10, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
def puncturedDisk : Set Disk := {z | z.val ≠ 0}

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.diskExteriorInversion, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/ExteriorDisk.lean:19-51, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- Inversion exchanges the punctured closed disk and the finite closed exterior. -/
noncomputable def diskExteriorInversion : puncturedDisk ≃ₜ finiteExterior := by
  have hy0 (y : finiteExterior) : y.val ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le zero_lt_one y.property)
  refine
    { toFun := fun x => ⟨EuclideanGeometry.inversion (0 : Plane) 1 x.val.val, ?_⟩
      invFun := fun y => ⟨⟨EuclideanGeometry.inversion (0 : Plane) 1 y.val, ?_⟩, ?_⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := ?_
      continuous_invFun := ?_ }
  · change 1 ≤ ‖EuclideanGeometry.inversion (0 : Plane) 1 x.val.val‖
    rw [norm_inversion_one]
    exact (one_le_div (norm_pos_iff.mpr x.property)).mpr
      (mem_closedBall_zero_iff.mp x.val.property)
  · apply mem_closedBall_zero_iff.mpr
    rw [norm_inversion_one]
    exact (div_le_one (norm_pos_iff.mpr (hy0 y))).mpr y.property
  · change EuclideanGeometry.inversion (0 : Plane) 1 y.val ≠ 0
    exact (EuclideanGeometry.inversion_eq_center one_ne_zero).not.mpr (hy0 y)
  · intro x
    apply Subtype.ext
    apply Subtype.ext
    exact EuclideanGeometry.inversion_inversion 0 one_ne_zero x.val.val
  · intro y
    apply Subtype.ext
    exact EuclideanGeometry.inversion_inversion 0 one_ne_zero y.val
  · apply Continuous.subtype_mk
    exact continuous_const.inversion continuous_const
      (continuous_subtype_val.comp continuous_subtype_val) (fun x => x.property)
  · apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_const.inversion continuous_const continuous_subtype_val hy0

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.exists_onepoint_exterior_disk_coordinates, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/ExteriorDisk.lean:53-116, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- Inversion gives disk coordinates on the closed exterior, fixing the unit circle. -/
theorem exists_onepoint_exterior_disk_coordinates :
    ∃ e : Disk ≃ₜ ↥((OnePoint.some '' ball (0 : Plane) 1)ᶜ : Set (OnePoint Plane)),
      ∀ z : Disk, ‖z.val‖ = 1 → (e z).val = OnePoint.some z.val := by
  have hclosed : IsClosed closedExterior :=
    (OnePoint.isOpenEmbedding_coe.isOpenMap _ isOpen_ball).isClosed_compl
  let : CompactSpace closedExterior := isCompact_iff_compactSpace.mp hclosed.isCompact
  let p : closedExterior := ⟨OnePoint.infty, by simp [closedExterior]⟩
  let z : Disk := ⟨0, by simp [Disk]⟩
  have heq : OnePoint.some '' finiteExterior =
      {x : OnePoint Plane | x ∈ closedExterior ∧ x ≠ OnePoint.infty} := by
    ext x
    induction x using OnePoint.rec with
    | infty => simp
    | coe x =>
      constructor
      · rintro ⟨y, hnorm, hyx⟩
        have hyx' : y = x := OnePoint.coe_injective hyx
        subst y
        refine ⟨?_, by simp⟩
        rintro ⟨y, hy, hyx⟩
        have hyx' : y = x := OnePoint.coe_injective hyx
        subst y
        exact (not_lt_of_ge hnorm) (mem_ball_zero_iff.mp hy)
      · rintro ⟨hx, _⟩
        refine ⟨x, ?_, rfl⟩
        change 1 ≤ ‖x‖
        by_contra h
        exact hx ⟨x, mem_ball_zero_iff.mpr (lt_of_not_ge h), rfl⟩
  let b : (OnePoint.some '' finiteExterior) ≃ₜ ({p}ᶜ : Set closedExterior) :=
    { toFun := fun x => ⟨⟨x.val, (heq.subset x.property).1⟩, by
        intro h
        exact (heq.subset x.property).2 (congrArg Subtype.val h)⟩
      invFun := fun y => ⟨y.val.val, heq.symm.subset
        ⟨y.val.property, fun h => y.property (Subtype.ext h)⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let a : ({z}ᶜ : Set Disk) ≃ₜ puncturedDisk := Homeomorph.setCongr (by
    ext x
    change x ≠ z ↔ x.val ≠ 0
    constructor
    · intro hx h
      exact hx (Subtype.ext h)
    · intro hx h
      exact hx (congrArg Subtype.val h))
  let e : ({z}ᶜ : Set Disk) ≃ₜ ({p}ᶜ : Set closedExterior) :=
    a.trans (diskExteriorInversion.trans
      ((OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage finiteExterior).trans b))
  let F := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PeriodicSurfaceLocalRotation.Rays.extendPunctureHomeomorph
    z p e
  refine ⟨F, ?_⟩
  intro w hw
  have hw0 : w ≠ z := by
    intro h
    have h0 : w.val = 0 := congrArg Subtype.val h
    simp [h0] at hw
  have hF := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PeriodicSurfaceLocalRotation.Rays.extendPunctureHomeomorph_apply
    z p e ⟨w, hw0⟩
  change (F w).val = _
  rw [hF]
  change OnePoint.some (EuclideanGeometry.inversion (0 : Plane) 1 w.val) = _
  rw [EuclideanGeometry.inversion_of_mem_sphere (mem_sphere_zero_iff_norm.mpr hw)]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.onepoint_closed_exterior_is_disk, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/ExteriorDisk.lean:118-122, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- The closed exterior of the standard disk in the compactified plane is a disk. -/
theorem onepoint_closed_exterior_is_disk :
    Nonempty (↥((OnePoint.some '' ball (0 : Plane) 1)ᶜ : Set (OnePoint Plane)) ≃ₜ Disk) := by
  obtain ⟨e, _⟩ := exists_onepoint_exterior_disk_coordinates
  exact ⟨e.symm⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.exists_planar_disk_normalization, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/PlanarDisk.lean:13-47, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- A planar embedded closed disk is carried to the unit disk by an ambient
homeomorphism, with its interior and frontier carried to the standard ones. -/
theorem exists_planar_disk_normalization (d : C(Disk, Plane)) (hd : Function.Injective d) :
    ∃ H : Plane ≃ₜ Plane, H '' range d = Disk ∧
      H '' interior (range d) = ball 0 1 ∧ H '' frontier (range d) = sphere 0 1 := by
  have hc : IsCompact (range d) := isCompact_range d.continuous
  have hr := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour.embedded_disk_regular d hd
  have hf := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour.embedded_disk_frontier_circle d hd
  obtain ⟨H,hH⟩ := SphericalTopology.straighten_plane_circle
    (d.comp SurfaceEmptyBigonDetour.diskCircle) (hd.comp SurfaceEmptyBigonDetour.diskCircle_injective)
  rw [hf] at hH
  have hIf : frontier (interior (range d)) = frontier (range d) := by
    rw [frontier, hr, interior_interior, hc.isClosed.frontier_eq]
  have hIc : IsCompact (closure (H '' interior (range d))) := by
    rw [← H.image_closure, hr]
    exact hc.image H.continuous
  have hIne : (H '' interior (range d)).Nonempty := by
    apply Nonempty.image
    apply Nonempty.of_closure
    rw [hr]
    exact ⟨d ⟨0, by simp [Disk]⟩, mem_range_self _⟩
  have hIf' : frontier (H '' interior (range d)) = frontier (ball (0 : Plane) 1) := by
    rw [← H.image_frontier, hIf, hH, frontier_ball (0 : Plane) one_ne_zero]
  have hIb : H '' interior (range d) = ball (0 : Plane) 1 := by
    apply Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SeparatorShellCollaredGeometry.eq_of_same_frontier
      isOpen_ball (convex_ball (0 : Plane) 1).isPreconnected
      (by simpa only [closure_ball (0 : Plane) one_ne_zero] using isCompact_closedBall (0 : Plane) 1)
      (by simpa only [closure_ball (0 : Plane) one_ne_zero] using
        Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.SphereGraph.isConnected_compl_closedBall_one.isPreconnected)
      (H.isOpenMap _ isOpen_interior) hIc hIne hIf'
  refine ⟨H, ?_, hIb, hH⟩
  rw [← hr, H.image_closure, hIb, closure_ball (0 : Plane) one_ne_zero]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.disk_boundary_image, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/SphereComplement.lean:13-20, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- The parameter circle is exactly the frontier of an embedded surface disk. -/
theorem disk_boundary_image {X : Type*} [TopologicalSpace X] [T2Space X]
    [ChartedSpace Plane X] (d : C(Disk, X)) (hd : Function.Injective d) :
    d '' {z : Disk | ‖z.val‖ = 1} = frontier (range d) := by
  have h := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour.embedded_disk_frontier_circle d hd
  change range (d ∘ Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour.diskCircle) = _ at h
  rw [range_comp, Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour.range_diskCircle] at h
  exact h

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.onepoint_interior_closed_disk, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/SphereComplement.lean:43-56, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
theorem onepoint_interior_closed_disk :
    interior (OnePoint.some '' Disk : Set (OnePoint Plane)) =
      OnePoint.some '' ball (0 : Plane) 1 := by
  have hpre : OnePoint.some ⁻¹' interior (OnePoint.some '' Disk) =
      ball (0 : Plane) 1 := by
    rw [OnePoint.isOpenEmbedding_coe.isOpenMap.preimage_interior_eq_interior_preimage
      OnePoint.continuous_coe, preimage_image_eq _ OnePoint.coe_injective]
    exact interior_closedBall _ one_ne_zero
  apply Subset.antisymm
  · intro y hy
    obtain ⟨x, _, rfl⟩ := interior_subset hy
    exact ⟨x, hpre.subset hy, rfl⟩
  · rw [← interior_closedBall (0 : Plane) one_ne_zero]
    exact OnePoint.isOpenEmbedding_coe.isOpenMap.image_interior_subset _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.exists_punctured_disk_normalization, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/SphereDisk.lean:13-45, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- Normalize a disk lying in a planar puncture chart of a compact space. -/
theorem exists_punctured_disk_normalization
    {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X]
    (p : X) (e : ({p}ᶜ : Set X) ≃ₜ Plane)
    (d : C(Disk, X)) (hd : Function.Injective d) (hp : ∀ z, d z ≠ p) :
    ∃ F : X ≃ₜ OnePoint Plane, F '' range d = OnePoint.some '' Disk := by
  let d' : C(Disk, Plane) :=
    ⟨fun z => e ⟨d z, hp z⟩, e.continuous.comp (d.continuous.subtype_mk _)⟩
  have hd' : Function.Injective d' := by
    intro z w h
    have he : (⟨d z, hp z⟩ : ({p}ᶜ : Set X)) = ⟨d w, hp w⟩ := e.injective h
    exact hd (congrArg Subtype.val he)
  obtain ⟨H, hH, _, _⟩ := exists_planar_disk_normalization d' hd'
  change H '' range d' = Disk at hH
  let q := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.PeriodicSurfaceLocalRotation.Rays.punctureCompactification p
  let F : X ≃ₜ OnePoint Plane := q.symm.trans (e.trans H).onePointCongr
  have hF (x : ({p}ᶜ : Set X)) : F x.val = OnePoint.some (H (e x)) := by
    change (e.trans H).onePointCongr (q.symm (q (OnePoint.some x))) = _
    rw [q.symm_apply_apply]
    rfl
  refine ⟨F, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨z, rfl⟩, rfl⟩
    rw [hF ⟨d z, hp z⟩]
    refine ⟨H (d' z), ?_, rfl⟩
    exact hH.subset (mem_image_of_mem H (mem_range_self z))
  · rintro ⟨v, hv, rfl⟩
    rw [← hH] at hv
    obtain ⟨w, ⟨z, rfl⟩, hw⟩ := hv
    refine ⟨d z, mem_range_self z, ?_⟩
    rw [hF ⟨d z, hp z⟩]
    exact congrArg OnePoint.some hw

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.exists_spherical_disk_normalization, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/SphereDisk.lean:47-67, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- Any embedded disk in the two-sphere becomes the standard finite disk in
one-point coordinates. -/
theorem exists_spherical_disk_normalization
    (d : C(Disk, Sphere)) (hd : Function.Injective d) :
    ∃ F : Sphere ≃ₜ OnePoint Plane, F '' range d = OnePoint.some '' Disk := by
  have hproper : range d ≠ univ := by
    intro h
    have hf := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour.embedded_disk_frontier_circle d hd
    have hn : (range (d.comp Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour.diskCircle)).Nonempty :=
      range_nonempty _
    rw [hf, h, frontier_univ] at hn
    exact not_nonempty_empty hn
  obtain ⟨p, hp⟩ := (Set.ne_univ_iff_exists_notMem (range d)).mp hproper
  let : Fact (Module.finrank ℝ Space = 2 + 1) := ⟨by simp [Space]⟩
  let e : ({p}ᶜ : Set Sphere) ≃ₜ Plane :=
    (Homeomorph.setCongr (stereographic'_source (n := 2) p).symm).trans
      ((stereographic' 2 p).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target p)).trans (Homeomorph.Set.univ _)))
  apply exists_punctured_disk_normalization p e d hd
  intro z hz
  exact hp (hz ▸ mem_range_self z)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.sphere_complementary_disk, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/SphereComplement.lean:58-71, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- The closed complementary region of a disk in the two-sphere is another disk. -/
theorem sphere_complementary_disk
    (d : C(Disk, Sphere)) (hd : Function.Injective d) :
    Nonempty (↥(closure (range d)ᶜ) ≃ₜ Disk) := by
  obtain ⟨F, hF⟩ := exists_spherical_disk_normalization d hd
  have hFI : F '' interior (range d) = OnePoint.some '' ball (0 : Plane) 1 := by
    rw [F.image_interior, hF]
    exact onepoint_interior_closed_disk
  have hcomp : F '' (interior (range d))ᶜ =
      (OnePoint.some '' ball (0 : Plane) 1)ᶜ := by
    rw [F.image_compl, hFI]
  obtain ⟨e⟩ := onepoint_closed_exterior_is_disk
  rw [closure_compl]
  exact ⟨(F.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr hcomp).trans e)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.spherical_space_complementary_disk, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/SphereComplement.lean:73-94, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- The complementary disk statement transported to any chosen sphere coordinates. -/
theorem spherical_space_complementary_disk
    {X : Type*} [TopologicalSpace X] (e : X ≃ₜ Sphere)
    {Q : Set X} (q : ↥Q ≃ₜ Disk) :
    Nonempty (↥(closure Qᶜ) ≃ₜ Disk) := by
  let d : C(Disk, Sphere) :=
    ⟨fun z => e (q.symm z).val,
      e.continuous.comp (continuous_subtype_val.comp q.symm.continuous)⟩
  have hd : Function.Injective d := by
    intro z w h
    exact q.symm.injective (Subtype.ext (e.injective h))
  have hrange : range d = e '' Q := by
    ext y
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨(q.symm z).val, (q.symm z).property, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨q ⟨x, hx⟩, by simp [d]⟩
  have hcomp : e '' closure Qᶜ = closure (range d)ᶜ := by
    rw [e.image_closure, e.image_compl, hrange]
  obtain ⟨b⟩ := sphere_complementary_disk d hd
  exact ⟨(e.isEmbedding.homeomorphImage _).trans ((Homeomorph.setCongr hcomp).trans b)⟩

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_collared_closed_ball_surgery.exists_complementary_disk_parameterization, obligation o315, Submission/Obl/hs_collared_closed_ball_surgery/SphereComplement.lean:96-125, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_collared_closed_ball_surgery | open Set Metric
/-- A disk in a sphere has a complementary disk with exactly the same boundary. -/
theorem exists_complementary_disk_parameterization
    {X : Type*} [TopologicalSpace X] [T2Space X] (e : X ≃ₜ Sphere)
    (d : C(Disk, X)) (hd : Function.Injective d) :
    ∃ f : C(Disk, X), Function.Injective f ∧
      range f = closure (range d)ᶜ ∧
      f '' {z : Disk | ‖z.val‖ = 1} = d '' {z : Disk | ‖z.val‖ = 1} ∧
      range d ∩ range f = d '' {z : Disk | ‖z.val‖ = 1} := by
  let : ChartedSpace Plane X := e.symm.chartedSpace
  let q : range d ≃ₜ Disk :=
    (d.continuous.isClosedEmbedding hd).isEmbedding.toHomeomorph.symm
  obtain ⟨b⟩ := spherical_space_complementary_disk e q
  let f : C(Disk, X) := ⟨fun z => (b.symm z).val,
    continuous_subtype_val.comp b.symm.continuous⟩
  have hf : Function.Injective f := fun _ _ h => b.symm.injective (Subtype.ext h)
  have hrange : range f = closure (range d)ᶜ := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      exact (b.symm z).property
    · intro hx
      refine ⟨b ⟨x, hx⟩, ?_⟩
      exact congrArg Subtype.val (b.symm_apply_apply ⟨x, hx⟩)
  have hr := Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.SurfaceEmptyBigonDetour.embedded_disk_regular d hd
  have hc := (isCompact_range d.continuous).isClosed
  have hfront : frontier (closure (range d)ᶜ) = frontier (range d) := by
    rw [closure_compl, frontier_compl, frontier, hr, interior_interior, hc.frontier_eq]
  refine ⟨f, hf, hrange, ?_, ?_⟩
  · rw [disk_boundary_image f hf, hrange, hfront, disk_boundary_image d hd]
  · rw [hrange, closure_compl, ← sdiff_eq, ← hc.frontier_eq, disk_boundary_image d hd]

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.CornerCap.CollaredClosedBallSurgery
