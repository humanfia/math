
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.CrosscutModel
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.CrosscutRegions
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.DiskBasics
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O071.JordanDisk
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic

noncomputable section


section
open Set Metric
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
open Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension
section

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.complexDiskModel, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrosscutCoordinates.lean:18-25, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrosscutCoordinates.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CrosscutCoordinates.lean.
/-- Transfer between the complex and Euclidean parameter disks. -/
def complexDiskModel : Disk ≃ₜ
    ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype
    (fun z => by
      simp only [mem_closedBall_zero_iff]
      change ‖z‖ ≤ 1 ↔ ‖Complex.orthonormalBasisOneI.repr z‖ ≤ 1
      rw [LinearIsometryEquiv.norm_map])

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.complexDiskModel_norm, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrosscutCoordinates.lean:27-29, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrosscutCoordinates.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CrosscutCoordinates.lean.
@[simp] theorem complexDiskModel_norm (z : Disk) :
    ‖(complexDiskModel z : EuclideanSpace ℝ (Fin 2))‖ = ‖(z : ℂ)‖ :=
  Complex.orthonormalBasisOneI.repr.norm_map _

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.realDiameter, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrosscutCoordinates.lean:31-36, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrosscutCoordinates.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CrosscutCoordinates.lean.
/-- The standard parametrized real diameter, transported from the accepted
crosscut model. -/
def realDiameter : C(unitInterval, Disk) :=
  (complexDiskModel.symm : C(_, _)).comp
    (Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension.diskDiameter
      (Complex.orthonormalBasisOneI.repr (1 : ℂ)) (by simp))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.realDiameter_coe, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrosscutCoordinates.lean:38-43, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrosscutCoordinates.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CrosscutCoordinates.lean.
theorem realDiameter_coe (t : unitInterval) :
    (realDiameter t : ℂ) = ((2 * (t : ℝ) - 1 : ℝ) : ℂ) := by
  change Complex.orthonormalBasisOneI.repr.symm
    ((2 * (t : ℝ) - 1) • Complex.orthonormalBasisOneI.repr (1 : ℂ)) = _
  rw [map_smul, LinearIsometryEquiv.symm_apply_apply]
  simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.mem_range_realDiameter_iff, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrosscutCoordinates.lean:45-63, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrosscutCoordinates.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CrosscutCoordinates.lean.
theorem mem_range_realDiameter_iff (z : Disk) :
    z ∈ range realDiameter ↔ (z : ℂ).im = 0 := by
  constructor
  · rintro ⟨t, rfl⟩
    rw [realDiameter_coe]
    simp
  · intro hi
    have hle : |(z : ℂ).re| ≤ 1 :=
      (Complex.abs_re_le_norm (z : ℂ)).trans (mem_closedBall_zero_iff.mp z.property)
    let t : unitInterval := ⟨((z : ℂ).re + 1) / 2, by
      constructor <;> linarith [(abs_le.mp hle).1, (abs_le.mp hle).2]⟩
    refine ⟨t, ?_⟩
    apply Subtype.ext
    rw [realDiameter_coe]
    apply Complex.ext
    · simp only [Complex.ofReal_re]
      dsimp [t]
      ring
    · simpa using hi.symm

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_crosscut_coordinates, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/CrosscutCoordinates.lean:65-115, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/CrosscutCoordinates.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/CrosscutCoordinates.lean.
/-- Any proper embedded crosscut of the complex unit disk has exact diameter
coordinates preserving the boundary. This imports the accepted Jordan-crosscut
classification rather than proving that classification again. -/
theorem exists_crosscut_coordinates (a : C(unitInterval, Disk))
    (ha : Function.Injective a)
    (ha0 : ‖(a 0 : ℂ)‖ = 1) (ha1 : ‖(a 1 : ℂ)‖ = 1)
    (hain : ∀ t, t ≠ 0 → t ≠ 1 → ‖(a t : ℂ)‖ < 1) :
    ∃ e : Disk ≃ₜ Disk, (∀ t, e (realDiameter t) = a t) ∧
      ∀ z : Disk, ‖(e z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  let C := sphere (0 : EuclideanSpace ℝ (Fin 2)) 1
  have hreg : jordanRegion C =
      closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1 := by
    rw [jordanRegion,
      Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension.inside_sphere, sphere_union_ball]
  let r : ↥(closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ≃ₜ
      jordanRegion C := Homeomorph.setCongr hreg.symm
  let A : C(unitInterval, jordanRegion C) :=
    (r : C(_, _)).comp ((complexDiskModel : C(Disk, ↥(closedBall
      (0 : EuclideanSpace ℝ (Fin 2)) 1))).comp a)
  have hA (t : unitInterval) :
      (A t : EuclideanSpace ℝ (Fin 2)) = Complex.orthonormalBasisOneI.repr (a t : ℂ) := rfl
  obtain ⟨d, hd, hdB⟩ :=
    Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension.exists_disk_crosscut_model
      Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension.isJordanCurve_sphere A
      (r.injective.comp (complexDiskModel.injective.comp ha))
      (by rw [hA, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact ha0)
      (by rw [hA, mem_sphere_zero_iff_norm, LinearIsometryEquiv.norm_map]; exact ha1)
      (by
        intro t ht0 ht1
        rw [Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_surface_graph_isotopy_extension.inside_sphere,
          mem_ball_zero_iff, hA, LinearIsometryEquiv.norm_map]
        exact hain t ht0 ht1)
      (Complex.orthonormalBasisOneI.repr (1 : ℂ)) (by simp)
  let e : Disk ≃ₜ Disk :=
    complexDiskModel.trans (d.trans (r.symm.trans complexDiskModel.symm))
  refine ⟨e, ?_, ?_⟩
  · intro t
    change complexDiskModel.symm (r.symm (d (complexDiskModel (realDiameter t)))) = a t
    change complexDiskModel.symm (r.symm (d
      (complexDiskModel (complexDiskModel.symm _)))) = a t
    rw [Homeomorph.apply_symm_apply, hd]
    exact (complexDiskModel.trans r).symm_apply_apply (a t)
  · intro z
    have hB := hdB (complexDiskModel z)
    rw [mem_sphere_zero_iff_norm, complexDiskModel_norm] at hB
    have he : ‖(e z : ℂ)‖ = ‖(d (complexDiskModel z) : EuclideanSpace ℝ (Fin 2))‖ := by
      change ‖(complexDiskModel.symm (r.symm (d (complexDiskModel z))) : ℂ)‖ = _
      rw [← complexDiskModel_norm, Homeomorph.apply_symm_apply]
      rfl
    rw [he]
    exact hB

end
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
