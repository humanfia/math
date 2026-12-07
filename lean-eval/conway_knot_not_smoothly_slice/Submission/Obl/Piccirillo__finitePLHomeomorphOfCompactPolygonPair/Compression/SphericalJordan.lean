-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/SphericalJordan.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.JordanPartner
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.CirclePosition.Schoenflies

/-! A circle on a spherical frontier component bounds a disk with its
specified parametrization, by the accepted relative planar Schoenflies theorem. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology

open Set Function Metric Topology LeanEval.KnotTheory
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves
open Submission.Lib.RoundTubeGeometry (squareAngle)

abbrev Plane := EuclideanSpace ℝ (Fin 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_surface_graph_isotopy_extension.planeCircleHomeomorph, obligation o071, Submission/Obl/hs_surface_graph_isotopy_extension/AngularCoordinates.lean:13-18, lib 73afa41051ce.
--   where it stands there: namespace Submission.Obl.hs_surface_graph_isotopy_extension | open Set Metric | section
/-- The standard complex coordinate identifies the two unit circles. -/
def planeCircleHomeomorph : Circle ≃ₜ sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype (fun z => by
    change z ∈ sphere (0 : ℂ) 1 ↔ Complex.orthonormalBasisOneI.repr z ∈ sphere 0 1
    rw [mem_sphere_zero_iff_norm, mem_sphere_zero_iff_norm,
      Complex.orthonormalBasisOneI.repr.norm_map])

theorem jordan_range (c : C(Circle,Plane)) (hc : Injective c) : Schoenflies.IsJordanCurve (range c) := by
  let d := c.comp (⟨squareAngle,squareAngle.continuous⟩ : C(Submission.Lib.SquareTubeGeometry.Square,Circle))
  have j := jordanCurve_range d (hc.comp squareAngle.injective)
  have cover : range d = range c := squareAngle.surjective.range_comp c
  exact cover ▸ j

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk.exists_plane_circle_extension, obligation o307, Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Jordan.lean:14-31, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk | open Set Metric
/-- Schoenflies in the exact circle parametrization used by the disk obligation. -/
theorem exists_plane_circle_extension (c : C(Circle, Plane)) (hc : Function.Injective c) :
    ∃ F : Plane ≃ₜ Plane,
      ∀ z : Circle, F (Complex.orthonormalBasisOneI.repr (z : ℂ)) = c z := by
  let e := planeCircleHomeomorph
  let ec := (c.continuous.isClosedEmbedding hc).isEmbedding.toHomeomorph
  let coord : C(Circle,Plane) := ⟨fun z => (e z).val,continuous_subtype_val.comp e.continuous⟩
  have cover : range coord = sphere (0 : Plane) 1 := by
    change range (Subtype.val ∘ e) = _
    rw [e.surjective.range_comp,Subtype.range_coe]
  have standard : Schoenflies.IsJordanCurve (sphere (0 : Plane) 1) :=
    cover ▸ jordan_range coord (Subtype.val_injective.comp e.injective)
  obtain ⟨F, hF⟩ :=
    Annular.CirclePosition.jordan_schoenflies_of_homeomorph
      standard
      (jordan_range c hc)
      (e.symm.trans ec)
  refine ⟨F, fun z => ?_⟩
  have hh := hF (e z)
  simp only [Homeomorph.trans_apply, e.symm_apply_apply] at hh
  have heval : (e z : Plane) = Complex.orthonormalBasisOneI.repr (z : ℂ) := by
    rfl
  rw [heval] at hh
  exact hh

/-- Straighten the entire image of a circle by an ambient homeomorphism of the plane. -/
theorem straighten_plane_circle (c : C(Circle,Plane)) (hc : Injective c) :
    ∃ H : Plane ≃ₜ Plane, H '' range c = sphere (0 : Plane) 1 := by
  obtain ⟨F,hF⟩ := exists_plane_circle_extension c hc
  refine ⟨F.symm,Set.ext fun x => ⟨?_,?_⟩⟩
  · rintro ⟨y,⟨z,rfl⟩,rfl⟩
    rw [← hF z,F.symm_apply_apply]
    exact (planeCircleHomeomorph z).property
  · intro hx
    obtain ⟨z,hz⟩ := planeCircleHomeomorph.surjective ⟨x,hx⟩
    refine ⟨c z,mem_range_self z,?_⟩
    rw [← hF z,F.symm_apply_apply]
    exact congrArg Subtype.val hz

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk.exists_spherical_jordan_disk, obligation o307, Submission/Obl/hs_sphere_boundary_corner_region_embedded_disk/Jordan.lean:50-87, lib 73afa41051ce.
--   where it stands there: section | namespace Submission.Obl.hs_sphere_boundary_corner_region_embedded_disk | open Set Metric
/-- Every parametrized embedded circle on a topological two-sphere bounds an
embedded disk with the same boundary parametrization. -/
theorem exists_spherical_jordan_disk {X : Type*} [TopologicalSpace X] [T2Space X]
    (e : X ≃ₜ sphere (0 : R3) 1) (c : C(Circle, X)) (hc : Function.Injective c) :
    ∃ d : C(RoundDisk, X), Function.Injective d ∧ ∀ z : Circle, d (roundRim z) = c z := by
  let : SimplyConnectedSpace (sphere (0 : R3) 1) :=
    simplyConnected_sphere
  let : SimplyConnectedSpace X := e.toHomotopyEquiv.simplyConnectedSpace
  obtain ⟨p, hp⟩ := exists_point_outside_circle c hc
  let : Fact (Module.finrank ℝ R3 = 2 + 1) := ⟨by simp [R3]⟩
  let ep : ({p}ᶜ : Set X) ≃ₜ ({e p}ᶜ : Set (sphere (0 : R3) 1)) :=
    e.subtype (fun x => by
      change x ≠ p ↔ e x ≠ e p
      exact e.injective.ne_iff.symm)
  let P : ({p}ᶜ : Set X) ≃ₜ Plane := ep.trans
    ((Homeomorph.setCongr (stereographic'_source (n := 2) (e p)).symm).trans
      ((stereographic' 2 (e p)).toHomeomorphSourceTarget.trans
        ((Homeomorph.setCongr (stereographic'_target (e p))).trans (Homeomorph.Set.univ _))))
  let cp : C(Circle, ({p}ᶜ : Set X)) :=
    ⟨fun z => ⟨c z, fun hz => hp ⟨z, hz⟩⟩, c.continuous.subtype_mk _⟩
  let a : C(Circle, Plane) := (P : C(_, _)).comp cp
  have ha : Function.Injective a := by
    intro z w hzw
    exact hc (congrArg Subtype.val (P.injective hzw))
  obtain ⟨F, hF⟩ := exists_plane_circle_extension a ha
  let d : C(RoundDisk, X) :=
    ⟨fun z => (P.symm (F (Complex.orthonormalBasisOneI.repr (z : ℂ))) : X),
      continuous_subtype_val.comp (P.symm.continuous.comp
        (F.continuous.comp (Complex.orthonormalBasisOneI.repr.continuous.comp
          continuous_subtype_val)))⟩
  refine ⟨d, ?_, ?_⟩
  · exact Subtype.val_injective.comp (P.symm.injective.comp
      (F.injective.comp (Complex.orthonormalBasisOneI.repr.injective.comp
        Subtype.val_injective)))
  · intro z
    change (P.symm (F (Complex.orthonormalBasisOneI.repr (z : ℂ))) : X) = c z
    rw [hF z]
    exact congrArg Subtype.val (P.symm_apply_apply (cp z))

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.SphericalTopology
