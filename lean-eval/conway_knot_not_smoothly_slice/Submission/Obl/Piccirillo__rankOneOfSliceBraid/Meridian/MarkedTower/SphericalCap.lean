-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SphericalCap.lean.
-- Adapted from o150/x0392 at 715ed45, SphericalCap.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SphericalChart
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.JordanPartner
import Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.CirclePosition.Schoenflies

open Set Function Topology
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Submission.Lib.SquareTubeGeometry (Square)
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves (jordanCurve_range)
open Submission.Obl.Piccirillo__matchCollaredSolidTori.TorusCurves.Annular.CirclePosition
  (jordan_schoenflies_of_homeomorph)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower

/-- Parametrized planar Schoenflies on the actual boundary polygon. -/
theorem extend_parameterized_polygon (J : PolygonalCircle) (f : C(J.carrier,Plane))
    (fi : Injective f) : ∃ h : Plane ≃ₜ Plane, ∀ x : J.carrier, h x.val = f x := by
  obtain ⟨p,hp⟩ := J.isConnected_interiorRegion.nonempty
  obtain ⟨u,_,rim⟩ := centered_polygon_chart J hp
  let e : J.carrier ≃ₜ Square := (u.image J.carrier).trans (Homeomorph.setCongr rim)
  let j : C(Square,J.carrier) := (e.symm : C(Square,J.carrier))
  let a := (ContinuousMap.subtypeVal J.carrier).comp j
  let b := f.comp j
  have ra : range a = J.carrier := by
    ext z
    constructor
    · rintro ⟨x,rfl⟩
      exact (j x).property
    · intro hz
      obtain ⟨y,hy⟩ := e.symm.surjective ⟨z,hz⟩
      exact ⟨y,congrArg Subtype.val hy⟩
  have rb : range b = range f := e.symm.surjective.range_comp f
  have ja := jordanCurve_range a (Subtype.val_injective.comp e.symm.injective)
  have jb := jordanCurve_range b (fi.comp e.symm.injective)
  rw [ra] at ja
  rw [rb] at jb
  let _ : CompactSpace J.carrier := isCompact_iff_compactSpace.mp J.isCompact_carrier
  let k := (f.continuous.isClosedEmbedding fi).isEmbedding.toHomeomorph
  exact jordan_schoenflies_of_homeomorph ja jb k

/-- A prescribed injective polygon on a spherical component extends to an
open plane chart. Its compact polygonal disk has precisely the marked frontier. -/
theorem cap_on_spherical_component {M : Type*} [TopologicalSpace M] [T2Space M]
    (s : M ≃ₜ RimSphere) (J : PolygonalCircle) (f : C(J.carrier,M)) (fi : Injective f) :
    ∃ k : C(Plane,M), IsOpenEmbedding k ∧ (∀ x : J.carrier, k x.val = f x) ∧
      frontier (k '' J.closedRegion) = k '' J.carrier := by
  obtain ⟨k,ke,mark⟩ := sphere_chart_of_planar_extension s J f fi (extend_parameterized_polygon J)
  exact ⟨k,ke,mark,frontier_of_open_polygon_chart J ke⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower
