import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.Markov.Dehn.PlacedSpan
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.SourceCycles

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.PlacedSpan

open Set Function Topology Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source

variable {D B U : Set R3} {h : R3 ≃ₜ R3} {A : PreparedMeridian D B U h}
    {L : LiftedDisk (A.flatDisk.restrict D)} {S : DoubleCoverStep L} {W : Set L.ambient} (P : PlacedSpan S W)

abbrev lower := S.down ∘ P.lift

/-- An injective projected chart is already the required lower disk. -/
theorem spans_of_injective (hd : IsCompact D) (inj : InjOn P.lower D) : SpansIn A L W := by
  classical
  let := L.hausdorff
  let := isCompact_iff_compactSpace.mp hd
  let f : D → L.ambient := D.domRestrict P.lower
  have cf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (S.down.continuous.comp_continuousOn P.continuous)
  let e := Equiv.ofInjective f (fun x y eq => Subtype.ext (inj x.property y.property eq))
  let p : D ≃ₜ range f := (show Continuous e from cf.subtype_mk _).homeoOfEquivCompactToT2
  let := P.finite.fintype
  choose M eq using fun s : P.mesh.faces => P.affine s.val s.property
  refine ⟨range f,p,?_,?_,Finset.univ.image M,?_⟩
  · rintro _ ⟨z,rfl⟩
    exact P.within _ z.property
  · intro x hx
    exact (congrArg S.down (P.fixed x hx)).trans (S.commutes x)
  · intro x
    obtain ⟨s,hs,xs⟩ := P.mesh.mem_space_iff.mp (P.space.symm.subset x.property)
    exact ⟨M ⟨s,hs⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),eq ⟨s,hs⟩ xs⟩

variable (H : MeridianFrame D B)

abbrev coords := H.coords P.space

theorem plane_domain : (P.coords H).project '' P.mesh.space = H.triangle :=
  (congrArg (Set.image H.project) P.space).trans H.projected

theorem regular : closure (interior ((P.coords H).project '' P.mesh.space)) = (P.coords H).project '' P.mesh.space :=
  (P.plane_domain H).symm ▸ H.regular

theorem inside_source (x : R3) (hx : x ∈ P.mesh.space) (y : R3) (hy : y ∈ P.mesh.space)
    (ne : x ≠ y) (eq : P.lower x = P.lower y) : (P.coords H).project x ∈ interior ((P.coords H).project '' P.mesh.space) := by
  have xd := P.space.subset hx
  have off := (P.clear x xd y (P.space.subset hy) ne eq).1
  rw [P.plane_domain H]
  by_contra out
  exact off ((H.rim_iff xd).mpr ⟨subset_closure (H.projected.subset (mem_image_of_mem _ xd)),out⟩)

theorem two (x : R3) (hx : x ∈ P.mesh.space) (y : R3) (hy : y ∈ P.mesh.space) (z : R3) (hz : z ∈ P.mesh.space)
    (xy : P.lower x = P.lower y) (xz : P.lower x = P.lower z) : x = y ∨ x = z ∨ y = z :=
  (S.at_most_two _ _ _ xy xz).imp (P.embedded (P.space.subset hx) (P.space.subset hy))
    (fun rest => rest.imp (P.embedded (P.space.subset hx) (P.space.subset hz)) (P.embedded (P.space.subset hy) (P.space.subset hz)))

theorem physical_faces : ImmersedFaces P.mesh (L.projection ∘ P.lower) := by
  refine ⟨?_,P.affine⟩
  exact S.next.localProjection.isLocallyInjective.comp_right
    (continuousOn_iff_continuous_domRestrict.mp (P.space.symm ▸ P.continuous))
    (fun x y eq => Subtype.ext (P.embedded (P.space.subset x.property) (P.space.subset y.property) eq))

theorem curves : Finite P.diagram.graph.ConnectedComponent ∧ Nonempty (P.diagram.CurveRealization (P.coords H)) :=
  P.diagram.realize_curves (P.coords H) P.finite (P.regular H) (P.inside_source H) P.two

/-- The two ordered planar polygons of each double curve in this actual
projection are distinct. The signed traversal fixes their relative direction. -/
theorem exchange_free (H : MeridianFrame D B) (i : P.diagram.graph.ConnectedComponent) : P.diagram.componentExchange i ≠ i := by
  classical
  let vertices : P.mesh.vertices.Finite := P.mesh.vertices_eq.symm ▸ P.finite.biUnion (fun s _ => s.finite_toSet)
  let := vertices.fintype
  obtain ⟨T⟩ := P.diagram.signed_traversal (P.coords H) L.projection P.physical_faces
    (fun e => ⟨P.diagram.dis e,P.general e⟩) P.finite (P.regular H) (P.inside_source H)
  exact i.ind (fun v => (T.distinct v).symm)

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower.PlacedSpan
