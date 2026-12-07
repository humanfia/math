-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/TowerGeometry/Descent.lean.
-- Adapted from o150/x0392 at 715ed45, TowerGeometry/Descent.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry.SectionTower
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PlanarDiskPlacement
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.ResolveProjection
import Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage.TrianglePolygon

open Set Function Topology LeanEval.KnotTheory
open Submission.Lib.PolyhedralPairs
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Tower
open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
open Submission.Obl.Piccirillo__plBallOfPolyhedralBoundaryImage (trianglePolygon trianglePolygon_region)

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry

private theorem at_most_two {X : Type} [TopologicalSpace X] {f : C(X,R3)} {L : LiftedDisk f}
    (S : DoubleCoverStep L) (a b c : S.space) (ab : S.down a = S.down b) (ac : S.down a = S.down c) :
    a = b ∨ a = c ∨ b = c := by
  obtain ⟨e⟩ := S.twoSheets (S.cover a)
  let A : S.cover ⁻¹' {S.cover a} := ⟨a,rfl⟩
  let B : S.cover ⁻¹' {S.cover a} := ⟨b,Subtype.ext ab.symm⟩
  let C : S.cover ⁻¹' {S.cover a} := ⟨c,Subtype.ext ac.symm⟩
  rcases (by decide : ∀ i j k : Fin 2, i = j ∨ i = k ∨ j = k) (e.symm A) (e.symm B) (e.symm C)
    with eq|eq|eq
  · exact Or.inl (congrArg Subtype.val (e.symm.injective eq))
  · exact Or.inr (Or.inl (congrArg Subtype.val (e.symm.injective eq)))
  · exact Or.inr (Or.inr (congrArg Subtype.val (e.symm.injective eq)))

private theorem clean_projected_rim {Y : Type} (q : Y → R3) (b : AffineBasis (Fin 4) ℝ R3)
    (p : AffineBasis (Fin 3) ℝ Plane) (h : R3 ≃ₜ R3) (a : triangle p → Y)
    (rim : ∀ z : triangle p, z.val ∈ frontier (triangle p) → q (a z) = h (sectionMap b p z.val))
    (proper : ∀ z : triangle p, z.val ∈ interior (triangle p) → q (a z) ∈ h '' interior (solid b)) :
    ∀ z : triangle p, z.val ∈ frontier (triangle p) → ∀ w, a z = a w → z = w := by
  intro z hz w eq
  by_cases hi : w.val ∈ interior (triangle p)
  · obtain ⟨x,hx,ex⟩ := proper w hi
    have same := h.injective (ex.trans ((congrArg q eq).symm.trans (rim z hz)))
    exact (((sectionMap_frontier b p z.property).mpr hz).2 (same ▸ hx)).elim
  · have hw : w.val ∈ frontier (triangle p) := ⟨subset_closure w.property,hi⟩
    exact Subtype.ext ((leftInverse_sectionMap b p).injective
      (h.injective ((rim z hz).symm.trans ((congrArg q eq).trans (rim w hw)))))

/-- Resolve the projection through one two-sheeted tower map. Compact rim
values stay fixed, and injectivity keeps every interior parameter on the
prescribed open side after the tube surgeries. -/
theorem descend_one_section (b : AffineBasis (Fin 4) ℝ R3) (p : AffineBasis (Fin 3) ℝ Plane)
    (h : R3 ≃ₜ R3) {f : C(triangle p,R3)}
    (old : ∀ z : triangle p, z.val ∈ frontier (triangle p) → f z = h (sectionMap b p z.val))
    (L : LiftedDisk f) (S : DoubleCoverStep L) (d : MarkedSection S.next (h '' interior (solid b))) :
    Nonempty (MarkedSection L (h '' interior (solid b))) := by
  classical
  let _ := L.hausdorff
  let _ := S.hausdorff
  let T := triangle p
  let O := L.projection ⁻¹' (h '' interior (solid b))
  have op : IsOpen O := (h.isOpenMap _ isOpen_interior).preimage L.projection.continuous
  have pd : IsLocalHomeomorph S.down := S.openNeighborhood.isOpenEmbedding_subtypeVal.isLocalHomeomorph.comp
    S.covering.isLocalHomeomorph
  have ct : IsCompact T := (finite_range p).isCompact_convexHull ℝ
  have cv : Convex ℝ T := convex_convexHull ℝ _
  have ni : (interior T).Nonempty := ⟨_,p.centroid_mem_interior_convexHull⟩
  have reg := (cv.closure_interior_eq_closure_of_nonempty_interior ni).trans ct.isClosed.closure_eq
  have rf (z : T) (hz : z.val ∈ frontier T) :
      L.projection (S.down (d.disk z)) = h (sectionMap b p z.val) := by
    change S.next.projection (d.disk z) = _
    rw [d.rim z hz,S.next.projects,old z hz]
  have clean := clean_projected_rim L.projection b p h (S.down ∘ d.disk) rf d.proper
  have inner (z : T) (out : z.val ∉ frontier T) : z.val ∈ interior T :=
    not_not.mp fun no => out ⟨subset_closure z.property,no⟩
  have oldSide (z : T) (out : z.val ∉ frontier T) : S.down (d.disk z) ∈ O := d.proper z (inner z out)
  have cr := ct.of_isClosed_subset isClosed_frontier ct.isClosed.frontier_subset
  obtain ⟨N,U,_,contains,keep,_,side⟩ := place_planar_disk (E := S.space) (Y := L.ambient) (D := T)
    (R := frontier T) (O := O) S.down pd (at_most_two S)
    L.projection L.localProjection ct (ni.mono interior_subset) reg (sectionProjection b p) (sectionMap b p)
    (leftInverse_sectionMap b p) (cuts_embedded_triangle (sectionMap b p) p) d.disk d.injective d.affine cr
    ct.isClosed.frontier_subset (fun x hx => ⟨subset_closure hx.1,hx.2⟩) clean op
    oldSide univ isOpen_univ (fun x => mem_univ _)
  let a (z : T) := S.down (N.disk z.val)
  have rimA (z : T) (hz : z.val ∈ frontier T) : a z = S.down (d.disk z) := congrArg S.down (keep z (contains hz))
  have properA (z : T) (hz : z.val ∈ interior T) : a z ∈ O := side ⟨z.property,fun rh => rh.2 hz⟩
  have cleanA := clean_projected_rim L.projection b p h a
    (fun z hz => (congrArg L.projection (rimA z hz)).trans (rf z hz)) properA
  have cf : ContinuousOn (S.down ∘ N.upstairs) N.mesh.space := S.down.continuous.comp_continuousOn N.continuous
  let D := CrossingDiagram.planeDomain N.coords
  have domain : D = T := N.domain
  have regularD : closure (interior D) = D := by rw [domain]; exact reg
  have convexD : Convex ℝ D := by rw [domain]; exact cv
  have poly : (trianglePolygon p).closedRegion = D := (trianglePolygon_region p).trans domain.symm
  have sideD : ∀ x ∈ D, ∀ y ∈ D, x ≠ y → S.down (N.disk x) = S.down (N.disk y) → S.down (N.disk x) ∈ O := by
    intro x hx y hy ne eq
    let z : T := ⟨x,domain.subset hx⟩
    let w : T := ⟨y,domain.subset hy⟩
    apply properA z
    by_contra no
    exact ne (congrArg Subtype.val (cleanA z ⟨subset_closure z.property,no⟩ w eq))
  obtain ⟨g,cg,gi,fix,within,F,form⟩ := N.diagram.resolve L.localProjection cf N.finite
    (trianglePolygon p) poly regularD convexD op sideD
  change ContinuousOn g D at cg
  change InjOn g D at gi
  change EqOn g (S.down ∘ N.disk) (frontier D) at fix
  change g '' D ⊆ (S.down ∘ N.disk) '' D ∪ O at within
  change ∀ x ∈ D, ∃ A ∈ F, L.projection (g x) = A x at form
  rw [domain] at cg gi fix within form
  let k : C(T,L.ambient) := ⟨T.domRestrict g,continuousOn_iff_continuous_domRestrict.mp cg⟩
  have marked (z : T) (hz : z.val ∈ frontier T) : k z = L.disk z :=
    (fix hz).trans ((rimA z hz).trans ((congrArg S.down (d.rim z hz)).trans (S.commutes z)))
  refine ⟨⟨k,fun x y eq => Subtype.ext (gi x.property y.property eq),marked,fun z hz => ?_,
    F,fun z => form z.val z.property⟩⟩
  change g z.val ∈ O
  rcases within (mem_image_of_mem g z.property) with ⟨w,hw,eq⟩ | ok
  · by_cases wi : w ∈ interior T
    · exact eq ▸ properA ⟨w,hw⟩ wi
    · have fw : w ∈ frontier T := ⟨subset_closure hw,wi⟩
      have same := gi hw z.property ((fix fw).trans eq)
      exact (wi (same.symm ▸ hz)).elim
  · exact ok

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TowerGeometry
