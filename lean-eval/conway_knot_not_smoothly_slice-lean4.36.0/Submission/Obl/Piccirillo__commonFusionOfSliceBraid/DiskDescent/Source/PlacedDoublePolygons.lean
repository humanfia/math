-- Adapted from this LOT tree, o150/x0355 at 6e59bba,
-- Submission/Obl/Piccirillo__straightenTriangleRelativeToRim/PlacedDoublePolygons.lean.
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.TransversePlacement
import Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source.DoublePolygons

open Set Function Geometry LeanEval.KnotTheory
open Submission.Obl.Piccirillo__collarTriangulatedRegion.Moise (PolygonalCircle)

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source

/-- A relative perturbation of an embedded disk upstairs in a double cover yields
a mesh with transverse crossings and finitely many disjoint polygonal double curves.
Both a neighborhood of the marked rim and the prescribed position constraints survive. -/
theorem place_double_polygons {E Y : Type*} [TopologicalSpace E] [T2Space E]
    [TopologicalSpace Y] [T2Space Y] (π : E → Y) (pLoc : IsLocalHomeomorph π)
    (two : ∀ a b d : E, π a = π b → π a = π d → a = b ∨ a = d ∨ b = d)
    (r : Y → R3) (rLoc : IsLocalHomeomorph r)
    (K : SimplicialComplex ℝ R3) (fin : K.faces.Finite) (c : PlanarCoordinates K)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (f : R3 → E) (cf : ContinuousOn f K.space) (inj : InjOn f K.space)
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (r ∘ π ∘ f) A (sourceHull s))
    {R : Set R3} (cr : IsCompact R)
    (rim : ∀ x ∈ K.space, c.project x ∉ interior (c.project '' K.space) → x ∈ R)
    (clean : ∀ x ∈ R, ∀ y ∈ K.space, π (f x) = π (f y) → x = y)
    (W : Set (K.space × E)) (ow : IsOpen W) (inside : ∀ x : K.space, (x,f x) ∈ W) :
    ∃ (J : SimplicialComplex ℝ R3) (g : R3 → E) (U : Set R3) (M : CrossingDiagram J (π ∘ g)),
      J.faces.Finite ∧ J.space = K.space ∧ ContinuousOn g K.space ∧ InjOn g K.space ∧
      (∀ x : K.space, (x,g x) ∈ W) ∧ IsOpen U ∧ R ⊆ U ∧ EqOn g f (K.space ∩ U) ∧
      (∀ s ∈ J.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (r ∘ π ∘ g) A (sourceHull s)) ∧
      (∀ e : CrossingPair J (π ∘ g), Disjoint (sourceHull e.s) U ∧
        ∀ u : Finset R3, u ⊆ e.s ∪ e.t → u.card ≤ 4 → AffineIndependent ℝ (fun v : u => r (π (g v)))) ∧
      Finite M.graph.ConnectedComponent ∧ ∃ C : M.graph.ConnectedComponent → PolygonalCircle,
        Pairwise (fun i j => Disjoint (C i).carrier (C j).carrier) ∧
        c.project '' {x ∈ K.space | ∃ y ∈ K.space, x ≠ y ∧ π (g x) = π (g y)} = ⋃ i, (C i).carrier := by
  obtain ⟨J,g,U,fj,space,cg,ig,within,ou,ru,fixed,affg,general⟩ :=
    transverse_placement π pLoc r rLoc K fin f cf inj aff cr clean W ow inside
  let c' : PlanarCoordinates J := ⟨c.project,c.lift,space.symm ▸ c.left⟩
  have reg' : closure (interior (c'.project '' J.space)) = c'.project '' J.space := by
    change closure (interior (c.project '' J.space)) = c.project '' J.space
    rwa [space]
  have cj : ContinuousOn g J.space := space.symm ▸ cg
  have ij : InjOn g J.space := space.symm ▸ ig
  have loc : IsLocallyInjective (J.space.domRestrict (π ∘ g)) := pLoc.isLocallyInjective.comp_right
    (continuousOn_iff_continuous_domRestrict.mp cj) (fun a b eq => Subtype.ext (ij a.2 b.2 eq))
  have hit (e : CrossingPair J (π ∘ g)) : collides (π ∘ g) e.s e.t := by
    obtain ⟨z,hz⟩ := e.hit
    exact ⟨z.1,hz.1,z.2,hz.2⟩
  obtain ⟨M⟩ := CrossingDiagram.of_general_position rLoc.isLocallyInjective
    (pLoc.continuous.comp_continuousOn cj) loc affg (fun e =>
      ⟨(general e.s e.hs e.t e.ht (hit e)).1,(general e.s e.hs e.t e.ht (hit e)).2.2.2⟩)
  have clear (x) (hx : x ∈ J.space) (y) (hy : y ∈ J.space) (ne : x ≠ y) (eq : π (g x) = π (g y)) :
      c'.project x ∈ interior (c'.project '' J.space) := by
    obtain ⟨s,hs,xs⟩ := J.mem_space_iff.mp hx
    obtain ⟨t,ht,yt⟩ := J.mem_space_iff.mp hy
    have dis := (general s hs t ht ⟨x,xs,y,yt,ne,eq⟩).2.2.1
    change c.project x ∈ interior (c.project '' J.space)
    rw [space]
    by_contra outside
    exact Set.disjoint_left.mp dis xs (ru (rim x (space ▸ hx) outside))
  have two' (x) (hx : x ∈ J.space) (y) (hy : y ∈ J.space) (z) (hz : z ∈ J.space)
      (hxy : π (g x) = π (g y)) (hxz : π (g x) = π (g z)) : x = y ∨ x = z ∨ y = z :=
    (two _ _ _ hxy hxz).imp (ij hx hy) (fun h => h.imp (ij hx hz) (ij hy hz))
  obtain ⟨finite,C,dis,cover⟩ := M.polygonal_locus c' fj reg' clear two'
  refine ⟨J,g,U,M,fj,space,cg,ig,within,ou,ru,fixed,affg,fun e => (general e.s e.hs e.t e.ht (hit e)).2.2,
    finite,C,dis,?_⟩
  change c.project '' {x ∈ J.space | ∃ y ∈ J.space, x ≠ y ∧ π (g x) = π (g y)} = _ at cover
  rwa [space] at cover

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.DiskDescent.Source
