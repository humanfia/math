-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/PairedPosition.lean.
-- Adapted from o150/x0392 at 715ed45, PairedPosition.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.SourceCycles
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.TransversePlacement
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.InnermostDoubleCap

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- A physically transverse diagram with its exact parameter polygons and no
self-paired component. The two triangles of each crossing are still recorded. -/
structure PairedDiagram {K : SimplicialComplex ℝ R3} (c : PlanarCoordinates K) {Y : Type*}
    (f : R3 → Y) (q : Y → R3) where
  diagram : CrossingDiagram K f
  curves : diagram.CurveRealization c
  finite : Finite diagram.graph.ConnectedComponent
  free : ∀ i, diagram.componentExchange i ≠ i
  clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space)
  two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z
  faces : ImmersedFaces K (q ∘ f)
  general : RegularCrossings K f (q ∘ f)

theorem paired_diagram_of_regular {K : SimplicialComplex ℝ R3} (c : PlanarCoordinates K) {Y : Type*}
    [TopologicalSpace Y] [T2Space Y] (f : R3 → Y) (q : Y → R3) (hq : IsLocallyInjective q)
    (fin : K.faces.Finite) (reg : closure (interior (c.project '' K.space)) = c.project '' K.space)
    (cf : ContinuousOn f K.space) (loc : IsLocallyInjective (K.space.domRestrict f))
    (aff : ∀ s ∈ K.faces, ∃ A : R3 →ᵃ[ℝ] R3, EqOn (q ∘ f) A (sourceHull s))
    (gen : RegularCrossings K f (q ∘ f))
    (clean : ∀ x ∈ K.space, ∀ y ∈ K.space, x ≠ y → f x = f y → c.project x ∈ interior (c.project '' K.space))
    (two : ∀ x ∈ K.space, ∀ y ∈ K.space, ∀ z ∈ K.space, f x = f y → f x = f z → x = y ∨ x = z ∨ y = z) :
    Nonempty (PairedDiagram c f q) := by
  classical
  have fv : K.vertices.Finite := K.vertices_eq.symm ▸ fin.biUnion (fun s _ => s.finite_toSet)
  let := fv.fintype
  obtain ⟨M⟩ := CrossingDiagram.of_general_position hq cf loc aff gen
  have faces := ImmersedFaces.of_tower cf loc hq aff
  obtain ⟨orient⟩ := M.signed_traversal c q faces gen fin reg clean
  obtain ⟨finite,⟨C⟩⟩ := M.realize_curves c fin reg clean two
  exact ⟨⟨M,C,finite,fun i => i.ind (fun v => (orient.distinct v).symm),clean,two,faces,gen⟩⟩

/-- Normalize an embedded PL disk in a two-sheeted tower in one relative step.
Each resulting double circle is paired with a distinct parameter circle, while
its lift stays embedded, fixes the clean rim, and meets the prescribed bounds. -/
theorem place_paired_diagram {E Y : Type*} [TopologicalSpace E] [T2Space E]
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
    ∃ (J : SimplicialComplex ℝ R3) (g : R3 → E) (U : Set R3) (d : PlanarCoordinates J),
      J.faces.Finite ∧ J.space = K.space ∧ d.project = c.project ∧ d.lift = c.lift ∧
      ContinuousOn g K.space ∧ InjOn g K.space ∧ (∀ x : K.space, (x,g x) ∈ W) ∧
      IsOpen U ∧ R ⊆ U ∧ EqOn g f (K.space ∩ U) ∧ Nonempty (PairedDiagram d (π ∘ g) r) := by
  obtain ⟨J,g,U,fj,space,cg,ig,within,ou,ru,fixed,affg,general⟩ :=
    transverse_placement π pLoc r rLoc K fin f cf inj aff cr clean W ow inside
  let d : PlanarCoordinates J := ⟨c.project,c.lift,space.symm ▸ c.left⟩
  have reg' : closure (interior (d.project '' J.space)) = d.project '' J.space := by
    change closure (interior (c.project '' J.space)) = c.project '' J.space
    rwa [space]
  have cj : ContinuousOn g J.space := space.symm ▸ cg
  have ij : InjOn g J.space := space.symm ▸ ig
  have localg : IsLocallyInjective (J.space.domRestrict (π ∘ g)) := pLoc.isLocallyInjective.comp_right
    (continuousOn_iff_continuous_domRestrict.mp cj) (fun a b eq => Subtype.ext (ij a.2 b.2 eq))
  refine ⟨J,g,U,d,fj,space,rfl,rfl,cg,ig,within,ou,ru,fixed,
    paired_diagram_of_regular d _ r rLoc.isLocallyInjective fj reg' (pLoc.continuous.comp_continuousOn cj)
      localg affg ?_ ?_ ?_⟩
  · intro e
    obtain ⟨z,hz⟩ := e.hit
    have data := general e.s e.hs e.t e.ht ⟨z.1,hz.1,z.2,hz.2⟩
    exact ⟨data.1,data.2.2.2⟩
  · intro x hx y hy ne eq
    obtain ⟨s,hs,xs⟩ := J.mem_space_iff.mp hx
    obtain ⟨t,ht,yt⟩ := J.mem_space_iff.mp hy
    have dis := (general s hs t ht ⟨x,xs,y,yt,ne,eq⟩).2.2.1
    change c.project x ∈ interior (c.project '' J.space)
    rw [space]
    by_contra outside
    exact Set.disjoint_left.mp dis xs (ru (rim x (space ▸ hx) outside))
  · intro x hx y hy z hz hxy hxz
    exact (two _ _ _ hxy hxz).imp (ij hx hy) (fun h => h.imp (ij hx hz) (ij hy hz))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
