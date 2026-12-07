-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Orientation/LiftedSupport.lean.
-- Adapted from o150/x0392 at 715ed45, Orientation/LiftedSupport.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DiskDescent/LiftedSupport.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Orientation.MarkedCells
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.LiftedCycle

/-! Uniform support of the two lifted sheets, at positive prism width, in the
original triangulation of the disk. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal

open Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrientedSheets

open Set Function Geometry LeanEval.KnotTheory Topology Filter
open PlanarCoordinates
open PolygonClocks.Meridian SpatialPrism

noncomputable section
variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}
    {M : CrossingDiagram K f} {c : PlanarCoordinates K} [Fintype K.vertices] {q : Y → R3}
    {S : M.SignedTraversal c q}

def sourceSide (first : Bool) (z : R3 × R3) := if first then z.1 else z.2

def faceSide (first : Bool) (e : CrossingPair K f) := if first then e.s else e.t

def NearbyOn (S : M.SignedTraversal c q) (first : Bool) (v : M.nodes) (u : Finset R3) : Prop :=
  ∃ w : M.nodes, (w = v ∨ w = S.next.symm v ∨ w = S.next v) ∧ u = faceSide first (S.edgeAt w)

theorem nearby_on_core (first : Bool) {v : M.nodes} {z : R3 × R3}
    (hz : z ∈ orderedFacePoints f (S.edgeAt v).s (S.edgeAt v).t)
    {u : Finset R3} (hu : u ∈ K.faces) (tri : u.card = 3) (inFace : sourceSide first z ∈ sourceHull u) :
    S.NearbyOn first v u := by
  let e := S.edgeAt v
  cases first with
  | true =>
    let k : CrossingPair K f := ⟨u,e.t,hu,e.ht,tri,e.tc,z,inFace,hz.2⟩
    obtain ⟨w,near,eq⟩ := S.meeting_labels (k := k) hz ⟨inFace,hz.2⟩
    exact ⟨w,near,congrArg CrossingPair.s eq⟩
  | false =>
    let k : CrossingPair K f := ⟨e.s,u,e.hs,hu,e.sc,tri,z,hz.1,inFace,hz.2.2⟩
    obtain ⟨w,near,eq⟩ := S.meeting_labels (k := k) hz ⟨hz.1,inFace,hz.2.2⟩
    exact ⟨w,near,congrArg CrossingPair.t eq⟩

namespace Cells
variable [TopologicalSpace Y] (C : S.Cells) (H : ImmersedFaces K (q ∘ f)) (cf : ContinuousOn f K.space)

def arc (v : M.nodes) : LiftedArc (physicalCoordinates ∘ q) (C.mark v).cell where
  path := ⟨fun t => f (S.arcPoint v t).1,S.continuous_arc cf v⟩
  projects t := (S.physical_arc H v t).trans ((C.mark v).core_eq _).symm

theorem arc_joins (v : M.nodes) : (C.arc H cf v).path 1 = (C.arc H cf (S.next v)).path 0 := by
  simp [arc,arcPoint]

theorem charts (hq : IsLocalHomeomorph q) : Nonempty (∀ v, ArcChart (C.arc H cf v)) := by
  have loc : IsLocalHomeomorph (physicalCoordinates ∘ q) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isLocalHomeomorph.comp hq
  exact ⟨fun v => Classical.choice ((C.arc H cf v).choose_chart loc)⟩

variable [T2Space Y]

/-- On any closed source neighborhood missing the opposite source arc, the
points mapping into the thin cell belong only to this sheet's three faces.
One width works for every edge, every source face and every cell parameter. -/
theorem narrow_support (A : ∀ v, ArcChart (C.arc H cf v)) (two : AtMostTwo K f) (fin : K.faces.Finite)
    (side : Bool) (Z : Set R3) (cl : IsClosed Z) :
    ∀ᶠ ε in 𝓝[>] (0:ℝ), ∀ (v : M.nodes), (∀ t, sourceSide (!side) (S.arcPoint v t) ∉ Z) →
      ∀ u ∈ K.faces, u.card = 3 → ∀ x ∈ sourceHull u ∩ Z, ∀ p : PrismCoordinates,
        inBox ε p → f x = (A v).liftCell ε p → S.NearbyOn side v u := by
  classical
  let := CrossingPair.finite K f fin
  let : Finite M.nodes := ((finite_range M.a).union (finite_range M.b)).to_subtype
  let := fin.to_subtype
  have near (v : M.nodes) (u : K.faces) :
      ∀ᶠ ε in 𝓝 (0:ℝ), ∀ t : UnitCell, (∀ s, sourceSide (!side) (S.arcPoint v s) ∉ Z) →
        u.val.card = 3 → (A v).liftCell ε (expand ε t) ∈ f '' (sourceHull u.val ∩ Z) → S.NearbyOn side v u.val := by
    by_cases left : S.NearbyOn side v u.val
    · exact .of_forall fun _ _ _ _ _ => left
    by_cases miss : ∀ s, sourceSide (!side) (S.arcPoint v s) ∉ Z
    · by_cases tri : u.val.card = 3
      · have closed : IsClosed (f '' (sourceHull u.val ∩ Z)) :=
          (((u.val.finite_toSet.isCompact_convexHull ℝ).inter_right cl).image_of_continuousOn
            (cf.mono (inter_subset_left.trans (K.convexHull_subset_space u.property)))).isClosed
        apply uniform_at_fiber
        intro t
        have no : (A v).liftCell 0 (expand 0 t) ∉ f '' (sourceHull u.val ∩ Z) := by
          rw [ArcChart.zero_lift]
          rintro ⟨x,⟨hx,hZ⟩,eq⟩
          let z := S.arcPoint v t.2
          have hz := S.arcPoint_mem v t.2
          have eq' : f x = f z.1 := eq
          have possible := two x (K.convexHull_subset_space u.property hx) z.1
            (K.convexHull_subset_space (S.edgeAt v).hs hz.1) z.2
            (K.convexHull_subset_space (S.edgeAt v).ht hz.2.1) eq' (eq'.trans hz.2.2.2)
          have options : x = z.1 ∨ x = z.2 := possible.elim Or.inl (fun h => Or.inr (h.resolve_right hz.2.2.1))
          apply left
          apply nearby_on_core side hz u.property tri
          cases side <;> rcases options with h|h <;> subst x
          · exact False.elim (miss t.2 hZ)
          · exact hx
          · exact hx
          · exact False.elim (miss t.2 hZ)
        have event : ∀ᶠ z : ℝ × UnitCell in 𝓝 (0,t), (A v).liftCell z.1 (expand z.1 z.2) ∉ f '' (sourceHull u.val ∩ Z) :=
          (A v).continuous_zero t (closed.isOpen_compl.mem_nhds no)
        exact event.mono fun _ h _ _ inside => (h inside).elim
      · exact .of_forall fun _ _ _ ht _ => (tri ht).elim
    · exact .of_forall fun _ _ hm _ _ => (miss hm).elim
  have all := eventually_all.mpr (fun v => eventually_all.mpr (near v))
  filter_upwards [all.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with ε use pos v away u hu tri x hx p hp eq
  obtain ⟨t,rfl⟩ := expand_surjective (show 0 < ε from pos) hp
  exact use v ⟨u,hu⟩ t away tri ⟨x,hx,eq⟩

end Cells
end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints.CrossingDiagram.SignedTraversal
