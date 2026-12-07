-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/DoubleEdgeIncidence.lean.
-- Adapted from o150/x0392 at 715ed45, DoubleEdgeIncidence.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CrossingDiagram
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.SourceEdgeIncidence

open Set Function Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

variable {K : SimplicialComplex ℝ R3} {Y : Type*} {f : R3 → Y}

theorem swap_mem_face_points {s t : Finset R3} {z : R3 × R3} :
    z.swap ∈ orderedFacePoints f t s ↔ z ∈ orderedFacePoints f s t :=
  ⟨fun h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩,
    fun h => ⟨h.2.1,h.1,h.2.2.1.symm,h.2.2.2.symm⟩⟩

def CrossingPair.swap (e : CrossingPair K f) : CrossingPair K f where
  s := e.t
  t := e.s
  hs := e.ht
  ht := e.hs
  sc := e.tc
  tc := e.sc
  hit := by obtain ⟨z,hz⟩ := e.hit; exact ⟨z.swap,swap_mem_face_points.mpr hz⟩

theorem CrossingPair.swap_swap (e : CrossingPair K f) : e.swap.swap = e := CrossingPair.eq_of_faces rfl rfl

private theorem two_cells_edge_left (c : PlanarCoordinates K) (fin : K.faces.Finite)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space) (e : CrossingPair K f)
    {z : R3 × R3} (hz : z ∈ orderedFacePoints f e.s e.t)
    (openLeft : c.project z.1 ∈ interior (c.project '' K.space)) (edge : (carrierFace K z.1).card = 2)
    (full : carrierFace K z.2 = e.t) :
    ∃ l r : CrossingPair K f, l ≠ r ∧ ∀ k : CrossingPair K f,
      (z ∈ orderedFacePoints f k.s k.t ↔ k = l ∨ k = r) := by
  let u := carrierFace K z.1
  have sx := carrierFace_spec K (K.convexHull_subset_space e.hs hz.1)
  have sy := carrierFace_spec K (K.convexHull_subset_space e.ht hz.2.1)
  have us : u ⊆ e.s := sx.2.2 _ e.hs hz.1
  obtain ⟨l,r,lr,which⟩ := c.two_incident_faces fin reg e.hs e.sc us edge sx.2.1 openLeft
  let good (v : Finset R3) := v ∈ K.faces ∧ v.card = 3 ∧ u ⊆ v
  have through (v : Finset R3) (hv : good v) : z ∈ orderedFacePoints f v e.t :=
    ⟨convexHull_mono hv.2.2 sx.2.1,hz.2⟩
  let make (v : Finset R3) (hv : good v) : CrossingPair K f := ⟨v,e.t,hv.1,e.ht,hv.2.1,e.tc,⟨z,through v hv⟩⟩
  have hl : good l := (which l).mpr (Or.inl rfl)
  have hr : good r := (which r).mpr (Or.inr rfl)
  refine ⟨make l hl,make r hr,fun eq => lr (congrArg CrossingPair.s eq),fun k => ?_⟩
  constructor
  · intro hk
    have right : e.t ⊆ k.t := full ▸ sy.2.2 _ k.ht hk.2.1
    have fixed := (Finset.eq_of_subset_of_card_le right (by rw [e.tc,k.tc])).symm
    rcases (which k.s).mp ⟨k.hs,k.sc,sx.2.2 _ k.hs hk.1⟩ with left | left
    · exact Or.inl (CrossingPair.eq_of_faces left fixed)
    · exact Or.inr (CrossingPair.eq_of_faces left fixed)
  · rintro (rfl | rfl)
    · exact through l hl
    · exact through r hr

namespace CrossingDiagram

/-- Exactly two distinct crossing segments end at any node of the ordered diagram
whose two source points lie in the interior of the planar disk. -/
theorem two_cells_at_endpoint (M : CrossingDiagram K f) (c : PlanarCoordinates K) (fin : K.faces.Finite)
    (reg : closure (interior (c.project '' K.space)) = c.project '' K.space) (e : CrossingPair K f)
    {z : R3 × R3} (atEnd : z = M.a e ∨ z = M.b e)
    (openLeft : c.project z.1 ∈ interior (c.project '' K.space))
    (openRight : c.project z.2 ∈ interior (c.project '' K.space)) :
    ∃ l r : CrossingPair K f, l ≠ r ∧ ∀ k : CrossingPair K f, (z = M.a k ∨ z = M.b k) ↔ k = l ∨ k = r := by
  have endpoint (k : CrossingPair K f) (here : z = M.a k ∨ z = M.b k) : z ∈ segment ℝ (M.a k) (M.b k) :=
    here.elim (fun h => h ▸ left_mem_segment ..) (fun h => h ▸ right_mem_segment ..)
  have hz : z ∈ orderedFacePoints f e.s e.t := M.points e ▸ endpoint e atEnd
  have both (k : CrossingPair K f) : (z = M.a k ∨ z = M.b k) ↔ z ∈ orderedFacePoints f k.s k.t := by
    refine ⟨fun h => M.points k ▸ endpoint k h,fun h => ?_⟩
    by_cases same : e = k
    · exact same ▸ atEnd
    · exact (M.meets_at_ends same (endpoint e atEnd) (M.points k ▸ h)).2
  have tag : ∃! i, omittedSourceVertex e.s e.t z i :=
    atEnd.elim (fun h => h ▸ M.first e) (fun h => h ▸ M.last e)
  rcases faces_at_crossing_end e.hs e.ht (M.dis e) e.sc e.tc hz tag with ⟨edge,full⟩ | ⟨full,edge⟩
  · obtain ⟨l,r,lr,inc⟩ := two_cells_edge_left c fin reg e hz openLeft edge full
    exact ⟨l,r,lr,fun k => (both k).trans (inc k)⟩
  · obtain ⟨l,r,lr,inc⟩ := two_cells_edge_left c fin reg e.swap (z := z.swap) (swap_mem_face_points.mpr hz)
      openRight edge full
    have sw (u v : CrossingPair K f) : u.swap = v ↔ u = v.swap := by
      constructor <;> intro h
      · exact u.swap_swap.symm.trans (congrArg CrossingPair.swap h)
      · exact (congrArg CrossingPair.swap h).trans v.swap_swap
    refine ⟨l.swap,r.swap,fun h => lr (l.swap_swap.symm.trans ((congrArg CrossingPair.swap h).trans r.swap_swap)),fun k => ?_⟩
    exact (both k).trans (swap_mem_face_points.symm.trans ((inc k.swap).trans ((sw k l).or (sw k r))))

end CrossingDiagram
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
