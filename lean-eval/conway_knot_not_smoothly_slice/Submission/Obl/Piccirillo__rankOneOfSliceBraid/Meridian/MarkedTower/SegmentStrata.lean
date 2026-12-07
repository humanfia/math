-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/SegmentStrata.lean.
-- Adapted from o150/x0392 at 715ed45, SegmentStrata.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.CarrierFace
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.OrderedSegments

open Set Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

private theorem omitted_iff {Y : Type*} {f : R3 → Y} {K : SimplicialComplex ℝ R3} {s t : Finset R3}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) {z : R3 × R3} (hz : z ∈ orderedFacePoints f s t) (i : R3) :
    omittedSourceVertex s t z i ↔ i ∈ (s \ carrierFace K z.1) ∪ (t \ carrierFace K z.2) := by
  simp only [omittedSourceVertex,erase_contains_iff hs hz.1,erase_contains_iff ht hz.2.1,
    Finset.mem_union,Finset.mem_sdiff]

theorem faces_at_crossing_end {Y : Type*} {f : R3 → Y} {K : SimplicialComplex ℝ R3} {s t : Finset R3}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (dis : Disjoint s t) (sc : s.card = 3) (tc : t.card = 3)
    {z : R3 × R3} (hz : z ∈ orderedFacePoints f s t) (endpt : ∃! i, omittedSourceVertex s t z i) :
    ((carrierFace K z.1).card = 2 ∧ carrierFace K z.2 = t) ∨
      (carrierFace K z.1 = s ∧ (carrierFace K z.2).card = 2) := by
  classical
  let u := carrierFace K z.1
  let v := carrierFace K z.2
  have us : u ⊆ s := (carrierFace_spec K (K.convexHull_subset_space hs hz.1)).2.2 _ hs hz.1
  have vt : v ⊆ t := (carrierFace_spec K (K.convexHull_subset_space ht hz.2.1)).2.2 _ ht hz.2.1
  obtain ⟨i,hi,one⟩ := endpt
  have eq : (s \ u) ∪ (t \ v) = {i} := by
    ext j
    rw [Finset.mem_singleton,← omitted_iff hs ht hz j]
    exact ⟨one j,fun h => h ▸ hi⟩
  have card := congrArg Finset.card eq
  rw [Finset.card_union_of_disjoint (dis.mono Finset.sdiff_subset Finset.sdiff_subset),
    Finset.card_sdiff_of_subset us,Finset.card_sdiff_of_subset vt,Finset.card_singleton] at card
  have lu := Finset.card_le_card us
  have lv := Finset.card_le_card vt
  change (u.card = 2 ∧ v = t) ∨ (u = s ∧ v.card = 2)
  by_cases same : u.card = 3
  · exact Or.inr ⟨Finset.eq_of_subset_of_card_le us (by omega),show v.card = 2 by omega⟩
  · exact Or.inl ⟨show u.card = 2 by omega,Finset.eq_of_subset_of_card_le vt (by omega)⟩

theorem faces_inside_crossing {Y : Type*} {f : R3 → Y} {K : SimplicialComplex ℝ R3} {s t : Finset R3}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) {z : R3 × R3} (hz : z ∈ orderedFacePoints f s t)
    (inner : ∀ i, ¬omittedSourceVertex s t z i) : carrierFace K z.1 = s ∧ carrierFace K z.2 = t := by
  have subl := (carrierFace_spec K (K.convexHull_subset_space hs hz.1)).2.2 _ hs hz.1
  have subr := (carrierFace_spec K (K.convexHull_subset_space ht hz.2.1)).2.2 _ ht hz.2.1
  have no (i : R3) := mt (omitted_iff hs ht hz i).mpr (inner i)
  refine ⟨Finset.Subset.antisymm subl (fun i hi => not_not.mp (fun n => no i
    (Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hi,n⟩)))),?_⟩
  exact Finset.Subset.antisymm subr (fun i hi => not_not.mp (fun n => no i
    (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hi,n⟩))))

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
