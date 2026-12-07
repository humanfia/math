-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/CarrierFace.lean.
-- Adapted from o150/x0392 at 715ed45, CarrierFace.lean.
import Mathlib
import ChallengeDeps

open Set Geometry LeanEval.KnotTheory

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints

/-- The least source face containing a given point of a geometric complex. -/
private theorem exists_carrier_face (K : SimplicialComplex ℝ R3) {x : R3} (hx : x ∈ K.space) :
    ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set R3) ∧
      ∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set R3) → s ⊆ t := by
  classical
  let P (n : ℕ) := ∃ s ∈ K.faces, x ∈ convexHull ℝ (s : Set R3) ∧ s.card = n
  obtain ⟨u,hu,xu⟩ := K.mem_space_iff.mp hx
  have ex : ∃ n, P n := ⟨_,u,hu,xu,rfl⟩
  obtain ⟨s,hs,xs,card⟩ := Nat.find_spec ex
  refine ⟨s,hs,xs,fun t ht xt => ?_⟩
  have both : x ∈ convexHull ℝ ((s ∩ t : Finset R3) : Set R3) := by
    rw [Finset.coe_inter]
    exact K.inter_subset_convexHull hs ht ⟨xs,xt⟩
  have ne : (s ∩ t).Nonempty := Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,both⟩)
  have le : Nat.find ex ≤ (s ∩ t).card := Nat.find_min' ex ⟨_,K.down_closed hs Finset.inter_subset_left ne,both,rfl⟩
  have eq := Finset.eq_of_subset_of_card_le (Finset.inter_subset_left (s₁ := s) (s₂ := t)) (card ▸ le)
  exact eq ▸ Finset.inter_subset_right

noncomputable def carrierFace (K : SimplicialComplex ℝ R3) (x : R3) : Finset R3 := by
  classical
  exact if hx : x ∈ K.space then (exists_carrier_face K hx).choose else ∅

theorem carrierFace_spec (K : SimplicialComplex ℝ R3) {x : R3} (hx : x ∈ K.space) :
    carrierFace K x ∈ K.faces ∧ x ∈ convexHull ℝ (carrierFace K x : Set R3) ∧
      ∀ t ∈ K.faces, x ∈ convexHull ℝ (t : Set R3) → carrierFace K x ⊆ t := by
  classical
  simpa only [carrierFace,dite_eq_left hx] using (exists_carrier_face K hx).choose_spec

theorem carrierFace_subset_iff {K : SimplicialComplex ℝ R3} {x : R3} (hx : x ∈ K.space)
    {u v : Finset R3} (hv : v ∈ K.faces) (uv : u ⊆ v) :
    carrierFace K x ⊆ u ↔ x ∈ convexHull ℝ (u : Set R3) := by
  have data :=  carrierFace_spec K hx
  refine ⟨fun sub => convexHull_mono sub data.2.1,fun h => ?_⟩
  exact data.2.2 u (K.down_closed hv uv (Finset.coe_nonempty.mp (convexHull_nonempty_iff.mp ⟨x,h⟩))) h

/-- The erasable vertex labels of a containing face are exactly those outside the
point's least face. -/
theorem erase_contains_iff {K : SimplicialComplex ℝ R3} {x : R3} {v : Finset R3}
    (hv : v ∈ K.faces) (hx : x ∈ convexHull ℝ (v : Set R3)) (i : R3) :
    x ∈ convexHull ℝ (v.erase i : Set R3) ↔ i ∉ carrierFace K x := by
  have h := K.convexHull_subset_space hv hx
  have sub := (carrierFace_spec K h).2.2 _ hv hx
  rw [← carrierFace_subset_iff h hv (Finset.erase_subset ..)]
  constructor
  · intro r hi
    exact (Finset.mem_erase.mp (r hi)).1 rfl
  · intro hi j hj
    exact Finset.mem_erase.mpr ⟨fun eq => hi (eq ▸ hj),sub hj⟩

end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.DoublePoints
