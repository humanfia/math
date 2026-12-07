-- Adapted from this LOT tree, o156/dad7e10, Submission/Obl/Piccirillo__plDiskSpanningTetrahedronMeridian/MarkedTower/Surgery/PairedTraces.lean.
-- Adapted from o150/x0392 at 715ed45, Surgery/PairedTraces.lean.
-- Adapted from LOT o011, branch x0328, 0ed8345, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Markov/Meridian/PairedTraces.lean.
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PairedRegions
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.Surgery.PartnerFormulas

/-! Locate precisely the two source rims over each marked physical core. -/

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.PairedCaps

open Set Function Topology Filter
open LeanEval.Topology.ClassificationOfSurfaces.Moise (Plane)
open Piccirillo__plBallOfPolyhedralBoundaryImage (compactImageChart)

noncomputable section

variable {I Y : Type*} {J : NestedPolygons (I × Bool)} {f : Plane → Y} (P : PairedCaps J f)

abbrev physicalCore (_P : PairedCaps J f) (i : I) : Set Y := f '' J.rim (some (i,true))

private theorem rootCap (v : Option (I × Bool)) : J.cap v ⊆ J.cap none := by
  cases v with
  | none => exact Subset.rfl
  | some i => exact (J.within i).trans interior_subset

theorem image_of_rim (i : I × Bool) : f '' J.rim (some i) = P.physicalCore i.1 := by
  have incl (a : I × Bool) : f '' J.rim (some (partner I a)) ⊆ f '' J.rim (some a) := by
    rintro _ ⟨x,hx,rfl⟩
    let z : J.cap (some (partner I a)) := ⟨x,J.rim_in_cap _ hx⟩
    exact ⟨(P.mark a z).val,P.rim a z hx,P.trace a z hx⟩
  cases i with
  | mk c s =>
    cases s
    · exact subset_antisymm (incl (c,true)) (incl (c,false))
    · rfl

private theorem rim_index {i j : I × Bool} {x : Plane}
    (a : x ∈ J.rim (some i)) (b : x ∈ J.rim (some j)) : i = j :=
  by_contra fun h => disjoint_left.mp (J.apart i j h) a b

theorem over_core (i : I) (x : Plane) (hx : x ∈ J.cap none) :
    f x ∈ P.physicalCore i ↔ x ∈ J.rim (some (i,true)) ∨ x ∈ J.rim (some (i,false)) := by
  constructor
  · rintro ⟨y,hy,eq⟩
    by_cases same : x = y
    · exact Or.inl (same ▸ hy)
    obtain ⟨j,rj,rx⟩ := P.collisions y (rootCap _ (J.rim_in_cap _ hy)) x hx eq (Ne.symm same)
    obtain rfl := rim_index rj hy
    exact Or.inr rx
  · rintro (h|h)
    · exact mem_image_of_mem f h
    · exact P.image_of_rim (i,false) ▸ mem_image_of_mem f h

theorem disjoint_cores : Pairwise (fun i j => Disjoint (P.physicalCore i) (P.physicalCore j)) := by
  intro i j ne
  apply disjoint_left.mpr
  rintro z ⟨x,hx,eq⟩ hz
  have sub := rootCap _ (J.rim_in_cap _ hx)
  rcases (P.over_core j x sub).mp (eq ▸ hz) with r|r
  · exact ne (congrArg Prod.fst (rim_index hx r))
  · exact ne (congrArg Prod.fst (rim_index hx r))

variable [TopologicalSpace Y] [T2Space Y]

omit [T2Space Y] in
theorem compact_core (cf : ContinuousOn f (J.cap none)) (i : I) : IsCompact (P.physicalCore i) :=
  (J.polygon (some (i,true))).isCompact_carrier.image_of_continuousOn
    (cf.mono ((J.rim_in_cap _).trans (rootCap _)))

def core_mark (cf : ContinuousOn f (J.cap none)) (i : I × Bool) :
    P.physicalCore i.1 ≃ₜ J.rim (some i) :=
  (compactImageChart (J.polygon (some i)).isCompact_carrier f (cf.mono ((J.rim_in_cap _).trans (rootCap _)))
      (P.injective_rim i) (P.image_of_rim i)).symm

/-- Make all physical surgery neighborhoods disjoint before choosing their
radii. Only compactness and Hausdorff separation are needed upstairs. -/
theorem open_core_neighborhoods [Finite I] (cf : ContinuousOn f (J.cap none)) :
    ∃ V : I → Set Y, (∀ i, IsOpen (V i) ∧ P.physicalCore i ⊆ V i) ∧ Pairwise (fun i j => Disjoint (V i) (V j)) := by
  have sep : Pairwise (fun i j => Disjoint (𝓝ˢ (P.physicalCore i)) (𝓝ˢ (P.physicalCore j))) :=
    fun i j hij => (SeparatedNhds.of_isCompact_isCompact (P.compact_core cf i) (P.compact_core cf j)
      (P.disjoint_cores hij)).disjoint_nhdsSet
  exact sep.exists_mem_filter_basis_of_disjoint (fun i => hasBasis_nhdsSet (P.physicalCore i))

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.Meridian.MarkedTower.PolygonClocks.Meridian.PairedCaps
