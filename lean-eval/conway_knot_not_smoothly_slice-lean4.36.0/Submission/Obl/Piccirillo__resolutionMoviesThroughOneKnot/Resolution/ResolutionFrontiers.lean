-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/ResolutionFrontiers.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ResolutionFrontiers.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.Resolutions
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.RimParameters

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__polygonalClosureOfBoundaryClass
open Piccirillo__cutRibbonImmersionIntoDisksAndBands (frontier_rim)
open scoped Topology

variable {d : ℕ} (B : Presentation d)

/-- A point of a disk has a neighborhood missing every other disk. -/
theorem diskPart_near {i : Fin B.disks} {p : Plane} (hp : p ∈ diskSet B i) :
    ∀ᶠ y in 𝓝 p, y ∈ diskPart d B.band ↔ y ∈ diskSet B i := by
  let others := ⋃ k : {k : Fin B.disks // k ≠ i}, diskSet B k.val
  have outside : p ∉ others := by
    rintro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact k.2 (disk_eq_of_meet B hk hp)
  have cl : IsClosed others := isClosed_iUnion_of_finite fun k => diskSet_closed B k.val
  filter_upwards [cl.isOpen_compl.mem_nhds outside] with y hy
  rw [← diskSet_cover B]
  constructor
  · intro h
    obtain ⟨k,hk⟩ := mem_iUnion.mp h
    by_contra hn
    have neq : k ≠ i := fun e => hn (e ▸ hk)
    exact hy (mem_iUnion_of_mem (⟨k,neq⟩ : {k : Fin B.disks // k ≠ i}) hk)
  · exact mem_iUnion_of_mem i

theorem diskPart_frontier_at {i : Fin B.disks} {p : Plane} (hp : p ∈ diskSet B i) :
    p ∈ frontier (diskPart d B.band) ↔ p ∈ frontier (diskSet B i) := by
  have sub : diskSet B i ⊆ diskPart d B.band := diskSet_cover B ▸ subset_iUnion _ i
  have intEq : p ∈ interior (diskPart d B.band) ↔ p ∈ interior (diskSet B i) := by
    simp only [mem_interior_iff_mem_nhds]
    exact ⟨fun h => ((show ∀ᶠ y in 𝓝 p, y ∈ diskPart d B.band from h).and (diskPart_near B hp)).mono (fun _ hh => hh.2.mp hh.1),
      fun h => Filter.mem_of_superset h sub⟩
  exact and_congr (iff_of_true (subset_closure (sub hp)) (subset_closure hp)) (not_congr intEq)

theorem diskPart_frontier :
    frontier (diskPart d B.band) = ⋃ i, frontier (diskSet B i) := by
  have cl : IsClosed (diskPart d B.band) := diskSet_cover B ▸ isClosed_iUnion_of_finite (diskSet_closed B)
  ext p
  constructor
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp ((diskSet_cover B).symm ▸ cl.frontier_subset h)
    exact mem_iUnion_of_mem i ((diskPart_frontier_at B hi).mp h)
  · intro h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    exact (diskPart_frontier_at B ((diskSet_closed B i).frontier_subset hi)).mpr hi

/-- A long edge of the rectangle is a side of the full ribbon boundary. -/
def longSide (j : Fin B.bands) (s : Bool) : Set Plane :=
  (fun t : ℝ => B.band j (t,if s then 1 else 0)) '' Icc 0 1

theorem rim_band (j : Fin B.bands) :
    bandSet B j ∩ rim d = longSide B j false ∪ longSide B j true := by
  ext p
  constructor
  · rintro ⟨⟨⟨u,v⟩,h,rfl⟩,hr⟩
    rcases (B.bandLocation j _ h).2.mp hr with eq|eq
    · exact Or.inl ⟨u,h.1,congrArg (fun z => B.band j (u,z)) eq.symm⟩
    · exact Or.inr ⟨u,h.1,congrArg (fun z => B.band j (u,z)) eq.symm⟩
  · have each (s : Bool) : longSide B j s ⊆ bandSet B j ∩ rim d := by
      rintro _ ⟨u,hu,rfl⟩
      let p : Plane := (u,if s then 1 else 0)
      have hp : p ∈ strip := ⟨hu,by cases s <;> simp [p]⟩
      exact ⟨⟨p,hp,rfl⟩,(B.bandLocation j p hp).2.mpr (by cases s <;> simp [p])⟩
    exact fun h => union_subset (each false) (each true) h

open Classical in
/-- The exterior is common to all resolutions. Each chosen rectangle
contributes its two long sides and each omitted one contributes its feet. -/
theorem resolved_sides (S : Set (Fin B.bands)) :
    frontier (region B S) =
      (diskPart d B.band ∩ rim d) ∪ ⋃ j, if j ∈ S then
        longSide B j false ∪ longSide B j true else foot B j false ∪ foot B j true := by
  classical
  rw [region_frontier]
  ext p
  simp only [region, mem_iUnion, mem_inter_iff, mem_union, mem_compl_iff, exists_prop]
  constructor
  · rintro (⟨h|⟨j,hj,h⟩,hr⟩ | ⟨j,hj,h⟩)
    · exact Or.inl ⟨h,hr⟩
    · exact Or.inr ⟨j,by rw [ite_eq_left hj,← rim_band]; exact ⟨h,hr⟩⟩
    · exact Or.inr ⟨j,by rwa [ite_eq_right hj]⟩
  · rintro (⟨h,hr⟩ | ⟨j,h⟩)
    · exact Or.inl ⟨Or.inl h,hr⟩
    · by_cases hj : j ∈ S
      · rw [ite_eq_left hj,← rim_band] at h
        exact Or.inl ⟨Or.inr ⟨j,hj,h.1⟩,h.2⟩
      · exact Or.inr ⟨j,hj,by rwa [ite_eq_right hj] at h⟩

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
