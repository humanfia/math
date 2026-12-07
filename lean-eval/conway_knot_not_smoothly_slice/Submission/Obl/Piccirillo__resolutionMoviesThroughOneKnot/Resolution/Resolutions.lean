-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/Resolutions.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/Resolutions.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.DiskBoundary

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function Filter LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open Piccirillo__cutRibbonImmersionIntoDisksAndBands (frontier_rim)
open scoped Topology

variable {d : ℕ} (B : Presentation d)

/-- The parameter subsurface consisting of all zero-handles and the chosen bands. -/
noncomputable def region (S : Set (Fin B.bands)) : Set Plane :=
  diskPart d B.band ∪ ⋃ j ∈ S, bandSet B j

theorem region_closed (S : Set (Fin B.bands)) : IsClosed (region B S) := by
  unfold region
  rw [← diskSet_cover B]
  exact (isClosed_iUnion_of_finite (diskSet_closed B)).union
    (S.toFinite.isClosed_biUnion fun j _ => bandSet_closed B j)

theorem region_subset (S : Set (Fin B.bands)) : region B S ⊆ domain d := by
  rintro p (h | h)
  · exact h.1
  · obtain ⟨j,_,u,hu,rfl⟩ := mem_iUnion₂.mp h
    exact (B.bandLocation j u hu).1

theorem region_empty : region B ∅ = diskPart d B.band := by simp [region]

theorem region_univ : region B univ = domain d := by
  refine (region_subset B _).antisymm ?_
  intro p hp
  obtain ⟨i|j,h⟩ := mem_iUnion.mp ((pieces_cover B).symm ▸ hp)
  · exact Or.inl ((diskSet_cover B) ▸ mem_iUnion_of_mem i h)
  · exact Or.inr (mem_iUnion₂.mpr ⟨j,trivial,h⟩)

theorem region_mono : Monotone (region B) := by
  intro S T sub p hp
  rcases hp with h|h
  · exact Or.inl h
  · obtain ⟨i,hi,h⟩ := mem_iUnion₂.mp h
    exact Or.inr (mem_iUnion₂.mpr ⟨i,sub hi,h⟩)

/-- In the interior of a missing strip the subsurface has no points. -/
theorem mid_not_mem {S : Set (Fin B.bands)} {j : Fin B.bands} (miss : j ∉ S)
    {u v : ℝ} (hu : u ∈ Ioo 0 1) (hv : v ∈ Icc 0 1) :
    B.band j (u,v) ∉ region B S := by
  rintro (part | other)
  · exact part.2 (mem_iUnion_of_mem j (mem_image_of_mem _ (show (u,v) ∈ _ ×ˢ _ from ⟨hu,hv⟩)))
  · obtain ⟨k,hk,hp⟩ := mem_iUnion₂.mp other
    exact miss (band_eq_of_meet B hp (mem_image_of_mem _ (show (u,v) ∈ strip from
      ⟨Ioo_subset_Icc_self hu,hv⟩)) ▸ hk)

/-- Both attaching edges remain in the subsurface. When their strip is
absent, approaching from its interior shows that they are in the frontier. -/
theorem foot_on_frontier {S : Set (Fin B.bands)} {j : Fin B.bands} (miss : j ∉ S)
    (s : Bool) : foot B j s ⊆ frontier (region B S) := by
  intro p hp
  refine ⟨subset_closure (Or.inl (foot_in_diskPart B j s hp)), ?_⟩
  obtain ⟨v,hv,rfl⟩ := hp
  let f (u : ℝ) := B.band j (u,v)
  have hc : Continuous f := (B.bandSmooth j).continuous.comp (continuous_id.prodMk continuous_const)
  have hi : f '' Ioo 0 1 ⊆ (region B S)ᶜ := by
    rintro _ ⟨u,hu,rfl⟩
    exact mid_not_mem B miss hu hv
  have lim : (if s then (1:ℝ) else 0) ∈ closure (Ioo 0 1) := by
    rw [closure_Ioo zero_ne_one]
    cases s <;> simp
  have h := (closure_mono hi) (image_closure_subset_closure_image hc (mem_image_of_mem f lim))
  rwa [closure_compl] at h

/-- Switching between disk feet and rim sides describes the entire boundary
of every partial band resolution. -/
theorem region_frontier (S : Set (Fin B.bands)) :
    frontier (region B S) = (region B S ∩ rim d) ∪ ⋃ j ∈ Sᶜ, foot B j false ∪ foot B j true := by
  ext p
  constructor
  · intro hp
    have reg := (region_closed B S).frontier_subset hp
    by_cases rimPt : p ∈ rim d
    · exact Or.inl ⟨reg,rimPt⟩
    · right
      let absent := ⋃ j ∈ Sᶜ, bandSet B j
      have meet : p ∈ absent := by
        by_contra away
        have big : p ∈ interior (domain d) := by
          by_contra hi
          exact rimPt (frontier_rim d ▸ ⟨subset_closure (region_subset B S reg),hi⟩)
        have cl : IsClosed absent := Sᶜ.toFinite.isClosed_biUnion fun j _ => bandSet_closed B j
        apply hp.2 (interior_maximal (t := interior (domain d) ∩ absentᶜ) ?_
          (isOpen_interior.inter cl.isOpen_compl) ⟨big,away⟩)
        rintro q ⟨hq,clear⟩
        rcases ((region_univ B).symm ▸ interior_subset hq : q ∈ region B univ) with part|h
        · exact Or.inl part
        · obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp h
          exact Or.inr (mem_iUnion₂.mpr ⟨j,not_not.mp (fun hn => clear (mem_iUnion₂.mpr ⟨j,hn,hj⟩)),hj⟩)
      obtain ⟨j,miss,hj⟩ := mem_iUnion₂.mp meet
      have part : p ∈ diskPart d B.band := by
        rcases reg with h|h
        · exact h
        · obtain ⟨k,hk,h⟩ := mem_iUnion₂.mp h
          exact (miss (band_eq_of_meet B h hj ▸ hk)).elim
      obtain ⟨i,hi⟩ := mem_iUnion.mp ((diskSet_cover B).symm ▸ part)
      obtain ⟨s,hs,_⟩ := joint_at_foot B hj hi
      exact mem_iUnion₂.mpr ⟨j,miss,by cases s <;> first | exact Or.inl hs | exact Or.inr hs⟩
  · rintro (⟨reg,hr⟩|h)
    · rw [← frontier_rim] at hr
      exact ⟨subset_closure reg, fun hi => hr.2 (interior_mono (region_subset B S) hi)⟩
    · obtain ⟨j,miss,h⟩ := mem_iUnion₂.mp h
      exact h.elim (fun hp => foot_on_frontier B miss false hp) (fun hp => foot_on_frontier B miss true hp)

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
