-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/BandExterior.lean.
-- Adapted from this LOT tree, o011 at e094f3c, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/BandExterior.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ResolutionSpine
import Submission.Lib.BranchedCoverSheets.SheetCharts

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Piccirillo__cutRibbonImmersionIntoDisksAndBands (frontier_rim)
noncomputable section

variable {d : ℕ} (B : Presentation d)

def chosenPair (T : Finset (Fin B.bands)) (k : Fin B.bands) : Set Plane :=
  if k ∈ T then foot B k false ∪ foot B k true else longSide B k false ∪ longSide B k true

/-- All the arcs common to the two resolutions at the indicated band. -/
def remainingArcs (T : Finset (Fin B.bands)) (j : Fin B.bands) : Set Plane :=
  diskPart d B.band ∩ rim d ∪ ⋃ k : {k : Fin B.bands // k ≠ j}, chosenPair B T k

theorem remaining_insert (T : Finset (Fin B.bands)) (j : Fin B.bands) :
    remainingArcs B (insert j T) j = remainingArcs B T j := by
  unfold remainingArcs
  congr 1
  apply iUnion_congr
  intro k
  simp [chosenPair,k.property]

theorem frontier_at_band (T : Finset (Fin B.bands)) (j : Fin B.bands) :
    frontier (region B (T : Set _)ᶜ) = remainingArcs B T j ∪ chosenPair B T j := by
  have full : frontier (region B (T : Set _)ᶜ) = (diskPart d B.band ∩ rim d) ∪ ⋃ k, chosenPair B T k := by
    rw [resolved_sides]
    congr 1
    apply iUnion_congr
    intro k
    by_cases e : k ∈ T <;> simp [chosenPair,e]
  rw [full]
  ext x
  constructor
  · rintro (h|h)
    · exact Or.inl (Or.inl h)
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      by_cases eq : k=j
      · exact Or.inr (eq ▸ hk)
      · exact Or.inl (Or.inr (mem_iUnion_of_mem (⟨k,eq⟩ : {k // k ≠ j}) hk))
  · rintro ((h|h)|h)
    · exact Or.inl h
    · obtain ⟨k,hk⟩ := mem_iUnion.mp h
      exact Or.inr (mem_iUnion_of_mem k.val hk)
    · exact Or.inr (mem_iUnion_of_mem j h)

private theorem pair_compact (T : Finset (Fin B.bands)) (j : Fin B.bands) : IsCompact (chosenPair B T j) := by
  have feet (s : Bool) : IsCompact (foot B j s) :=
    isCompact_Icc.image ((B.bandSmooth j).continuous.comp (continuous_const.prodMk continuous_id))
  have sides (s : Bool) : IsCompact (longSide B j s) :=
    isCompact_Icc.image ((B.bandSmooth j).continuous.comp (continuous_id.prodMk continuous_const))
  unfold chosenPair
  split_ifs
  · exact (feet false).union (feet true)
  · exact (sides false).union (sides true)

theorem remaining_compact (T : Finset (Fin B.bands)) (j : Fin B.bands) : IsCompact (remainingArcs B T j) := by
  have disk := region_closed B ∅
  rw [region_empty] at disk
  have rimclosed := frontier_rim d ▸ (isClosed_frontier (s := domain d))
  have base := (Lib.BranchedCoverSheets.domain_compact d).of_isClosed_subset (disk.inter rimclosed)
    (show diskPart d B.band ∩ rim d ⊆ domain d from fun _ h => h.1.1)
  exact base.union (isCompact_iUnion (fun k : {k : Fin B.bands // k ≠ j} => pair_compact B T k))

private theorem pair_within (T : Finset (Fin B.bands)) (k : Fin B.bands) : chosenPair B T k ⊆ bandSet B k := by
  have footSub (s : Bool) : foot B k s ⊆ bandSet B k := by
    rintro _ ⟨u,hu,rfl⟩
    exact mem_image_of_mem _ (show (_,u) ∈ strip from ⟨by cases s <;> norm_num,hu⟩)
  have longSub (s : Bool) : longSide B k s ⊆ bandSet B k := by
    rintro _ ⟨u,hu,rfl⟩
    exact mem_image_of_mem _ (show (u,_) ∈ strip from ⟨hu,by cases s <;> norm_num⟩)
  unfold chosenPair
  split_ifs
  · exact union_subset (footSub false) (footSub true)
  · exact union_subset (longSub false) (longSub true)

theorem remaining_on_spine (T : Finset (Fin B.bands)) (j : Fin B.bands) : remainingArcs B T j ⊆ spine B := by
  rintro p (h|h)
  · exact Or.inl h.2
  · obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion_of_mem k.val (pair_within B T k hk))

/-- Within the entire spatial band rectangle, its common exterior has only
corner contacts. This includes the other resolved bands and every untouched rim arc. -/
theorem remaining_contacts (T : Finset (Fin B.bands)) (j : Fin B.bands) (p : Plane) (hp : p ∈ strip)
    (meet : B.spatial (B.band j p) ∈ B.spatial '' remainingArcs B T j) :
    (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1) := by
  obtain ⟨y,hy,ey⟩ := meet
  have band : B.band j p ∈ bandSet B j := mem_image_of_mem _ hp
  have inSpine : B.band j p ∈ spine B := Or.inr (mem_iUnion_of_mem j band)
  obtain rfl : y = B.band j p := spatial_inj_spine B (remaining_on_spine B T j hy) inSpine ey
  rcases hy with h|h
  · refine ⟨?_,(B.bandLocation j p hp).2.mp h.2⟩
    by_contra! e
    exact h.1.2 (mem_iUnion_of_mem j (mem_image_of_mem _
      (show p ∈ Ioo (0:ℝ) 1 ×ˢ Icc 0 1 from ⟨⟨lt_of_le_of_ne hp.1.1 e.1.symm,lt_of_le_of_ne hp.1.2 e.2⟩,hp.2⟩)))
  · obtain ⟨k,hk⟩ := mem_iUnion.mp h
    exact (k.property (band_eq_of_meet B (pair_within B T k hk) band)).elim

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
