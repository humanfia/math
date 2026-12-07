-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/DualIncidence.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/DualIncidence.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ResolutionSpine

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink Submission.Lib.BraidBands
open Piccirillo__polygonalClosureOfBoundaryClass

variable {d : ℕ} (B : Presentation d)

private theorem rim_closed (k : Option (Fin d)) : IsClosed (range (rimParameter k)) := by
  rw [← (rimParameter_periodic k).image_Icc zero_lt_one 0]
  exact (isCompact_Icc.image (rimParameter_continuous k)).isClosed

/-- Each long edge is contained in precisely one of the original rims. -/
theorem exists_side_rim (j : Fin B.bands) (s : Bool) :
    ∃ k : Option (Fin d), longSide B j s ⊆ range (rimParameter k) := by
  let A := longSide B j s
  have inside : A ⊆ ⋃ k : Option (Fin d), range (rimParameter k) := by
    intro p hp
    have h : p ∈ bandSet B j ∩ rim d := by
      rw [rim_band]
      cases s <;> first | exact Or.inl hp | exact Or.inr hp
    obtain ⟨k,t,rfl⟩ := exists_rimParameter h.2
    exact mem_iUnion_of_mem k (mem_range_self t)
  let p := B.band j (0,if s then 1 else 0)
  have pA : p ∈ A := ⟨0,left_mem_Icc.mpr zero_le_one,rfl⟩
  obtain ⟨k,hk⟩ := mem_iUnion.mp (inside pA)
  refine ⟨k,fun q hq => ?_⟩
  obtain ⟨l,hl⟩ := mem_iUnion.mp (inside hq)
  have conn : IsPreconnected A := isPreconnected_Icc.image _
    ((B.bandSmooth j).continuous.comp (continuous_id.prodMk continuous_const)).continuousOn
  have eq : k = l := closed_cover_label conn (fun k => range (rimParameter k))
    rim_closed inside id (by rintro _ _ _ ⟨t,rfl⟩ _ ⟨u,eq⟩; exact rimParameter_index eq.symm)
    pA hk hq hl
  exact eq ▸ hl

noncomputable def sideRim (j : Fin B.bands) (s : Bool) :=
  (exists_side_rim B j s).choose

theorem side_subset_rim (j : Fin B.bands) (s : Bool) :
    longSide B j s ⊆ range (rimParameter (sideRim B j s)) :=
  (exists_side_rim B j s).choose_spec

/-- The bands connect all boundary rims from the upper side as well. -/
theorem side_rims_connected :
    BandsConnected (1 : Equiv.Perm (Option (Fin d)))
      (fun j => (sideRim B j false,sideRim B j true))
      (List.ofFn (id : Fin B.bands → Fin B.bands)) := by
  intro r _ edges a b
  have edge (j : Fin B.bands) : r (sideRim B j false) (sideRim B j true) := edges j (by simp)
  let P : Option (Fin d) ⊕ Fin B.bands → Set Plane := Sum.elim (fun k => range (rimParameter k)) (bandSet B)
  have cl (k) : IsClosed (P k) := by cases k <;> first | apply rim_closed | apply bandSet_closed
  have cov : spine B ⊆ ⋃ k, P k := by
    rintro p (hp|hp)
    · obtain ⟨k,t,rfl⟩ := exists_rimParameter hp
      exact mem_iUnion_of_mem (.inl k) (mem_range_self t)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hp
      exact mem_iUnion_of_mem (.inr j) hj
  let label : Option (Fin d) ⊕ Fin B.bands → Quotient r :=
    Sum.elim (Quotient.mk r) (fun j => Quotient.mk r (sideRim B j false))
  have mixed {k j p} (h : p ∈ range (rimParameter k)) (q : p ∈ bandSet B j) :
      label (.inl k) = label (.inr j) := by
    obtain ⟨t,rfl⟩ := h
    have both := (rim_band B j) ▸ (show rimParameter k t ∈ bandSet B j ∩ rim d from
      ⟨q,(rimParameter_mem k t).2⟩)
    rcases both with lo|hi
    · obtain ⟨u,e⟩ := side_subset_rim B j false lo
      exact Quotient.sound (rimParameter_index e ▸ r.refl k)
    · obtain ⟨u,e⟩ := side_subset_rim B j true hi
      exact Quotient.sound ((rimParameter_index e) ▸ r.symm (edge j))
  have agree p (_ : p ∈ spine B) i (hi : p ∈ P i) j (hj : p ∈ P j) : label i = label j := by
    cases i with
    | inl k =>
      cases j with
      | inl l =>
        obtain ⟨t,rfl⟩ := hi
        obtain ⟨u,e⟩ := hj
        exact congrArg (fun k => label (.inl k)) (rimParameter_index e).symm
      | inr j => exact mixed hi hj
    | inr i =>
      cases j with
      | inl k => exact (mixed hj hi).symm
      | inr j => exact congrArg (fun j => label (.inr j)) (band_eq_of_meet B hi hj)
  exact Quotient.exact (closed_cover_label (spine_preconnected B) P cl cov label agree
    (Or.inl (rimParameter_mem a 0).2) (i := .inl a) (mem_range_self 0)
    (Or.inl (rimParameter_mem b 0).2) (j := .inl b) (mem_range_self 0))

end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
