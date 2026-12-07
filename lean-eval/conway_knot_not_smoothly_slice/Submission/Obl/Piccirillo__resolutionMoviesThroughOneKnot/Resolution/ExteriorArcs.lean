-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/ExteriorArcs.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ExteriorArcs.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ResolutionEdges

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Piccirillo__polygonalClosureOfBoundaryClass

noncomputable section

variable {d : ℕ} {B : Presentation d}

namespace Listing

variable (L : Listing B)

def gapTime (q : Side B) (u : ℝ) : ℝ := finish B q + u * (L.nextTime q - finish B q)

def gapPath (q : Side B) (u : ℝ) := rimParameter (owner B q) (L.gapTime q u)

theorem gapTime_mono (q : Side B) : StrictMono (L.gapTime q) :=
  fun _ _ h => add_lt_add_right (mul_lt_mul_of_pos_right h (sub_pos.mpr (L.finish_lt_nextTime q))) _

theorem gapTime_zero (q : Side B) : L.gapTime q 0 = finish B q := by simp [gapTime]

theorem gapTime_one (q : Side B) : L.gapTime q 1 = L.nextTime q := by simp [gapTime]

theorem gapPath_start (q : Side B) : L.gapPath q 0 = sidePath B q.1 q.2 1 := by
  rw [gapPath,L.gapTime_zero]
  exact clock_eq B q (by simp)

theorem gapPath_end (q : Side B) : L.gapPath q 1 = sidePath B (L.successor q).1 (L.successor q).2 0 := by
  rw [gapPath,L.gapTime_one,L.nextTime_value]
  exact clock_eq B _ (by simp)

theorem gapTime_range (q : Side B) :
    L.gapTime q '' Icc 0 1 = Icc (finish B q) (L.nextTime q) := by
  rw [←L.gapTime_zero q,←L.gapTime_one q]
  apply Subset.antisymm (L.gapTime_mono q).monotone.image_Icc_subset
  exact isPreconnected_Icc.intermediate_value (by simp) (by simp) (by unfold gapTime; fun_prop)

theorem gap_cell (q : Side B) {u : ℝ} (hu : u ∈ Ico 0 1) :
    L.gapTime q u ∈ Ico (start B q) (L.nextTime q) := by
  have lo := (L.gapTime_mono q).monotone hu.1
  have hi := L.gapTime_mono q hu.2
  rw [L.gapTime_zero] at lo
  rw [L.gapTime_one] at hi
  exact ⟨(start_lt_finish B q).le.trans lo,hi⟩

theorem gapPath_unique {q r : Side B} {u v : ℝ} (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1)
    (he : L.gapPath q u = L.gapPath r v) : q = r ∧ u = v := by
  obtain ⟨e,et⟩ := L.rim_cell_unique (L.gap_cell q hu) (L.gap_cell r hv) he
  subst r
  exact ⟨rfl,(L.gapTime_mono q).injective et⟩

theorem clock_cell (q : Side B) {u : ℝ} (hu : u ∈ Icc 0 1) :
    clock B q u ∈ Ico (start B q) (L.nextTime q) := by
  have m := (exists_side_clock B q.1 q.2).choose_spec.2.2.1.monotoneOn
  exact ⟨m (by simp) hu hu.1,(m hu (by simp) hu.2).trans_lt (L.finish_lt_nextTime q)⟩

theorem side_gap_separate {q r : Side B} {u v : ℝ} (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) :
    sidePath B q.1 q.2 u ≠ L.gapPath r v := by
  intro eq
  rw [←clock_eq B q ⟨hu.1,hu.2.le⟩] at eq
  obtain ⟨e,et⟩ := L.rim_cell_unique (L.clock_cell q ⟨hu.1,hu.2.le⟩) (L.gap_cell r hv) eq
  subst r
  have before : clock B q u < finish B q :=
    (exists_side_clock B q.1 q.2).choose_spec.2.2.1 ⟨hu.1,hu.2.le⟩ (by simp) hu.2
  have after := (L.gapTime_mono q).monotone hv.1
  rw [L.gapTime_zero,←et] at after
  exact before.not_ge after

theorem band_gap_separate (T : Finset (Fin B.bands)) {q r : Side B} {u v : ℝ}
    (hu : u ∈ Ico 0 1) (hv : v ∈ Ico 0 1) : bandPath B T q u ≠ L.gapPath r v := by
  rcases eq_or_lt_of_le hu.1 with e|lt
  · subst u
    rw [bandPath_start]
    exact L.side_gap_separate hu hv
  by_cases h : q.1 ∈ T
  · have notrim := footPath_open_off_rim B q ⟨lt,hu.2⟩
    exact fun eq => notrim ((show footPath B q u = L.gapPath r v by
      simpa [bandPath,h] using eq) ▸ (rimParameter_mem (owner B r) (L.gapTime r v)).2)
  · simpa [bandPath,h] using L.side_gap_separate (q := q) (r := r) hu hv

theorem open_gap_off_band {q : Side B} {t : ℝ}
    (ht : t ∈ Ioo (finish B q) (L.nextTime q)) (j : Fin B.bands) :
    rimParameter (owner B q) t ∉ bandSet B j := by
  intro hit
  have h := (rim_band B j) ▸ (show rimParameter (owner B q) t ∈ bandSet B j ∩ rim d from
    ⟨hit,(rimParameter_mem _ _).2⟩)
  have neq (r : Side B) (m : rimParameter (owner B q) t ∈ longSide B r.1 r.2) : False := by
    obtain ⟨u,hu,he⟩ := (sidePath_image B r).symm ▸ m
    rw [←clock_eq B r hu] at he
    obtain ⟨e,et⟩ := L.rim_cell_unique (L.clock_cell r hu) ⟨(start_lt_finish B q).le.trans ht.1.le,ht.2⟩ he
    subst r
    have le : clock B q u ≤ finish B q :=
      (exists_side_clock B q.1 q.2).choose_spec.2.2.1.monotoneOn hu (by simp) hu.2
    exact ht.1.not_ge (et ▸ le)
  exact h.elim (neq (j,false)) (neq (j,true))

theorem gap_in_exterior (q : Side B) {u : ℝ} (hu : u ∈ Icc 0 1) :
    L.gapPath q u ∈ diskPart d B.band ∩ rim d := by
  refine ⟨?_,(rimParameter_mem _ _).2⟩
  rcases eq_or_lt_of_le hu.1 with e|lo
  · subst u
    rw [L.gapPath_start]
    exact (sidePath_corners B q).2
  rcases eq_or_lt_of_le hu.2 with e|hi
  · subst u
    rw [L.gapPath_end]
    exact (sidePath_corners B _).1
  have h₁ := L.gapTime_mono q lo
  have h₂ := L.gapTime_mono q hi
  rw [L.gapTime_zero] at h₁
  rw [L.gapTime_one] at h₂
  refine ⟨(rimParameter_mem _ _).1,?_⟩
  rintro h
  obtain ⟨j,v,hv,eq⟩ := mem_iUnion.mp h
  exact L.open_gap_off_band ⟨h₁,h₂⟩ j ⟨v,⟨Ioo_subset_Icc_self hv.1,hv.2⟩,eq⟩

/-- The common exterior of all resolutions is exactly the union of the
closed oriented gaps from one side exit to the next side entry. -/
theorem gap_cover (hn : 0 < B.bands) :
    (⋃ q : Side B, L.gapPath q '' Icc 0 1) = diskPart d B.band ∩ rim d := by
  apply Subset.antisymm
  · intro x hx
    obtain ⟨q,u,hu,rfl⟩ := mem_iUnion.mp hx
    exact L.gap_in_exterior q hu
  rintro x ⟨hd,hr⟩
  obtain ⟨k,s,hs⟩ := exists_rimParameter hr
  let t := s - ⌊s-L.base k⌋
  have per : rimParameter k t = x := by
    rw [←hs]
    exact (rimParameter_eq_iff k ..).mpr ⟨-⌊s-L.base k⌋,by simp [t,sub_eq_add_neg]⟩
  have ht : t ∈ Ico (L.base k) (L.base k+1) := by
    have l := Int.floor_le (s-L.base k)
    have h := Int.lt_floor_add_one (s-L.base k)
    constructor <;> dsimp [t] <;> linarith
  obtain ⟨q,hq,hcell⟩ := L.cell_cover (L.size_pos hn k) ht
  rw [←hq] at per
  by_cases h : finish B q ≤ t
  · obtain ⟨u,hu,eu⟩ := (L.gapTime_range q).symm ▸ (show t ∈ Icc (finish B q) (L.nextTime q) from ⟨h,hcell.2.le⟩)
    exact mem_iUnion_of_mem q ⟨u,hu,(congrArg (rimParameter _) eu).trans per⟩
  have side := longSide_of_interval B q ⟨hcell.1,(lt_of_not_ge h).le⟩
  obtain ⟨u,hu,eu⟩ := (sidePath_image B q).symm ▸ side
  have before : u < 1 := by
    by_contra! ge
    obtain rfl : u = 1 := le_antisymm hu.2 ge
    rw [←clock_eq B q (by simp)] at eu
    exact h ((L.rim_cell_unique (L.clock_cell q (by simp)) hcell eu).2 ▸ le_refl (finish B q))
  have zero : u = 0 := by
    by_contra ne
    exact sidePath_open_off_disks B q ⟨lt_of_le_of_ne hu.1 (Ne.symm ne),before⟩ ((eu.trans per).symm ▸ hd)
  rw [zero] at eu
  let r := L.successor.symm q
  have er : L.successor r = q := L.successor.apply_symm_apply q
  exact mem_iUnion_of_mem r ⟨1,by simp,by rw [L.gapPath_end,er,eu,per]⟩

end Listing
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
