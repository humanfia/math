-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/ResolutionEdges.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ResolutionEdges.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.RimPartition

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Piccirillo__polygonalClosureOfBoundaryClass

noncomputable section

variable {d : ℕ} (B : Presentation d)

theorem orientedParam_involutive (b : Bool) : Involutive (orientedParam b) := by
  intro t
  cases b <;> simp [orientedParam]

theorem sideLevel_mem (b : Bool) : sideLevel b ∈ Icc 0 1 := by cases b <;> simp [sideLevel]

theorem sideLevel_injective : Injective sideLevel := by
  intro a b h
  cases a <;> cases b <;> simp_all [sideLevel]

theorem orientedParam_open (b : Bool) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    orientedParam b u ∈ Ioo 0 1 := by
  cases b
  · exact hu
  · change 0 < 1-u ∧ 1-u < 1
    constructor <;> linarith [hu.1,hu.2]

theorem sidePath_image (q : Side B) : sidePath B q.1 q.2 '' Icc 0 1 = longSide B q.1 q.2 := by
  apply Subset.antisymm
  · rintro _ ⟨u,hu,rfl⟩
    exact sidePath_mem B q.1 q.2 hu
  · rintro _ ⟨u,hu,rfl⟩
    let b := backward B q.1 q.2
    exact ⟨orientedParam b u,orientedParam_mem _ hu,
      congrArg (fun x => B.band q.1 (x,sideLevel q.2)) (orientedParam_involutive b u)⟩

/-- With the long edges removed, traverse the foot from the very same
incoming corner to the exit on the opposite long edge. -/
def footPath (q : Side B) (u : ℝ) : Plane :=
  B.band q.1 (sideLevel (backward B q.1 q.2),orientedParam q.2 u)

theorem footPath_image (q : Side B) :
    footPath B q '' Icc 0 1 = foot B q.1 (backward B q.1 q.2) := by
  ext x
  constructor
  · rintro ⟨u,hu,rfl⟩
    exact ⟨_,orientedParam_mem _ hu,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨orientedParam q.2 t,orientedParam_mem _ ht,
      congrArg (fun y => B.band q.1 (sideLevel _,y)) (orientedParam_involutive q.2 t)⟩

theorem footPath_start (q : Side B) : footPath B q 0 = sidePath B q.1 q.2 0 := by
  cases q with
  | mk j s => cases s <;> cases h : reverseBandWindow B j <;> simp [sidePath,footPath,orientedParam,backward,sideLevel,h]

theorem footPath_end (q : Side B) : footPath B q 1 = sidePath B q.1 (!q.2) 1 := by
  cases q with
  | mk j s => cases s <;> cases h : reverseBandWindow B j <;> simp [sidePath,footPath,orientedParam,backward,sideLevel,h]

theorem footPath_open_off_rim (q : Side B) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    footPath B q u ∉ rim d := by
  have pos := orientedParam_open q.2 hu
  have c := B.bandLocation q.1 (_,_) (show (_,_) ∈ strip from
    ⟨sideLevel_mem (backward B q.1 q.2),Ioo_subset_Icc_self pos⟩)
  rintro h
  rcases c.2.mp h with h|h
  · exact pos.1.ne' h
  · exact pos.2.ne h

theorem sidePath_open_off_disks (q : Side B) {u : ℝ} (hu : u ∈ Ioo 0 1) :
    sidePath B q.1 q.2 u ∉ diskPart d B.band := by
  intro hd
  exact hd.2 (mem_iUnion_of_mem q.1 (mem_image_of_mem _ (show (_,_) ∈ _ ×ˢ _ from
    ⟨orientedParam_open (backward B q.1 q.2) hu,sideLevel_mem q.2⟩)))

theorem sidePath_corners (q : Side B) :
    sidePath B q.1 q.2 0 ∈ diskPart d B.band ∧ sidePath B q.1 q.2 1 ∈ diskPart d B.band := by
  have foot_mem (r : Side B) {u : ℝ} (hu : u ∈ Icc 0 1) : footPath B r u ∈ diskPart d B.band :=
    foot_in_diskPart B _ _ (footPath_image B r ▸ mem_image_of_mem _ hu)
  refine ⟨(footPath_start B q) ▸ foot_mem q (by simp),?_⟩
  have he := footPath_end B (q.1,!q.2)
  simp only [Bool.not_not] at he
  exact he ▸ foot_mem (q.1,!q.2) (by simp)

def bandPath (T : Finset (Fin B.bands)) (q : Side B) : ℝ → Plane :=
  if q.1 ∈ T then footPath B q else sidePath B q.1 q.2

theorem bandPath_start (T : Finset (Fin B.bands)) (q : Side B) :
    bandPath B T q 0 = sidePath B q.1 q.2 0 := by
  unfold bandPath
  split_ifs <;> first | apply footPath_start | rfl

theorem bandPath_end (T : Finset (Fin B.bands)) (q : Side B) :
    bandPath B T q 1 = sidePath B (pairing T q).1 (pairing T q).2 1 := by
  simp only [bandPath,pairing_apply]
  split_ifs <;> first | apply footPath_end | rfl

private theorem backward_injective (j : Fin B.bands) : Injective (backward B j) := by
  intro a b h
  cases a <;> cases b <;> cases e : reverseBandWindow B j <;> simp_all [backward]

/-- No two points on the disjoint local resolved arcs have the same image,
including their endpoints. -/
theorem bandPath_unique (T : Finset (Fin B.bands)) {q r : Side B} {t u : ℝ}
    (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1) (he : bandPath B T q t = bandPath B T r u) :
    q = r ∧ t = u := by
  have mem (a : Side B) {v : ℝ} (hv : v ∈ Icc 0 1) : bandPath B T a v ∈ bandSet B a.1 := by
    unfold bandPath
    split_ifs
    · exact mem_image_of_mem _ (show (_,_) ∈ strip from ⟨sideLevel_mem _,orientedParam_mem _ hv⟩)
    · exact mem_image_of_mem _ (show (_,_) ∈ strip from ⟨orientedParam_mem _ hv,sideLevel_mem _⟩)
  have ij := band_eq_of_meet B (mem q ht) (he.symm ▸ mem r hu)
  obtain ⟨j,s⟩ := q
  obtain ⟨k,b⟩ := r
  change j = k at ij
  subst k
  by_cases h : j ∈ T
  · have ef : footPath B (j,s) t = footPath B (j,b) u := by simpa only [bandPath,h,ite_true] using he
    have eq := band_injective B
      (a₁ := (j,⟨(sideLevel (backward B j s),orientedParam s t),sideLevel_mem _,orientedParam_mem _ ht⟩))
      (a₂ := (j,⟨(sideLevel (backward B j b),orientedParam b u),sideLevel_mem _,orientedParam_mem _ hu⟩)) ef
    have sb := backward_injective B j (sideLevel_injective
      (congrArg (fun z : Fin B.bands × ↥strip => z.2.val.1) eq))
    subst b
    exact ⟨rfl,(orientedParam_involutive s).injective (congrArg (fun z : Fin B.bands × ↥strip => z.2.val.2) eq)⟩
  · have sides : sidePath B j s t = sidePath B j b u := by simpa [bandPath,h] using he
    have sb := side_label_eq B (q := (j,s)) (r := (j,b))
      (sidePath_mem B j s ht) (sides.symm ▸ sidePath_mem B j b hu)
    obtain rfl : s = b := congrArg Prod.snd sb
    exact ⟨rfl,sidePath_injective B j s ht hu sides⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
