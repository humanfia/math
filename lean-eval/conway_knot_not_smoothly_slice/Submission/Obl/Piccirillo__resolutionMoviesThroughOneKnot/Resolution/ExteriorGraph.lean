-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/ExteriorGraph.lean.
-- Adapted from this LOT tree, o011 at e094f3c, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/ExteriorGraph.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ClosedGaps
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.BandExterior

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function LeanEval.KnotTheory
open Lib.RibbonSurface Lib.BandedUnlink

noncomputable section

variable {d : ℕ} {B : Presentation d}

theorem bandPath_mem_band (T : Finset (Fin B.bands)) (q : Side B) {t : ℝ}
    (ht : t ∈ Icc 0 1) : bandPath B T q t ∈ bandSet B q.1 := by
  unfold bandPath
  split_ifs
  · exact mem_image_of_mem _ (show (_,_) ∈ strip from ⟨sideLevel_mem _,orientedParam_mem _ ht⟩)
  · exact mem_image_of_mem _ (show (_,_) ∈ strip from ⟨orientedParam_mem _ ht,sideLevel_mem _⟩)

theorem bandPath_pair (T : Finset (Fin B.bands)) (k : Fin B.bands) :
    (⋃ s : Bool, bandPath B T (k,s) '' Icc 0 1) = chosenPair B T k := by
  ext x
  by_cases h : k ∈ T
  · cases r : reverseBandWindow B k <;>
      simp [bandPath,chosenPair,h,footPath_image,backward,r,Bool.exists_bool,or_comm]
  · simp [bandPath,chosenPair,h,← sidePath_image B (k,false),← sidePath_image B (k,true),Bool.exists_bool]

/-- Oriented arcs outside one distinguished band. Every rim gap is present
and every other band contributes its two resolved sides. -/
abbrev ExteriorEdge (j : Fin B.bands) := Side B ⊕ {q : Side B // q.1 ≠ j}

namespace Listing

variable (L : Listing B) (T : Finset (Fin B.bands))

def exteriorArc (j : Fin B.bands) : ExteriorEdge j → ℝ → Plane
  | .inl q => L.gapPath q
  | .inr q => bandPath B T q.val

theorem band_gap_ends {q r : Side B} {t u : ℝ} (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1)
    (eq : bandPath B T q t = L.gapPath r u) :
    (t = 0 ∧ u = 1 ∧ q = L.successor r) ∨ (t = 1 ∧ u = 0 ∧ pairing T q = r) := by
  rcases eq_or_lt_of_le ht.2 with e | lt
  · subst t
    rw [bandPath_end,← L.gapPath_start] at eq
    obtain ⟨e,h⟩ := L.closed_gap_unique (by simp) hu eq
    exact Or.inr ⟨rfl,h.symm,e⟩
  rcases eq_or_lt_of_le hu.2 with e | lu
  · subst u
    rw [L.gapPath_end,← bandPath_start B T] at eq
    obtain ⟨e,h⟩ := bandPath_unique B T ht (by simp) eq
    exact Or.inl ⟨h,rfl,e⟩
  exact (L.band_gap_separate T ⟨ht.1,lt⟩ ⟨hu.1,lu⟩ eq).elim

theorem exterior_cover (j : Fin B.bands) :
    (⋃ e : ExteriorEdge j, L.exteriorArc T j e '' Icc 0 1) = remainingArcs B T j := by
  have hn : 0 < B.bands := Nat.zero_lt_of_lt j.isLt
  rw [remainingArcs,← L.gap_cover hn]
  simp_rw [← bandPath_pair T]
  ext x
  simp only [mem_iUnion,mem_union,Sum.exists,Subtype.exists,Prod.exists,exteriorArc]
  constructor
  · rintro (h | ⟨k,s,hk,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k,hk,s,h⟩
  · rintro (h | ⟨k,hk,s,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k,s,hk,h⟩

theorem exterior_simple (j : Fin B.bands) (e : ExteriorEdge j) :
    InjOn (L.exteriorArc T j e) (Icc 0 1) := by
  intro t ht u hu eq
  cases e with
  | inl q => exact (L.closed_gap_unique ht hu eq).2
  | inr q => exact (bandPath_unique B T ht hu eq).2

/-- Different exterior arcs can touch only at endpoints of both arcs.
This includes the two gaps belonging to a one-cycle of the rim order. -/
theorem exterior_meets (j : Fin B.bands) (e g : ExteriorEdge j) (ne : e ≠ g)
    {t u : ℝ} (ht : t ∈ Icc 0 1) (hu : u ∈ Icc 0 1)
    (eq : L.exteriorArc T j e t = L.exteriorArc T j g u) :
    (t = 0 ∨ t = 1) ∧ (u = 0 ∨ u = 1) := by
  cases e with
  | inl q =>
    cases g with
    | inl r => exact (ne (congrArg Sum.inl (L.closed_gap_unique ht hu eq).1)).elim
    | inr r => rcases L.band_gap_ends T hu ht eq.symm with h|h <;> tauto
  | inr q =>
    cases g with
    | inl r => rcases L.band_gap_ends T ht hu eq with h|h <;> tauto
    | inr r => exact (ne (congrArg Sum.inr (Subtype.ext (bandPath_unique B T ht hu eq).1))).elim

theorem exterior_on_spine (j : Fin B.bands) (e : ExteriorEdge j) {t : ℝ}
    (ht : t ∈ Icc 0 1) : L.exteriorArc T j e t ∈ spine B :=
  remaining_on_spine B T j ((L.exterior_cover T j) ▸ mem_iUnion_of_mem e (mem_image_of_mem _ ht))

/-- Every point of a selected band which meets an exterior arc is one
of its four corners, at the corresponding endpoint of that exterior arc. -/
theorem exterior_band_contacts (j : Fin B.bands) (e : ExteriorEdge j) {t : ℝ} (ht : t ∈ Icc 0 1)
    {p : Plane} (hp : p ∈ strip) (eq : L.exteriorArc T j e t = B.band j p) :
    (t = 0 ∨ t = 1) ∧ (p.1 = 0 ∨ p.1 = 1) ∧ (p.2 = 0 ∨ p.2 = 1) := by
  have mem : L.exteriorArc T j e t ∈ remainingArcs B T j :=
    (L.exterior_cover T j) ▸ mem_iUnion_of_mem e (mem_image_of_mem _ ht)
  refine ⟨?_,remaining_contacts B T j p hp (mem_image_of_mem _ (eq ▸ mem))⟩
  cases e with
  | inl r =>
    by_contra! h
    have lo := L.gapTime_mono r (lt_of_le_of_ne ht.1 h.1.symm)
    have hi := L.gapTime_mono r (lt_of_le_of_ne ht.2 h.2)
    rw [L.gapTime_zero] at lo
    rw [L.gapTime_one] at hi
    exact L.open_gap_off_band ⟨lo,hi⟩ j ⟨p,hp,eq.symm⟩
  | inr q =>
    exact (q.property (band_eq_of_meet B (bandPath_mem_band T q.val ht) ⟨p,hp,eq.symm⟩)).elim

end Listing
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
