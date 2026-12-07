-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/JoinedArcs.lean.
-- Adapted from this LOT tree, o011 at 79ef445, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/JoinedArcs.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ExteriorArcs
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.PermutationPaths

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Set Function LeanEval.KnotTheory
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Piccirillo__polygonalClosureOfBoundaryClass

noncomputable section

variable {d : ℕ} {B : Presentation d}

namespace Listing

variable (L : Listing B) (T : Finset (Fin B.bands))

/-- One unit of circuit time follows the chosen band arc and then its own
outgoing exterior arc. At the midpoint the new edge uses its starting value. -/
def path (q : Side B) (t : ℝ) : Plane :=
  if 1/2 ≤ t then L.gapPath (pairing T q) (2*t-1) else bandPath B T q (2*t)

theorem path_first (q : Side B) (t : ℝ) (ht : t ≤ 1/2) :
    L.path T q t = bandPath B T q (2*t) := by
  rcases eq_or_lt_of_le ht with e|h
  · subst t
    norm_num [path,L.gapPath_start,bandPath_end]
  · exact ite_eq_right (not_le.mpr h)

theorem path_last (q : Side B) (t : ℝ) (ht : 1/2 ≤ t) :
    L.path T q t = L.gapPath (pairing T q) (2*t-1) := ite_eq_left ht

theorem path_join (q : Side B) : L.path T q 1 = L.path T (resolution L T q) 0 := by
  rw [L.path_first T _ 0 (by norm_num),L.path_last T q 1 (by norm_num)]
  norm_num only [mul_one, Nat.cast_ofNat, mul_zero, show (2:ℝ)-1=1 by norm_num]
  rw [L.gapPath_end,bandPath_start]
  rfl

theorem path_continuous (q : Side B) : Continuous (L.path T q) := by
  have co (b : Bool) : Continuous (orientedParam b) :=
    continuous_iff_continuousAt.mpr fun u => (orientedParam_deriv b u).continuousAt
  have cg (r : Side B) : Continuous (L.gapPath r) :=
    (rimParameter_continuous _).comp (by unfold gapTime; fun_prop)
  have cb : Continuous (bandPath B T q) := by
    unfold bandPath
    split_ifs
    · exact (B.bandSmooth _).continuous.comp (continuous_const.prodMk (co _))
    · exact (B.bandSmooth _).continuous.comp ((co _).prodMk continuous_const)
  refine Continuous.if_le ((cg _).comp (by fun_prop)) (cb.comp (by fun_prop))
    continuous_const continuous_id ?_
  intro t h
  change (1/2:ℝ) = t at h
  subst t
  norm_num [L.gapPath_start,bandPath_end]

theorem path_unique {q r : Side B} {t u : ℝ} (ht : t ∈ Ico 0 1) (hu : u ∈ Ico 0 1)
    (e : L.path T q t = L.path T r u) : q = r ∧ t = u := by
  have first {s : ℝ} (hs : s ∈ Ico 0 1) (lt : ¬1/2 ≤ s) : 2*s ∈ Ico 0 1 :=
    ⟨by linarith [hs.1],by linarith⟩
  have last {s : ℝ} (hs : s ∈ Ico 0 1) (le : 1/2 ≤ s) : 2*s-1 ∈ Ico 0 1 :=
    ⟨by linarith,by linarith [hs.2]⟩
  simp only [path] at e
  split_ifs at e with h k k
  · obtain ⟨eq,eu⟩ := L.gapPath_unique (last ht h) (last hu k) e
    exact ⟨(pairing T).injective eq,by linarith⟩
  · exact (L.band_gap_separate T (first hu k) (last ht h) e.symm).elim
  · exact (L.band_gap_separate T (first ht h) (last hu k) e).elim
  · obtain ⟨eq,eu⟩ := bandPath_unique B T (Ico_subset_Icc_self (first ht h))
      (Ico_subset_Icc_self (first hu k)) e
    exact ⟨eq,by linarith⟩

theorem path_image (q : Side B) :
    L.path T q '' Icc 0 1 = bandPath B T q '' Icc 0 1 ∪ L.gapPath (pairing T q) '' Icc 0 1 := by
  ext x
  constructor
  · rintro ⟨t,ht,rfl⟩
    rcases le_total t (1/2) with h|h
    · exact Or.inl ⟨2*t,⟨by linarith [ht.1],by linarith⟩,(L.path_first T _ _ h).symm⟩
    · exact Or.inr ⟨2*t-1,⟨by linarith,by linarith [ht.2]⟩,(L.path_last T _ _ h).symm⟩
  · rintro (⟨u,hu,rfl⟩|⟨u,hu,rfl⟩)
    · refine ⟨u/2,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
      rw [L.path_first T _ _ (by linarith [hu.2]),show 2*(u/2)=u by ring]
    · refine ⟨(u+1)/2,⟨by linarith [hu.1],by linarith [hu.2]⟩,?_⟩
      rw [L.path_last T _ _ (by linarith [hu.1]),show 2*((u+1)/2)-1=u by ring]

theorem path_cover (hn : 0 < B.bands) :
    (⋃ q : Side B, L.path T q '' Icc 0 1) = frontier (region B (↑T : Set _)ᶜ) := by
  rw [resolved_sides,←L.gap_cover hn]
  ext x
  simp only [L.path_image,mem_iUnion,mem_union,mem_compl_iff,Finset.mem_coe]
  have edges (j : Fin B.bands) :
      (∃ s : Bool, x ∈ bandPath B T (j,s) '' Icc 0 1) ↔
        x ∈ (if j ∉ T then longSide B j false ∪ longSide B j true else foot B j false ∪ foot B j true) := by
    by_cases h : j ∈ T
    · simp only [bandPath,h,ite_true,not_true_eq_false,ite_false,footPath_image,Bool.exists_bool,mem_union]
      cases hr : reverseBandWindow B j <;> simp [backward,hr,or_comm]
    · simp [bandPath,h,Bool.exists_bool,←sidePath_image B (j,false),←sidePath_image B (j,true)]
  constructor
  · rintro ⟨⟨j,s⟩,b|g⟩
    · exact Or.inr ⟨j,(edges j).mp ⟨s,b⟩⟩
    · exact Or.inl ⟨_,g⟩
  · rintro (⟨q,g⟩|⟨j,h⟩)
    · exact ⟨(pairing T).symm q,Or.inr (by simpa using g)⟩
    · obtain ⟨s,b⟩ := (edges j).mpr h
      exact ⟨(j,s),Or.inl b⟩

end Listing
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
