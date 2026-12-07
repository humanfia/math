-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/CutCircuits.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/CutCircuits.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.ActualSwitch
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.SpatialCircuits

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Set Function LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink Submission.Lib.RibbonBoundary
open Submission.Lib.PolygonRounding (composeIsotopies)
open SaddleGerm
noncomputable section

variable {d : ℕ} {B : Presentation d} {T : Finset (Fin B.bands)} {j : Fin B.bands}

private theorem original_band_pair (e : Side B) {t : ℝ} (ht : t ∈ Icc 0 1) :
    bandPath B T e t ∈ chosenPair B T e.1 := by
  obtain ⟨k,s⟩ := e
  by_cases inc : k ∈ T
  · simp only [chosenPair,bandPath,inc,ite_true]
    have he : footPath B (k,s) t ∈ foot B k (backward B k s) := footPath_image B (k,s) ▸ mem_image_of_mem _ ht
    cases eq : backward B k s
    · exact Or.inl (eq ▸ he)
    · exact Or.inr (eq ▸ he)
  · simp only [chosenPair,bandPath,inc,ite_false]
    have he := sidePath_mem B k s ht
    cases s <;> tauto

theorem nonswitched_in_remaining (e : Side B) (ne : e.1 ≠ j) {t : ℝ} (ht : t ∈ Icc 0 1) :
    bandPath B T e t ∈ remainingArcs B T j :=
  Or.inr (mem_iUnion_of_mem (⟨e.1,ne⟩ : {k // k ≠ j}) (original_band_pair e ht))

namespace CutPartial

variable {A : TopAmbientIsotopy} {q : ℝ} (X : CutPartial B T j A q) (L : Listing B)

def projected : TopAmbientIsotopy := composeIsotopies X.H projectiveTurn

def arc (e : Side B) (t : ℝ) := X.projected.H 1 (B.spatial (L.path T e t))

theorem arc_joint (e : Side B) : X.arc L e 1 = X.arc L (resolution L T e) 0 :=
  congrArg (X.projected.H 1 ∘ B.spatial) (L.path_join T e)

theorem arc_cont (e : Side B) : Continuous (X.arc L e) :=
  (X.projected.continuous.uncurry_left 1).comp (B.smooth.continuous.comp (L.path_continuous T e))

private theorem path_spine (e : Side B) {t : ℝ} (ht : t ∈ Icc 0 1) : L.path T e t ∈ spine B := by
  by_cases h : 1/2 ≤ t
  · rw [L.path_last T e t h]
    exact Or.inl (L.gap_in_exterior _ (show 2*t-1 ∈ Icc 0 1 from ⟨by linarith,by linarith [ht.2]⟩)).2
  · rw [L.path_first T _ t (le_of_not_ge h)]
    have u : 2*t ∈ Icc 0 1 := ⟨by linarith [ht.1],by linarith⟩
    have m : bandPath B T e (2*t) ∈ bandSet B e.1 := by
      unfold bandPath
      split_ifs
      · exact mem_image_of_mem _ (show (_,_) ∈ strip from ⟨sideLevel_mem _,orientedParam_mem _ u⟩)
      · exact mem_image_of_mem _ (show (_,_) ∈ strip from ⟨orientedParam_mem _ u,sideLevel_mem _⟩)
    exact Or.inr (mem_iUnion_of_mem e.1 m)

theorem arc_unique {i k : Side B} {t u : ℝ} (ht : t ∈ Ico 0 1) (hu : u ∈ Ico 0 1)
    (eq : X.arc L i t = X.arc L k u) : i = k ∧ t = u :=
  L.path_unique T ht hu (spatial_inj_spine B (path_spine L i (Ico_subset_Icc_self ht))
    (path_spine L k (Ico_subset_Icc_self hu)) (LeftInverse.injective (X.projected.inv_left 1) eq))

theorem arc_carrier : (⋃ e, X.arc L e '' Icc 0 1) =
    projectiveTurn.H 1 '' SaddleGerm.resolution (switchExterior B T j A) q inLimit outLimit (decide (j ∈ T)) := by
  have n : 0 < B.bands := (Nat.zero_le j.val).trans_lt j.isLt
  have eq : (⋃ e, X.arc L e '' Icc 0 1) =
      (projectiveTurn.H 1 ∘ X.H.H 1 ∘ B.spatial) '' (⋃ e, L.path T e '' Icc 0 1) := by
    rw [image_iUnion]
    apply iUnion_congr
    intro e
    rw [← image_comp]
    rfl
  rw [eq,L.path_cover T n,image_comp,image_comp,X.whole]

/-- The concatenation of transformed marked arcs is precisely the ambient
image of each original spatial loop with the identical period-one clock. -/
theorem arc_orientation : LinkIsotopic (L.spatialLoop T) (Circuit.loop (resolution L T) (X.arc L)) :=
  ⟨X.projected,fun e => ⟨e,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩,
    fun e => ⟨e,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩⟩

end CutPartial
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
