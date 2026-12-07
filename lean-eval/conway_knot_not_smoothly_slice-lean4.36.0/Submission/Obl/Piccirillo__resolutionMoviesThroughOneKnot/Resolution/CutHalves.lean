-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Resolution/CutHalves.lean.
-- Adapted from this LOT tree, o011/x0019 at f299c70, Submission/Obl/Piccirillo__commonFusionOfSliceBraid/CutHalves.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Resolution.CutCircuits

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands

open Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading

open Function Set LeanEval.KnotTheory
open Submission.Lib.RibbonSurface Submission.Lib.BandedUnlink
open SaddleGerm
noncomputable section

variable {d : ℕ} {B : Presentation d} {T : Finset (Fin B.bands)} {j : Fin B.bands}

def exteriorPoint (B : Presentation d) (A : TopAmbientIsotopy) (p : Plane) : R3 :=
  projectiveTurn.H 1 (tilt.H 1 (A.H 1 (B.spatial p)))

namespace CutPartial

variable {A : TopAmbientIsotopy} {q : ℝ} (X : CutPartial B T j A q) (L : Listing B)

def sideCurve (e : Side B) (t : ℝ) := X.projected.H 1 (B.spatial (bandPath B T e t))

theorem side_unchanged {e : Side B} (other : e.1 ≠ j) {t : ℝ} (ht : t ∈ Icc 0 1) :
    X.sideCurve e t = exteriorPoint B A (bandPath B T e t) :=
  congrArg (projectiveTurn.H 1) (X.exterior _ (nonswitched_in_remaining e other ht))

theorem side_cut_image (s : Bool) : X.sideCurve (j,s) '' Icc 0 1 =
    projectiveTurn.H 1 '' (tilt.H 1 '' SaddleBox.cutSide (input s)
      (output (if j ∈ T then !s else s)) (inRadius q s) (outRadius q)) := by
  change (projectiveTurn.H 1 ∘ X.H.H 1 ∘ B.spatial ∘ bandPath B T (j,s)) '' _ = _
  rw [image_comp,X.sides s]

theorem side_cut_start (s : Bool) : X.sideCurve (j,s) 0 = projectiveTurn.H 1 (tilt.H 1 (input s)) :=
  congrArg (projectiveTurn.H 1) (X.entry s)

theorem side_cut_end (s : Bool) : X.sideCurve (j,s) 1 =
    projectiveTurn.H 1 (tilt.H 1 (output (if j ∈ T then !s else s))) :=
  congrArg (projectiveTurn.H 1) (X.exit s)

theorem arc_first (e : Side B) (t : ℝ) (ht : t ≤ 1/2) : X.arc L e t = X.sideCurve e (2*t) :=
  congrArg (X.projected.H 1 ∘ B.spatial) (L.path_first T e t ht)

theorem arc_second (e : Side B) {t : ℝ} (ht : t ∈ Icc (1/2) 1) :
    X.arc L e t = exteriorPoint B A (L.gapPath (pairing T e) (2*t-1)) := by
  rw [arc,L.path_last T e t ht.1]
  exact congrArg (projectiveTurn.H 1) (X.exterior _ (Or.inl (L.gap_in_exterior _
    (show 2*t-1 ∈ Icc 0 1 from ⟨by linarith [ht.1],by linarith [ht.2]⟩))))

theorem arc_first_image (e : Side B) : X.arc L e '' Icc 0 (1/2) = X.sideCurve e '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨2*t,⟨by linarith [ht.1],by linarith [ht.2]⟩,(X.arc_first L e t ht.2).symm⟩
  · rintro ⟨t,ht,rfl⟩
    refine ⟨t/2,⟨by linarith [ht.1],by linarith [ht.2]⟩,?_⟩
    rw [X.arc_first L e _ (by linarith [ht.2]),show 2*(t/2)=t by ring]

theorem arc_second_image (e : Side B) : X.arc L e '' Icc (1/2) 1 =
    (exteriorPoint B A ∘ L.gapPath (pairing T e)) '' Icc 0 1 := by
  ext p
  constructor
  · rintro ⟨t,ht,rfl⟩
    exact ⟨2*t-1,⟨by linarith [ht.1],by linarith [ht.2]⟩,(X.arc_second L e ht).symm⟩
  · rintro ⟨t,ht,rfl⟩
    have mem : (t+1)/2 ∈ Icc (1/2:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    exact ⟨(t+1)/2,mem,by rw [X.arc_second L e mem,show 2*((t+1)/2)-1=t by ring]; rfl⟩

end CutPartial
end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialBands
