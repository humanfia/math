-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/Geometry/PolyhedralSaddles.lean.
-- Adapted from this LOT tree, o030 at 508f422, Submission/Obl/Piccirillo__bandsOfPlanarRibbon/PolyhedralSaddles.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.Geometry.PolyhedralWindows

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolyhedralWindows

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.BandedUnlink Submission.Lib.RibbonSurface
open Submission.Lib.BraidSaddleMoves (coordinates)
open Submission.Lib.BraidSaddleMoves.SaddleBox (mk_cont mk_ext)
open Submission.Lib.PolygonRounding (composeIsotopies)
open scoped ContDiff Topology
noncomputable section

/-- Localize the vertical displacement to one slab by piecewise affine clipping.
Thus the terminal ambient map is piecewise affine on any line segment. -/
def localBend (i : ℕ) (x z : ℝ) : ℝ :=
  let U := 2*(x-radius i)-1
  let V := 2*z-1
  let bound := (radius i+2)*max 0 (min 1 (2-|U|))
  max (-bound) (min bound (bend i U V))

def totalBend (n : ℕ) (x z : ℝ) : ℝ := ∑ i : Fin n, localBend i x z

private theorem total_continuous (n : ℕ) : Continuous (fun p : ℝ × ℝ => totalBend n p.1 p.2) := by
  unfold totalBend localBend bend saddle
  fun_prop

private def lift (n : ℕ) (s : ℝ) (x : R3) :=
  mkR3 (x 0) (x 1 - s*totalBend n (x 0) (x 2)) (x 2)

private theorem lift_continuous (n : ℕ) (s : ℝ × R3 → ℝ) (hs : Continuous s) :
    Continuous (fun p : ℝ × R3 => lift n (s p) p.2) := by
  have c (j : Fin 3) : Continuous (fun p : ℝ × R3 => p.2 j) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).continuous.comp continuous_snd
  have coords : Continuous (fun p : ℝ × R3 => (p.2 0,p.2 2)) := (c 0).prodMk (c 2)
  have cB : Continuous (fun p : ℝ × R3 => totalBend n (p.2 0) (p.2 2)) :=
    (total_continuous n).comp (f := fun p : ℝ × R3 => (p.2 0,p.2 2)) coords
  unfold lift
  apply mk_cont
  · exact c 0
  · exact (c 1).sub (hs.mul cB)
  · exact c 2

/-- A shear in the second coordinate, leaving both transverse coordinates fixed. -/
def shear (n : ℕ) : TopAmbientIsotopy where
  H := lift n
  Hinv := fun s => lift n (-s)
  continuous := lift_continuous n Prod.fst continuous_fst
  continuous_inv := lift_continuous n (fun p => -p.1) continuous_fst.neg
  inv_left := by intro s x; apply mk_ext <;> simp [lift,coordinates]
  inv_right := by intro s x; apply mk_ext <;> simp [lift,coordinates]
  start := by funext x; apply mk_ext <;> simp [lift,coordinates]

theorem shear_apply (n : ℕ) (s : ℝ) (x : R3) :
    (shear n).H s x = mkR3 (x 0) (x 1 - s*totalBend n (x 0) (x 2)) (x 2) := rfl

private theorem local_here (i : ℕ) {u z : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (hz : z ∈ Icc (0:ℝ) 1) :
    localBend i (radius i+u) z = bend i (2*u-1) (2*z-1) := by
  have U : |2*u-1| ≤ 1 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have V : |2*z-1| ≤ 1 := abs_le.mpr ⟨by linarith [hz.1],by linarith [hz.2]⟩
  have h := abs_le.mp (saddle_bound (V := 2*z-1) U)
  have hv := abs_le.mp V
  have r := radius_pos i
  have bound : |bend i (2*u-1) (2*z-1)| ≤ radius i+2 := by
    apply abs_le.mpr
    constructor <;> dsimp [bend] <;>
      nlinarith [mul_nonneg (show 0 ≤ 2*radius i+1 by linarith) (sub_nonneg.mpr h.2),
        mul_nonneg (show 0 ≤ 2*radius i+1 by linarith) (sub_nonneg.mpr h.1)]
  simp only [localBend,add_sub_cancel_left,min_eq_left (show (1:ℝ) ≤ 2-|2*u-1| by linarith),
    max_eq_right zero_le_one,mul_one,min_eq_right (abs_le.mp bound).2,max_eq_right (abs_le.mp bound).1]

private theorem local_away {i j : ℕ} (ne : j ≠ i) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) (z : ℝ) :
    localBend j (radius i+u) z = 0 := by
  have large : 2 ≤ |2*(radius i+u-radius j)-1| := by
    rcases lt_or_gt_of_ne ne with lt | gt
    · have le : (j:ℝ)+1 ≤ i := by exact_mod_cast Nat.succ_le_of_lt lt
      exact (show 2 ≤ 2*(radius i+u-radius j)-1 by dsimp [radius]; linarith [hu.1]).trans (le_abs_self _)
    · have le : (i:ℝ)+1 ≤ j := by exact_mod_cast Nat.succ_le_of_lt gt
      exact (show 2 ≤ -(2*(radius i+u-radius j)-1) by dsimp [radius]; linarith [hu.2]).trans (neg_le_abs _)
  have h : min 1 (2-|2*(radius i+u-radius j)-1|) ≤ 0 :=
    (min_le_right _ _).trans (sub_nonpos.mpr large)
  simp only [localBend,max_eq_left h,mul_zero,neg_zero,max_eq_left (min_le_left ..)]

theorem shear_flat {n : ℕ} (i : Fin n) (r : Bool) (p : Plane) (hp : p ∈ strip) :
    (shear n).H 1 (flat i r p) = window i r p := by
  have z : height r p.2 ∈ Icc (0:ℝ) 1 := by
    cases r <;> simp only [height,Bool.false_eq_true,ite_false,ite_true,mem_Icc] <;>
      constructor <;> linarith [hp.2.1,hp.2.2]
  have q : totalBend n (radius i+p.1) (height r p.2) = bend i (2*p.1-1) (2*height r p.2-1) := by
    unfold totalBend
    rw [Finset.sum_eq_single i (fun j _ ne => local_away (fun eq => ne (Fin.ext eq)) hp.1 _) (by simp)]
    exact local_here i hp.1 z
  change lift n 1 _ = _
  apply mk_ext <;> simp [lift,flat,window,coordinates,q]

/-- One ambient isotopy matches every parameter of the physical bands to the
polyhedral windows, preserving all four marked end points of both resolutions. -/
theorem polyhedral_bands {d : ℕ} (B : Presentation d) (rev : Fin B.bands → Bool) :
    ∃ H : TopAmbientIsotopy, ∀ i, ∀ p ∈ strip, H.H 1 (B.spatial (B.band i p)) = window i (rev i) p := by
  obtain ⟨A,hA⟩ := flat_bands B rev
  let T : TopAmbientIsotopy := ⟨A.H,A.Hinv,A.smooth.continuous,A.smooth_inv.continuous,A.inv_left,A.inv_right,A.start⟩
  exact ⟨composeIsotopies T (shear B.bands),fun i p hp =>
    (congrArg ((shear B.bands).H 1) (hA i p hp)).trans (shear_flat i (rev i) p hp)⟩

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.PolyhedralWindows
