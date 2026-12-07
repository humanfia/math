-- Adapted from o050, session x0264, Submission/Obl/Piccirillo__handleAtlasesOfPantsSlide/Cuffs.lean (1c72bc7).
import Submission.Lib.PantsBlock
import Submission.Obl.Piccirillo__existsCollaredSliceDisk.Polar
import Submission.Obl.Piccirillo__linearizeBidiskDifference.Filling

namespace Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion

open Set Function Filter Topology LeanEval.KnotTheory
open Submission.Lib.KnotTrace Submission.Lib.PantsBlock
open Submission.Lib.MarkedHandles (redCircle tubeImage)
open Submission.Obl.Piccirillo__existsCollaredSliceDisk
open Submission.Obl.Piccirillo__linearizeBidiskDifference (radius_norm)

noncomputable section

def center (i : Fin 3) : Plane := ![(-2,0), (2,0), (0 : Plane)] i
def baseRadius (i : Fin 3) : ℝ := if i = 2 then 4 else 1
def fiberSign (i : Fin 3) : ℝ := if i = 2 then -1 else 1
def cuffRadius (i : Fin 3) (x : ℝ) : ℝ := baseRadius i + fiberSign i * x / 16
def rimPoint (i : Fin 3) (u : Plane) : Plane := center i + baseRadius i • u
def rimDistance (i : Fin 3) (x : Plane) := radius (x - center i)

theorem collarPoint_eq (i : Fin 3) (u v : Plane) :
    collarPoint i u v = (center i + cuffRadius i v.1 • u, v.2/16) := by
  fin_cases i <;> simp [center,cuffRadius,baseRadius,fiberSign,collarPoint,sub_eq_add_neg, neg_div]

theorem collarPoint_zero (i : Fin 3) (u : Plane) : collarPoint i u 0 = (rimPoint i u, 0) := by
  simp [collarPoint_eq, rimPoint, cuffRadius]

theorem cuffRadius_pos (i : Fin 3) {x : ℝ} (hx : |x| ≤ 2) : 0 < cuffRadius i x := by
  have hx' := abs_le.mp hx
  fin_cases i <;> simp [cuffRadius,baseRadius,fiberSign] <;> linarith

theorem distance_collarPoint (i : Fin 3) {u v : Plane} (hu : u ∈ circle1) (hv : |v.1| ≤ 2) :
    rimDistance i (collarPoint i u v).1 = cuffRadius i v.1 := by
  simp [rimDistance, collarPoint_eq, radius_smul, abs_of_pos (cuffRadius_pos i hv), mem_circle.mp hu]

theorem radius_triangle (x y : Plane) : radius (x+y) ≤ radius x + radius y := by
  simp only [radius_norm,map_add]; exact norm_add_le _ _

theorem distance_bounds (x : Plane) :
    4 ≤ rimDistance 0 x + rimDistance 1 x ∧
    radius x ≤ rimDistance 0 x + 2 ∧ radius x ≤ rimDistance 1 x + 2 := by
  have h0 := radius_triangle (x-center 0) (center 0)
  have h1 := radius_triangle (x-center 1) (center 1)
  have hb := radius_triangle (x-center 0) (-(x-center 1))
  have hsub : x-center 0 + -(x-center 1) = center 1 - center 0 := by abel
  rw [hsub] at hb
  have hneg (a : Plane) : radius (-a) = radius a := by simp [radius_norm]
  rw [hneg] at hb
  have e0 : radius (center 0) = 2 := by norm_num [center,radius]
  have e1 : radius (center 1) = 2 := by norm_num [center,radius]
  have ed : radius (center 1-center 0) = 4 := by norm_num [center,radius]
  exact ⟨ed ▸ hb, by simpa only [sub_add_cancel,e0,rimDistance] using h0,
    by simpa only [sub_add_cancel,e1,rimDistance] using h1⟩

end
end Submission.Obl.Piccirillo__smoothBlockOfEmbeddedPants.CuffMotion
