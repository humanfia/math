import Submission.Lib.BraidSaddleMoves.Coordinates
import Submission.Lib.DiskMeridians
import Submission.Lib.PolygonRounding.RoundFamily

namespace Submission.Lib.BraidSaddleMoves.SaddleBox

open Set Function LeanEval.KnotTheory LeanEval.KnotTheory.BraidClosure
open Submission.Lib.DiskMeridians
noncomputable section

theorem mk_cont {X : Type*} [TopologicalSpace X] {f g h : X → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous fun x => mkR3 (f x) (g x) (h x) := by
  delta mkR3
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i <;> first | exact hf | exact hg | exact hh

theorem mk_ext {a b : R3} (x : a 0 = b 0) (y : a 1 = b 1) (z : a 2 = b 2) : a = b := by
  ext i
  fin_cases i <;> assumption

/-- One directed side of the planar saddle diamond. Opposite vertices are the
two inputs; the other opposite pair are the outputs. -/
def leg (i j : Bool) (t : ℝ) : R3 :=
  mkR3 ((if i then 1 else -1)*(1-t)) 0 ((if j then 1 else -1)*t)

theorem leg_line (i j : Bool) (t : ℝ) :
    leg i j t = AffineMap.lineMap (leg i j 0) (leg i j 1) t := by
  cases i <;> cases j <;> rw [AffineMap.lineMap_apply_module] <;>
    apply mk_ext <;> simp [leg,coordinates]

private def forward (s : ℝ) (x : R3) : R3 :=
  let u := x 0 + s*x 2
  let t := x 1 + s*|x 2|
  mkR3 u t (x 2 - s*t*u)

private def backward (s : ℝ) (x : R3) : R3 :=
  let v := x 2 + s*x 1*x 0
  mkR3 (x 0 - s*v) (x 1 - s*|v|) v

/-- Three triangular shears of all of space realize both local resolutions in one chart. -/
def shear : TopAmbientIsotopy where
  H := forward
  Hinv := backward
  continuous := by
    unfold uncurry forward
    apply mk_cont <;> fun_prop
  continuous_inv := by
    unfold uncurry backward
    apply mk_cont <;> fun_prop
  inv_left s x := by
    apply mk_ext <;> simp [forward,backward,coordinates]
  inv_right s x := by
    apply mk_ext <;> simp [forward,backward,coordinates]
  start := by funext x; apply mk_ext <;> simp [forward,coordinates]

private theorem shear_apply (t : ℝ) (x : R3) : shear.H t x = forward t x := rfl

/-- The first pair of opposite sides becomes the two stationary strands. -/
theorem straight_leg (i : Bool) {t : ℝ} (ht : 0 ≤ t) :
    shear.H 1 (leg i i t) = mkR3 (if i then 1 else -1) t 0 := by
  cases i <;> apply mk_ext <;>
    simp [shear_apply,forward,leg,coordinates,abs_of_nonneg ht] <;> ring

/-- On the complementary pair the left strand goes through positive imaginary height. -/
theorem crossing_leg (i : Bool) {t : ℝ} (ht : 0 ≤ t) :
    shear.H 1 (leg i (!i) t) =
      mkR3 ((if i then 1 else -1)*(1-2*t)) t ((if i then -2 else 2)*t*(1-t)) := by
  cases i <;> apply mk_ext <;>
    simp [shear_apply,forward,leg,coordinates,abs_of_nonneg ht] <;> ring

/-- Normalized transverse coordinate in the row between adjacent positions k and k+1. -/
def row (k : ℕ) (x : R3) : ℂ :=
  (k:ℂ) + (1 + (x 0 : ℂ) + (x 2 : ℂ)*Complex.I)/2

def strand (k : ℕ) (i : Bool) : ℕ := if i then k+1 else k

theorem row_straight (k : ℕ) (i : Bool) {t : ℝ} (ht : 0 ≤ t) :
    row k (shear.H 1 (leg i i t)) = (strand k i : ℂ) := by
  rw [straight_leg i ht]
  cases i <;> simp [row,strand,coordinates]

theorem row_crossing (k : ℕ) (i : Bool) {t : ℝ} (ht : 0 ≤ t) :
    row k (shear.H 1 (leg i (!i) t)) = crossingPoint k t (strand k i) := by
  rw [crossing_leg i ht]
  cases i <;> simp [row,strand,crossing_coordinates,coordinates] <;> ring

end
end Submission.Lib.BraidSaddleMoves.SaddleBox
