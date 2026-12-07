-- Adapted from this LOT tree, o154/x0444 at 7c84fb99dc, Submission/Obl/Piccirillo__approximateEdgeTubeRelativeToCaps/CircleLine.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube.Puncture
import Submission.Lib.RoundTubeGeometry.Model

namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube

open Set Metric EuclideanGeometry LeanEval.KnotTheory
open Submission.Lib.MarkedHandles (redCircle)
open scoped Topology

def puncturePoint : R3 := !₂[1,0,0]

def axialPoint (t : ℝ) : R3 := !₂[0,t,0]

theorem axial_mem {x : R3} : x ∈ range axialPoint ↔ x 0 = 0 ∧ x 2 = 0 := by
  constructor
  · rintro ⟨t,rfl⟩; exact ⟨rfl,rfl⟩
  · rintro ⟨h₀,h₂⟩
    refine ⟨x 1,?_⟩
    ext i
    fin_cases i
    · exact h₀.symm
    · rfl
    · exact h₂.symm

theorem red_coordinates {x : R3} : x ∈ redCircle ↔ (x 0)^2+(x 1)^2 = 1 ∧ x 2 = 0 := by
  rw [Submission.Lib.RoundTubeGeometry.red_iff]
  have sq := Complex.sq_norm (Submission.Lib.RoundTubeGeometry.base x)
  rw [Complex.normSq_apply] at sq
  change ‖Submission.Lib.RoundTubeGeometry.base x‖^2 = x 0 * x 0 + x 1 * x 1 at sq
  have nn := norm_nonneg (Submission.Lib.RoundTubeGeometry.base x)
  constructor <;> rintro ⟨h,hz⟩ <;> exact ⟨by nlinarith,hz⟩

theorem puncture_mem : puncturePoint ∈ redCircle := red_coordinates.mpr ⟨by norm_num [puncturePoint],rfl⟩

private theorem radius_sq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
theorem circle_inversion_radius_ne : Real.sqrt 2 ≠ 0 := by positivity

private theorem invert_coord (x : R3) (i : Fin 3) :
    inversion puncturePoint (Real.sqrt 2) x i =
      (2 / dist x puncturePoint ^ 2)*(x i-puncturePoint i)+puncturePoint i := by
  change (Real.sqrt 2 / dist x puncturePoint)^2 * (x i-puncturePoint i)+puncturePoint i = _
  rw [div_pow,radius_sq]

private theorem dist_coord (x : R3) :
    dist x puncturePoint ^ 2 = (x 0-1)^2 + (x 1)^2 + (x 2)^2 := by
  rw [dist_eq_norm,EuclideanSpace.real_norm_sq_eq,Fin.sum_univ_three]
  change (x 0-1)^2+(x 1-0)^2+(x 2-0)^2 = _
  simp

/-- Inversion based at the east point of the unit circle takes its complement
on the circle onto the entire second coordinate axis. -/
theorem inverted_circle_eq_axis :
    inversion puncturePoint (Real.sqrt 2) '' (redCircle \ {puncturePoint}) = range axialPoint := by
  ext y
  constructor
  · rintro ⟨x,⟨hx,ne⟩,rfl⟩
    obtain ⟨hs,hz⟩ := red_coordinates.mp hx
    have hn := dist_ne_zero.mpr (show x ≠ puncturePoint from ne)
    apply axial_mem.mpr
    constructor
    · rw [invert_coord]
      change 2/dist x puncturePoint^2*(x 0-1)+1=0
      field_simp
      nlinarith [dist_coord x]
    · rw [invert_coord,hz]
      change _*(0-0)+0=0
      ring
  · rintro ⟨t,rfl⟩
    let x := axialPoint t
    let c := puncturePoint
    have h : x ≠ c := by
      intro eq
      have h := congrArg (fun z : R3 => z 0) eq
      change (0:ℝ)=1 at h
      norm_num at h
    have hd : dist x puncturePoint^2 = 1+t^2 := by
      rw [dist_coord]
      change ((0:ℝ)-1)^2+t^2+0^2=_
      ring
    refine ⟨inversion c (Real.sqrt 2) x,⟨red_coordinates.mpr ?_,inversion_ne_center circle_inversion_radius_ne h⟩,
      inversion_inversion c circle_inversion_radius_ne x⟩
    constructor
    · change (inversion puncturePoint _ x 0)^2 + (inversion puncturePoint _ x 1)^2 = 1
      rw [invert_coord,invert_coord,hd]
      change (2/(1+t^2)*(0-1)+1)^2+(2/(1+t^2)*(t-0)+0)^2=1
      have ne : 1+t^2 ≠ 0 := by positivity
      field_simp
      ring
    · change inversion puncturePoint _ x 2 = 0
      rw [invert_coord]
      change _*((0:ℝ)-0)+0=0
      ring

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.EdgeTube
