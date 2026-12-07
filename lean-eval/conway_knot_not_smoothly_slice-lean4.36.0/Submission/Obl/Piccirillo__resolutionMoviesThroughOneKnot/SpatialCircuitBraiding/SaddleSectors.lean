-- Adapted from this LOT tree, o108/x0322 at 44842c1, Submission/Obl/Piccirillo__bandWordMotionOfSpatialBands/SpatialCircuitBraiding/SaddleSectors.lean.
-- Adapted from o004/x0003 ce9c957, Submission/Obl/Piccirillo__rankOneOfSliceBraid/SaddleSectors.lean.
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.SaddleReading.PhysicalSaddle
import Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.AngularEdges

namespace Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge

open Set Function LeanEval.KnotTheory
open Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass TubeCoords
open SaddleReading.SaddleGerm
open Lib.BraidSaddleMoves.SaddleBox (clock)
open scoped unitInterval

noncomputable section

private theorem slope_phase (s : ℝ) : 0 < (phase (clock s)).re ∧
    (phase (clock s)).im = (phase (clock s)).re*s := by
  change 0 < Real.cos (2*Real.pi*(Real.arctan s/(2*Real.pi))) ∧
    Real.sin (2*Real.pi*(Real.arctan s/(2*Real.pi))) = Real.cos (2*Real.pi*(Real.arctan s/(2*Real.pi)))*s
  rw [show 2*Real.pi*(Real.arctan s/(2*Real.pi)) = Real.arctan s by field_simp,
    Real.cos_arctan,Real.sin_arctan]
  constructor
  · positivity
  · ring

private theorem longitude_scalar {k : ℝ} (hk : 0 < k) (z : ℂ) : longitude (k • z) = longitude z := by
  rcases eq_or_ne z 0 with rfl|ne
  · simp
  apply Subtype.ext
  have n : ‖k • z‖ = k*‖z‖ := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos hk]
  have nz : ‖k • z‖ ≠ 0 := n.trans_ne (mul_ne_zero hk.ne' (norm_ne_zero_iff.mpr ne))
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr nz)
  rw [radius_longitude,n,Complex.ofReal_mul,mul_assoc,radius_longitude,Complex.real_smul]

theorem projective_longitude (x : R3) : longitude (planar (projectiveTurn.H 1 x)) = longitude (planar x) := by
  obtain ⟨k,hk,eq⟩ := projective_dilation 1 x
  have h : planar (k • x) = k • planar x := by
    rw [Complex.real_smul]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]; rfl
    · rw [Complex.im_ofReal_mul]; rfl
  rw [eq,h,longitude_scalar hk]

theorem slope_of_longitude {x : R3} {s : ℝ} (h : longitude (planar (projectiveTurn.H 1 x)) = phaseCircle (clock s)) :
    0 ≤ x 0 ∧ x 1 = x 0*s := by
  rw [projective_longitude] at h
  have eq := radius_longitude (planar x)
  rw [h,coe_phaseCircle] at eq
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  rw [Complex.re_ofReal_mul] at re
  rw [Complex.im_ofReal_mul,(slope_phase s).2,← mul_assoc,re] at im
  exact ⟨(mul_nonneg (norm_nonneg _) (slope_phase s).1.le).trans_eq re,im.symm⟩

theorem longitude_of_slope {x : R3} {s : ℝ} (hx : 0 < x 0) (hy : x 1 = x 0*s) :
    longitude (planar (projectiveTurn.H 1 x)) = phaseCircle (clock s) := by
  let p := phase (clock s)
  let r := x 0/p.re
  have pr : 0 < p.re := (slope_phase s).1
  have eq : planar x = r • p := by
    rw [Complex.real_smul]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul]
      exact (div_mul_cancel₀ _ pr.ne').symm
    · rw [Complex.im_ofReal_mul]
      change x 1 = r*(phase (clock s)).im
      rw [(slope_phase s).2,← mul_assoc]
      change x 1 = (x 0/p.re*p.re)*s
      rw [div_mul_cancel₀ _ pr.ne',hy]
  rw [projective_longitude,eq,longitude_scalar (div_pos hx pr)]
  apply Subtype.ext
  simpa only [p,phase_norm,Complex.ofReal_one,one_mul,coe_phaseCircle] using radius_longitude p

theorem chord_longitude {q : ℝ} (hq : q ∈ Ioo 0 (1/3:ℝ)) (i j : Bool) (t : I) :
    longitude (planar (projectiveTurn.H 1 (point q i j t))) = phaseCircle (throughWindow q t) :=
  longitude_of_slope (div_pos (by norm_num) (den_pos ⟨hq.1,by linarith [hq.2]⟩ t.property i)) rfl

private theorem window_bounds {x y : ℝ} (p : Path x y) (inc : StrictMono p) (t : I) : x ≤ p t ∧ p t ≤ y :=
  ⟨p.source.symm.le.trans (inc.monotone (show (0:I) ≤ t from t.property.1)),
    (inc.monotone (show t ≤ (1:I) from t.property.2)).trans_eq p.target⟩

theorem through_unique {q : ℝ} (hq : 0 < q) {s t : I}
    (h : phaseCircle (throughWindow q s) = phaseCircle (throughWindow q t)) : s = t := by
  have inc := throughWindow_strictMono hq
  obtain ⟨lb,ub⟩ := window_bounds _ inc s
  obtain ⟨lc,uc⟩ := window_bounds _ inc t
  have gap := aroundWindow_strictMono q (show (0:I) < 1 from zero_lt_one)
  rw [Path.source,Path.target] at gap
  obtain ⟨k,eq⟩ := phaseCircle_eq.mp h
  have lo : (-1:ℝ) < k := by linarith
  have hi : (k:ℝ) < 1 := by linarith
  have lo' : (-1:ℤ) < k := by exact_mod_cast lo
  have hi' : k < (1:ℤ) := by exact_mod_cast hi
  exact inc.injective (by simpa only [show k = 0 by omega,Int.cast_zero,add_zero] using eq)

theorem around_through_ends {q : ℝ} (hq : 0 < q) {s t : I}
    (h : phaseCircle (throughWindow q s) = phaseCircle (aroundWindow q t)) : s = 0 ∨ s = 1 := by
  by_contra! ne
  have inc := throughWindow_strictMono hq
  have low := inc (lt_of_le_of_ne (show (0:I) ≤ s from s.property.1) ne.1.symm)
  have high := inc (lt_of_le_of_ne (show s ≤ (1:I) from s.property.2) ne.2)
  rw [Path.source] at low
  rw [Path.target] at high
  obtain ⟨lb,ub⟩ := window_bounds _ (aroundWindow_strictMono q) t
  obtain ⟨k,eq⟩ := phaseCircle_eq.mp h
  have lo : (-1:ℝ) < k := by linarith
  have hi : (k:ℝ) < 0 := by linarith
  have lo' : (-1:ℤ) < k := by exact_mod_cast lo
  have hi' : k < (0:ℤ) := by exact_mod_cast hi
  omega

end
end Submission.Obl.Piccirillo__resolutionMoviesThroughOneKnot.SpatialCircuitBraiding.BraidingEdge
