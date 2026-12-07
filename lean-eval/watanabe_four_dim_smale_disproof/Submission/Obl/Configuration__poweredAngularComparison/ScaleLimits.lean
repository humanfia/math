import Submission.Obl.Configuration__poweredAngularComparison.ScaledGaps

namespace Submission.Obl.Configuration__poweredAngularComparison.GapSector

open Finset Set Filter Topology NormedSpace
open Submission.Lib.TetrahedronIntegral
open scoped BigOperators ContDiff

noncomputable section

def rationalPoint (O : Order) (v : Fin 5) (s : Ratios) : E :=
  level (O.rank none) (peak O 0 v) s • unitVector O 0 v s

def radius (O : Order) (v w : Fin 5) (s : Ratios) : ℝ :=
  level (O.rank none) (peak O v w) s * ‖unitVector O v w s‖

theorem rationalPoint_eq (O : Order) (v : Fin 5) {s : Ratios} (hs : ∀ k, 0 < s k) :
    rationalPoint O v s = position O v s := by simpa [rationalPoint] using (position_sub O 0 v hs).symm

theorem smoothAt_rationalPoint (O : Order) (v : Fin 5) {s : Ratios} (hb : denominator O 0 v s ≠ 0) :
    ContDiffAt ℝ ∞ (rationalPoint O v) s :=
  ((smooth_segment _ _).contDiffAt.div (smooth_segment _ _).contDiffAt hb).smul (smooth_unitVector O 0 v).contDiffAt

theorem smoothAt_radius (O : Order) {v w : Fin 5} (hvw : v ≠ w) {s : Ratios} (hs : ∀ k, 0 ≤ s k)
    (hb : denominator O v w s ≠ 0) : ContDiffAt ℝ ∞ (radius O v w) s :=
  ((smooth_segment _ _).contDiffAt.div (smooth_segment _ _).contDiffAt hb).mul
    ((smooth_unitVector O v w).contDiffAt.norm ℝ (unitVector_ne O hvw hs))

theorem radius_pos (O : Order) {v w : Fin 5} (hn : v ≠ w) {s : Ratios} (hs : ∀ k, 0 < s k) :
    0 < radius O v w s := mul_pos (level_pos hs _ _) (norm_pos_iff.mpr (unitVector_ne O hn (fun i ↦ (hs i).le)))

theorem radius_nonneg (O : Order) (v w : Fin 5) {s : Ratios} (hs : ∀ k, 0 ≤ s k) :
    0 ≤ radius O v w s := mul_nonneg (div_nonneg (segment_nonneg hs _ _) (segment_nonneg hs _ _)) (norm_nonneg _)

theorem norm_diff (O : Order) (v w : Fin 5) {s : Ratios} (hs : ∀ k, 0 < s k) :
    ‖position O w s - position O v s‖ = radius O v w s := by
  rw [position_sub O v w hs,norm_smul,Real.norm_eq_abs,abs_of_pos (level_pos hs _ _)]
  rfl

theorem normalize_diff (O : Order) (v w : Fin 5) {s : Ratios} (hs : ∀ k, 0 < s k) :
    normalize (position O w s - position O v s) = normalize (unitVector O v w s) := by
  rw [position_sub O v w hs,normalize_smul_of_pos (level_pos hs _ _)]

theorem position_ne (O : Order) {v w : Fin 5} (hvw : v ≠ w) {s : Ratios} (hs : ∀ k, 0 < s k) :
    position O v s ≠ position O w s := by
  intro he
  have h := (norm_diff O v w hs).symm
  rw [he,sub_self,norm_zero] at h
  exact (radius_pos O hvw hs).ne' h

theorem denominator_mono_ne (O : Order) {s : Ratios} {j k : Fin 17} (hjk : j ≤ k)
    (h : segment (O.rank none) k s ≠ 0) : segment (O.rank none) j s ≠ 0 := by
  rcases le_total (O.rank none) j with hj | hj
  · rw [← segment_mul hj hjk] at h
    exact left_ne_zero_of_mul h
  · rw [segment_empty hj]
    norm_num

theorem den_finite (O : Order) {s : Ratios} {v w y : Fin 5}
    (hv : denominator O v y s ≠ 0) (hw : denominator O y w s ≠ 0) : denominator O v w s ≠ 0 := by
  apply denominator_mono_ne O (peak_triangle O v w y)
  rcases le_total (peak O v y) (peak O y w) with hy | hy
  · rwa [max_eq_right hy]
  · rwa [max_eq_left hy]

theorem den_finite_anchored (O : Order) {s : Ratios} {v w : Fin 5}
    (hv : denominator O 0 v s ≠ 0) (hw : denominator O 0 w s ≠ 0) : denominator O v w s ≠ 0 :=
  den_finite O (by simpa only [denominator,peak_comm O v 0] using hv) hw

theorem num_of_pole (O : Order) {v w : Fin 5} {s : Ratios} (h : denominator O v w s = 0) :
    numerator O v w = fun _ ↦ 1 := by
  rcases num_or_den O v w with hv | hv
  · exact hv
  · simp [hv] at h

theorem escape_norm (O : Order) {v : Fin 5} (hv : v ≠ 0) {s : Ratios} (hb : denominator O 0 v s = 0)
    (M : ℝ) : ∀ᶠ t in 𝓝 s, (∀ k, 0 < t k) → M < ‖position O v t‖ := by
  let c := max M 0 + 1
  have hc : 0 < c := by dsimp [c]; positivity
  have hn : numerator O 0 v = fun _ ↦ 1 := num_of_pole O hb
  have small : ∀ᶠ t in 𝓝 s, denominator O 0 v t < 1/c :=
    (smooth_segment (O.rank none) (peak O 0 v)).continuous.continuousAt.eventually_lt_const (by change denominator O 0 v s < 1/c; rw [hb]; exact one_div_pos.mpr hc)
  filter_upwards [small] with t ht hpos
  have hb' := segment_pos hpos (O.rank none) (peak O 0 v)
  change 0 < denominator O 0 v t at hb'
  have hlt : c < 1 / denominator O 0 v t := (lt_div_iff₀ hb').mpr (by
    have := (lt_div_iff₀ hc).mp ht; linarith only [mul_comm (denominator O 0 v t) c,this])
  calc
    M < c := by dsimp [c]; linarith [le_max_left M 0]
    _ < _ := hlt
    _ ≤ (1/denominator O 0 v t) * ‖unitVector O 0 v t‖ := le_mul_of_one_le_right (one_div_pos.mpr hb').le
      (unitVector_norm O hv.symm (fun k ↦ (hpos k).le))
    _ = ‖position O v t‖ := by
      rw [← rationalPoint_eq O v hpos,rationalPoint,norm_smul,Real.norm_eq_abs,abs_of_pos (level_pos hpos _ _)]
      change _ = numerator O 0 v t / denominator O 0 v t * _
      rw [hn]

end
end Submission.Obl.Configuration__poweredAngularComparison.GapSector
