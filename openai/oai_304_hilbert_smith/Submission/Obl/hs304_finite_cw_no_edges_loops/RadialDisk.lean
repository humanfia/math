import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Topology.Homotopy.Basic
import Mathlib.Tactic.Linarith

namespace Submission.Obl.hs304_finite_cw_no_edges_loops

noncomputable section

open Set Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Radially move a nonzero vector to the unit sphere. -/
def radialPoint (t : unitInterval) (x : E) : E :=
  ((1 - (t : ℝ)) + (t : ℝ) / ‖x‖) • x

theorem radialPoint_zero (x : E) : radialPoint 0 x = x := by
  simp [radialPoint]

theorem radialPoint_one (x : E) : radialPoint 1 x = ‖x‖⁻¹ • x := by
  simp [radialPoint]

theorem radialPoint_fixed (t : unitInterval) {x : E} (hx : ‖x‖ = 1) :
    radialPoint t x = x := by
  simp [radialPoint, hx]

-- The radial blend and its norm calculation are adapted from the private declarations
-- `Smale.PuncturedRadial` and `Smale.PuncturedBall` in LeanPool.HopfProblem,
-- file `LeanPool/HopfProblem/Recognition/Smale9.lean`.
theorem radialPoint_ne_zero (t : unitInterval) {x : E} (hx : x ≠ 0) :
    radialPoint t x ≠ 0 := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hpos : 0 < (1 - (t : ℝ)) + (t : ℝ) / ‖x‖ := by
    rcases lt_or_eq_of_le t.2.2 with ht | ht
    · exact add_pos_of_pos_of_nonneg (sub_pos.mpr ht) (div_nonneg t.2.1 hnorm.le)
    · rw [ht]
      simpa using inv_pos.mpr hnorm
  exact smul_ne_zero hpos.ne' hx

theorem norm_radialPoint (t : unitInterval) {x : E} (hx : x ≠ 0) :
    ‖radialPoint t x‖ = (1 - (t : ℝ)) * ‖x‖ + (t : ℝ) := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hc : 0 ≤ (1 - (t : ℝ)) + (t : ℝ) / ‖x‖ :=
    add_nonneg (sub_nonneg.mpr t.2.2) (div_nonneg t.2.1 hnorm.le)
  rw [radialPoint, norm_smul, Real.norm_eq_abs, abs_of_nonneg hc, add_mul,
    div_mul_cancel₀ _ hnorm.ne']

theorem norm_radialPoint_le (t : unitInterval) {x : E} (hx : x ≠ 0) (hball : ‖x‖ ≤ 1) :
    ‖radialPoint t x‖ ≤ 1 := by
  rw [norm_radialPoint t hx]
  nlinarith [mul_nonneg (sub_nonneg.mpr t.2.2) (sub_nonneg.mpr hball)]

theorem norm_le_norm_radialPoint (t : unitInterval) {x : E} (hx : x ≠ 0)
    (hball : ‖x‖ ≤ 1) : ‖x‖ ≤ ‖radialPoint t x‖ := by
  rw [norm_radialPoint t hx]
  nlinarith [mul_nonneg t.2.1 (sub_nonneg.mpr hball)]

theorem continuous_radialPoint :
    Continuous (fun q : unitInterval × {x : E // x ≠ 0} => radialPoint q.1 q.2.1) := by
  have ht : Continuous (fun q : unitInterval × {x : E // x ≠ 0} => (q.1 : ℝ)) :=
    continuous_subtype_val.comp continuous_fst
  have hx : Continuous (fun q : unitInterval × {x : E // x ≠ 0} => q.2.1) :=
    continuous_subtype_val.comp continuous_snd
  exact ((continuous_const.sub ht).add
    (ht.div hx.norm (fun q => norm_ne_zero_iff.mpr q.2.2))).smul hx

/-- The punctured closed unit disk, with no restriction on dimension. -/
abbrev PuncturedDisk (E : Type*) [NormedAddCommGroup E] :=
  {x : E // ‖x‖ ≤ 1 ∧ x ≠ 0}

/-- The radial deformation stays in the punctured disk and fixes its sphere. -/
def diskRadial : C(unitInterval × PuncturedDisk E, PuncturedDisk E) where
  toFun q := ⟨radialPoint q.1 q.2.1,
    norm_radialPoint_le q.1 q.2.2.2 q.2.2.1, radialPoint_ne_zero q.1 q.2.2.2⟩
  continuous_toFun := (continuous_radialPoint.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk
      (fun q => q.2.2.2)))).subtype_mk _

theorem diskRadial_zero (x : PuncturedDisk E) : diskRadial (0, x) = x := by
  apply Subtype.ext
  exact radialPoint_zero x.1

theorem diskRadial_one_norm (x : PuncturedDisk E) : ‖(diskRadial (1, x) : E)‖ = 1 := by
  simpa [diskRadial] using norm_radialPoint (1 : unitInterval) x.2.2

theorem diskRadial_fixed (t : unitInterval) (x : PuncturedDisk E) (hx : ‖(x : E)‖ = 1) :
    diskRadial (t, x) = x := by
  apply Subtype.ext
  exact radialPoint_fixed t hx

end

end Submission.Obl.hs304_finite_cw_no_edges_loops
