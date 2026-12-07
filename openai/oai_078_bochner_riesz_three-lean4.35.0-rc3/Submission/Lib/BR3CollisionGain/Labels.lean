import Submission.Lib.BR3TwoSided.Basic
import Submission.Lib.BR3CollisionGain.Conditioning

/- Adapted from: here:o168 (x0618; o168 branch x0620, commit c4314ea, file
`Submission/Obl/br3_rw_saturated_spatial_collision/GridRefinement.lean`), moved into the namespace
`Submission.Lib.BR3CollisionGain`. -/

namespace Submission.Lib.BR3CollisionGain

open Submission.Lib.BR3TwoSided (Plane)

/-- The spatial floor cell of mesh `a` (the frozen `q a`). From x0618's
`Predicates.lean` (o168). -/
noncomputable def spatialLabel (a : ℝ) (x : Plane) (j : Fin 2) : ℤ := ⌊x j / a⌋

/-- The slope bin of mesh `h` (the frozen `p h`). From x0618's `Predicates.lean` (o168). -/
noncomputable def slopeLabel (h : ℝ) (l : Plane) : ℤ := ⌊l 0 / h⌋

/-- Dividing a floor label by an integer recovers the coarser grid label. -/
theorem spatialLabel_div_factor {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    (x : Plane) (j : Fin 2) :
    spatialLabel (a / n) x j / (n : ℤ) = spatialLabel a x j := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hscale : x j / (a / n) = (n : ℝ) * (x j / a) := by
    field_simp
  unfold spatialLabel
  rw [hscale]
  exact Int.natCast_mul_floor_div_cancel hn.ne' _

theorem spatialLabel_nesting {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n)
    {x y : Plane} (hxy : spatialLabel (a / n) x = spatialLabel (a / n) y) :
    spatialLabel a x = spatialLabel a y := by
  funext j
  rw [← spatialLabel_div_factor ha hn x j, ← spatialLabel_div_factor ha hn y j,
    congrFun hxy j]

/-- Exact integer mesh refinement is compatible with the frozen spatial grids. -/
theorem spatial_collision_mono_integer_refinement {P : Finset Plane} {m : ℕ}
    (T : Plane → Finset Plane) (p : Plane → ℤ) (hP : P.Nonempty) (hm : 0 < m)
    {a : ℝ} (ha : 0 < a) {n : ℕ} (hn : 0 < n) :
    conditionalCollision P m T p (spatialLabel a) ≤
      conditionalCollision P m T p (spatialLabel (a / n)) := by
  exact conditionalCollision_mono_refinement T p _ _ hP hm
    (fun x _ y _ hxy => spatialLabel_nesting ha hn hxy)

end Submission.Lib.BR3CollisionGain
