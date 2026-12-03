import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ShadedClassData
import Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow.ActualClassPlanks

/-! The actual readable old-cell flag is the cell visited by the native shading. -/

namespace Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
open MeasureTheory Set
open Submission.Lib.K4ChartLifting (Frame Trajectory)
open Submission.Lib.K4XInterface (gy gx gv)
open Submission.Obl.k4_initial_horizon_bound (actualBaseCell)
open Submission.Obl.k4_profile_adapted_quadratic_completion.OriginalSource
  (OriginalPath AtlasData Incidence nativeClockEncoding originalClockLength originalClockStart
   originalPlankFrame originalClockLength_pos fineCellFlag)
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

theorem originalPlankFrame_norm_clock {W : ℕ} (p : OriginalPath W) (b : Fin p.C) (z : Incidence) :
    (originalPlankFrame p b).normInc ((nativeClockEncoding p b).symm z) =
      ((originalPlankFrame p b).normTraj z.1,z.2) := by
  apply Prod.ext
  · rfl
  · change (originalClockStart p b + originalClockLength p b * z.2 - originalClockStart p b) /
      originalClockLength p b = z.2
    field_simp [(originalClockLength_pos p b).ne']
    <;> ring

theorem actualBaseCell_native_frame {W : ℕ} (p : OriginalPath W) (b : Fin p.C)
    (D : ℕ) (z : Incidence) :
    actualBaseCell D (nativePlankStart (originalPlankFrame p b))
      (nativePlankSpeed (originalPlankFrame p b)) z =
    actualBaseCell D physicalStart physicalVelocity
      ((originalPlankFrame p b).normInc ((nativeClockEncoding p b).symm z)) := by
  rw [originalPlankFrame_norm_clock]
  simp [actualBaseCell,nativePlankStart,nativePlankSpeed,physicalStart,physicalVelocity,gy,gx,gv]

section Actual
variable {W m Mp Dp : ℕ} {p : OriginalPath W} {N L κ₁ δ₀ σ : ℝ}
    {ω : Fin W → ℝ} {ν : Fin W → Measure Trajectory}
    {Ev : Fin W → Set Incidence} {B : Fin W → ℝ} {f : ℝ → ℝ} {s : ℕ → ℝ}
    {a : AtlasData p} {Ξ : ℝ} {Mf Df : ℕ} {α e : ℝ}
    {H : Fin W → Set Incidence}
    (ha : a.Valid N L ω ν Ev B m s Ξ Mf Df 2 α e H)
include ha in
/-- No new cell oracle is required by T1: the pointwise flag of the actual
old fine-cell cut gives precisely its visited native cell. -/
theorem shadedClassSection_visits_old_cells {width : ℝ} {D : ℕ}
    {Good : Fin a.n × ℤ → Finset (ℕ × (Fin 2 → ℤ))}
    {E : Set ((Fin a.n × Trajectory) × ℝ)}
    (hflag : E ⊆ a.clockEncoding.symm ⁻¹' fineCellFlag a width D Good)
    (l : Fin a.n × ℤ) (z : Incidence) (hz : z ∈ shadedClassSection a width E l) :
    actualBaseCell D (nativePlankStart (originalPlankFrame p (a.original l.1)))
      (nativePlankSpeed (originalPlankFrame p (a.original l.1))) z ∈ Good l := by
  have hh := hflag hz.1
  change actualBaseCell D physicalStart physicalVelocity
    ((originalPlankFrame p (a.original l.1)).normInc (a.clockEncoding.symm ((l.1,z.1),z.2)).2) ∈
      Good (l.1,a.interceptCode l.1 width z.1) at hh
  rw [hz.2] at hh
  rw [actualBaseCell_native_frame,class_clock_inverse ha]
  exact hh

end Actual
end
end Submission.Obl.k4_profile_adapted_quadratic_completion.Narrow
