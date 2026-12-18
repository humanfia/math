import Submission.Lib.CliffordAxisHardy.Estimate
import Submission.Lib.CliffordAxisHardy.Radial

/-! # Application to strip charts -/

open MeasureTheory Set Filter
open scoped Topology ContDiff
open Submission.Lib.CliffordAngular.Angular (Function2 dr dt)
open Submission.Lib.CliffordEnergy (Point Space base amp vel weight hess strip_measurable strip_subset)
open Submission.Lib.CliffordStripDrive
open Submission.Lib.CliffordScaleEnergy
open Submission.Lib.CliffordStripTrials (Margins domain)
open Submission.Lib.CliffordWindow (Window strip energy variation center coeff)

noncomputable section
set_option autoImplicit false
namespace Submission.Lib.CliffordAxisHardy

open Submission.Lib.CliffordSliceDual (boundary)
open Submission.Lib.CliffordEnergy (vel_eq)
open Submission.Lib.CliffordWindowBounds (envelope coord_mem center_eq center_ang)
variable {k : ℕ} {p : Point} {A F : Function2}

/-- The scaled radial entry in the limiting chart can tolerate 0.04 error. -/
theorem entries (ha : Amplitude A) (hm : Margins (1/100) A) (hp : p ∈ strip)
    (hd : |(chart k A p).2.2.1 - (base A p).2.2.1| ≤ 0.04) :
    |(chart k A p).2.1| ≤ 1.5 ∧ |(chart k A p).2.2.1| ≤ 2.2 ∧
    |(chart k A p).2.2.2| ≤ 0.5 ∧ |p.2| * (chart k A p).2.1^2 ≤ 0.99 := by
  have hr := (strip_subset hp).1
  have hz := abs_le.mpr (strip_subset hp).2
  obtain ⟨hb,ha',hc⟩ := hm.window p.1 p.2 hp.1.1 hr.2 hz
  have hh := vel_eq (amp_test ha).1 hp.1.1
  have hh' : (base A p).2.2.1 =
      2*p.1*(1-p.1) * dr (variation (amp A)) p := congrArg (fun x : Space => x.2.2.1) hh
  rw [hh'] at hd
  rw [center_eq] at hb
  refine ⟨?_,?_,?_,?_⟩
  · let b := variation (amp A) p
    change |b| ≤ _
    change |b - _| ≤ _ at hb
    linarith only [hb,envelope (coord_mem hr) hz, abs_nonneg p.2,
      abs_sub_abs_le_abs_sub b (√(Lib.CliffordWindowBounds.coord p.1) *
        Lib.CliffordWindowBounds.P (Lib.CliffordWindowBounds.coord p.1) p.2)]
  · change |2*p.1*(1-p.1)*(dr (variation (amp A)) p - dr center p)| ≤ _ at ha'
    have hh := radial_bound hp.1.1 hr.2 hz
    rw [abs_le] at hd ha' hh ⊢
    constructor <;> linarith only [hd,ha',hh]
  · change |(vel (amp A) p).2.2.2| ≤ _
    rw [hh]
    have hn := center_ang hp.1.1 hr.2 hz
    have hs : √(Lib.CliffordWindowBounds.coord p.1) ≤ 1 :=
      Real.sqrt_le_one.mpr (coord_mem hr).2
    change |dt (variation (amp A)) p - dt center p| ≤ _ at hc
    change |dt (variation (amp A)) p| ≤ _
    rw [abs_le] at hc hn ⊢
    constructor <;> linarith
  have hu : |p.1*p.2| * A (p.1,p.1*p.2)^2 ≤ 1-1/100 :=
    hm.upper _ ⟨by rw [abs_mul,abs_of_pos hp.1.1]; exact mul_le_of_le_one_right hr.1 hz,hr.2⟩
  change |p.2| * (√p.1 * A (p.1,p.1*p.2))^2 ≤ _
  rw [abs_mul,abs_of_nonneg hr.1] at hu
  rw [mul_pow,Real.sq_sqrt hr.1]
  linarith

theorem point (ha : Amplitude A) (hm : Margins (1/100) A) (hp : p ∈ strip)
    (hd : |(chart k A p).2.2.1 - (base A p).2.2.1| ≤ 0.04) (F : Function2) :
    3/4 * boundary p.2 (vel F p).2.1 (vel F p).2.2.2 +
      (0.2-190000*p.2^2)*(p.1*F p^2) ≤ hess (chart k A p) (tangent k F p) (tangent k F p) := by
  obtain ⟨hb,ha',hc,hk⟩ := entries ha hm hp hd
  have he : p.1*F p^2 = (tangent k F p).2.1^2 := by
    dsimp only [tangent]
    rw [mul_pow,Real.sq_sqrt hp.1.1.le]
  rw [he]
  exact hardy (abs_le.mpr (strip_subset hp).2) hb ha' hc hk
    (tangent k F p).2.1 (tangent k F p).2.2.1 (tangent k F p).2.2.2

end Submission.Lib.CliffordAxisHardy

