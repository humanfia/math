import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RationalRayDisks

-- v4.36 port: noncomputable section
noncomputable section


/-! Rational certificates for expansion of a finite antiholomorphic iterate. -/

open Complex Set Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.attachment_periodic_access_height

lemma norm_add_lower_of_disk {x y a : ℂ} {r L : ℝ}
    (hx : ‖x - a‖ ≤ r) (hy : ‖y - a‖ ≤ r) (ha : L ≤ ‖a‖) :
    2 * L - 2 * r ≤ ‖x + y‖ := by
  have he : 2 * a = (x + y) - (x - a) - (y - a) := by ring
  have hh : ‖2 * a‖ ≤ ‖x + y‖ + ‖x - a‖ + ‖y - a‖ := by
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
  rw [norm_mul, Complex.norm_two] at hh
  linarith

structure RationalExpansionFrame where
  disk : RationalRayDisk
  centerRadius : ℚ
  factor : ℚ

structure RationalExpansionCheck where
  lower : ℚ
  upper : ℚ
  error : ℚ

def RationalExpansionCheck.Valid (q : RationalExpansionCheck)
    (D E : RationalExpansionFrame) : Prop :=
  0 ≤ q.lower ∧ q.lower ^ 2 ≤ D.disk.normSq ∧
  0 ≤ q.upper ∧ D.disk.normSq ≤ q.upper ^ 2 ∧
  0 ≤ q.error ∧ D.disk.imageDistSq E.disk ≤ q.error ^ 2 ∧
  D.disk.radius * (2 * q.upper + D.disk.radius) + q.error ≤ E.disk.radius ∧
  D.centerRadius * (2 * q.upper + D.centerRadius) + q.error ≤ E.centerRadius ∧
  0 ≤ D.factor ∧ 0 ≤ 2 * q.lower - 2 * D.disk.radius ∧
  E.factor ≤ D.factor * (2 * q.lower - 2 * D.disk.radius)

scoped instance (q : RationalExpansionCheck) (D E : RationalExpansionFrame) :
    Decidable (q.Valid D E) := by unfold RationalExpansionCheck.Valid; infer_instance

theorem RationalExpansionCheck.sound {q : RationalExpansionCheck}
    {D E : RationalExpansionFrame} (hq : q.Valid D E) {x y z : ℂ} {d : ℝ}
    (hx : ‖x - D.disk.center‖ ≤ (D.disk.radius : ℝ))
    (hy : ‖y - D.disk.center‖ ≤ (D.disk.radius : ℝ))
    (hz : ‖z - D.disk.center‖ ≤ (D.centerRadius : ℝ))
    (hd : 0 ≤ d) (hxy : (D.factor : ℝ) * d ≤ ‖x - y‖) :
    ‖Tantibar cW x - E.disk.center‖ ≤ (E.disk.radius : ℝ) ∧
    ‖Tantibar cW y - E.disk.center‖ ≤ (E.disk.radius : ℝ) ∧
    ‖Tantibar cW z - E.disk.center‖ ≤ (E.centerRadius : ℝ) ∧
    (E.factor : ℝ) * d ≤ ‖Tantibar cW x - Tantibar cW y‖ := by
  rcases hq with ⟨hL0, hL, hU0, hU, he0, he, hr, hs, hK, hfac, hbound⟩
  have hA := RationalRayDisk.norm_le hU0 hU
  have herr := RationalRayDisk.imageDist_le he0 he
  have hp : ‖cW - cW‖ ≤ (0 : ℝ) := by simp
  refine ⟨disk_step hp hx hA herr (by simp only [add_zero]; exact_mod_cast hr),
    disk_step hp hy hA herr (by simp only [add_zero]; exact_mod_cast hr),
    disk_step hp hz hA herr (by simp only [add_zero]; exact_mod_cast hs), ?_⟩
  have hfac' : (0 : ℝ) ≤ 2 * (q.lower : ℝ) - 2 * D.disk.radius := by exact_mod_cast hfac
  have hK' : (0 : ℝ) ≤ D.factor := by exact_mod_cast hK
  have hsum := norm_add_lower_of_disk hx hy (RationalRayDisk.le_norm hL0 hL)
  rw [norm_tantibar_sub]
  calc
    _ ≤ ((D.factor : ℝ) * (2 * q.lower - 2 * D.disk.radius)) * d := by
      apply mul_le_mul_of_nonneg_right _ hd
      exact_mod_cast hbound
    _ = ((D.factor : ℝ) * d) * (2 * q.lower - 2 * D.disk.radius) := by ring
    _ ≤ ‖x - y‖ * ‖x + y‖ := mul_le_mul hxy hsum hfac' (norm_nonneg _)

end Submission.Obl.attachment_periodic_access_height
