import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_neutral_data.TenCycleIntervals

-- v4.36 port: noncomputable section
noncomputable section


/-! Geometric inputs for the finite marked ten-cycle cover. -/

open Complex Set Function
open scoped ComplexConjugate
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.localized_attachment_neutral_data
open Submission.Obl.relative_characteristic_wake
namespace ExactIntervals

noncomputable def tenCenterPoint (j : Fin 5) : ℂ :=
  Complex.mk ((tenCenterX j : ℝ) / 1000000000) ((tenCenterY j : ℝ) / 1000000000)

noncomputable def tenRadiusValue (j : Fin 5) : ℝ := (tenRadius j : ℝ) / 1000000000

def tenLower : Fin 5 → ℚ := ![0, 111 / 100, 227 / 500, 267 / 200, 31 / 50]

def TenDiskOrbit (z : Fin 10 → ℂ) : Prop :=
  ∀ j, ‖z j - tenCenterPoint (tenPhase j)‖ ≤ tenRadiusValue (tenPhase j)

lemma tenCenter_norm_lower (j : Fin 5) (hj : j ≠ 0) :
    (tenLower j : ℝ) + tenRadiusValue j ≤ ‖tenCenterPoint j‖ := by
  have hs : ((tenLower j : ℝ) + tenRadiusValue j) ^ 2 ≤ ‖tenCenterPoint j‖ ^ 2 := by
    fin_cases j <;> norm_num [tenLower, tenRadiusValue, tenCenterPoint,
      tenCenterX, tenCenterY, tenRadius, Complex.sq_norm] at *
  nlinarith [norm_nonneg (tenCenterPoint j)]

lemma ten_point_lower {z : Fin 10 → ℂ} (hz : TenDiskOrbit z) (j : Fin 10)
    (hj : tenPhase j ≠ 0) : (tenLower (tenPhase j) : ℝ) ≤ ‖z j‖ := by
  have hc := tenCenter_norm_lower (tenPhase j) hj
  have ht := norm_le_norm_add_norm_sub (z j) (tenCenterPoint (tenPhase j))
  have hd := hz j
  linarith

theorem ten_smaller_phase_bound {z : Fin 10 → ℂ} (hz : TenDiskOrbit z)
    (hm : ‖z 0‖ ≤ ‖z 5‖) (hd : tenComplexProduct z = 1) : ‖z 0‖ ≤ 3 / 40 := by
  have h1 : (111 : ℝ) / 100 ≤ ‖z 1‖ := by
    simpa [tenPhase, tenLower] using ten_point_lower hz 1 (by decide)
  have h2 : (227 : ℝ) / 500 ≤ ‖z 2‖ := by
    simpa [tenPhase, tenLower] using ten_point_lower hz 2 (by decide)
  have h3 : (267 : ℝ) / 200 ≤ ‖z 3‖ := by
    simpa [tenPhase, tenLower] using ten_point_lower hz 3 (by decide)
  have h4 : (31 : ℝ) / 50 ≤ ‖z 4‖ := by
    simpa [tenPhase, tenLower] using ten_point_lower hz 4 (by decide)
  have h6 : (111 : ℝ) / 100 ≤ ‖z 6‖ := by
    simpa [tenPhase, tenLower] using ten_point_lower hz 6 (by decide)
  have h7 : (227 : ℝ) / 500 ≤ ‖z 7‖ := by
    simpa [tenPhase, tenLower] using ten_point_lower hz 7 (by decide)
  have h8 : (267 : ℝ) / 200 ≤ ‖z 8‖ := by
    simpa [tenPhase, tenLower] using ten_point_lower hz 8 (by decide)
  have h9 : (31 : ℝ) / 50 ≤ ‖z 9‖ := by
    simpa [tenPhase, tenLower] using ten_point_lower hz 9 (by decide)
  have hn := congrArg norm hd
  simp only [tenComplexProduct, norm_mul, Complex.norm_ofNat, Complex.norm_conj, norm_one] at hn
  have hp : 1024 * ‖z 0‖ * (111 / 100) * (227 / 500) * (267 / 200) * (31 / 50) *
      ‖z 0‖ * (111 / 100) * (227 / 500) * (267 / 200) * (31 / 50) ≤ (1 : ℝ) := by
    calc
      _ ≤ 1024 * ‖z 0‖ * ‖z 1‖ * ‖z 2‖ * ‖z 3‖ * ‖z 4‖ * ‖z 5‖ *
          ‖z 6‖ * ‖z 7‖ * ‖z 8‖ * ‖z 9‖ := by gcongr
      _ = 1 := hn
  nlinarith [norm_nonneg (z 0)]

theorem tenConstraints_of_disk_orbit {c : ℂ} {z : Fin 10 → ℂ}
    (hs : ∀ j, Tantibar c (z j) = z (tenNext j)) (hc : ‖c - cW‖ ≤ 1 / 100)
    (hz : TenDiskOrbit z) (hm : ‖z 0‖ ≤ ‖z 5‖)
    (hd : tenComplexProduct z = 1) (hsec : tenSecantProduct z = 1) : TenConstraints c z := by
  refine ⟨hs, hc, hm, ten_smaller_phase_bound hz hm hd, ?_, hd, hsec⟩
  intro j
  exact Rectangle.mem_diskBox (by norm_num : (0 : ℤ) < 1000000000) (hz j)

end ExactIntervals
end Submission.Obl.localized_attachment_neutral_data
