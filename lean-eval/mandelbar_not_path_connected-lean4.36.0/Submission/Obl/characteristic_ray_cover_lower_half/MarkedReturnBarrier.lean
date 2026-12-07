import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_lower_half.ParameterRayDisks

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height

/-! A uniform outer boundary for the marked fifth return. -/

open Complex Set
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_lower_half

lemma tantibar_annulus_image {c z a b : ℂ} {L U A B e : ℝ}
    (hL : 0 ≤ L) (hfactor : 0 ≤ 2 * A - U)
    (hz : L ≤ ‖z - a‖ ∧ ‖z - a‖ ≤ U)
    (ha : A ≤ ‖a‖ ∧ ‖a‖ ≤ B) (he : ‖Tantibar c a - b‖ ≤ e) :
    L * (2 * A - U) - e ≤ ‖Tantibar c z - b‖ ∧
      ‖Tantibar c z - b‖ ≤ U * (2 * B + U) + e := by
  have hU : 0 ≤ U := (norm_nonneg _).trans hz.2
  have hsumlo : 2 * A - U ≤ ‖z + a‖ := by
    have hh := two_norm_sub_le_norm_add z a
    linarith
  have hsumhi : ‖z + a‖ ≤ 2 * B + U := by
    calc
      ‖z + a‖ = ‖(z - a) + 2 * a‖ := by congr 1; ring
      _ ≤ ‖z - a‖ + ‖2 * a‖ := norm_add_le _ _
      _ ≤ 2 * B + U := by rw [norm_mul, Complex.norm_two]; linarith
  have hlo : L * (2 * A - U) ≤ ‖Tantibar c z - Tantibar c a‖ := by
    rw [norm_tantibar_sub]
    exact mul_le_mul hz.1 hsumlo hfactor (norm_nonneg _)
  have hhi : ‖Tantibar c z - Tantibar c a‖ ≤ U * (2 * B + U) := by
    rw [norm_tantibar_sub]
    exact mul_le_mul hz.2 hsumhi (norm_nonneg _) hU
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) b (Tantibar c a)
  rw [norm_sub_rev b (Tantibar c a)] at ht₁
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) (Tantibar c a) b
  constructor <;> linarith

structure RationalAnnulusCheck where
  lowerCenter : ℚ
  upperCenter : ℚ
  error : ℚ

def RationalAnnulusCheck.Valid (P D E : RationalRayDisk) (l m : ℚ)
    (q : RationalAnnulusCheck) : Prop :=
  0 ≤ l ∧ 0 ≤ q.lowerCenter ∧ 0 ≤ q.upperCenter ∧
    q.lowerCenter ^ 2 ≤ D.normSq ∧ D.normSq ≤ q.upperCenter ^ 2 ∧
    0 ≤ q.error ∧ RationalRayDisk.imageDistSqAt P D E ≤ q.error ^ 2 ∧
    0 ≤ 2 * q.lowerCenter - D.radius ∧
    m ≤ l * (2 * q.lowerCenter - D.radius) - (q.error + P.radius) ∧
    D.radius * (2 * q.upperCenter + D.radius) + (q.error + P.radius) ≤ E.radius

scoped instance instDecidableAnnulusCheckValid (P D E : RationalRayDisk) (l m : ℚ) (q : RationalAnnulusCheck) :
    Decidable (q.Valid P D E l m) := inferInstanceAs (Decidable (_ ∧ _))

theorem RationalAnnulusCheck.sound {P D E : RationalRayDisk} {l m : ℚ}
    {q : RationalAnnulusCheck} (h : q.Valid P D E l m) {c z : ℂ}
    (hc : ‖c - P.center‖ ≤ (P.radius : ℝ))
    (hz : (l : ℝ) ≤ ‖z - D.center‖ ∧ ‖z - D.center‖ ≤ (D.radius : ℝ)) :
    (m : ℝ) ≤ ‖Tantibar c z - E.center‖ ∧
      ‖Tantibar c z - E.center‖ ≤ (E.radius : ℝ) := by
  rcases h with ⟨hl, hA, hB, hA₂, hB₂, he, he₂, hfactor, hlo, hhi⟩
  have hh := tantibar_annulus_image (by exact_mod_cast hl) (by exact_mod_cast hfactor) hz
    ⟨RationalRayDisk.le_norm hA hA₂, RationalRayDisk.norm_le hB hB₂⟩
    (RationalRayDisk.imageDist_uniform hc he he₂)
  constructor
  · exact le_trans (by exact_mod_cast hlo) hh.1
  · exact le_trans hh.2 (by exact_mod_cast hhi)

def markedParameterDisk : RationalRayDisk := ⟨-5883 / 5000, 447 / 2500, 1 / 100⟩

def markedReturnDisk : Fin 6 → RationalRayDisk := ![
  ⟨0, 0, 1 / 5⟩,
  ⟨-5883 / 5000, 447 / 2500, 1 / 20⟩,
  ⟨175818120 / 1000000000, 599552160 / 1000000000, 329 / 2500⟩,
  ⟨-1505150781 / 1000000000, -32024267 / 1000000000, 1919 / 10000⟩,
  ⟨1087853321 / 1000000000, 82397298 / 1000000000, 5 / 8⟩,
  ⟨0, 0, 883 / 500⟩]

def markedReturnLower : Fin 6 → ℚ := ![1 / 5, 3 / 100, 299 / 5000, 71 / 1250, 3 / 20, 11 / 50]

def markedReturnCheck : Fin 4 → RationalAnnulusCheck := ![
  ⟨11901 / 10000, 5951 / 5000, 1 / 1000000⟩,
  ⟨6247 / 10000, 6249 / 10000, 1 / 1000000⟩,
  ⟨7527 / 5000, 941 / 625, 1 / 1000000⟩,
  ⟨10909 / 10000, 10911 / 10000, 1 / 2000⟩]

lemma markedReturnCheck_valid (j : Fin 4) :
    (markedReturnCheck j).Valid markedParameterDisk
      (markedReturnDisk ⟨j.val + 1, by omega⟩) (markedReturnDisk ⟨j.val + 2, by omega⟩)
      (markedReturnLower ⟨j.val + 1, by omega⟩) (markedReturnLower ⟨j.val + 2, by omega⟩) := by
  fin_cases j <;> decide +kernel

def MarkedReturnAnnulus (c z : ℂ) (j : Fin 6) : Prop :=
  (markedReturnLower j : ℝ) ≤ ‖(Tantibar c)^[j.val] z - (markedReturnDisk j).center‖ ∧
    ‖(Tantibar c)^[j.val] z - (markedReturnDisk j).center‖ ≤ ((markedReturnDisk j).radius : ℝ)

lemma markedReturnAnnulus_step {c z : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100) (j : Fin 4)
    (hz : MarkedReturnAnnulus c z ⟨j.val + 1, by omega⟩) :
    MarkedReturnAnnulus c z ⟨j.val + 2, by omega⟩ := by
  have hcP : ‖c - markedParameterDisk.center‖ ≤ (markedParameterDisk.radius : ℝ) := by
    simpa [markedParameterDisk, RationalRayDisk.center, cW] using hc
  have hh := RationalAnnulusCheck.sound (markedReturnCheck_valid j) hcP hz
  simpa only [MarkedReturnAnnulus, Function.iterate_succ_apply'] using hh

/-- The marked fifth return carries the circle of radius `1/5` outside the
closed disk of radius `11/50`, uniformly on the full parameter disk. -/
theorem marked_return_outer_annulus {c z : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100)
    (hz : ‖z‖ = 1 / 5) :
    11 / 50 ≤ ‖(Tantibar c)^[5] z‖ ∧ ‖(Tantibar c)^[5] z‖ ≤ 883 / 500 := by
  have hnorm : ‖Tantibar c z - c‖ = 1 / 25 := by
    simp only [Tantibar, add_sub_cancel_right, norm_pow, Complex.norm_conj, hz]
    norm_num
  have ht₁ := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) cW c
  rw [norm_sub_rev cW c] at ht₁
  have ht₂ := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) c cW
  have h₁ : MarkedReturnAnnulus c z 1 := by
    have hcW : (markedReturnDisk 1).center = cW := by
      apply Complex.ext <;> norm_num [markedReturnDisk, RationalRayDisk.center, cW]
    change (markedReturnLower 1 : ℝ) ≤ ‖Tantibar c z - (markedReturnDisk 1).center‖ ∧ _
    rw [hcW]
    norm_num [markedReturnLower, markedReturnDisk]
    constructor <;> linarith
  have h₂ := markedReturnAnnulus_step hc 0 h₁
  have h₃ := markedReturnAnnulus_step hc 1 h₂
  have h₄ := markedReturnAnnulus_step hc 2 h₃
  have h₅ := markedReturnAnnulus_step hc 3 h₄
  simpa [MarkedReturnAnnulus, markedReturnLower, markedReturnDisk, RationalRayDisk.center,
    show Complex.mk (0 : ℝ) 0 = (0 : ℂ) from rfl] using h₅

theorem marked_return_boundary_expands {c z : ℂ} (hc : ‖c - cW‖ ≤ 1 / 100)
    (hz : ‖z‖ = 1 / 5) : 1 / 5 < ‖(Tantibar c)^[5] z‖ :=
  lt_of_lt_of_le (by norm_num) (marked_return_outer_annulus hc hz).1

end Submission.Obl.characteristic_ray_cover_lower_half
