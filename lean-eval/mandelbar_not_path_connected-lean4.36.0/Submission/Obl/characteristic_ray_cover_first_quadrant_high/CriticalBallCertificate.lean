import Submission.Port.RealIrreducible
import Mathlib
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.CriticalBallData
import Submission.Seed.Mandelbar.Basic

/-! Exact disk enclosures for a finite segment of the critical orbit. -/

open Complex Set Filter Topology Function
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high

noncomputable def CriticalBall.center (D : CriticalBall) : ℂ :=
  ⟨(D.x : ℝ) / criticalBallScale, (D.y : ℝ) / criticalBallScale⟩
noncomputable def CriticalBall.rad (D : CriticalBall) : ℝ := (D.radius : ℝ) / criticalBallScale

lemma CriticalBall.norm_sq (D : CriticalBall) :
    ‖D.center‖ ^ 2 = (D.normSq : ℝ) / (criticalBallScale : ℝ) ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [CriticalBall.center, CriticalBall.normSq, Int.cast_add, Int.cast_pow]
  ring

lemma CriticalBall.image_norm_sq (P D E : CriticalBall) :
    ‖Tantibar P.center D.center - E.center‖ ^ 2 =
      (P.imageSq D E : ℝ) / (criticalBallScale : ℝ) ^ 4 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, tantibar_re, tantibar_im,
    CriticalBall.center, CriticalBall.imageSq, Int.cast_add, Int.cast_sub,
    Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_ofNat]
  field_simp
  ring

lemma CriticalBall.Step.sound {P D E : CriticalBall} {upper error : ℤ}
    (h : CriticalBall.Step P D E upper error) {c z : ℂ}
    (hc : ‖c - P.center‖ ≤ P.rad) (hz : ‖z - D.center‖ ≤ D.rad) :
    ‖Tantibar c z - E.center‖ ≤ E.rad := by
  rcases h with ⟨hr, hu, hn, he, herr, hrad⟩
  have hDr : 0 ≤ D.rad := by
    exact div_nonneg (by exact_mod_cast hr) (by norm_num [criticalBallScale])
  have huR : (0 : ℝ) ≤ (upper : ℝ) / criticalBallScale :=
    div_nonneg (by exact_mod_cast hu) (by norm_num [criticalBallScale])
  have heR : (0 : ℝ) ≤ (error : ℝ) / criticalBallScale :=
    div_nonneg (by exact_mod_cast he) (by norm_num [criticalBallScale])
  have hnorm : ‖D.center‖ ≤ (upper : ℝ) / criticalBallScale := by
    have hh : (D.normSq : ℝ) ≤ (upper : ℝ) ^ 2 := by exact_mod_cast hn
    have hs := D.norm_sq
    norm_num [criticalBallScale] at hs huR ⊢
    nlinarith only [hh, hs, huR, norm_nonneg D.center]
  have herr' : ‖Tantibar P.center D.center - E.center‖ ≤ (error : ℝ) / criticalBallScale := by
    have hh : (P.imageSq D E : ℝ) ≤ (error : ℝ) ^ 2 * (criticalBallScale : ℝ) ^ 2 := by
      exact_mod_cast herr
    have hs := P.image_norm_sq D E
    norm_num [criticalBallScale] at hs hh heR ⊢
    nlinarith only [hh, hs, heR, norm_nonneg (Tantibar P.center D.center - E.center)]
  have hparam : ‖Tantibar c D.center - E.center‖ ≤ (error : ℝ) / criticalBallScale + P.rad := by
    have heq : Tantibar c D.center - E.center =
        (Tantibar P.center D.center - E.center) + (c - P.center) := by
      unfold Tantibar
      ring
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add herr' hc)
  have hz0 := norm_sub_le_norm_sub_add_norm_sub z D.center 0
  simp only [sub_zero, zero_sub, norm_neg] at hz0
  have hsum : ‖z + D.center‖ ≤ D.rad + 2 * ((upper : ℝ) / criticalBallScale) := by
    have hh := norm_add_le z D.center
    linarith
  have him : ‖Tantibar c z - Tantibar c D.center‖ ≤
      D.rad * (D.rad + 2 * ((upper : ℝ) / criticalBallScale)) := by
    rw [norm_tantibar_sub]
    exact mul_le_mul hz hsum (norm_nonneg _) hDr
  have hR : D.rad * (D.rad + 2 * ((upper : ℝ) / criticalBallScale)) +
      (error : ℝ) / criticalBallScale + P.rad ≤ E.rad := by
    have hh : 2 * (upper : ℝ) * D.radius + (D.radius : ℝ) ^ 2 +
        ((error : ℝ) + P.radius) * criticalBallScale ≤ (E.radius : ℝ) * criticalBallScale := by
      exact_mod_cast hrad
    norm_num [CriticalBall.rad, criticalBallScale] at hh ⊢
    nlinarith only [hh]
  have htri := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) (Tantibar c D.center) E.center
  linarith

lemma CriticalBall.Escapes.sound {D : CriticalBall} (h : D.Escapes) {z : ℂ}
    (hz : ‖z - D.center‖ ≤ D.rad) : 2 < ‖z‖ := by
  have hh0 : (0 : ℝ) ≤ (D.radius : ℝ) + 2 * criticalBallScale := by exact_mod_cast h.1
  have hh : ((D.radius : ℝ) + 2 * criticalBallScale) ^ 2 < (D.normSq : ℝ) := by
    exact_mod_cast h.2
  have hs := D.norm_sq
  have hcenter : D.rad + 2 < ‖D.center‖ := by
    norm_num [CriticalBall.rad, criticalBallScale] at hs hh0 hh ⊢
    nlinarith only [hs, hh0, hh, norm_nonneg D.center]
  have htri := norm_sub_le_norm_sub_add_norm_sub D.center z 0
  simp only [sub_zero, norm_sub_rev D.center z] at htri
  linarith

lemma criticalBallRun_sound {c : ℂ} {P : CriticalBall} (hc : ‖c - P.center‖ ≤ P.rad)
    (ss : List CriticalBallStep) {D : CriticalBall} {n : ℕ}
    (hz : ‖orbit c n - D.center‖ ≤ D.rad) (h : criticalBallRun P D ss = true) : c ∉ Mandelbar := by
  induction ss generalizing D n with
  | nil =>
    have he : D.Escapes := of_decide_eq_true h
    intro hcM
    exact not_lt_of_ge ((mem_mandelbar_iff c).mp hcM n) (CriticalBall.Escapes.sound he hz)
  | cons s ss ih =>
    simp only [criticalBallRun, Bool.and_eq_true] at h
    have hs := CriticalBall.Step.sound (of_decide_eq_true h.1) hc hz
    have hz' : ‖orbit c (n + 1) - s.next.center‖ ≤ s.next.rad := by
      simpa only [orbit_succ, Tantibar] using hs
    exact ih hz' h.2

theorem criticalBallCertificate_not_mem {P : CriticalBall} (ss : List CriticalBallStep)
    (h : criticalBallRun P ⟨0, 0, 0⟩ ss = true) {c : ℂ}
    (hc : ‖c - P.center‖ ≤ P.rad) : c ∉ Mandelbar :=
  criticalBallRun_sound hc ss (n := 0)
    (by simp [orbit_zero, CriticalBall.center, CriticalBall.rad,
      show (Complex.mk (0 : ℝ) 0) = (0 : ℂ) from rfl]) h

end Submission.Obl.characteristic_ray_cover_first_quadrant_high
