import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.RationalRayDisks

-- v4.36 port: noncomputable section
noncomputable section

/-! Rational inverse-ray certificates uniform on a parameter disk. -/

open Complex Set Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

open Submission.Obl.attachment_periodic_access_height

namespace Submission.Obl.localized_attachment_simple_root

namespace RationalRayDisk

def imageDistSqAt (P D E : RationalRayDisk) : ℚ :=
  (D.x ^ 2 - D.y ^ 2 + P.x - E.x) ^ 2 +
    (-(2 * D.x * D.y) + P.y - E.y) ^ 2

lemma imageDistAt_le {P D E : RationalRayDisk} {r : ℚ} (hr : 0 ≤ r)
    (h : imageDistSqAt P D E ≤ r ^ 2) :
    ‖Tantibar P.center D.center - E.center‖ ≤ (r : ℝ) := by
  apply norm_le_of_sq_le (by exact_mod_cast hr)
  have hh : ((D.x : ℝ) ^ 2 - (D.y : ℝ) ^ 2 + (P.x : ℝ) - E.x) ^ 2 +
      (-(2 * (D.x : ℝ) * D.y) + (P.y : ℝ) - E.y) ^ 2 ≤ (r : ℝ) ^ 2 := by exact_mod_cast h
  convert hh using 1 <;>
    simp only [Tantibar, Submission.Obl.attachment_periodic_access_height.RationalRayDisk.center, pow_two, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.conj_re, Complex.conj_im] <;> ring

lemma imageDist_uniform {P D E : RationalRayDisk} {r : ℚ} {c : ℂ}
    (hc : ‖c - P.center‖ ≤ (P.radius : ℝ)) (hr : 0 ≤ r)
    (h : imageDistSqAt P D E ≤ r ^ 2) :
    ‖Tantibar c D.center - E.center‖ ≤ (r : ℝ) + P.radius := by
  have hdist : ‖Tantibar c D.center - Tantibar P.center D.center‖ ≤ (P.radius : ℝ) := by
    simpa only [Tantibar, add_sub_add_left_eq_sub] using hc
  have he := imageDistAt_le hr h
  have hh := norm_sub_le_norm_sub_add_norm_sub (Tantibar c D.center)
    (Tantibar P.center D.center) E.center
  linarith

end RationalRayDisk

def ParameterPullbackCheck (P : RationalRayDisk) (q : RationalPullbackCheck)
    (prev prevEnd top current currentEnd : RationalRayDisk) : Prop :=
  0 ≤ q.lower ∧ q.lower ^ 2 ≤ current.normSq ∧
  0 ≤ q.error ∧ RationalRayDisk.imageDistSqAt P current prev ≤ q.error ^ 2 ∧
  0 ≤ q.topDist ∧ top.distSq current ≤ q.topDist ^ 2 ∧
  top.radius + q.topDist < current.radius ∧
  prev.radius + q.error + P.radius < current.radius * (2 * q.lower - current.radius) ∧
  0 ≤ q.endLower ∧ q.endLower ^ 2 ≤ currentEnd.normSq ∧
  0 ≤ q.endDist ∧ current.distSq currentEnd ≤ q.endDist ^ 2 ∧
  0 ≤ q.endError ∧ RationalRayDisk.imageDistSqAt P currentEnd prevEnd ≤ q.endError ^ 2 ∧
  0 < 2 * q.endLower - current.radius - q.endDist ∧
  prevEnd.radius + q.endError + P.radius ≤
    currentEnd.radius * (2 * q.endLower - current.radius - q.endDist)

scoped instance (P : RationalRayDisk) (q : RationalPullbackCheck) (p e t d f : RationalRayDisk) :
    Decidable (ParameterPullbackCheck P q p e t d f) := inferInstanceAs (Decidable (_ ∧ _))

theorem ParameterPullbackCheck.sound {P : RationalRayDisk} {q : RationalPullbackCheck}
    {prev prevEnd top current currentEnd : RationalRayDisk}
    (hq : ParameterPullbackCheck P q prev prevEnd top current currentEnd)
    {c : ℂ} (hc : ‖c - P.center‖ ≤ (P.radius : ℝ))
    {γ : ℝ → ℂ} {l h : ℝ} (hlh : l ≤ h)
    (hcont : ContinuousOn γ (Icc l h))
    (him : ∀ t ∈ Icc l h, ‖Tantibar c (γ t) - prev.center‖ ≤ (prev.radius : ℝ))
    (hend : ‖Tantibar c (γ l) - prevEnd.center‖ ≤ (prevEnd.radius : ℝ))
    (htop : ‖γ h - top.center‖ ≤ (top.radius : ℝ)) :
    (∀ t ∈ Icc l h, ‖γ t - current.center‖ < (current.radius : ℝ)) ∧
      ‖γ l - currentEnd.center‖ ≤ (currentEnd.radius : ℝ) := by
  rcases hq with ⟨hA0, hA, he0, he, ht0, ht, htopr, hr,
    hB0, hB, hd0, hd, hf0, hf, hpos, hendr⟩
  have ht' : ‖γ h - current.center‖ < (current.radius : ℝ) := by
    calc
      _ ≤ ‖γ h - top.center‖ + ‖top.center - current.center‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ ≤ (top.radius : ℝ) + q.topDist := add_le_add htop (RationalRayDisk.dist_le ht0 ht)
      _ < current.radius := by exact_mod_cast htopr
  have hI := pullback_curve_disk hcont him ht'
    (RationalRayDisk.le_norm hA0 hA) (RationalRayDisk.imageDist_uniform hc he0 he)
    (by exact_mod_cast (by simpa only [add_assoc] using hr))
  refine ⟨hI, ?_⟩
  exact pullback_point_disk (hI l ⟨le_rfl, hlh⟩).le
    (RationalRayDisk.dist_le hd0 hd) (RationalRayDisk.le_norm hB0 hB)
    hend (RationalRayDisk.imageDist_uniform hc hf0 hf) (by exact_mod_cast hpos)
    (by exact_mod_cast (by simpa only [add_assoc] using hendr))

end Submission.Obl.localized_attachment_simple_root
