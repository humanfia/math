import Submission.Port.RealIrreducible
import Submission.Obl.relative_characteristic_wake.CertifiedPullback

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Rational verification of inverse-ray disk bounds

The certificate predicate contains only rational arithmetic. Its soundness
theorem supplies the analytic bounds on an entire interval and its lower
endpoint. Concrete certificates may therefore be checked by ordinary kernel
reduction, without numerical or native evaluation in the proof.
-/

open Complex Set Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.relative_characteristic_wake

structure RationalRayDisk where
  x : ℚ
  y : ℚ
  radius : ℚ

scoped instance : DecidableEq RationalRayDisk := fun a b =>
  decidable_of_iff (a.x = b.x ∧ a.y = b.y ∧ a.radius = b.radius) (by
    cases a
    cases b
    simp only [RationalRayDisk.mk.injEq])

namespace RationalRayDisk

noncomputable def center (D : RationalRayDisk) : ℂ := ⟨D.x, D.y⟩

def normSq (D : RationalRayDisk) : ℚ := D.x ^ 2 + D.y ^ 2

def distSq (D E : RationalRayDisk) : ℚ := (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2

def imageDistSq (D E : RationalRayDisk) : ℚ :=
  (D.x ^ 2 - D.y ^ 2 - 5883 / 5000 - E.x) ^ 2 +
  (-(2 * D.x * D.y) + 447 / 2500 - E.y) ^ 2

lemma norm_le {D : RationalRayDisk} {r : ℚ} (hr : 0 ≤ r) (h : D.normSq ≤ r ^ 2) :
    ‖D.center‖ ≤ (r : ℝ) := by
  apply norm_le_of_sq_le (by exact_mod_cast hr)
  change (D.x : ℝ) ^ 2 + (D.y : ℝ) ^ 2 ≤ (r : ℝ) ^ 2
  exact_mod_cast h

lemma le_norm {D : RationalRayDisk} {r : ℚ} (hr : 0 ≤ r) (h : r ^ 2 ≤ D.normSq) :
    (r : ℝ) ≤ ‖D.center‖ := by
  have hr' : (0 : ℝ) ≤ r := by exact_mod_cast hr
  have h' : (r : ℝ) ^ 2 ≤ (D.x : ℝ) ^ 2 + (D.y : ℝ) ^ 2 := by exact_mod_cast h
  have he : ‖D.center‖ ^ 2 = (D.x : ℝ) ^ 2 + (D.y : ℝ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; simp only [center, pow_two]
  nlinarith [norm_nonneg D.center]

lemma dist_le {D E : RationalRayDisk} {r : ℚ} (hr : 0 ≤ r) (h : D.distSq E ≤ r ^ 2) :
    ‖D.center - E.center‖ ≤ (r : ℝ) := by
  apply norm_le_of_sq_le (by exact_mod_cast hr)
  change ((D.x : ℝ) - E.x) ^ 2 + ((D.y : ℝ) - E.y) ^ 2 ≤ (r : ℝ) ^ 2
  exact_mod_cast h

lemma imageDist_le {D E : RationalRayDisk} {r : ℚ} (hr : 0 ≤ r)
    (h : D.imageDistSq E ≤ r ^ 2) : ‖Tantibar cW D.center - E.center‖ ≤ (r : ℝ) := by
  apply norm_tantibar_cW_sub_le (by exact_mod_cast hr)
  change ((D.x : ℝ) ^ 2 - (D.y : ℝ) ^ 2 + (-5883 / 5000) - E.x) ^ 2 +
    (-(2 * (D.x : ℝ) * D.y) + 447 / 2500 - E.y) ^ 2 ≤ (r : ℝ) ^ 2
  have h' : ((D.x : ℝ) ^ 2 - (D.y : ℝ) ^ 2 - 5883 / 5000 - E.x) ^ 2 +
    (-(2 * (D.x : ℝ) * D.y) + 447 / 2500 - E.y) ^ 2 ≤ (r : ℝ) ^ 2 := by
      unfold imageDistSq at h
      have hc := (Rat.cast_le (K := ℝ)).mpr h
      push_cast at hc
      exact hc
  convert h' using 1 <;> ring

end RationalRayDisk

structure RationalPullbackCheck where
  lower : ℚ
  error : ℚ
  topDist : ℚ
  endLower : ℚ
  endDist : ℚ
  endError : ℚ

def RationalPullbackCheck.Valid (q : RationalPullbackCheck)
    (prev prevEnd top current currentEnd : RationalRayDisk) : Prop :=
  0 ≤ q.lower ∧ q.lower ^ 2 ≤ current.normSq ∧
  0 ≤ q.error ∧ current.imageDistSq prev ≤ q.error ^ 2 ∧
  0 ≤ q.topDist ∧ top.distSq current ≤ q.topDist ^ 2 ∧
  top.radius + q.topDist < current.radius ∧
  prev.radius + q.error < current.radius * (2 * q.lower - current.radius) ∧
  0 ≤ q.endLower ∧ q.endLower ^ 2 ≤ currentEnd.normSq ∧
  0 ≤ q.endDist ∧ current.distSq currentEnd ≤ q.endDist ^ 2 ∧
  0 ≤ q.endError ∧ currentEnd.imageDistSq prevEnd ≤ q.endError ^ 2 ∧
  0 < 2 * q.endLower - current.radius - q.endDist ∧
  prevEnd.radius + q.endError ≤
    currentEnd.radius * (2 * q.endLower - current.radius - q.endDist)

scoped instance (q : RationalPullbackCheck) (p e t d f : RationalRayDisk) :
    Decidable (q.Valid p e t d f) := inferInstanceAs (Decidable (_ ∧ _))

theorem RationalPullbackCheck.sound {q : RationalPullbackCheck}
    {prev prevEnd top current currentEnd : RationalRayDisk}
    (hq : q.Valid prev prevEnd top current currentEnd)
    {γ : ℝ → ℂ} {l h : ℝ} (hlh : l ≤ h)
    (hcont : ContinuousOn γ (Icc l h))
    (him : ∀ t ∈ Icc l h, ‖Tantibar cW (γ t) - prev.center‖ ≤ (prev.radius : ℝ))
    (hend : ‖Tantibar cW (γ l) - prevEnd.center‖ ≤ (prevEnd.radius : ℝ))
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
    (RationalRayDisk.le_norm hA0 hA) (RationalRayDisk.imageDist_le he0 he)
    (by exact_mod_cast hr)
  refine ⟨hI, ?_⟩
  exact pullback_point_disk (hI l ⟨le_rfl, hlh⟩).le
    (RationalRayDisk.dist_le hd0 hd) (RationalRayDisk.le_norm hB0 hB)
    hend (RationalRayDisk.imageDist_le hf0 hf) (by exact_mod_cast hpos)
    (by exact_mod_cast hendr)

end Submission.Obl.relative_characteristic_wake
