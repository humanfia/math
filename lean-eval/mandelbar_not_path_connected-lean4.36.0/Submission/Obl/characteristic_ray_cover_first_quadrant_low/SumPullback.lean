import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.IntegerPullback

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height
open Submission.Obl.localized_attachment_simple_root

/-! An endpoint bound using the sum of the two disk centers. -/

open Complex Set Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

structure SumPullbackCheck where
  lower : ℚ
  error : ℚ
  topDist : ℚ
  sumLower : ℚ
  endError : ℚ

def SumPullbackCheck.Valid (P : RationalRayDisk) (q : SumPullbackCheck)
    (prev prevEnd top current currentEnd : RationalRayDisk) : Prop :=
  0 ≤ q.lower ∧ q.lower ^ 2 ≤ current.normSq ∧
  0 ≤ q.error ∧ RationalRayDisk.imageDistSqAt P current prev ≤ q.error ^ 2 ∧
  0 ≤ q.topDist ∧ top.distSq current ≤ q.topDist ^ 2 ∧
  top.radius + q.topDist < current.radius ∧
  prev.radius + q.error + P.radius < current.radius * (2 * q.lower - current.radius) ∧
  0 ≤ q.sumLower ∧ q.sumLower ^ 2 ≤
    (current.x + currentEnd.x) ^ 2 + (current.y + currentEnd.y) ^ 2 ∧
  0 ≤ q.endError ∧ RationalRayDisk.imageDistSqAt P currentEnd prevEnd ≤ q.endError ^ 2 ∧
  0 < q.sumLower - current.radius ∧
  prevEnd.radius + q.endError + P.radius ≤ currentEnd.radius * (q.sumLower - current.radius)

scoped instance sumPullbackValidDecidable (P : RationalRayDisk) (q : SumPullbackCheck)
    (p e t d f : RationalRayDisk) : Decidable (SumPullbackCheck.Valid P q p e t d f) :=
  inferInstanceAs (Decidable (_ ∧ _))

theorem SumPullbackCheck.sound {P : RationalRayDisk} {q : SumPullbackCheck}
    {prev prevEnd top current currentEnd : RationalRayDisk}
    (hq : SumPullbackCheck.Valid P q prev prevEnd top current currentEnd)
    {c : ℂ} (hc : ‖c - P.center‖ ≤ (P.radius : ℝ))
    {γ : ℝ → ℂ} {l h : ℝ} (hlh : l ≤ h)
    (hcont : ContinuousOn γ (Icc l h))
    (him : ∀ t ∈ Icc l h, ‖Tantibar c (γ t) - prev.center‖ ≤ (prev.radius : ℝ))
    (hend : ‖Tantibar c (γ l) - prevEnd.center‖ ≤ (prevEnd.radius : ℝ))
    (htop : ‖γ h - top.center‖ ≤ (top.radius : ℝ)) :
    (∀ t ∈ Icc l h, ‖γ t - current.center‖ < (current.radius : ℝ)) ∧
      ‖γ l - currentEnd.center‖ ≤ (currentEnd.radius : ℝ) := by
  rcases hq with ⟨hA0, hA, he0, he, ht0, ht, htopr, hr, hB0, hB, hf0, hf, hpos, hendr⟩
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
  have hsum : (q.sumLower : ℝ) ≤ ‖current.center + currentEnd.center‖ := by
    have hp : (0 : ℝ) ≤ q.sumLower := by exact_mod_cast hB0
    have hs : (q.sumLower : ℝ) ^ 2 ≤ ‖current.center + currentEnd.center‖ ^ 2 := by
      have hh : (q.sumLower : ℝ) ^ 2 ≤ ((current.x : ℝ) + currentEnd.x) ^ 2 +
          ((current.y : ℝ) + currentEnd.y) ^ 2 := by exact_mod_cast hB
      rw [Complex.sq_norm, Complex.normSq_apply]
      simpa only [RationalRayDisk.center,
        Complex.add_re, Complex.add_im, pow_two] using hh
    nlinarith [norm_nonneg (current.center + currentEnd.center)]
  have hcur := (hI l ⟨le_rfl, hlh⟩).le
  have hden : (q.sumLower : ℝ) - current.radius ≤ ‖γ l + currentEnd.center‖ := by
    have htri := norm_add_le (current.center - γ l) (γ l + currentEnd.center)
    rw [show current.center - γ l + (γ l + currentEnd.center) =
      current.center + currentEnd.center by abel] at htri
    rw [norm_sub_rev current.center (γ l)] at htri
    linarith
  have himg := RationalRayDisk.imageDist_uniform hc hf0 hf
  have hdist := norm_sub_le_norm_sub_add_norm_sub (Tantibar c (γ l))
    prevEnd.center (Tantibar c currentEnd.center)
  rw [norm_sub_rev prevEnd.center (Tantibar c currentEnd.center)] at hdist
  have hprod : ‖γ l - currentEnd.center‖ * ((q.sumLower : ℝ) - current.radius) ≤
      (prevEnd.radius : ℝ) + q.endError + P.radius := by
    calc
      _ ≤ ‖γ l - currentEnd.center‖ * ‖γ l + currentEnd.center‖ :=
        mul_le_mul_of_nonneg_left hden (norm_nonneg _)
      _ = ‖Tantibar c (γ l) - Tantibar c currentEnd.center‖ := (norm_tantibar_sub _ _ _).symm
      _ ≤ (prevEnd.radius : ℝ) + q.endError + P.radius := by linarith
  have hdpos : (0 : ℝ) < q.sumLower - current.radius := by exact_mod_cast hpos
  have hbound : (prevEnd.radius : ℝ) + q.endError + P.radius ≤
      (currentEnd.radius : ℝ) * (q.sumLower - current.radius) := by exact_mod_cast hendr
  nlinarith

structure IntegerSumCheck where
  lower : ℤ
  error : ℤ
  topDist : ℤ
  sumLower : ℤ
  endError : ℤ

scoped instance : DecidableEq IntegerSumCheck := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (IntegerSumCheck.mk.injEq _ _ _ _ _ _ _ _ _ _)).symm

def IntegerSumCheck.toRat (q : IntegerSumCheck) : SumPullbackCheck :=
  ⟨(q.lower : ℚ) / 1000000000000, (q.error : ℚ) / 1000000000000,
    (q.topDist : ℚ) / 1000000000000, (q.sumLower : ℚ) / 1000000000000,
    (q.endError : ℚ) / 1000000000000⟩

def IntegerSumCheck.Valid (P : IntegerRayDisk) (q : IntegerSumCheck)
    (prev prevEnd top current currentEnd : IntegerRayDisk) : Prop :=
  0 ≤ q.lower ∧ q.lower ^ 2 ≤ current.normSq ∧
  0 ≤ q.error ∧ IntegerRayDisk.imageDistSq P current prev ≤ q.error ^ 2 * 1000000000000 ^ 2 ∧
  0 ≤ q.topDist ∧ top.distSq current ≤ q.topDist ^ 2 ∧
  top.radius + q.topDist < current.radius ∧
  (prev.radius + q.error + P.radius) * 1000000000000 < current.radius * (2 * q.lower - current.radius) ∧
  0 ≤ q.sumLower ∧ q.sumLower ^ 2 ≤
    (current.x + currentEnd.x) ^ 2 + (current.y + currentEnd.y) ^ 2 ∧
  0 ≤ q.endError ∧ IntegerRayDisk.imageDistSq P currentEnd prevEnd ≤ q.endError ^ 2 * 1000000000000 ^ 2 ∧
  0 < q.sumLower - current.radius ∧
  (prevEnd.radius + q.endError + P.radius) * 1000000000000 ≤
    currentEnd.radius * (q.sumLower - current.radius)

scoped instance integerSumCheckValidDecidable (P : IntegerRayDisk) (q : IntegerSumCheck)
    (p e t d f : IntegerRayDisk) : Decidable (IntegerSumCheck.Valid P q p e t d f) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxHeartbeats 2000000 in
lemma IntegerSumCheck.sound {P : IntegerRayDisk} {q : IntegerSumCheck}
    {p e t d f : IntegerRayDisk} (h : IntegerSumCheck.Valid P q p e t d f) :
    SumPullbackCheck.Valid P.toRat q.toRat p.toRat e.toRat t.toRat d.toRat f.toRat := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
  unfold IntegerRayDisk.normSq at h2
  unfold IntegerRayDisk.distSq at h6
  unfold IntegerRayDisk.imageDistSq at h4 h12
  qify at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  dsimp [SumPullbackCheck.Valid, IntegerRayDisk.toRat, IntegerSumCheck.toRat,
    RationalRayDisk.normSq, RationalRayDisk.distSq, RationalRayDisk.imageDistSqAt, integerRayScale] at *
  norm_num at h4 h12 ⊢
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · nlinarith only [h1]
  · nlinarith only [h2]
  · nlinarith only [h3]
  · nlinarith only [h4]
  · nlinarith only [h5]
  · nlinarith only [h6]
  · nlinarith only [h7]
  · nlinarith only [h8]
  · nlinarith only [h9]
  · nlinarith only [h10]
  · nlinarith only [h11]
  · nlinarith only [h12]
  · nlinarith only [h13]
  · nlinarith only [h14]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
