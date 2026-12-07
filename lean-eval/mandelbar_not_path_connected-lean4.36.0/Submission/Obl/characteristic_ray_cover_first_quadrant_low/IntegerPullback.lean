import Submission.Port.RealIrreducible
import Submission.Obl.localized_attachment_simple_root.ParameterRayGrid

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height
open Submission.Obl.localized_attachment_simple_root

/-! Fixed-denominator integer checks for uniform inverse-ray bounds. -/

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

def integerRayScale : ℤ := 1000000000000

structure IntegerRayDisk where
  x : ℤ
  y : ℤ
  radius : ℤ

scoped instance : DecidableEq IntegerRayDisk := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (IntegerRayDisk.mk.injEq _ _ _ _ _ _)).symm

structure IntegerRayCheck where
  lower : ℤ
  error : ℤ
  topDist : ℤ
  endLower : ℤ
  endDist : ℤ
  endError : ℤ

scoped instance : DecidableEq IntegerRayCheck := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (IntegerRayCheck.mk.injEq _ _ _ _ _ _ _ _ _ _ _ _)).symm

def IntegerRayDisk.toRat (D : IntegerRayDisk) : RationalRayDisk :=
  ⟨(D.x : ℚ) / integerRayScale, (D.y : ℚ) / integerRayScale, (D.radius : ℚ) / integerRayScale⟩

def IntegerRayCheck.toRat (q : IntegerRayCheck) : RationalPullbackCheck :=
  ⟨(q.lower : ℚ) / integerRayScale, (q.error : ℚ) / integerRayScale, (q.topDist : ℚ) / integerRayScale,
    (q.endLower : ℚ) / integerRayScale, (q.endDist : ℚ) / integerRayScale, (q.endError : ℚ) / integerRayScale⟩

def IntegerRayDisk.normSq (D : IntegerRayDisk) : ℤ := D.x ^ 2 + D.y ^ 2

def IntegerRayDisk.distSq (D E : IntegerRayDisk) : ℤ := (D.x - E.x) ^ 2 + (D.y - E.y) ^ 2

def IntegerRayDisk.imageDistSq (P D E : IntegerRayDisk) : ℤ :=
  (D.x ^ 2 - D.y ^ 2 + (P.x - E.x) * integerRayScale) ^ 2 +
    (-2 * D.x * D.y + (P.y - E.y) * integerRayScale) ^ 2

def IntegerRayCheck.Valid (P : IntegerRayDisk) (q : IntegerRayCheck)
    (prev prevEnd top current currentEnd : IntegerRayDisk) : Prop :=
  0 ≤ q.lower ∧ q.lower ^ 2 ≤ current.normSq ∧
  0 ≤ q.error ∧ IntegerRayDisk.imageDistSq P current prev ≤ q.error ^ 2 * integerRayScale ^ 2 ∧
  0 ≤ q.topDist ∧ top.distSq current ≤ q.topDist ^ 2 ∧
  top.radius + q.topDist < current.radius ∧
  (prev.radius + q.error + P.radius) * integerRayScale < current.radius * (2 * q.lower - current.radius) ∧
  0 ≤ q.endLower ∧ q.endLower ^ 2 ≤ currentEnd.normSq ∧
  0 ≤ q.endDist ∧ current.distSq currentEnd ≤ q.endDist ^ 2 ∧
  0 ≤ q.endError ∧ IntegerRayDisk.imageDistSq P currentEnd prevEnd ≤ q.endError ^ 2 * integerRayScale ^ 2 ∧
  0 < 2 * q.endLower - current.radius - q.endDist ∧
  (prevEnd.radius + q.endError + P.radius) * integerRayScale ≤
    currentEnd.radius * (2 * q.endLower - current.radius - q.endDist)

scoped instance integerRayCheckValidDecidable (P : IntegerRayDisk) (q : IntegerRayCheck)
    (p e t d f : IntegerRayDisk) : Decidable (IntegerRayCheck.Valid P q p e t d f) :=
  inferInstanceAs (Decidable (_ ∧ _))

set_option maxHeartbeats 2000000 in
lemma IntegerRayCheck.sound {P : IntegerRayDisk} {q : IntegerRayCheck}
    {p e t d f : IntegerRayDisk} (h : IntegerRayCheck.Valid P q p e t d f) :
    ParameterPullbackCheck P.toRat q.toRat p.toRat e.toRat t.toRat d.toRat f.toRat := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16⟩
  unfold IntegerRayDisk.normSq at h2 h10
  unfold IntegerRayDisk.distSq at h6 h12
  unfold IntegerRayDisk.imageDistSq at h4 h14
  unfold integerRayScale at h4 h8 h14 h16
  qify at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15 h16
  dsimp [ParameterPullbackCheck, IntegerRayDisk.toRat, IntegerRayCheck.toRat,
    RationalRayDisk.normSq, RationalRayDisk.distSq, RationalRayDisk.imageDistSqAt, integerRayScale]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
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
  · nlinarith only [h15]
  · nlinarith only [h16]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
