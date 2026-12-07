import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateData
import Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCycleCertificate

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.relative_characteristic_wake Submission.Obl.localized_attachment_neutral_data

/-! Transport pure integer certificate packets into the existing analytic soundness theorem. -/

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateData

def IntegerRayDisk.toAnalytic (D : IntegerRayDisk) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerRayDisk :=
  ⟨D.x, D.y, D.radius⟩

def IntegerSumCheck.toAnalytic (q : IntegerSumCheck) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerSumCheck :=
  ⟨q.lower, q.error, q.topDist, q.sumLower, q.endError⟩

def IntegerSphereCheck.toAnalytic (q : IntegerSphereCheck) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerSphereCheck :=
  ⟨q.lower, q.error, q.critical⟩

def rowToAnalytic {k : ℕ} (D : IntegerCompactRow k) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCompactRow k :=
  fun i j => (D i j).toAnalytic

def cycleToAnalytic (C : IntegerCycleDisks) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCycleDisks :=
  fun j => (C j).toAnalytic

def IntegerCompactStep.toAnalytic {k : ℕ} (s : IntegerCompactStep k) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCompactStep k :=
  ⟨rowToAnalytic s.disks, rowToAnalytic s.endpoints, fun i j => (s.checks i j).toAnalytic⟩

theorem top_toAnalytic {k : ℕ} (E F : IntegerCompactRow k)
    (i : Fin (k + 1)) (j : Fin 10) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactTop
      (rowToAnalytic E) (rowToAnalytic F) i j =
      (integerCompactTop E F i j).toAnalytic := by
  by_cases hi : i.val + 1 < k + 1 <;>
    simp only [Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactTop,
      integerCompactTop, hi, dite_true, dite_false, rowToAnalytic]

theorem check_toAnalytic {k : ℕ} (P : IntegerRayDisk)
    (D E F G : IntegerCompactRow k) (q : Fin (k + 1) → Fin 10 → IntegerSumCheck) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCompactCheck P.toAnalytic
      (rowToAnalytic D) (rowToAnalytic E) (rowToAnalytic F) (rowToAnalytic G)
      (fun i j => (q i j).toAnalytic) = IntegerCompactCheck P D E F G q := by
  simp only [Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCompactCheck,
    IntegerCompactCheck, top_toAnalytic]
  rfl

theorem run_true_toAnalytic {k : ℕ} (P : IntegerRayDisk)
    (D E : IntegerCompactRow k) (ss : List (IntegerCompactStep k))
    (h : integerCompactRun P D E ss = true) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactRun P.toAnalytic
      (rowToAnalytic D) (rowToAnalytic E) (ss.map IntegerCompactStep.toAnalytic) = true := by
  induction ss generalizing D E with
  | nil => rfl
  | cons s ss ih =>
    simp only [integerCompactRun, Bool.and_eq_true] at h
    change decide (Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCompactCheck
      P.toAnalytic (rowToAnalytic D) (rowToAnalytic E) (rowToAnalytic s.disks)
      (rowToAnalytic s.endpoints) (fun i j => (s.checks i j).toAnalytic)) &&
      Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactRun P.toAnalytic
        (rowToAnalytic s.disks) (rowToAnalytic s.endpoints)
        (ss.map IntegerCompactStep.toAnalytic) = true
    rw [Bool.and_eq_true]
    constructor
    · rw [decide_eq_true_eq, check_toAnalytic]
      exact of_decide_eq_true h.1
    · exact ih s.disks s.endpoints h.2

theorem lastD_toAnalytic {k : ℕ} (D : IntegerCompactRow k)
    (ss : List (IntegerCompactStep k)) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactLastD
      (rowToAnalytic D) (ss.map IntegerCompactStep.toAnalytic) =
      rowToAnalytic (integerCompactLastD D ss) := by
  induction ss generalizing D with
  | nil => rfl
  | cons s ss ih => exact ih s.disks

theorem RepellingCertificate.sound {P : IntegerRayDisk} (h : RepellingCertificate P) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerParameterRepelling
      P.toAnalytic := by
  obtain ⟨k, ss, C, q, hk, hr, hi, hs, hp⟩ := h
  have hr' := run_true_toAnalytic P (integerCompactDisks_0 k)
    (integerCompactEndpoints_0 k) ss hr
  have hi' : Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCompactInside
      (Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactLastD
        (rowToAnalytic (integerCompactDisks_0 k)) (ss.map IntegerCompactStep.toAnalytic))
      (cycleToAnalytic C) := by
    rw [lastD_toAnalytic]
    exact hi
  exact Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactCertificate_repelling
    (C := cycleToAnalytic C) (q := fun j => (q j).toAnalytic) hk
    (ss.map IntegerCompactStep.toAnalytic) hr' hi' hs hp

theorem SeparatedCertificate.sound {P : IntegerRayDisk} (h : SeparatedCertificate P) :
    Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerParameterNotCommon
      P.toAnalytic := by
  obtain ⟨k, ss, C, q, j, hk, hr, hi, hs, hj⟩ := h
  have hr' := run_true_toAnalytic P (integerCompactDisks_0 k)
    (integerCompactEndpoints_0 k) ss hr
  have hi' : Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCompactInside
      (Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactLastD
        (rowToAnalytic (integerCompactDisks_0 k)) (ss.map IntegerCompactStep.toAnalytic))
      (cycleToAnalytic C) := by
    rw [lastD_toAnalytic]
    exact hi
  exact Submission.Obl.characteristic_ray_cover_first_quadrant_high.integerCompactCertificate_not_common
    (C := cycleToAnalytic C) (q := fun j => (q j).toAnalytic) hk
    (ss.map IntegerCompactStep.toAnalytic) hr' hi' hs j hj

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateData
