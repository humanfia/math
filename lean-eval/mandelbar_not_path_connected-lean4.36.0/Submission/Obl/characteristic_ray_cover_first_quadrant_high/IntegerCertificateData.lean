import Submission.Port.RealIrreducible
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

-- v4.36 port: noncomputable section
noncomputable section


/-! Pure integer data for the ray certificates.  The analytic soundness
lemmas are deliberately outside this module so the finite checks need only
small arithmetic imports.  Computational definitions are extracted from
workspace o064 commit de1f048, relayed by x0316 on 2026-10-12 at 18:50 UTC.
The namespace is adapted here for a separate computational layer. -/

open scoped BigOperators

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateData

/-- The successor index around the ten-cycle. -/
def integerTraceNext (j : Fin 10) : Fin 10 :=
  ⟨(j.val + 1) % 10, Nat.mod_lt _ (by decide)⟩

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

abbrev IntegerCompactRow (k : ℕ) := Fin (k + 1) → Fin 10 → IntegerRayDisk

def integerCompactTop {k : ℕ} (prevEnd currentEnd : IntegerCompactRow k)
    (i : Fin (k + 1)) (j : Fin 10) : IntegerRayDisk :=
  if h : i.val + 1 < k + 1 then currentEnd ⟨i.val + 1, h⟩ j else prevEnd 0 j

def traceUnitIntX : Fin 10 → ℤ :=
  ![-650207, -154463, -952283, 813684, 324164, -789835, 247678, -877311, 539348, -418206]

def traceUnitIntY : Fin 10 → ℤ :=
  ![759757, 987999, 305218, 581307, -946001, 613319, 968842, -479923, -842083, 908352]

def integerCompactDisks_0 (k : ℕ) : IntegerCompactRow k := fun i j =>
  ⟨3 * 2 ^ (k + i.val) * traceUnitIntX j * 1000000,
    3 * 2 ^ (k + i.val) * traceUnitIntY j * 1000000,
    (2 ^ (k + i.val) + 2) * 1000000000000 + 3 * 2 ^ (k + i.val) * 1000000000⟩

def integerCompactEndpoints_0 (k : ℕ) : IntegerCompactRow k := fun i j =>
  ⟨2 ^ (k + 1 + i.val) * traceUnitIntX j * 1000000,
    2 ^ (k + 1 + i.val) * traceUnitIntY j * 1000000,
    2 * 1000000000000 + 2 ^ (k + 1 + i.val) * 1000000000⟩

abbrev IntegerCycleDisks := Fin 10 → IntegerRayDisk

structure IntegerSphereCheck where
  lower : ℤ
  error : ℤ
  critical : Bool

scoped instance : DecidableEq IntegerSphereCheck := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (IntegerSphereCheck.mk.injEq _ _ _ _ _ _)).symm

def IntegerSphereCheck.Valid (P D E : IntegerRayDisk) (q : IntegerSphereCheck) : Prop :=
  0 ≤ q.lower ∧ q.lower ^ 2 ≤ D.normSq ∧
  0 ≤ q.error ∧ IntegerRayDisk.imageDistSq P D E ≤ q.error ^ 2 * integerRayScale ^ 2 ∧
  if q.critical then D.x = 0 ∧ D.y = 0 ∧
    (E.radius + q.error + P.radius) * integerRayScale < D.radius ^ 2
  else (E.radius + q.error + P.radius) * integerRayScale < D.radius * (2 * q.lower - D.radius)

scoped instance integerSphereCheckValidDecidable (P D E : IntegerRayDisk) (q : IntegerSphereCheck) :
    Decidable (IntegerSphereCheck.Valid P D E q) := inferInstanceAs (Decidable (_ ∧ _))

def IntegerCycleSphereCheck (P : IntegerRayDisk) (C : IntegerCycleDisks)
    (q : Fin 10 → IntegerSphereCheck) : Prop :=
  ∀ j, IntegerSphereCheck.Valid P (C j) (C (integerTraceNext j)) (q j)

scoped instance integerCycleSphereCheckDecidable (P : IntegerRayDisk) (C : IntegerCycleDisks)
    (q : Fin 10 → IntegerSphereCheck) : Decidable (IntegerCycleSphereCheck P C q) := by
  unfold IntegerCycleSphereCheck
  infer_instance

def IntegerCompactInside {k : ℕ} (D : IntegerCompactRow k) (C : IntegerCycleDisks) : Prop :=
  ∀ i j, 0 < (C j).radius - (D i j).radius ∧
    (D i j).distSq (C j) < ((C j).radius - (D i j).radius) ^ 2

scoped instance integerCompactInsideDecidable {k : ℕ} (D : IntegerCompactRow k) (C : IntegerCycleDisks) :
    Decidable (IntegerCompactInside D C) := by unfold IntegerCompactInside; infer_instance

def IntegerRepellingCheck (C : IntegerCycleDisks) (q : Fin 10 → IntegerSphereCheck) : Prop :=
  (∀ j, 0 ≤ (q j).lower - (C j).radius) ∧
    integerRayScale ^ 10 < 1024 * ∏ j : Fin 10, ((q j).lower - (C j).radius)

scoped instance integerRepellingCheckDecidable (C : IntegerCycleDisks) (q : Fin 10 → IntegerSphereCheck) :
    Decidable (IntegerRepellingCheck C q) := by unfold IntegerRepellingCheck; infer_instance

def IntegerSeparatedCheck (C : IntegerCycleDisks) (j : Fin 5) : Prop :=
  ((C ⟨j.val, by omega⟩).radius + (C ⟨j.val + 5, by omega⟩).radius) ^ 2 <
    (C ⟨j.val, by omega⟩).distSq (C ⟨j.val + 5, by omega⟩)

scoped instance integerSeparatedCheckDecidable (C : IntegerCycleDisks) (j : Fin 5) :
    Decidable (IntegerSeparatedCheck C j) := inferInstanceAs (Decidable (_ < _))

structure IntegerSumCheck where
  lower : ℤ
  error : ℤ
  topDist : ℤ
  sumLower : ℤ
  endError : ℤ

scoped instance : DecidableEq IntegerSumCheck := fun x y => by
  cases x <;> cases y
  exact decidable_of_iff _ (Iff.of_eq (IntegerSumCheck.mk.injEq _ _ _ _ _ _ _ _ _ _)).symm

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

def IntegerCompactCheck {k : ℕ} (P : IntegerRayDisk)
    (prev prevEnd current currentEnd : IntegerCompactRow k)
    (q : Fin (k + 1) → Fin 10 → IntegerSumCheck) : Prop :=
  ∀ i j, IntegerSumCheck.Valid P (q i j) (prev i (integerTraceNext j)) (prevEnd i (integerTraceNext j))
    (integerCompactTop prevEnd currentEnd i j) (current i j) (currentEnd i j)

scoped instance integerCompactCheckDecidable {k : ℕ} (P : IntegerRayDisk)
    (p e d f : IntegerCompactRow k) (q : Fin (k + 1) → Fin 10 → IntegerSumCheck) :
    Decidable (IntegerCompactCheck P p e d f q) := by unfold IntegerCompactCheck; infer_instance

structure IntegerCompactStep (k : ℕ) where
  disks : IntegerCompactRow k
  endpoints : IntegerCompactRow k
  checks : Fin (k + 1) → Fin 10 → IntegerSumCheck

def integerCompactRun {k : ℕ} (P : IntegerRayDisk) (D E : IntegerCompactRow k) :
    List (IntegerCompactStep k) → Bool
  | [] => true
  | s :: ss => decide (IntegerCompactCheck P D E s.disks s.endpoints s.checks) &&
      integerCompactRun P s.disks s.endpoints ss

def integerCompactLastD {k : ℕ} (D : IntegerCompactRow k) : List (IntegerCompactStep k) → IntegerCompactRow k
  | [] => D
  | s :: ss => integerCompactLastD s.disks ss

def integerCompactLastE {k : ℕ} (E : IntegerCompactRow k) : List (IntegerCompactStep k) → IntegerCompactRow k
  | [] => E
  | s :: ss => integerCompactLastE s.endpoints ss

/-- A package of the exact numerical premises of the analytic repelling
certificate theorem.  This predicate asserts only finite integer checks. -/
def RepellingCertificate (P : IntegerRayDisk) : Prop :=
  ∃ (k : ℕ) (ss : List (IntegerCompactStep k)) (C : IntegerCycleDisks)
      (q : Fin 10 → IntegerSphereCheck),
    2 ≤ k ∧
    integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true ∧
    IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C ∧
    IntegerCycleSphereCheck P C q ∧ IntegerRepellingCheck C q

theorem repellingCertificate_of_checks {k : ℕ} (hk : 2 ≤ k) {P : IntegerRayDisk}
    (ss : List (IntegerCompactStep k)) {C : IntegerCycleDisks} {q : Fin 10 → IntegerSphereCheck}
    (hr : integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true)
    (hi : IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C)
    (hs : IntegerCycleSphereCheck P C q) (hp : IntegerRepellingCheck C q) :
    RepellingCertificate P :=
  ⟨k, ss, C, q, hk, hr, hi, hs, hp⟩

/-- The analogous finite package for a separated pair of cycle disks. -/
def SeparatedCertificate (P : IntegerRayDisk) : Prop :=
  ∃ (k : ℕ) (ss : List (IntegerCompactStep k)) (C : IntegerCycleDisks)
      (q : Fin 10 → IntegerSphereCheck) (j : Fin 5),
    2 ≤ k ∧
    integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true ∧
    IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C ∧
    IntegerCycleSphereCheck P C q ∧ IntegerSeparatedCheck C j

theorem separatedCertificate_of_checks {k : ℕ} (hk : 2 ≤ k) {P : IntegerRayDisk}
    (ss : List (IntegerCompactStep k)) {C : IntegerCycleDisks} {q : Fin 10 → IntegerSphereCheck}
    (hr : integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true)
    (hi : IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C)
    (hs : IntegerCycleSphereCheck P C q) (j : Fin 5) (hj : IntegerSeparatedCheck C j) :
    SeparatedCertificate P :=
  ⟨k, ss, C, q, j, hk, hr, hi, hs, hj⟩

/-- Apply an analytic soundness theorem without unfolding any numerical
certificate data in the analytic environment. -/
theorem RepellingCertificate.elim {P : IntegerRayDisk} {Q : Prop}
    (h : RepellingCertificate P)
    (sound : ∀ {k : ℕ}, 2 ≤ k → ∀ (ss : List (IntegerCompactStep k))
      {C : IntegerCycleDisks} {q : Fin 10 → IntegerSphereCheck},
      integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true →
      IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C →
      IntegerCycleSphereCheck P C q → IntegerRepellingCheck C q → Q) : Q := by
  obtain ⟨k, ss, C, q, hk, hr, hi, hs, hp⟩ := h
  exact sound hk ss hr hi hs hp

theorem SeparatedCertificate.elim {P : IntegerRayDisk} {Q : Prop}
    (h : SeparatedCertificate P)
    (sound : ∀ {k : ℕ}, 2 ≤ k → ∀ (ss : List (IntegerCompactStep k))
      {C : IntegerCycleDisks} {q : Fin 10 → IntegerSphereCheck},
      integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true →
      IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C →
      IntegerCycleSphereCheck P C q → ∀ (j : Fin 5), IntegerSeparatedCheck C j → Q) : Q := by
  obtain ⟨k, ss, C, q, j, hk, hr, hi, hs, hj⟩ := h
  exact sound hk ss hr hi hs j hj


inductive IntegerCompactTrace {k : ℕ} (P : IntegerRayDisk) :
    IntegerCompactRow k → IntegerCompactRow k → List (IntegerCompactStep k) → Prop
  | nil {D E} : IntegerCompactTrace P D E []
  | step {D E : IntegerCompactRow k} {s : IntegerCompactStep k}
      {ss : List (IntegerCompactStep k)}
      (hc : IntegerCompactCheck P D E s.disks s.endpoints s.checks)
      (ht : IntegerCompactTrace P s.disks s.endpoints ss) :
      IntegerCompactTrace P D E (s :: ss)

theorem IntegerCompactTrace.to_run_true {k : ℕ} {P : IntegerRayDisk}
    {D E : IntegerCompactRow k} {ss : List (IntegerCompactStep k)}
    (h : IntegerCompactTrace P D E ss) : integerCompactRun P D E ss = true := by
  induction h with
  | nil => rfl
  | step hc ht ih =>
    simp only [integerCompactRun, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨hc, ih⟩

theorem repellingCertificate_of_trace {k : ℕ} (hk : 2 ≤ k)
    {P : IntegerRayDisk} (ss : List (IntegerCompactStep k))
    {C : IntegerCycleDisks} {q : Fin 10 → IntegerSphereCheck}
    (ht : IntegerCompactTrace P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss)
    (hi : IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C)
    (hs : IntegerCycleSphereCheck P C q) (hp : IntegerRepellingCheck C q) :
    RepellingCertificate P :=
  repellingCertificate_of_checks hk ss ht.to_run_true hi hs hp

theorem separatedCertificate_of_trace {k : ℕ} (hk : 2 ≤ k)
    {P : IntegerRayDisk} (ss : List (IntegerCompactStep k))
    {C : IntegerCycleDisks} {q : Fin 10 → IntegerSphereCheck}
    (ht : IntegerCompactTrace P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss)
    (hi : IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C)
    (hs : IntegerCycleSphereCheck P C q) (j : Fin 5) (hj : IntegerSeparatedCheck C j) :
    SeparatedCertificate P :=
  separatedCertificate_of_checks hk ss ht.to_run_true hi hs j hj

end Submission.Obl.characteristic_ray_cover_first_quadrant_high.IntegerCertificateData
