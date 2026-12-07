import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CompactRayInitial

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height
open Submission.Obl.localized_attachment_simple_root

/-! Integer data for compact uniform ray grids and their finite traces. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

abbrev IntegerCompactRow (k : ℕ) := Fin (k + 1) → Fin 10 → IntegerRayDisk

def IntegerCompactRow.toRat {k : ℕ} (D : IntegerCompactRow k) : CompactRayRow k :=
  fun i j => (D i j).toRat

def integerCompactTop {k : ℕ} (prevEnd currentEnd : IntegerCompactRow k)
    (i : Fin (k + 1)) (j : Fin 10) : IntegerRayDisk :=
  if h : i.val + 1 < k + 1 then currentEnd ⟨i.val + 1, h⟩ j else prevEnd 0 j

def IntegerCompactCheck {k : ℕ} (P : IntegerRayDisk)
    (prev prevEnd current currentEnd : IntegerCompactRow k)
    (q : Fin (k + 1) → Fin 10 → IntegerSumCheck) : Prop :=
  ∀ i j, IntegerSumCheck.Valid P (q i j) (prev i (traceNext j)) (prevEnd i (traceNext j))
    (integerCompactTop prevEnd currentEnd i j) (current i j) (currentEnd i j)

scoped instance integerCompactCheckDecidable {k : ℕ} (P : IntegerRayDisk)
    (p e d f : IntegerCompactRow k) (q : Fin (k + 1) → Fin 10 → IntegerSumCheck) :
    Decidable (IntegerCompactCheck P p e d f q) := by unfold IntegerCompactCheck; infer_instance

lemma IntegerCompactCheck.sound {k : ℕ} {P : IntegerRayDisk}
    {p e d f : IntegerCompactRow k} {q : Fin (k + 1) → Fin 10 → IntegerSumCheck}
    (h : IntegerCompactCheck P p e d f q) :
    CompactTraceCheck P.toRat p.toRat e.toRat d.toRat f.toRat (fun i j => (q i j).toRat) := by
  intro i j
  have hh := IntegerSumCheck.sound (h i j)
  by_cases hi : i.val + 1 < k + 1 <;>
    simpa only [IntegerCompactRow.toRat, integerCompactTop, compactTopDisk,
      hi, dite_true, dite_false] using hh

abbrev IntegerCompactBounds (k : ℕ) (c : ℂ) (n : ℕ) (D E : IntegerCompactRow k) : Prop :=
  CompactTraceBounds k c n D.toRat E.toRat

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

lemma integerCompactDisks_0_toRat (k : ℕ) :
    (integerCompactDisks_0 k).toRat = compactDisks_0 k := by
  funext i j
  have hn : k + 1 + i.val = k + i.val + 1 := by omega
  fin_cases j <;>
    simp [IntegerCompactRow.toRat, integerCompactDisks_0, IntegerRayDisk.toRat,
      compactDisks_0, compactInitialRadius, traceUnitIntX, traceUnitIntY, traceUnit,
      integerRayScale, hn, pow_succ] <;> ring_nf <;> simp

lemma integerCompactEndpoints_0_toRat (k : ℕ) :
    (integerCompactEndpoints_0 k).toRat = compactEndpoints_0 k := by
  funext i j
  fin_cases j <;>
    simp [IntegerCompactRow.toRat, integerCompactEndpoints_0, IntegerRayDisk.toRat,
      compactEndpoints_0, compactInitialRadius, traceUnitIntX, traceUnitIntY, traceUnit,
      integerRayScale] <;> ring_nf <;> simp

lemma integerCompactBounds_0 {k : ℕ} (hk : 2 ≤ k) {c : ℂ} (hc : c ∈ Mandelbar) :
    IntegerCompactBounds k c 0 (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) := by
  unfold IntegerCompactBounds
  rw [integerCompactDisks_0_toRat, integerCompactEndpoints_0_toRat]
  exact compactBounds_0 hk hc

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

lemma integerCompactRun_sound {k : ℕ} {P : IntegerRayDisk} {c : ℂ} (hc : c ∈ Mandelbar)
    (hcP : ‖c - P.toRat.center‖ ≤ (P.toRat.radius : ℝ))
    (ss : List (IntegerCompactStep k)) {n : ℕ} {D E : IntegerCompactRow k}
    (hb : IntegerCompactBounds k c n D E) (hr : integerCompactRun P D E ss = true) :
    ∃ m : ℕ, IntegerCompactBounds k c m (integerCompactLastD D ss) (integerCompactLastE E ss) := by
  induction ss generalizing n D E with
  | nil => exact ⟨n, hb⟩
  | cons s ss ih =>
    simp only [integerCompactRun, Bool.and_eq_true] at hr
    have hcheck := of_decide_eq_true hr.1
    have hnext := compactTraceRow_step hc hcP hb (IntegerCompactCheck.sound hcheck)
    exact ih hnext hr.2

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
