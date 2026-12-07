import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.IntegerCompactGrid
import Submission.Obl.localized_attachment_simple_root.MarkedCycleBoundary

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height
open Submission.Obl.localized_attachment_simple_root

/-! Integer checks for cyclic barriers, including a disk centered at the critical point. -/

open Complex Set Filter Topology Metric
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

abbrev IntegerCycleDisks := Fin 10 → IntegerRayDisk

def IntegerCycleDisks.toRat (C : IntegerCycleDisks) : RayCycleDisks := fun j => (C j).toRat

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

lemma IntegerSphereCheck.lower_le_norm {P D E : IntegerRayDisk} {q : IntegerSphereCheck}
    (h : IntegerSphereCheck.Valid P D E q) :
    (q.lower : ℝ) / 1000000000000 ≤ ‖D.toRat.center‖ := by
  have h1 : (0 : ℚ) ≤ (q.lower : ℚ) / 1000000000000 := by
    exact div_nonneg (by exact_mod_cast h.1) (by norm_num)
  have h2 : ((q.lower : ℚ) / 1000000000000) ^ 2 ≤ D.toRat.normSq := by
    have hq := h.2.1
    unfold IntegerRayDisk.normSq at hq
    qify at hq
    dsimp [IntegerRayDisk.toRat, RationalRayDisk.normSq, integerRayScale]
    nlinarith only [hq]
  have hh := RationalRayDisk.le_norm h1 h2
  simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using hh

lemma IntegerSphereCheck.error_bound {P D E : IntegerRayDisk} {q : IntegerSphereCheck}
    (h : IntegerSphereCheck.Valid P D E q) :
    0 ≤ (q.error : ℚ) / 1000000000000 ∧
      RationalRayDisk.imageDistSqAt P.toRat D.toRat E.toRat ≤
        ((q.error : ℚ) / 1000000000000) ^ 2 := by
  have hq := h.2.2.2.1
  unfold IntegerRayDisk.imageDistSq integerRayScale at hq
  qify at hq
  constructor
  · exact div_nonneg (by exact_mod_cast h.2.2.1) (by norm_num)
  · dsimp [IntegerRayDisk.toRat, RationalRayDisk.imageDistSqAt, integerRayScale]
    nlinarith only [hq]

lemma IntegerSphereCheck.sound {P D E : IntegerRayDisk} {q : IntegerSphereCheck}
    (h : IntegerSphereCheck.Valid P D E q) {c : ℂ}
    (hc : ‖c - P.toRat.center‖ ≤ (P.toRat.radius : ℝ)) :
    DiskSphereSeparated c D.toRat E.toRat := by
  have ha := IntegerSphereCheck.lower_le_norm h
  obtain ⟨he0, he⟩ := IntegerSphereCheck.error_bound h
  have herr := RationalRayDisk.imageDist_uniform hc he0 he
  have herr' : ‖Tantibar c D.toRat.center - E.toRat.center‖ ≤
      (q.error : ℝ) / 1000000000000 + P.toRat.radius := by
    simpa only [Rat.cast_div, Rat.cast_intCast, Rat.cast_ofNat] using herr
  have hg := h.2.2.2.2
  cases hcrit : q.critical with
  | false =>
    simp only [hcrit, Bool.false_eq_true, ↓reduceIte] at hg
    intro z hz
    have hr : (0 : ℝ) ≤ D.toRat.radius := hz ▸ norm_nonneg _
    have hlo : (D.toRat.radius : ℝ) *
        (2 * ((q.lower : ℝ) / 1000000000000) - D.toRat.radius) ≤
        ‖Tantibar c z - Tantibar c D.toRat.center‖ := by
      rw [norm_tantibar_sub, hz]
      apply mul_le_mul_of_nonneg_left _ hr
      have hh := two_norm_sub_le_norm_add z D.toRat.center
      rw [hz] at hh
      linarith
    have hgap : (E.toRat.radius : ℝ) + (q.error : ℝ) / 1000000000000 + P.toRat.radius <
        (D.toRat.radius : ℝ) * (2 * ((q.lower : ℝ) / 1000000000000) - D.toRat.radius) := by
      have hh : ((E.radius : ℝ) + q.error + P.radius) * 1000000000000 <
          (D.radius : ℝ) * (2 * q.lower - D.radius) := by
        exact_mod_cast hg
      norm_num [IntegerRayDisk.toRat, integerRayScale]
      nlinarith only [hh]
    have htri := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) E.toRat.center
      (Tantibar c D.toRat.center)
    rw [norm_sub_rev E.toRat.center (Tantibar c D.toRat.center)] at htri
    linarith
  | true =>
    simp only [hcrit, ↓reduceIte] at hg
    obtain ⟨hx, hy, hgap⟩ := hg
    have hD : D.toRat.center = 0 := by
      apply Complex.ext <;> simp [IntegerRayDisk.toRat, RationalRayDisk.center, hx, hy]
    intro z hz
    have hz' : ‖z‖ = (D.toRat.radius : ℝ) := by simpa only [hD, sub_zero] using hz
    have himg : ‖Tantibar c z - Tantibar c D.toRat.center‖ = (D.toRat.radius : ℝ) ^ 2 := by
      rw [hD]
      simp only [Tantibar, map_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_add,
        add_sub_cancel_right, norm_pow, Complex.norm_conj, hz']
    have hgap' : (E.toRat.radius : ℝ) + (q.error : ℝ) / 1000000000000 + P.toRat.radius <
        (D.toRat.radius : ℝ) ^ 2 := by
      have hh : ((E.radius : ℝ) + q.error + P.radius) * 1000000000000 < (D.radius : ℝ) ^ 2 := by
        exact_mod_cast hgap
      norm_num [IntegerRayDisk.toRat, integerRayScale]
      nlinarith only [hh]
    have htri := norm_sub_le_norm_sub_add_norm_sub (Tantibar c z) E.toRat.center
      (Tantibar c D.toRat.center)
    rw [norm_sub_rev E.toRat.center (Tantibar c D.toRat.center), himg] at htri
    linarith

def IntegerCycleSphereCheck (P : IntegerRayDisk) (C : IntegerCycleDisks)
    (q : Fin 10 → IntegerSphereCheck) : Prop :=
  ∀ j, IntegerSphereCheck.Valid P (C j) (C (traceNext j)) (q j)

scoped instance integerCycleSphereCheckDecidable (P : IntegerRayDisk) (C : IntegerCycleDisks)
    (q : Fin 10 → IntegerSphereCheck) : Decidable (IntegerCycleSphereCheck P C q) := by
  unfold IntegerCycleSphereCheck
  infer_instance

lemma IntegerCycleSphereCheck.sound {P : IntegerRayDisk} {C : IntegerCycleDisks}
    {q : Fin 10 → IntegerSphereCheck} (h : IntegerCycleSphereCheck P C q) {c : ℂ}
    (hc : ‖c - P.toRat.center‖ ≤ (P.toRat.radius : ℝ)) : CycleSphereSeparated c C.toRat := by
  intro j
  exact IntegerSphereCheck.sound (h j) hc

def IntegerCompactInside {k : ℕ} (D : IntegerCompactRow k) (C : IntegerCycleDisks) : Prop :=
  ∀ i j, 0 < (C j).radius - (D i j).radius ∧
    (D i j).distSq (C j) < ((C j).radius - (D i j).radius) ^ 2

scoped instance integerCompactInsideDecidable {k : ℕ} (D : IntegerCompactRow k) (C : IntegerCycleDisks) :
    Decidable (IntegerCompactInside D C) := by unfold IntegerCompactInside; infer_instance

lemma IntegerCompactInside.sound {k : ℕ} {D : IntegerCompactRow k} {C : IntegerCycleDisks}
    (h : IntegerCompactInside D C) : CompactTraceInside D.toRat C.toRat := by
  intro i j
  obtain ⟨h1, h2⟩ := h i j
  unfold IntegerRayDisk.distSq at h2
  qify at h1 h2
  dsimp [IntegerCompactRow.toRat, IntegerCycleDisks.toRat, IntegerRayDisk.toRat,
    RationalRayDisk.distSq, integerRayScale]
  constructor
  · nlinarith only [h1]
  · nlinarith only [h2]

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
