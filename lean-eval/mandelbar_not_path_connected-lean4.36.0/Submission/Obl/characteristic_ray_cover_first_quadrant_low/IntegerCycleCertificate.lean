import Submission.Port.RealIrreducible
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.IntegerCycleChecks
import Submission.Obl.characteristic_ray_cover_first_quadrant_low.CertifiedCycleLanding

-- v4.36 port: noncomputable section
noncomputable section


open Submission.Obl.attachment_periodic_access_height
open Submission.Obl.localized_attachment_simple_root

/-! Finite integer certificates for the two dynamical outcomes used in the parameter cover. -/

open Complex Set Filter Topology Metric Function
open scoped BigOperators
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.characteristic_ray_cover_first_quadrant_low

def IntegerRepellingCheck (C : IntegerCycleDisks) (q : Fin 10 → IntegerSphereCheck) : Prop :=
  (∀ j, 0 ≤ (q j).lower - (C j).radius) ∧
    integerRayScale ^ 10 < 1024 * ∏ j : Fin 10, ((q j).lower - (C j).radius)

scoped instance integerRepellingCheckDecidable (C : IntegerCycleDisks) (q : Fin 10 → IntegerSphereCheck) :
    Decidable (IntegerRepellingCheck C q) := by unfold IntegerRepellingCheck; infer_instance

lemma IntegerRepellingCheck.sound {P : IntegerRayDisk} {C : IntegerCycleDisks}
    {q : Fin 10 → IntegerSphereCheck} (hs : IntegerCycleSphereCheck P C q)
    (hr : IntegerRepellingCheck C q) :
    ∃ l : Fin 10 → ℝ, (∀ j, 0 ≤ l j) ∧
      (∀ j, l j ≤ ‖(C.toRat j).center‖ - (C.toRat j).radius) ∧
      1 < 1024 * ∏ j : Fin 10, l j := by
  let l : Fin 10 → ℝ := fun j => (((q j).lower - (C j).radius : ℤ) : ℝ) / 1000000000000
  refine ⟨l, ?_, ?_, ?_⟩
  · intro j
    exact div_nonneg (by exact_mod_cast hr.1 j) (by norm_num)
  · intro j
    have hh := IntegerSphereCheck.lower_le_norm (hs j)
    dsimp [l, IntegerCycleDisks.toRat, IntegerRayDisk.toRat, integerRayScale] at *
    push_cast
    linarith
  · have hh : (1000000000000 : ℝ) ^ 10 <
        1024 * ∏ j : Fin 10, (((q j).lower - (C j).radius : ℤ) : ℝ) := by
      exact_mod_cast hr.2
    dsimp [l]
    rw [Finset.prod_div_distrib]
    norm_num only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    nlinarith only [hh]

def IntegerSeparatedCheck (C : IntegerCycleDisks) (j : Fin 5) : Prop :=
  ((C ⟨j.val, by omega⟩).radius + (C ⟨j.val + 5, by omega⟩).radius) ^ 2 <
    (C ⟨j.val, by omega⟩).distSq (C ⟨j.val + 5, by omega⟩)

scoped instance integerSeparatedCheckDecidable (C : IntegerCycleDisks) (j : Fin 5) :
    Decidable (IntegerSeparatedCheck C j) := inferInstanceAs (Decidable (_ < _))

lemma IntegerSeparatedCheck.sound {C : IntegerCycleDisks} {j : Fin 5}
    (h : IntegerSeparatedCheck C j) :
    (C.toRat ⟨j.val, by omega⟩).radius + (C.toRat ⟨j.val + 5, by omega⟩).radius <
      dist (C.toRat ⟨j.val, by omega⟩).center (C.toRat ⟨j.val + 5, by omega⟩).center := by
  let D := C ⟨j.val, by omega⟩
  let E := C ⟨j.val + 5, by omega⟩
  have hh : ((D.radius : ℝ) + E.radius) ^ 2 <
      ((D.x : ℝ) - E.x) ^ 2 + ((D.y : ℝ) - E.y) ^ 2 := by
    exact_mod_cast h
  have hn : ‖D.toRat.center - E.toRat.center‖ ^ 2 =
      (((D.x : ℝ) - E.x) ^ 2 + ((D.y : ℝ) - E.y) ^ 2) / 1000000000000 ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [IntegerRayDisk.toRat, RationalRayDisk.center, Complex.sub_re, Complex.sub_im,
      Rat.cast_div, Rat.cast_intCast, integerRayScale, Rat.cast_ofNat]
    ring
  change (D.toRat.radius : ℝ) + E.toRat.radius < dist D.toRat.center E.toRat.center
  rw [dist_eq_norm]
  have hrD : (D.toRat.radius : ℝ) = (D.radius : ℝ) / 1000000000000 := by
    norm_num [IntegerRayDisk.toRat, integerRayScale]
  have hrE : (E.toRat.radius : ℝ) = (E.radius : ℝ) / 1000000000000 := by
    norm_num [IntegerRayDisk.toRat, integerRayScale]
  rw [hrD, hrE]
  nlinarith only [hh, hn, norm_nonneg (D.toRat.center - E.toRat.center)]

def IntegerParameterRepelling (P : IntegerRayDisk) : Prop :=
  ∀ c : ℂ, c ∈ Mandelbar → ‖c - P.toRat.center‖ ≤ (P.toRat.radius : ℝ) →
    ∀ p : ℂ, Tendsto (ray (bchart c) 371) atBot (𝓝 p) →
      1 < ‖deriv ((Tantibar c)^[10]) p‖

def IntegerParameterNotCommon (P : IntegerRayDisk) : Prop :=
  ∀ c : ℂ, c ∈ Mandelbar → ‖c - P.toRat.center‖ ≤ (P.toRat.radius : ℝ) →
    ¬ CharacteristicCommonLanding c

lemma integerCompactCertificate_band {k : ℕ} (hk : 2 ≤ k) {P : IntegerRayDisk}
    (ss : List (IntegerCompactStep k)) {C : IntegerCycleDisks}
    (hr : integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true)
    (hi : IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C)
    {c : ℂ} (hc : c ∈ Mandelbar) (hcP : ‖c - P.toRat.center‖ ≤ (P.toRat.radius : ℝ)) :
    ∃ a : ℝ, 0 < a ∧ CyclePotentialBand c C.toRat a := by
  obtain ⟨m, hm⟩ := integerCompactRun_sound hc hcP ss (integerCompactBounds_0 hk hc) hr
  exact ⟨compactGridTime k 0 / 2 ^ m, div_pos (compactGridTime_pos k 0) (by positivity),
    CompactTraceInside.sound hm (IntegerCompactInside.sound hi)⟩

theorem integerCompactCertificate_repelling {k : ℕ} (hk : 2 ≤ k) {P : IntegerRayDisk}
    (ss : List (IntegerCompactStep k)) {C : IntegerCycleDisks} {q : Fin 10 → IntegerSphereCheck}
    (hr : integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true)
    (hi : IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C)
    (hs : IntegerCycleSphereCheck P C q) (hp : IntegerRepellingCheck C q) :
    IntegerParameterRepelling P := by
  intro c hc hcP p hl
  obtain ⟨a, ha, hb⟩ := integerCompactCertificate_band hk ss hr hi hc hcP
  obtain ⟨l, hl0, hlr, hlprod⟩ := IntegerRepellingCheck.sound hs hp
  exact CycleTrapping.landing_repelling hc hl ha
    (by simpa only [dist_eq_norm, CycleSphereSeparated, DiskSphereSeparated] using IntegerCycleSphereCheck.sound hs hcP)
    (by simpa only [dist_eq_norm, CyclePotentialBand] using hb) hl0 hlr hlprod

theorem integerCompactCertificate_not_common {k : ℕ} (hk : 2 ≤ k) {P : IntegerRayDisk}
    (ss : List (IntegerCompactStep k)) {C : IntegerCycleDisks} {q : Fin 10 → IntegerSphereCheck}
    (hr : integerCompactRun P (integerCompactDisks_0 k) (integerCompactEndpoints_0 k) ss = true)
    (hi : IntegerCompactInside (integerCompactLastD (integerCompactDisks_0 k) ss) C)
    (hs : IntegerCycleSphereCheck P C q) (j : Fin 5) (hj : IntegerSeparatedCheck C j) :
    IntegerParameterNotCommon P := by
  intro c hc hcP
  obtain ⟨a, ha, hb⟩ := integerCompactCertificate_band hk ss hr hi hc hcP
  exact CycleTrapping.not_common_of_disjoint_disks hc ha
    (by simpa only [dist_eq_norm, CycleSphereSeparated, DiskSphereSeparated] using IntegerCycleSphereCheck.sound hs hcP)
    (by simpa only [dist_eq_norm, CyclePotentialBand] using hb) ⟨j, IntegerSeparatedCheck.sound hj⟩

end Submission.Obl.characteristic_ray_cover_first_quadrant_low
