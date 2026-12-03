import Submission.Obl.br3_isotropic_uniform_rate_gap.ObservationStrip

namespace Submission.Obl.br3_isotropic_uniform_rate_gap

open Finset Submission.Lib.BR3Transport
open scoped Classical

theorem condLaw_pos_iff {Ω B : Type*} [Fintype Ω] [DecidableEq B]
    (P : Ω → ℝ) (base : Ω → B) (b : B) (hb : 0 < fiberMass P base b) (ω : Ω) :
    0 < Obs.condLaw P base b ω ↔ base ω = b ∧ 0 < P ω := by
  by_cases h : base ω = b <;> simp [Obs.condLaw, h, div_pos_iff_of_pos_right hb]

/-- A parameter depending on a conditioning label may be frozen inside its law. -/
theorem condLaw_expectation_parameter {Ω B : Type*} [Fintype Ω] [DecidableEq B]
    (P : Ω → ℝ) (base : Ω → B) (b : B) (F : B → Ω → ℝ) :
    (∑ ω, Obs.condLaw P base b ω * F b ω) =
      ∑ ω, Obs.condLaw P base b ω * F (base ω) ω := by
  apply sum_congr rfl
  intro ω hω
  by_cases h : base ω = b
  · rw [h]
  · simp [Obs.condLaw, h]

theorem total_condLaw_expectation_parameter {Ω B : Type*} [Fintype Ω] [DecidableEq B]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (base : Ω → B) (F : B → Ω → ℝ) :
    (∑ b ∈ univ.image base, fiberMass P base b *
      (∑ ω, Obs.condLaw P base b ω * F b ω)) = ∑ ω, P ω * F (base ω) ω := by
  simp_rw [condLaw_expectation_parameter]
  exact Obs.total_expectation_condLaw P hP base (fun ω => F (base ω) ω)

/-- The fixed conditioning label adds no further conditional entropy cost. -/
theorem condEnt_condLaw_pair_base {Ω B T A : Type*} [Fintype Ω]
    [DecidableEq B] [DecidableEq T] [DecidableEq A]
    (P : Ω → ℝ) (base : Ω → B) (b : B) (X : Ω → A) (T₀ : Ω → T) :
    Obs.condEnt (Obs.condLaw P base b) X (fun ω => (T₀ ω, base ω)) =
      Obs.condEnt (Obs.condLaw P base b) X T₀ := by
  have hpair := obs_ent_condLaw_parameter P base b (fun b ω => (X ω, (T₀ ω, b)))
  have hbase := obs_ent_condLaw_parameter P base b (fun b ω => (T₀ ω, b))
  have hepair : Obs.ent (Obs.condLaw P base b) (fun ω => (X ω, (T₀ ω, b))) =
      Obs.ent (Obs.condLaw P base b) (fun ω => (X ω, T₀ ω)) := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq, and_true, eq_self]
  have hebase : Obs.ent (Obs.condLaw P base b) (fun ω => (T₀ ω, b)) =
      Obs.ent (Obs.condLaw P base b) T₀ := by
    apply Obs.ent_congr
    intro ω ω'
    simp only [Prod.mk.injEq, and_true, eq_self]
  unfold Obs.condEnt
  rw [hpair, hbase, hepair, hebase]

/-- Average strip extraction over the actual parent-cell marginal.  The strip
may depend on both parent and child; nesting later removes the redundant parent. -/
theorem conditional_observation_strip_mass {Ω I J T B : Type*}
    [Fintype Ω] [Fintype I] [Fintype J]
    [DecidableEq I] [DecidableEq J] [DecidableEq T] [DecidableEq B]
    (P : Ω → ℝ) (hP : ∀ ω, 0 ≤ P ω) (hP1 : ∑ ω, P ω = 1)
    (point : Ω → I) (slope : Ω → J) (particle : Ω → T) (base : Ω → B)
    (Q : I → Fin 3 → ℤ) (hQ : Function.Injective Q) (v : J → ℂ)
    (hv : ∀ j, ‖v j‖ ≤ 2)
    (hslope : ∀ ω ω', particle ω' = particle ω → slope ω' = slope ω)
    (S : B → Finset I)
    (hsupport : ∀ b ω, 0 < Obs.condLaw P base b ω → point ω ∈ S b)
    (K E : ℝ) (hK : 1 ≤ K) (hcard : ∀ b, (((S b).image Q).card : ℝ) ≤ K)
    (hprojection : ∀ b, 0 < fiberMass P base b →
      Obs.condEnt (Obs.condLaw P base b) (fun ω =>
        singleIntercept (complexVector (v (slope ω))) (Q (point ω))) particle ≤ E)
    {δ t : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) (ht : 0 ≤ t) :
    ∃ R Z : B → I → ℂ, (∀ b i, ‖R b i‖ = 1) ∧ (∀ b i, ‖Z b i‖ ≤ 2) ∧
      t * (3 * Obs.condEnt P point (fun ω => (particle ω, base ω)) -
        Obs.condEnt P point base - 6 * Obs.condMutInf P point slope base - 3 * E -
        (6 * Real.log (84 / δ ^ 2) + 3 * Real.log 441) - 4 * Real.log K * t) ≤
        2 * Real.log K * (∑ ω,
          if |((v (slope ω) - Z (base ω) (point ω)) * R (base ω) (point ω)).im| ≤ 16 * δ
          then P ω else 0) := by
  classical
  let mass := fiberMass P base
  let d := fun b => Obs.condEnt (Obs.condLaw P base b) point particle
  let h := fun b => Obs.ent (Obs.condLaw P base b) point
  let i := fun b => Obs.mutInf (Obs.condLaw P base b) point slope
  let C := 3 * E + (6 * Real.log (84 / δ ^ 2) + 3 * Real.log 441) + 4 * Real.log K * t
  have hcell (b : B) : ∃ R Z : I → ℂ, (∀ j, ‖R j‖ = 1) ∧ (∀ j, ‖Z j‖ ≤ 2) ∧
      mass b * (t * (3 * d b - h b - 6 * i b - C)) ≤
        mass b * (2 * Real.log K * (∑ ω,
          if |((v (slope ω) - Z (point ω)) * R (point ω)).im| ≤ 16 * δ
          then Obs.condLaw P base b ω else 0)) := by
    by_cases hb : mass b = 0
    · refine ⟨fun _ => 1, fun _ => 0, fun _ => norm_one, fun _ => by norm_num, ?_⟩
      simp only [hb, zero_mul, le_refl]
    · have hbpos : 0 < fiberMass P base b :=
        lt_of_le_of_ne (fiberMass_nonneg P base hP b) (Ne.symm hb)
      obtain ⟨R, Z, hR, hZ, hh⟩ := observation_strip_mass (Obs.condLaw P base b)
        (Obs.condLaw_nonneg hP base b) (Obs.sum_condLaw base hb)
        point slope particle Q hQ v hv hslope (S b) (hsupport b) K E hK (hcard b)
        (hprojection b hbpos) hδ hδ1 ht
      refine ⟨R, Z, hR, hZ, ?_⟩
      have hh' := mul_le_mul_of_nonneg_left hh (fiberMass_nonneg P base hP b)
      dsimp only [mass, d, h, i, C]
      convert hh' using 1 <;> ring
  choose R Z hR hZ hmass using hcell
  refine ⟨R, Z, hR, hZ, ?_⟩
  have hh := sum_le_sum (s := univ.image base) (fun b _ => hmass b)
  have hmass1 : (∑ b ∈ univ.image base, mass b) = 1 := by
    rw [sum_fiberMass, hP1]
  have hd := Obs.sum_fiber_condEnt hP point particle base
  have hH := Obs.condEnt_eq_sum_condLaw hP point base
  have hi := Obs.sum_fiber_mutInf hP point slope base
  have hlhs : (∑ b ∈ univ.image base, mass b * (t * (3 * d b - h b - 6 * i b - C))) =
      t * (3 * Obs.condEnt P point (fun ω => (particle ω, base ω)) -
        Obs.condEnt P point base - 6 * Obs.condMutInf P point slope base - C) := by
    have hexpand (b : B) : mass b * (t * (3 * d b - h b - 6 * i b - C)) =
        t * (3 * (mass b * d b) - mass b * h b - 6 * (mass b * i b) - C * mass b) := by ring
    simp_rw [hexpand]
    simp only [← mul_sum, sum_sub_distrib, ← sum_mul]
    change t * (3 * (∑ b ∈ univ.image base, mass b * d b) -
      (∑ b ∈ univ.image base, mass b * h b) - 6 * (∑ b ∈ univ.image base, mass b * i b) -
      C * (∑ b ∈ univ.image base, mass b)) = _
    rw [hd, ← hH, hi, hmass1, mul_one]
  have hrhs : (∑ b ∈ univ.image base, mass b * (2 * Real.log K * (∑ ω,
      if |((v (slope ω) - Z b (point ω)) * R b (point ω)).im| ≤ 16 * δ
      then Obs.condLaw P base b ω else 0))) =
      2 * Real.log K * (∑ ω,
        if |((v (slope ω) - Z (base ω) (point ω)) * R (base ω) (point ω)).im| ≤ 16 * δ
        then P ω else 0) := by
    calc
      _ = 2 * Real.log K * (∑ b ∈ univ.image base, mass b *
          (∑ ω, Obs.condLaw P base b ω *
            (if |((v (slope ω) - Z b (point ω)) * R b (point ω)).im| ≤ 16 * δ then 1 else 0))) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro b hb
        simp only [mul_ite, mul_one, mul_zero]
        ring
      _ = _ := by
        rw [total_condLaw_expectation_parameter P hP base]
        simp only [mul_ite, mul_one, mul_zero]
  rw [hlhs, hrhs] at hh
  dsimp only [C] at hh
  linarith only [hh]

end Submission.Obl.br3_isotropic_uniform_rate_gap
