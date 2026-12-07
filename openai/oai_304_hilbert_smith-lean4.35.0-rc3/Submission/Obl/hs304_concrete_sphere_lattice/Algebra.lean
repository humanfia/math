import Mathlib
import Submission.Lib.HS304FiniteAlgebra

set_option autoImplicit false

namespace Submission.Obl.hs304_concrete_sphere_lattice

open Submission.Lib.HS304FiniteAlgebra

section Comparison

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- An integral signature vanishes on the bounded comparison kernel. -/
theorem signature_eq_of_comparison_eq (f : A →+ B) (s : A →+ ℤ)
    (q : ℕ) (hq : 0 < q) (h : HasExponentBound f q)
    {a b : A} (hab : f a = f b) : s a = s b := by
  have hzero : f (a - b) = 0 := by rw [map_sub, hab, sub_self]
  have hz := congrArg s (h.1 (a - b) hzero)
  simp only [map_nsmul, map_sub, map_zero] at hz
  have hq' : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
  have hs : s a - s b = 0 := by
    apply (mul_eq_zero.mp (show (q : ℤ) * (s a - s b) = 0 by
      simpa only [nsmul_eq_mul] using hz)).resolve_left hq'
  exact sub_eq_zero.mp hs

/-- The integral signature on the comparison source extends to a rational
coefficient on the target. The same cokernel exponent bounds every denominator. -/
theorem coefficient_of_bounded_comparison (f : A →+ B) (s : A →+ ℤ)
    (q : ℕ) (hq : 0 < q) (h : HasExponentBound f q) :
    ∃ ρ : B →+ ℚ, (∀ a : A, ρ (f a) = s a) ∧
      ∀ b : B, ∃ z : ℤ, (q : ℚ) * ρ b = z := by
  classical
  let a : B → A := fun b => (h.2 b).choose
  have ha : ∀ b : B, f (a b) = q • b := fun b => (h.2 b).choose_spec
  have hq' : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
  let t : B →+ ℤ :=
    { toFun := fun b => s (a b)
      map_zero' := by
        rw [← s.map_zero]
        apply signature_eq_of_comparison_eq f s q hq h
        simp only [ha, nsmul_zero, map_zero]
      map_add' := by
        intro b c
        change s (a (b + c)) = s (a b) + s (a c)
        rw [← map_add]
        apply signature_eq_of_comparison_eq f s q hq h
        simp only [ha, map_add, nsmul_add] }
  let ρ : B →+ ℚ :=
    { toFun := fun b => (t b : ℚ) / q
      map_zero' := by simp
      map_add' := by intro b c; simp only [map_add, Int.cast_add, add_div] }
  refine ⟨ρ, ?_, ?_⟩
  · intro x
    have hx : s (a (f x)) = q • s x := by
      rw [← map_nsmul]
      apply signature_eq_of_comparison_eq f s q hq h
      simp only [ha, map_nsmul]
    change (s (a (f x)) : ℚ) / q = (s x : ℚ)
    rw [hx]
    simp only [nsmul_eq_mul, Int.cast_mul, Int.cast_natCast]
    exact mul_div_cancel_left₀ _ hq'
  · intro b
    refine ⟨t b, ?_⟩
    change (q : ℚ) * ((t b : ℚ) / q) = (t b : ℚ)
    exact mul_div_cancel₀ _ hq'

/-- Rational rank one on the source passes through a comparison with bounded
cokernel. No torsion-freeness of either integral group is required. -/
theorem rational_line_of_bounded_cokernel (f : A →+ B) (v : A) (q : ℕ)
    (hq : 0 < q) (hc : ∀ b : B, ∃ a : A, f a = q • b)
    (hline : ∀ a : A, ∃ (m : ℕ) (z : ℤ), 0 < m ∧ m • a = z • v) :
    ∀ b : B, ∃ (m : ℕ) (z : ℤ), 0 < m ∧ m • b = z • f v := by
  intro b
  obtain ⟨a, ha⟩ := hc b
  obtain ⟨m, z, hm, hz⟩ := hline a
  refine ⟨m * q, z, Nat.mul_pos hm hq, ?_⟩
  have heq := congrArg f hz
  simpa only [map_nsmul, map_zsmul, ha, smul_smul] using heq

end Comparison

section RationalLine

variable {A : Type*} [AddCommGroup A] (u : A)
  (hline : ∀ x : A, ∃ (m : ℕ) (z : ℤ), 0 < m ∧ m • x = z • u)

include hline

/-- A rational coefficient on a rational line is determined by its value on
the distinguished integral generator, even when the line has integral torsion. -/
theorem hom_eq_of_value_on_generator (ρ σ : A →+ ℚ) (hu : ρ u = σ u) : ρ = σ := by
  ext x
  obtain ⟨m, z, hm, hx⟩ := hline x
  have hρ := congrArg ρ hx
  have hσ := congrArg σ hx
  simp only [map_nsmul, map_zsmul] at hρ hσ
  have hmul : (m : ℚ) * ρ x = (m : ℚ) * σ x := by
    simpa only [nsmul_eq_mul] using hρ.trans ((congrArg (fun a : ℚ => z • a) hu).trans hσ.symm)
  exact mul_left_cancel₀ (by exact_mod_cast hm.ne' : (m : ℚ) ≠ 0) hmul

/-- Degree covariance need only be checked on the distinguished class. -/
theorem coefficient_action_of_value_on_generator (ρ : A →+ ℚ) (hρ : ρ u = 1)
    (F : A →+ A) (d : ℤ) (hF : ρ (F u) = d) :
    ∀ x : A, ρ (F x) = (d : ℚ) * ρ x := by
  let σ : A →+ ℚ :=
    { toFun := fun x => (d : ℚ) * ρ x
      map_zero' := by simp
      map_add' := by intro x y; simp only [map_add, mul_add] }
  have heq : ρ.comp F = σ := by
    apply hom_eq_of_value_on_generator u hline
    change ρ (F u) = (d : ℚ) * ρ u
    simpa only [hρ, mul_one] using hF
  exact fun x => DFunLike.congr_fun heq x

end RationalLine

end Submission.Obl.hs304_concrete_sphere_lattice
