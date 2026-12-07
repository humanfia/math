import Mathlib

open Polynomial

noncomputable abbrev putnam_2024_a2_solution : Set ℝ[X] := {s • X + C a | (s : ℤˣ) (a : ℝ)}
-- {s • X + C a | (s : ℤˣ) (a : ℝ)}

private lemma putnam_2024_a2_square_dvd_X_add_pow_sub (f : ℝ[X]) (n : ℕ) :
    f ^ 2 ∣ (X + f) ^ n - X ^ n - ((X ^ n : ℝ[X]).derivative * f) := by
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rcases ih with ⟨r, hr⟩
      refine ⟨(X + f) * r + (X ^ n : ℝ[X]).derivative, ?_⟩
      have hder : ((X : ℝ[X]) ^ (n + 1)).derivative = ((X : ℝ[X]) ^ n).derivative * X + X ^ n := by
        rw [show ((X : ℝ[X]) ^ (n + 1)) = X ^ n * X by rw [pow_succ]]
        rw [derivative_mul, derivative_X]
        ring
      calc
        (X + f) ^ (n + 1) - X ^ (n + 1) - ((X ^ (n + 1) : ℝ[X]).derivative * f)
            = (X + f) * ((X + f) ^ n - X ^ n - ((X ^ n : ℝ[X]).derivative * f))
                + f ^ 2 * (X ^ n : ℝ[X]).derivative := by
              rw [hder]
              ring_nf
        _ = (X + f) * (f ^ 2 * r) + f ^ 2 * (X ^ n : ℝ[X]).derivative := by
              rw [hr]
        _ = f ^ 2 * ((X + f) * r + (X ^ n : ℝ[X]).derivative) := by
              ring

private lemma putnam_2024_a2_square_dvd_comp_X_add_sub (f p : ℝ[X]) :
    f ^ 2 ∣ p.comp (X + f) - p - p.derivative * f := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      have hsum : (p + q).comp (X + f) - (p + q) - (p + q).derivative * f =
          (p.comp (X + f) - p - p.derivative * f) +
            (q.comp (X + f) - q - q.derivative * f) := by
        rw [add_comp, derivative_add]
        ring
      rw [hsum]
      exact dvd_add hp hq
  | monomial n a =>
      have hpow := putnam_2024_a2_square_dvd_X_add_pow_sub f n
      have hmul : f ^ 2 ∣ C a * ((X + f) ^ n - X ^ n - ((X ^ n : ℝ[X]).derivative * f)) :=
        dvd_mul_of_dvd_right hpow (C a)
      convert hmul using 1
      rw [← C_mul_X_pow_eq_monomial]
      simp [mul_comp, derivative_mul, derivative_C]
      ring

private lemma putnam_2024_a2_dvd_derivative_add_two_of_square_dvd (f : ℝ[X]) (hf : f ≠ 0)
    (h : f ^ 2 ∣ f.comp (X + f) + f) : f ∣ f.derivative + C (2 : ℝ) := by
  have happrox := putnam_2024_a2_square_dvd_comp_X_add_sub f f
  have hdiff : f ^ 2 ∣ (f.comp (X + f) + f) -
      (f.comp (X + f) - f - f.derivative * f) := dvd_sub h happrox
  have heq : (f.comp (X + f) + f) -
      (f.comp (X + f) - f - f.derivative * f) = f * (f.derivative + C (2 : ℝ)) := by
    rw [Polynomial.C_ofNat]
    ring
  rw [heq] at hdiff
  rcases hdiff with ⟨r, hr⟩
  exact ⟨r, mul_left_cancel₀ hf (by simpa [pow_two, mul_assoc] using hr)⟩

private lemma putnam_2024_a2_coeff_derivative_add_two_ne_zero_of_one_lt_natDegree (f : ℝ[X])
    (hgt : 1 < f.natDegree) :
    (f.derivative + C (2 : ℝ)).coeff (f.natDegree - 1) ≠ 0 := by
  have hf : f ≠ 0 := by
    intro hf0
    simp [hf0] at hgt
  have hd1 : 1 ≤ f.natDegree := by omega
  have hdn1 : f.natDegree - 1 ≠ 0 := by omega
  have hlc : f.leadingCoeff ≠ 0 := by
    exact mt leadingCoeff_eq_zero.mp hf
  rw [coeff_add, coeff_derivative, coeff_C]
  simp only [if_neg hdn1, add_zero]
  have hsucc : f.natDegree - 1 + 1 = f.natDegree := Nat.sub_add_cancel hd1
  have hcast : ((f.natDegree - 1 : ℕ) : ℝ) + 1 = (f.natDegree : ℝ) := by
    exact_mod_cast hsucc
  rw [show f.coeff (f.natDegree - 1 + 1) = f.leadingCoeff by rw [hsucc, coeff_natDegree], hcast]
  exact mul_ne_zero hlc (Nat.cast_ne_zero.mpr (by omega))

private lemma putnam_2024_a2_natDegree_le_one_of_dvd_derivative_add_two (f : ℝ[X])
    (hdiv : f ∣ f.derivative + C (2 : ℝ)) : f.natDegree ≤ 1 := by
  by_contra hle
  have hgt : 1 < f.natDegree := Nat.lt_of_not_ge hle
  have hderlt : f.derivative.natDegree < f.natDegree := by
    exact natDegree_derivative_lt (by omega)
  have hClt : (C (2 : ℝ)).natDegree < f.natDegree := by
    rw [natDegree_C]
    omega
  have hglt : (f.derivative + C (2 : ℝ)).natDegree < f.natDegree := by
    exact lt_of_le_of_lt (natDegree_add_le _ _) (max_lt hderlt hClt)
  have hgzero : f.derivative + C (2 : ℝ) = 0 :=
    eq_zero_of_dvd_of_natDegree_lt hdiv hglt
  exact putnam_2024_a2_coeff_derivative_add_two_ne_zero_of_one_lt_natDegree f hgt (by
    rw [hgzero, coeff_zero])
/--
For which real polynomials $p$ is there a real polynomial $q$ such that
$p(p(x)) - x = (p(x) - x)^2q(x)$ for all real $x$?
-/
theorem putnam_2024_a2 :
    { p : Polynomial ℝ | ∃ (q : Polynomial ℝ),
      ∀ x, p.eval (p.eval x) - x = (p.eval x - x) ^ 2 * q.eval x } = putnam_2024_a2_solution :=
  by
  ext p
  constructor
  · rintro ⟨q, hq⟩
    have hpoly : p.comp p - X = (p - X) ^ 2 * q := by
      apply Polynomial.funext
      intro x
      simpa [eval_sub, eval_pow, eval_mul, eval_comp] using hq x
    let f : ℝ[X] := p - X
    have hpX : p = X + f := by
      dsimp [f]
      ring
    have hsq : f ^ 2 ∣ f.comp (X + f) + f := by
      refine ⟨q, ?_⟩
      have hpoly' := hpoly
      rw [hpX] at hpoly'
      simp [add_comp, X_comp] at hpoly'
      calc
        f.comp (X + f) + f = X + f + f.comp (X + f) - X := by ring
        _ = f ^ 2 * q := hpoly'
    by_cases hf0 : f = 0
    · refine ⟨(1 : ℤˣ), 0, ?_⟩
      rw [hpX, hf0]
      simp
    · have hdiv := putnam_2024_a2_dvd_derivative_add_two_of_square_dvd f hf0 hsq
      have hdeg := putnam_2024_a2_natDegree_le_one_of_dvd_derivative_add_two f hdiv
      obtain ⟨b, a, hf_lin⟩ := exists_eq_X_add_C_of_natDegree_le_one hdeg
      by_cases hb : b = 0
      · refine ⟨(1 : ℤˣ), a, ?_⟩
        rw [hpX, hf_lin, hb]
        simp
      · have hfd : f.natDegree = 1 := by
          rw [natDegree_eq_one]
          exact ⟨b, hb, a, hf_lin.symm⟩
        have hder_const : f.derivative + C (2 : ℝ) = C (b + 2) := by
          rw [hf_lin]
          simp [derivative_add, derivative_mul, derivative_C, derivative_X]
        have hgzero : f.derivative + C (2 : ℝ) = 0 := by
          by_contra hg
          have hle := natDegree_le_of_dvd hdiv hg
          have hgdeg : (f.derivative + C (2 : ℝ)).natDegree = 0 := by
            rw [hder_const, natDegree_C]
          rw [hfd, hgdeg] at hle
          omega
        have hbneg : b = -2 := by
          have : (C (b + 2) : ℝ[X]) = 0 := by
            rw [← hder_const, hgzero]
          linarith [C_eq_zero.mp this]
        refine ⟨(-1 : ℤˣ), a, ?_⟩
        rw [hpX, hf_lin, hbneg]
        simp
        rw [Polynomial.C_ofNat]
        ring
  · rintro ⟨s, a, rfl⟩
    rcases Int.units_eq_one_or s with hs | hs
    · rw [hs]
      by_cases ha : a = 0
      · refine ⟨0, ?_⟩
        intro x
        simp [ha]
      · refine ⟨C (2 / a), ?_⟩
        intro x
        simp
        field_simp [ha]
        ring
    · rw [hs]
      refine ⟨0, ?_⟩
      intro x
      simp
