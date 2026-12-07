import Mathlib

open MvPolynomial Set Nat

private lemma putnam_2003_b4_intCast_poly_coeff (m : ℤ) (n : ℕ) (hn : n ≠ 0) :
    ((m : Polynomial ℝ).coeff n) = 0 := by
  change (Polynomial.C (m : ℝ)).coeff n = 0
  rw [Polynomial.coeff_C]
  simp [hn]

/--
Let $f(z)=az^4+bz^3+cz^2+dz+e=a(z-r_1)(z-r_2)(z-r_3)(z-r_4)$ where $a,b,c,d,e$ are integers, $a \neq 0$. Show that if $r_1+r_2$ is a rational number and $r_1+r_2 \neq r_3+r_4$, then $r_1r_2$ is a rational number.
-/
theorem putnam_2003_b4
  (f : ℝ → ℝ)
  (a b c d e : ℤ)
  (r1 r2 r3 r4 : ℝ)
  (ane0 : a ≠ 0)
  (hf1 : ∀ z, f z = a * z ^ 4 + b * z ^ 3 + c * z ^ 2 + d * z + e)
  (hf2 : ∀ z, f z = a * (z - r1) * (z - r2) * (z - r3) * (z - r4)) :
  (¬Irrational (r1 + r2) ∧ r1 + r2 ≠ r3 + r4) → ¬Irrational (r1 * r2) :=
by
  intro hmain
  have hfun : ∀ z : ℝ,
      (a : ℝ) * z ^ 4 + (b : ℝ) * z ^ 3 + (c : ℝ) * z ^ 2 + (d : ℝ) * z + (e : ℝ) =
        (a : ℝ) * (z - r1) * (z - r2) * (z - r3) * (z - r4) := by
    intro z
    rw [← hf1 z, hf2 z]
  let P : Polynomial ℝ := Polynomial.monomial 4 (a : ℝ) + Polynomial.monomial 3 (b : ℝ) +
    Polynomial.monomial 2 (c : ℝ) + Polynomial.monomial 1 (d : ℝ) +
      Polynomial.monomial 0 (e : ℝ)
  let E : Polynomial ℝ := Polynomial.monomial 4 (a : ℝ) +
    Polynomial.monomial 3 (-(a : ℝ) * (r1 + r2 + r3 + r4)) +
    Polynomial.monomial 2
      ((a : ℝ) * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4)) +
    Polynomial.monomial 1
      (-(a : ℝ) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4)) +
    Polynomial.monomial 0 ((a : ℝ) * (r1 * r2 * r3 * r4))
  have hPE : P = E := by
    apply Polynomial.funext
    intro z
    calc
      Polynomial.eval z P =
          (a : ℝ) * z ^ 4 + (b : ℝ) * z ^ 3 + (c : ℝ) * z ^ 2 + (d : ℝ) * z + (e : ℝ) := by
        dsimp [P]
        simp [Polynomial.eval_monomial]
      _ = (a : ℝ) * (z - r1) * (z - r2) * (z - r3) * (z - r4) := hfun z
      _ = Polynomial.eval z E := by
        dsimp [E]
        simp [Polynomial.eval_monomial]
        ring
  have hb : (b : ℝ) = - (a : ℝ) * (r1 + r2 + r3 + r4) := by
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 3) hPE
    dsimp [P, E] at hcoeff
    simp [Polynomial.coeff_add, Polynomial.coeff_monomial] at hcoeff
    rw [putnam_2003_b4_intCast_poly_coeff e 3 (by norm_num)] at hcoeff
    simpa using hcoeff
  have hc : (c : ℝ) =
      (a : ℝ) * (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) := by
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 2) hPE
    dsimp [P, E] at hcoeff
    simp [Polynomial.coeff_add, Polynomial.coeff_monomial] at hcoeff
    rw [putnam_2003_b4_intCast_poly_coeff e 2 (by norm_num)] at hcoeff
    simpa using hcoeff
  have hd : (d : ℝ) =
      - (a : ℝ) * (r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4) := by
    have hcoeff := congrArg (fun p : Polynomial ℝ => p.coeff 1) hPE
    dsimp [P, E] at hcoeff
    simp [Polynomial.coeff_add, Polynomial.coeff_monomial] at hcoeff
    rw [putnam_2003_b4_intCast_poly_coeff e 1 (by norm_num)] at hcoeff
    simpa using hcoeff
  rcases hmain with ⟨hsrat, hstne⟩
  rcases exists_rat_of_not_irrational hsrat with ⟨qs, hqs⟩
  have haR : (a : ℝ) ≠ 0 := by exact_mod_cast ane0
  let qt : ℚ := - (b : ℚ) / (a : ℚ) - qs
  have hsumst : r1 + r2 + (r3 + r4) = - (b : ℝ) / (a : ℝ) := by
    rw [hb]
    field_simp [haR]
    ring
  have hqt : r3 + r4 = (qt : ℝ) := by
    calc
      r3 + r4 = (r1 + r2 + (r3 + r4)) - (r1 + r2) := by ring
      _ = - (b : ℝ) / (a : ℝ) - (r1 + r2) := by rw [hsumst]
      _ = (qt : ℝ) := by
        dsimp [qt]
        rw [Rat.cast_sub, Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast]
        simp [hqs]
  let R : ℚ := (c : ℚ) / (a : ℚ) - qs * qt
  have hpair : r1 * r2 + r3 * r4 = (R : ℝ) := by
    have hpairdiv :
        r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4 =
          (c : ℝ) / (a : ℝ) := by
      rw [hc]
      field_simp [haR]
    calc
      r1 * r2 + r3 * r4 =
          (r1 * r2 + r1 * r3 + r1 * r4 + r2 * r3 + r2 * r4 + r3 * r4) -
            (r1 + r2) * (r3 + r4) := by ring
      _ = (c : ℝ) / (a : ℝ) - (r1 + r2) * (r3 + r4) := by rw [hpairdiv]
      _ = (R : ℝ) := by
        dsimp [R]
        rw [Rat.cast_sub, Rat.cast_div, Rat.cast_mul, Rat.cast_intCast, Rat.cast_intCast]
        simp [hqs, hqt]
  let U : ℚ := - (d : ℚ) / (a : ℚ)
  have hlin : (r3 + r4) * (r1 * r2) + (r1 + r2) * (r3 * r4) = (U : ℝ) := by
    have htriple :
        r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4 =
          - (d : ℝ) / (a : ℝ) := by
      rw [hd]
      field_simp [haR]
    calc
      (r3 + r4) * (r1 * r2) + (r1 + r2) * (r3 * r4) =
          r1 * r2 * r3 + r1 * r2 * r4 + r1 * r3 * r4 + r2 * r3 * r4 := by ring
      _ = - (d : ℝ) / (a : ℝ) := htriple
      _ = (U : ℝ) := by
        dsimp [U]
        rw [Rat.cast_div, Rat.cast_neg, Rat.cast_intCast, Rat.cast_intCast]
  have hqt_ne_qs : qt ≠ qs := by
    intro h
    exact hstne (by
      calc
        r1 + r2 = (qs : ℝ) := hqs
        _ = (qt : ℝ) := by rw [h]
        _ = r3 + r4 := hqt.symm)
  have hdenR : (qt : ℝ) - (qs : ℝ) ≠ 0 := by
    exact sub_ne_zero.mpr (by exact_mod_cast hqt_ne_qs)
  let qp : ℚ := (U - qs * R) / (qt - qs)
  have hp : r1 * r2 = (qp : ℝ) := by
    have hcalc : ((qt : ℝ) - (qs : ℝ)) * (r1 * r2) = (U : ℝ) - (qs : ℝ) * (R : ℝ) := by
      calc
        ((qt : ℝ) - (qs : ℝ)) * (r1 * r2) =
            ((r3 + r4) - (r1 + r2)) * (r1 * r2) := by rw [hqt, hqs]
        _ = ((r3 + r4) * (r1 * r2) + (r1 + r2) * (r3 * r4)) -
            (r1 + r2) * (r1 * r2 + r3 * r4) := by ring
        _ = (U : ℝ) - (qs : ℝ) * (R : ℝ) := by rw [hlin, hqs, hpair]
    have hp_real :
        r1 * r2 = ((U : ℝ) - (qs : ℝ) * (R : ℝ)) / ((qt : ℝ) - (qs : ℝ)) := by
      rw [eq_div_iff hdenR]
      simpa [mul_comm] using hcalc
    calc
      r1 * r2 = ((U : ℝ) - (qs : ℝ) * (R : ℝ)) / ((qt : ℝ) - (qs : ℝ)) := hp_real
      _ = (qp : ℝ) := by
        norm_num [qp, Rat.cast_div, Rat.cast_sub, Rat.cast_mul]
  exact fun hirr => hirr ⟨qp, hp.symm⟩
