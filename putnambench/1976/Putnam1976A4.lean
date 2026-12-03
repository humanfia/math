import Mathlib

open Polynomial

noncomputable abbrev putnam_1976_a4_solution : (ℝ → ℝ) × (ℝ → ℝ) :=
  (fun r : ℝ => -1/(r + 1), fun r : ℝ => -(r + 1)/r)
/--
Let $r$ be a real root of $P(x) = x^3 + ax^2 + bx - 1$, where $a$ and $b$ are integers and $P$ is irreducible over the rationals. Suppose that $r + 1$ is a root of $x^3 + cx^2 + dx + 1$, where $c$ and $d$ are also integers. Express another root $s$ of $P$ as a function of $r$ that does not depend on the values of $a$, $b$, $c$, or $d$.
-/
theorem putnam_1976_a4
(a b c d : ℤ)
(r : ℝ)
(P Q: Polynomial ℚ)
(hP : P = X^3 + (C (a : ℚ))*X^2 + (C (b : ℚ))*X - (C 1) ∧ aeval r P = 0 ∧ Irreducible P)
(hQ : Q =  X^3 + (C (c : ℚ))*X^2 + (C (d : ℚ))*X + (C 1) ∧ aeval (r + 1) Q = 0)
: ∃ s : ℝ, aeval s P = 0 ∧ (s = putnam_1976_a4_solution.1 r ∨ s = putnam_1976_a4_solution.2 r) :=
by
  classical
  rcases hP with ⟨hPdef, hPr, hPirr⟩
  rcases hQ with ⟨hQdef, hQr1⟩
  have hPmonic : P.Monic := by
    rw [hPdef]
    monicity!
  have hPmin : P = minpoly ℚ r :=
    minpoly.eq_of_irreducible_of_monic hPirr hPr hPmonic
  have hPnat : P.natDegree = 3 := by
    rw [hPdef]
    compute_degree!
  have hQmonic : Q.Monic := by
    rw [hQdef]
    monicity!
  have hQnat : Q.natDegree = 3 := by
    rw [hQdef]
    compute_degree!
  have hQint : IsIntegral ℚ (r + 1) := ⟨Q, hQmonic, hQr1⟩
  have hmin_shift : minpoly ℚ (r + 1) = P.comp (X - C (1 : ℚ)) := by
    simpa [hPmin.symm] using
      (minpoly.add_algebraMap (A := ℚ) (B := ℝ) r (1 : ℚ))
  have hQmin : Q = minpoly ℚ (r + 1) := by
    refine eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hQint) hQmonic
      (minpoly.dvd ℚ (r + 1) hQr1) ?_
    rw [hQnat, hmin_shift, natDegree_comp, hPnat, natDegree_X_sub_C]
  have hQshift : Q = P.comp (X - C (1 : ℚ)) := hQmin.trans hmin_shift
  have hab_rat : (a : ℚ) = (b : ℚ) + 3 := by
    have hconst := congrArg (fun T : Polynomial ℚ => Polynomial.eval 0 T) hQshift
    rw [hQdef, hPdef] at hconst
    norm_num at hconst
    linarith
  have hab_real : (a : ℝ) = (b : ℝ) + 3 := by
    exact_mod_cast hab_rat
  have hPr_eq : r ^ 3 + (a : ℝ) * r ^ 2 + (b : ℝ) * r - 1 = 0 := by
    rw [hPdef] at hPr
    norm_num at hPr
    exact hPr
  have hden : r + 1 ≠ 0 := by
    intro hzero
    have hr : r = -1 := by linarith
    rw [hr, hab_real] at hPr_eq
    linarith
  have hroot : aeval (-1 / (r + 1)) P = 0 := by
    have hPr_b : r ^ 3 + ((b : ℝ) + 3) * r ^ 2 + (b : ℝ) * r - 1 = 0 := by
      rwa [hab_real] at hPr_eq
    rw [hPdef]
    norm_num
    rw [hab_real]
    field_simp [hden]
    ring_nf
    nlinarith [hPr_b]
  refine ⟨putnam_1976_a4_solution.1 r, ?_, ?_⟩
  · simpa [putnam_1976_a4_solution] using hroot
  · left
    rfl
