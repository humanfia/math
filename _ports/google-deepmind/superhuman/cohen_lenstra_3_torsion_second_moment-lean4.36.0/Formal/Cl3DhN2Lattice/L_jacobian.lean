/-
Copyright 2026 Google LLC

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/

import Mathlib
import Formal.Cl3DhN2Lattice.D_syzygy
import Formal.Cl3DhN2Lattice.L_syzygy_a

set_option autoImplicit false
open Real

noncomputable section
namespace Cl3DhN2Lattice

private lemma syzygyPhiTildePoly_jacobian (R : Type*) [CommRing R] :
    Matrix.det
        (Matrix.of fun i j : Fin 4 => MvPolynomial.pderiv j (syzygyPhiTildePoly R i)) =
      4 * (MvPolynomial.X (0 : Fin 4) ^ 2 +
          MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4)) *
        (MvPolynomial.X (0 : Fin 4) ^ 2 * MvPolynomial.X (1 : Fin 4) +
          2 * MvPolynomial.X (1 : Fin 4) ^ 2 * MvPolynomial.X (2 : Fin 4) +
          MvPolynomial.X (0 : Fin 4) * MvPolynomial.X (2 : Fin 4) *
            MvPolynomial.X (3 : Fin 4)) := by
  let x : Fin 4 → MvPolynomial (Fin 4) R := MvPolynomial.X
  let y : MvPolynomial (Fin 4) R := x 0 ^ 2 + x 1 * x 2
  let z : MvPolynomial (Fin 4) R := x 1 ^ 2 + x 0 * x 3
  let r : MvPolynomial (Fin 4) R := x 2 * x 3 - x 0 * x 1
  have hD : syzygyPhiTildePoly R 0 = 4 * y * z - r ^ 2 := by
    simp only [syzygyPhiTildePoly, syzygyPhiTilde, Dnum, Matrix.cons_val_zero, x, y, z, r]
    ring
  have hr : syzygyPhiTildePoly R 1 = r := rfl
  have hy : syzygyPhiTildePoly R 2 = y := rfl
  have hv : syzygyPhiTildePoly R 3 = x 0 := rfl
  have hpx : ∀ i j : Fin 4,
      MvPolynomial.pderiv j (x i) = if i = j then 1 else 0 := by
    intro i j
    split_ifs with h
    · subst h; exact MvPolynomial.pderiv_X_self i
    · exact MvPolynomial.pderiv_X_of_ne h
  have hpD : ∀ j : Fin 4,
      MvPolynomial.pderiv j (syzygyPhiTildePoly R 0) =
        4 * y * MvPolynomial.pderiv j z + 4 * z * MvPolynomial.pderiv j y -
          2 * r * MvPolynomial.pderiv j r := by
    intro j
    rw [hD,
      show (4 * y * z : MvPolynomial (Fin 4) R) = (4 : ℕ) • (y * z) by
        rw [nsmul_eq_mul, Nat.cast_ofNat, mul_assoc],
      pow_two, map_sub, map_nsmul, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_mul,
      nsmul_eq_mul, Nat.cast_ofNat]
    ring
  have hv0 : MvPolynomial.pderiv (0 : Fin 4) (syzygyPhiTildePoly R 3) = 1 := by
    simpa [hv] using hpx 0 0
  have hv1 : MvPolynomial.pderiv (1 : Fin 4) (syzygyPhiTildePoly R 3) = 0 := by
    simpa [hv] using hpx 0 1
  have hv2 : MvPolynomial.pderiv (2 : Fin 4) (syzygyPhiTildePoly R 3) = 0 := by
    simpa [hv] using hpx 0 2
  have hv3 : MvPolynomial.pderiv (3 : Fin 4) (syzygyPhiTildePoly R 3) = 0 := by
    simpa [hv] using hpx 0 3
  have hpy1 : MvPolynomial.pderiv (1 : Fin 4) y = x 2 := by
    simp [y, pow_two, hpx]
  have hpy2 : MvPolynomial.pderiv (2 : Fin 4) y = x 1 := by
    simp [y, pow_two, hpx]
  have hpy3 : MvPolynomial.pderiv (3 : Fin 4) y = 0 := by
    simp [y, pow_two, hpx]
  have hpz1 : MvPolynomial.pderiv (1 : Fin 4) z = 2 * x 1 := by
    simp [z, pow_two, hpx]
    ring
  have hpz2 : MvPolynomial.pderiv (2 : Fin 4) z = 0 := by
    simp [z, pow_two, hpx]
  have hpz3 : MvPolynomial.pderiv (3 : Fin 4) z = x 0 := by
    simp [z, pow_two, hpx]
  have hpr1 : MvPolynomial.pderiv (1 : Fin 4) r = -x 0 := by
    simp [r, hpx]
  have hpr2 : MvPolynomial.pderiv (2 : Fin 4) r = x 3 := by
    simp [r, hpx]
  have hpr3 : MvPolynomial.pderiv (3 : Fin 4) r = x 2 := by
    simp [r, hpx]
  have hs3 : (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 := by decide
  have hs0 : (0 : Fin 4).succAbove 0 = 1 ∧ (0 : Fin 4).succAbove 1 = 2 ∧
      (0 : Fin 4).succAbove 2 = 3 := by decide
  have h30 : ((3 : Fin 4) : ℕ) + ((0 : Fin 4) : ℕ) = 3 := rfl
  rw [Matrix.det_succ_row _ 3, Fin.sum_univ_four]
  simp only [Matrix.of_apply, hv0, hv1, hv2, hv3, mul_zero, zero_mul, mul_one, add_zero]
  rw [Matrix.det_fin_three]
  simp only [Matrix.submatrix_apply, Matrix.of_apply, h30,
    hs3.1, hs3.2.1, hs3.2.2, hs0.1, hs0.2.1, hs0.2.2,
    hr, hy, hpD, hpy1, hpy2, hpy3, hpz1, hpz2, hpz3, hpr1, hpr2, hpr3]
  change _ = 4 * y * (x 0 ^ 2 * x 1 + 2 * x 1 ^ 2 * x 2 + x 0 * x 2 * x 3)
  ring

theorem syzygy_jacobian_det (R : Type*) :
    (∀ [Field R] [CharZero R] (s : R), s ≠ 0 →
      (∃ p : Fin 4 → MvPolynomial (Fin 4) R,
        ∀ (x : Fin 4 → R) (i : Fin 4), MvPolynomial.eval x (p i) = syzygyPhi s x i) ∧
      ∀ (p : Fin 4 → MvPolynomial (Fin 4) R),
        (∀ (x : Fin 4 → R) (i : Fin 4), MvPolynomial.eval x (p i) = syzygyPhi s x i) →
        ∀ x : Fin 4 → R,
          MvPolynomial.eval x
            (Matrix.det (Matrix.of fun i j : Fin 4 => MvPolynomial.pderiv j (p i))) =
            4 * syzygyY x s * syzygyU1 x s / s ^ 5) ∧
    (∀ [CommRing R],
      Matrix.det
          (Matrix.of fun i j : Fin 4 => MvPolynomial.pderiv j (syzygyPhiTildePoly R i)) =
        4 * (MvPolynomial.X (0 : Fin 4) ^ 2 +
            MvPolynomial.X (1 : Fin 4) * MvPolynomial.X (2 : Fin 4)) *
          (MvPolynomial.X (0 : Fin 4) ^ 2 * MvPolynomial.X (1 : Fin 4) +
            2 * MvPolynomial.X (1 : Fin 4) ^ 2 * MvPolynomial.X (2 : Fin 4) +
            MvPolynomial.X (0 : Fin 4) * MvPolynomial.X (2 : Fin 4) *
              MvPolynomial.X (3 : Fin 4))) := by
  constructor
  · intro _ _ s hs
    let c : Fin 4 → R := ![(s ^ 6)⁻¹, (s ^ 2)⁻¹, (s ^ 2)⁻¹, 1]
    let q : Fin 4 → MvPolynomial (Fin 4) R :=
      fun i => MvPolynomial.C (c i) * syzygyPhiTildePoly R i
    have hq : ∀ (x : Fin 4 → R) (i : Fin 4), MvPolynomial.eval x (q i) = syzygyPhi s x i := by
      intro x i
      fin_cases i
      · have hD := (syzygy_forward x s hs).2.2.1
        have hDeval :
            MvPolynomial.eval x (Dnum (MvPolynomial.X : Fin 4 → MvPolynomial (Fin 4) R)) =
              Dnum x := by
          simp [Dnum]
        simp only [q, c, syzygyPhiTildePoly, syzygyPhiTilde, syzygyPhi,
          Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, map_mul, MvPolynomial.eval_C,
          hDeval, ← hD]
        field_simp <;> ring
      · simp [q, c, syzygyPhiTildePoly, syzygyPhiTilde, syzygyPhi, syzygyR]
        ring
      · simp [q, c, syzygyPhiTildePoly, syzygyPhiTilde, syzygyPhi, syzygyY]
        ring
      · simp [q, c, syzygyPhiTildePoly, syzygyPhiTilde, syzygyPhi]
    refine ⟨⟨q, hq⟩, ?_⟩
    intro p hp x
    have hpq : p = q := by
      funext i
      apply MvPolynomial.funext
      intro y
      rw [hp y i, hq y i]
    subst hpq
    have hmat :
        (Matrix.of fun i j : Fin 4 => MvPolynomial.pderiv j (q i)) =
          Matrix.diagonal (fun i => MvPolynomial.C (c i)) *
            Matrix.of (fun i j : Fin 4 => MvPolynomial.pderiv j (syzygyPhiTildePoly R i)) := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.of_apply, Matrix.diagonal_mul, q]
      rw [MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C]
      ring
    rw [hmat, Matrix.det_mul, Matrix.det_diagonal, syzygyPhiTildePoly_jacobian R,
      (syzygy_forward x s hs).1, syzygyY]
    simp [c, Fin.prod_univ_four]
    field_simp <;> ring
  · intro _
    exact syzygyPhiTildePoly_jacobian R

end Cl3DhN2Lattice
end
