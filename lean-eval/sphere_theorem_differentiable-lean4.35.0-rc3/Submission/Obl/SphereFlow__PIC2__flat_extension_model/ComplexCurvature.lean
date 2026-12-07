import Submission.Obl.SphereFlow__PIC2__flat_extension_model.Contraction

namespace Submission.Obl.SphereFlow__PIC2__flat_extension_model

open Finset
open scoped ComplexConjugate

def complexify {n : ℕ} (R : Tensor n) : CTensor n ℂ := fun i j k l => (R i j k l : ℂ)

def csection {n : ℕ} (R : Tensor n) (z w : Fin n → ℂ) : ℝ :=
  (contract (complexify R) z w (star z) (star w)).re

def complexVec {n : ℕ} (x y : Vec n) : Fin n → ℂ := fun i => (x i : ℂ) + Complex.I * y i

theorem complexify_skew {n : ℕ} (R : Tensor n) (hR : Algebraic R) :
    ∀ i j k l, complexify R i j k l = -complexify R j i k l := by
  intro i j k l
  dsimp [complexify]
  exact_mod_cast hR.1 i j k l

theorem complexify_pair {n : ℕ} (R : Tensor n) (hR : Algebraic R) :
    ∀ i j k l, complexify R i j k l = complexify R k l i j := by
  intro i j k l
  dsimp [complexify]
  exact_mod_cast hR.2.1 i j k l

theorem csection_combo {n : ℕ} (R : Tensor n) (hR : Algebraic R)
    (u v : Fin n → ℂ) (a b c d : ℂ) :
    csection R (a • u + b • v) (c • u + d • v) =
      Complex.normSq (a*d-b*c) * csection R u v := by
  have hstar (a b : ℂ) (u v : Fin n → ℂ) :
      star (a • u + b • v) = (star a) • (star u) + (star b) • (star v) := by
    ext i
    simp
  have hcon : contract (complexify R) (a • u + b • v) (c • u + d • v)
      (star (a • u + b • v)) (star (c • u + d • v)) =
      (a*d-b*c) * (star (a*d-b*c)) * contract (complexify R) u v (star u) (star v) := by
    rw [contract_combo _ (complexify_skew R hR),
      contract_pair _ (complexify_pair R hR) u v, hstar, hstar,
      contract_combo _ (complexify_skew R hR),
      contract_pair _ (complexify_pair R hR) (star u) (star v)]
    simp only [star_sub, star_mul]
    ring
  unfold csection
  rw [hcon, Complex.star_def, Complex.mul_conj]
  simp

theorem complex_sum_re {ι : Type*} [Fintype ι] (f : ι → ℂ) :
    (∑ i, f i).re = ∑ i, (f i).re :=
  map_sum Complex.reCLM f Finset.univ

theorem csection_expand {n : ℕ} (R : Tensor n) (x y z w : Vec n) :
    csection R (complexVec x y) (complexVec z w) =
      eval R x z x z + eval R x w x w + eval R y z y z + eval R y w y w -
      eval R x z y w - eval R y w x z + eval R x w y z + eval R y z x w := by
  simp only [csection, contract, complexify, complexVec, Pi.star_apply,
    Complex.star_def, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
    Complex.conj_re, Complex.conj_im, complex_sum_re, eval,
    zero_mul, mul_zero, one_mul, zero_add, add_zero, sub_zero,
    ← sum_add_distrib, ← sum_sub_distrib]
  apply sum_congr rfl; intro i _
  apply sum_congr rfl; intro j _
  apply sum_congr rfl; intro k _
  apply sum_congr rfl; intro l _
  ring

theorem csection_eq_isotropic {n : ℕ} (R : Tensor n) (hR : Algebraic R)
    (e : Fin 4 → Vec n) :
    csection R (complexVec (e 0) (e 1)) (complexVec (e 2) (e 3)) = isotropic R e := by
  have hpair₁ : eval R (e 1) (e 3) (e 0) (e 2) = eval R (e 0) (e 2) (e 1) (e 3) :=
    contract_pair R hR.2.1 _ _ _ _
  have hpair₂ : eval R (e 1) (e 2) (e 0) (e 3) = eval R (e 0) (e 3) (e 1) (e 2) :=
    contract_pair R hR.2.1 _ _ _ _
  have hskew : eval R (e 2) (e 0) (e 1) (e 3) = -eval R (e 0) (e 2) (e 1) (e 3) :=
    contract_skew R hR.1 _ _ _ _
  have hb : eval R (e 0) (e 1) (e 2) (e 3) + eval R (e 1) (e 2) (e 0) (e 3) +
      eval R (e 2) (e 0) (e 1) (e 3) = 0 := contract_bianchi R hR.2.2 _ _ _ _
  rw [hpair₂, hskew] at hb
  rw [csection_expand, hpair₁, hpair₂]
  unfold isotropic
  linarith

end Submission.Obl.SphereFlow__PIC2__flat_extension_model
