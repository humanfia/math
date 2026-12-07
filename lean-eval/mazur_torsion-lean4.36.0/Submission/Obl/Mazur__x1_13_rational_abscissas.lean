import Submission.Obl.Mazur__x13_reduced_value_unit
import Submission.Obl.Mazur__x13_affine_reduced_ideal
import Submission.Obl.Mazur__x13_reduced_ideal_half
import Submission.Obl.Mazur__x13_affine_two_separation
import Submission.Obl.Mazur__x1_13_rational_abscissas.Units
import Submission.Obl.Mazur__x1_13_rational_abscissas.Residue
import Submission.Obl.Mazur__x1_13_rational_abscissas.PointIdeal
namespace Submission.Obl.Mazur__x1_13_rational_abscissas
open Submission.Lib.LevelThirteenDescent
private theorem same_trans {R : Type*} [CommRing R] {I J K : Ideal R}
    (h₁ : SameIdealClass I J) (h₂ : SameIdealClass J K) : SameIdealClass I K := by
  obtain ⟨a,b,hab⟩ := h₁
  obtain ⟨c,d,hcd⟩ := h₂
  refine ⟨c*a,b*d,?_⟩
  simp only [Submonoid.coe_mul, ← Ideal.span_singleton_mul_span_singleton]
  calc
    _ = Ideal.span {(c : R)} * (Ideal.span {(a : R)} * I) := by ac_rfl
    _ = Ideal.span {(b : R)} * (Ideal.span {(c : R)} * J) := by rw [hab]; ac_rfl
    _ = _ := by rw [hcd]; ac_rfl
private theorem same_pow {R : Type*} [CommRing R] {I J : Ideal R}
    (h : SameIdealClass I J) (n : ℕ) : SameIdealClass (I^n) (J^n) := by
  obtain ⟨a,b,hab⟩ := h
  refine ⟨⟨(a : R)^n, pow_mem a.property n⟩, ⟨(b : R)^n, pow_mem b.property n⟩, ?_⟩
  simpa only [mul_pow, Ideal.span_singleton_pow] using
    congrArg (fun K : Ideal R => K^n) hab
private theorem exists_half (I : Ideal AffineRing) (hI : I ≠ ⊥) :
    ∃ J : Ideal AffineRing, J ≠ ⊥ ∧ SameIdealClass I (J^2) := by
  obtain ⟨u,v,hm,hdeg,hdiv,hrep⟩ := Mazur.x13_affine_reduced_ideal I hI
  have hb : ∃ B : PowerBasis ℤ Integers, (B.gen : RootField) = AdjoinRoot.root fieldPolynomial ∧ B.dim = 6 :=
    ⟨DescentField.integralPowerBasis, rfl, rfl⟩
  obtain ⟨c,e,w,hc,he,hw⟩ :=
    Mazur.x13_reduced_value_unit DescentField.H_irreducible hb DescentField.principal
      u v hm hdeg hdiv
  obtain ⟨d,hd⟩ := descent_unit_square e he
  obtain ⟨a,ha⟩ := square_congruence u c (d*w) (by rw [hw, hd]; ring)
  obtain ⟨J,hJ,hhalf⟩ := Mazur.x13_reduced_ideal_half u v hm hdeg hdiv c a hc ha
  exact ⟨J,hJ,same_trans hrep hhalf⟩
private theorem roots_of_all_two_powers (n : ℕ) (I : Ideal AffineRing) (hI : I ≠ ⊥) :
    ∃ J : Ideal AffineRing, SameIdealClass I (J ^ (2 ^ n)) := by
  induction n generalizing I with
  | zero => exact ⟨I,1,1,by simp⟩
  | succ n ih =>
    obtain ⟨K,hK,hIK⟩ := exists_half I hI
    obtain ⟨J,hKJ⟩ := ih K hK
    refine ⟨J, ?_⟩
    rw [pow_succ 2 n, pow_mul]
    exact same_trans hIK (same_pow hKJ 2)
theorem affine_ideal_principal (I : Ideal AffineRing) (hI : I ≠ ⊥) : I.IsPrincipal :=
  Mazur.x13_affine_two_separation I hI (fun n => roots_of_all_two_powers n I hI)
end Submission.Obl.Mazur__x1_13_rational_abscissas
open Submission.Obl.Mazur__x1_13_rational_abscissas
theorem Submission.Mazur.x1_13_rational_abscissas : ∀ x y : ℚ, y ^ 2 = x ^ 6 + 2 * x ^ 5 + x ^ 4 + 2 * x ^ 3 + 6 * x ^ 2 + 4 * x + 1 → x = 0 ∨ x = -1 := by
  intro x y h
  apply abscissa_of_principal affine_ideal_principal x y
  simpa [Submission.Lib.LevelThirteenDescent.curvePolynomial, Polynomial.eval_ofNat] using h
