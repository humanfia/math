import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Digits.Defs
import Mathlib.Algebra.BigOperators.Fin
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace MonomialCurve
open Polynomial
universe u
noncomputable section
def weight {n : ℕ} (m : ℕ) (v : Fin n → ℕ) : ℕ := ∑ i, m ^ i.val * v i
theorem weight_eq_digits {n : ℕ} (m : ℕ) (v : Fin n → ℕ) :
    weight m v = Nat.ofDigits m (List.ofFn v) := by
  induction n with
  | zero => simp [weight]
  | succ n ih =>
    rw [List.ofFn_succ,Nat.ofDigits_cons,← ih]
    simp only [weight,Fin.sum_univ_succ,Fin.val_zero,pow_zero,one_mul,Fin.val_succ,pow_succ,Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ac_rfl
theorem weight_injective {n m : ℕ} (hm : 1 < m) {v w : Fin n → ℕ} (hv : ∀ i, v i < m)
    (hw : ∀ i, w i < m) (h : weight m v = weight m w) : v = w := by
  rw [weight_eq_digits,weight_eq_digits] at h
  exact List.ofFn_injective <| Nat.ofDigits_inj_of_len_eq hm (by simp)
    (fun _ z => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp z; exact hv i)
    (fun _ z => by obtain ⟨i,rfl⟩ := List.mem_ofFn.mp z; exact hw i) h
variable {n : ℕ} {k : Type*} [CommRing k]
def substitution (m : ℕ) : MvPolynomial (Fin n) k →+* k[X] :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i => Polynomial.X ^ (m ^ i.val))
theorem substitution_monomial (m : ℕ) (v : Fin n →₀ ℕ) (a : k) :
    substitution m (MvPolynomial.monomial v a) = Polynomial.monomial (weight m v) a := by
  change MvPolynomial.eval₂Hom _ _ _ = _
  rw [MvPolynomial.eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp)]
  simp only [← pow_mul, Finset.prod_pow_eq_pow_sum, weight, Polynomial.C_mul_X_pow_eq_monomial]
theorem substitution_ne_zero (p : MvPolynomial (Fin n) k) (hp : p ≠ 0) {m : ℕ} (hm : 1 < m)
    (bound : ∀ v ∈ p.support, ∀ i, v i < m) : substitution m p ≠ 0 := by
  classical
  obtain ⟨v,hv⟩ := p.support_nonempty.mpr hp
  intro hz
  have eq : (substitution m p).coeff (weight m v) = p.coeff v := by
    conv_lhs => rw [p.as_sum, map_sum]
    simp only [substitution_monomial,finsetSum_coeff]
    rw [Finset.sum_eq_single v]
    · simp
    · intro w hw ne
      have h : weight m w ≠ weight m v := fun e => ne <| DFunLike.coe_injective
        (weight_injective hm (bound w hw) (bound v hv) e)
      simp [Polynomial.coeff_monomial,h]
    · exact fun h => (h hv).elim
  exact (MvPolynomial.mem_support_iff.mp hv) (eq.symm.trans (by rw [hz,Polynomial.coeff_zero]))
theorem eval_substitution (m : ℕ) (p : MvPolynomial (Fin n) k) (z : k) :
    (substitution m p).eval z = MvPolynomial.eval (fun i => z ^ (m ^ i.val)) p := by
  change Polynomial.evalRingHom z ((MvPolynomial.eval₂Hom _ _) p) = _
  rw [MvPolynomial.map_eval₂Hom]
  simp only [map_pow,Polynomial.coe_evalRingHom,Polynomial.eval_X]
  have h : (Polynomial.evalRingHom z).comp Polynomial.C = RingHom.id k := RingHom.ext fun x => Polynomial.eval_C
  rw [h]; rfl
theorem exists_exponent {ι : Type*} [Fintype ι] {K : ι → Type u} [∀ i, CommRing (K i)]
    (p : ∀ i, MvPolynomial (Fin n) (K i)) (hp : ∀ i, p i ≠ 0) :
    ∃ m, ∀ i, substitution m (p i) ≠ 0 := by
  classical
  let N := Finset.univ.sup (fun i => (p i).support.sup fun v => Finset.univ.sup v)
  refine ⟨N+2,fun i => substitution_ne_zero _ (hp i) (by omega) fun v hv j => ?_⟩
  have le : v j ≤ N := (Finset.le_sup (f := ⇑v) (Finset.mem_univ j)).trans
    ((Finset.le_sup (f := fun w : Fin n →₀ ℕ => Finset.univ.sup w) hv).trans (Finset.le_sup (f := fun k => (p k).support.sup fun w => Finset.univ.sup w) (Finset.mem_univ i)))
  omega
end
end MonomialCurve
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
