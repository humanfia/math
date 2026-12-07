import Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five.MonomialCurve
import Submission.Obl.Mazur__normalized_finite_j_open_smooth.SeparableCover
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
namespace Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
namespace CyclotomicAvoidance
open Polynomial MonomialCurve
universe u
noncomputable section
theorem unit_prime {R : Type*} [CommRing R] [IsLocalRing R] {p : ℕ} (hp : p.Prime)
    (h : ringChar (IsLocalRing.ResidueField R) < p) : IsUnit (p : R) := by
  let k := IsLocalRing.ResidueField R
  rw [← IsLocalRing.residue_ne_zero_iff_isUnit, map_natCast]
  intro H
  exact ((Nat.dvd_prime hp).mp ((CharP.cast_eq_zero_iff k (ringChar k) p).mp H)).elim
    CharP.ringChar_ne_one (Nat.ne_of_lt h)
theorem exists_parameter {R : Type u} [CommRing R] [IsLocalRing R] {ι : Type*}
    [Fintype ι] (K : ι → Type u) [∀ i, Field (K i)] [∀ i, Algebra R (K i)]
    {n : ℕ} (p : ∀ i, MvPolynomial (Fin n) (K i)) (hp : ∀ i, p i ≠ 0) :
    ∃ (B : Type u) (_ : CommRing B) (_ : Algebra R B) (_ : Module.Finite R B) (_ : Algebra.Etale R B)
      (_ : Module.FaithfullyFlat R B) (x : Fin n → B),
      ∀ (i : ι) (b : B →ₐ[R] K i), MvPolynomial.eval (fun j => b (x j)) (p i) ≠ 0 := by
  classical
  obtain ⟨m,nonzero⟩ := exists_exponent p hp
  let Q := fun i => substitution m (p i)
  let bound := fun i => (Q i).roots.toFinset.sup orderOf
  obtain ⟨ℓ,hℓ,prime⟩ := Nat.exists_infinite_primes (max (Finset.univ.sup bound) (ringChar (IsLocalRing.ResidueField R)) + 1)
  have lt : ringChar (IsLocalRing.ResidueField R) < ℓ := by omega
  have u : IsUnit (ℓ : R) := unit_prime prime lt
  let P := cyclotomic ℓ R
  have mon : P.Monic := cyclotomic.monic ..
  have sep : P.Separable := .of_dvd (show (X ^ ℓ - 1 : R[X]).Separable by
    simpa using separable_X_pow_sub_C_unit (1 : Rˣ) u) (cyclotomic.dvd_X_pow_sub_one ..)
  have pos : 0 < P.natDegree := (natDegree_cyclotomic ℓ R) ▸ Nat.totient_pos.mpr prime.pos
  let B := AdjoinRoot P
  have : Nontrivial B := (AdjoinRoot.nontrivial_iff_of_monic mon).mpr (Polynomial.natDegree_pos_iff_degree_pos.mp pos)
  have : Module.Free R B := mon.free_adjoinRoot
  have et := Mazur__normalized_finite_j_open_smooth.etale_adjoinRoot_of_monic_separable mon sep
  refine ⟨B,inferInstance,inferInstance,mon.finite_adjoinRoot,et,inferInstance,
    fun j => (AdjoinRoot.root P) ^ (m ^ j.val),fun i b hz => ?_⟩
  let z := b (AdjoinRoot.root P)
  have hz₁ : (Q i).eval z = 0 := by
    rw [eval_substitution]
    simpa only [map_pow] using hz
  have zb : orderOf z ≤ Finset.univ.sup bound := (Finset.le_sup (f := orderOf)
    (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots (nonzero i)).mpr hz₁))).trans
      (Finset.le_sup (f := bound) (Finset.mem_univ i))
  have uK : IsUnit (ℓ : K i) := by simpa using u.map (algebraMap R (K i))
  have : NeZero (ℓ : K i) := ⟨uK.ne_zero⟩
  have root : (cyclotomic ℓ (K i)).IsRoot z := by
    rw [Polynomial.IsRoot.def, ← map_cyclotomic ℓ (algebraMap R (K i)), ← eval₂_eq_eval_map]
    change aeval (b (AdjoinRoot.root P)) P = 0
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have order : ℓ = orderOf z := (isRoot_cyclotomic_iff.mp root).eq_orderOf
  omega
end
end CyclotomicAvoidance
end Submission.Obl.Mazur__curve_picard_model_on_geometric_divisors_at_five
