/-
Copyright (c) 2026 Xuanji Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xuanji Li
Adapted from: lean-pool:Chudnovsky
LeanPool.Chudnovsky, SingularModuli/ModularPolynomialQ.lean, ModularPolynomialZ.lean, and Valence.lean
-/
import Submission.Lib.PrimeModularPolynomial.Integral
import Submission.Lib.PrimeModularPolynomial.Surjectivity
namespace Submission.Lib.PrimeModularPolynomial
open Polynomial UpperHalfPlane
open scoped MatrixGroups
noncomputable section
/-- The integral modular polynomial for the prime level p. Its roots above j(τ)
are j(pτ) and j((τ+b)/p) for b modulo p, counted with multiplicity. -/
def phi (p : ℕ) [Fact p.Prime] : Polynomial (Polynomial ℤ) :=
  (exists_PhiZ_closed (m := p)).choose
theorem specialize_phi (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    specializeZ (j τ) (phi p) = orbitPoly p τ :=
  ((exists_PhiZ_closed (m := p)).choose_spec τ).symm
private theorem eq_of_aeval_j_eq {a b : Polynomial ℤ}
    (hab : ∀ τ, aeval (j τ) a = aeval (j τ) b) : a = b := by
  apply Polynomial.map_injective (Int.castRingHom ℂ) Int.cast_injective
  apply Polynomial.funext
  intro z
  obtain ⟨τ, rfl⟩ := j_surjective z
  simpa only [eval_map, aeval_def, algebraMap_int_eq] using hab τ
theorem phi_monic_natDegree (p : ℕ) [Fact p.Prime] :
    (phi p).Monic ∧ (phi p).natDegree = p + 1 := by
  have hc (τ : ℍ) (n : ℕ) : aeval (j τ) ((phi p).coeff n) = (orbitPoly p τ).coeff n := by
    simpa only [specializeZ, coe_mapRingHom, coeff_map, coe_eval₂RingHom, aeval_def,
      algebraMap_int_eq] using congrArg (fun g : Polynomial ℂ => g.coeff n) (specialize_phi p τ)
  have hd (τ : ℍ) : (orbitPoly p τ).natDegree = p+1 := by
    rw [orbitPoly, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_option, ZMod.card]
  have h1 : (phi p).coeff (p+1) = 1 := by
    apply eq_of_aeval_j_eq
    intro τ
    rw [map_one, hc, ← hd, (orbitPoly_monic τ).coeff_natDegree]
  have hle : (phi p).natDegree ≤ p+1 := by
    refine natDegree_le_iff_coeff_eq_zero.mpr fun n hn => eq_of_aeval_j_eq (fun τ => ?_)
    rw [map_zero, hc]
    exact coeff_eq_zero_of_natDegree_lt ((hd τ).trans_lt hn)
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one _ hle h1,
    natDegree_eq_of_le_of_coeff_ne_zero hle (h1 ▸ one_ne_zero)⟩
theorem eval_phi (p : ℕ) [Fact p.Prime] (τ : ℍ) (i : Option (ZMod p)) :
    (specializeZ (j τ) (phi p)).eval (f p i τ) = 0 := by
  rw [specialize_phi, orbitPoly_eval_eq_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
end
end Submission.Lib.PrimeModularPolynomial
