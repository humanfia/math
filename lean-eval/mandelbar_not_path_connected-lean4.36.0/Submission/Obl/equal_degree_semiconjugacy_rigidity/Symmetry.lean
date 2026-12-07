import Submission.Port.RealIrreducible
import Submission.Obl.equal_degree_semiconjugacy_rigidity.ReturnPolynomial

set_option maxRecDepth 4096

open Polynomial
open scoped ComplexConjugate

namespace Submission.Obl.equal_degree_semiconjugacy_rigidity

open Submission.Seed.Mandelbar

lemma coeff_secondIterate_four (c : ℂ) : (secondIterate c).coeff 4 = 1 := by
  have h := monic_secondIterate c
  rw [Monic.def, leadingCoeff, natDegree_secondIterate] at h
  exact h

lemma coeff_secondIterate_two (c : ℂ) : (secondIterate c).coeff 2 = 2 * conj c := by
  have he : secondIterate c = X ^ 4 + C (2 * conj c) * X ^ 2 + C ((conj c)^2 + c) := by
    dsimp [secondIterate]
    simp only [map_add, map_mul, map_pow, map_ofNat]
    ring
  rw [he]
  simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_C]
  norm_num

lemma coeff_secondIterate_zero (c : ℂ) : (secondIterate c).coeff 0 = (conj c)^2 + c := by
  rw [coeff_zero_eq_eval_zero]
  simp [secondIterate]

lemma quartic_scaling_symmetry (c a b : ℂ) (ha : a ≠ 0)
    (h : (secondIterate (conj c)).comp (C a * X) = C b * secondIterate c) :
    (c ^ 3).im = 0 := by
  have h4 := congrArg (fun p : ℂ[X] => p.coeff 4) h
  simp only [comp_C_mul_X_coeff, coeff_C_mul, coeff_secondIterate_four,
    one_mul, mul_one] at h4
  have h2 := congrArg (fun p : ℂ[X] => p.coeff 2) h
  simp only [comp_C_mul_X_coeff, coeff_C_mul, coeff_secondIterate_two,
    starRingEnd_self_apply] at h2
  have h0 := congrArg (fun p : ℂ[X] => p.coeff 0) h
  simp only [comp_C_mul_X_coeff, coeff_C_mul, coeff_secondIterate_zero,
    starRingEnd_self_apply, pow_zero, mul_one] at h0
  rw [← h4] at h2 h0
  have hc : c = a ^ 2 * conj c := by
    apply mul_right_cancel₀ (pow_ne_zero 2 ha)
    linear_combination h2 / 2
  have hsquare := congrArg (fun z : ℂ => z ^ 2) hc
  have hbar : conj c = a ^ 4 * c := by
    linear_combination h0 - hsquare
  apply Complex.conj_eq_iff_im.mp
  rw [map_pow]
  linear_combination (conj c) ^ 2 * hbar - c * hsquare

lemma proportional_return_semiconjugacies (c : ℂ) (P Q₁ Q₂ : ℂ[X])
    (hm : 0 < Q₁.natDegree) (hd : Q₁.natDegree = Q₂.natDegree)
    (h₁ : (returnPoly c).comp Q₁ = Q₁.comp P)
    (h₂ : (returnPoly (conj c)).comp Q₂ = Q₂.comp P) :
    ∃ a : ℂ, a ≠ 0 ∧ Q₂ = C a * Q₁ := by
  apply proportional_semiconjugacies (returnPoly c) (returnPoly (conj c)) P Q₁ Q₂ 1022
    (monic_returnPoly c) (monic_returnPoly (conj c))
    (natDegree_returnPoly c) (natDegree_returnPoly (conj c)) _ _ hm hd h₁ h₂
  · norm_num only [Nat.reduceAdd]
    exact remainder_returnPoly c
  · norm_num only [Nat.reduceAdd]
    exact remainder_returnPoly (conj c)

lemma symmetry_of_return_semiconjugacies (c : ℂ) (P Q₁ Q₂ : ℂ[X])
    (hm : 0 < Q₁.natDegree) (hd : Q₁.natDegree = Q₂.natDegree)
    (h₁ : (returnPoly c).comp Q₁ = Q₁.comp P)
    (h₂ : (returnPoly (conj c)).comp Q₂ = Q₂.comp P) :
    (c ^ 3).im = 0 := by
  obtain ⟨a, ha, hQ⟩ := proportional_return_semiconjugacies c P Q₁ Q₂ hm hd h₁ h₂
  have hconj := scalar_conjugacy hm h₁ h₂ hQ
  have hdeg : ((secondIterate (conj c)).comp (C a * X)).natDegree = 4 := by
    rw [natDegree_comp, natDegree_secondIterate, natDegree_C_mul_X a ha]
  have hcomm : (returnPoly (conj c)).comp ((secondIterate (conj c)).comp (C a * X)) =
      ((secondIterate (conj c)).comp (C a * X)).comp (returnPoly c) := by
    calc
      (returnPoly (conj c)).comp ((secondIterate (conj c)).comp (C a * X)) =
          (secondIterate (conj c)).comp ((returnPoly (conj c)).comp (C a * X)) := by
            rw [← comp_assoc, ← secondIterate_returnPoly_commute, comp_assoc]
      _ = (secondIterate (conj c)).comp (C a * returnPoly c) := by rw [hconj]
      _ = ((secondIterate (conj c)).comp (C a * X)).comp (returnPoly c) := by
        simp only [comp_assoc, mul_comp, C_comp, X_comp]
  obtain ⟨b, _, hb⟩ := proportional_return_semiconjugacies c (returnPoly c)
    (secondIterate c) ((secondIterate (conj c)).comp (C a * X))
    (by rw [natDegree_secondIterate]; norm_num)
    (by rw [natDegree_secondIterate, hdeg])
    (secondIterate_returnPoly_commute c).symm hcomm
  exact quartic_scaling_symmetry c a b ha hb

end Submission.Obl.equal_degree_semiconjugacy_rigidity
