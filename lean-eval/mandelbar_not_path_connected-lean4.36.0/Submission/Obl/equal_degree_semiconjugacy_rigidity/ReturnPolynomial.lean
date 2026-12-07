import Submission.Port.RealIrreducible
import Submission.Obl.equal_degree_semiconjugacy_rigidity.Degree
import Submission.Seed.Mandelbar.SecondIterate
-- v4.36 port: heartbeats
set_option maxHeartbeats 4000000

set_option maxRecDepth 4096

open Polynomial
open scoped ComplexConjugate

namespace Submission.Obl.equal_degree_semiconjugacy_rigidity

open Submission.Seed.Mandelbar

noncomputable def returnPoly (c : ℂ) : ℂ[X] := (secondIterate c).comp^[5] X

lemma natDegree_returnPoly (c : ℂ) : (returnPoly c).natDegree = 1024 := by
  rw [returnPoly, natDegree_iterate_comp, natDegree_secondIterate, natDegree_X]
  norm_num

lemma monic_iterate_comp (A : ℂ[X]) (hA : A.Monic) (hAd : 0 < A.natDegree) (n : ℕ) :
    (A.comp^[n] X).Monic := by
  induction n with
  | zero => exact monic_X
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    apply hA.comp ih
    simp only [natDegree_iterate_comp, natDegree_X, mul_one]
    exact pow_ne_zero _ (ne_of_gt hAd)

lemma monic_returnPoly (c : ℂ) : (returnPoly c).Monic := by
  exact monic_iterate_comp _ (monic_secondIterate c)
    (by rw [natDegree_secondIterate]; norm_num) 5

lemma even_secondIterate (c : ℂ) : (secondIterate c).comp (-X) = secondIterate c := by
  simp [secondIterate]

lemma even_iterate_comp (A : ℂ[X]) (he : A.comp (-X) = A) (n : ℕ) :
    (A.comp^[n + 1] X).comp (-X) = A.comp^[n + 1] X := by
  induction n with
  | zero => simpa using he
  | succ n ih =>
    rw [Function.iterate_succ_apply', comp_assoc, ih]

lemma next_coeff_returnPoly (c : ℂ) : (returnPoly c).coeff 1023 = 0 := by
  have he := even_iterate_comp _ (even_secondIterate c) 4
  change (returnPoly c).comp (-X) = returnPoly c at he
  have hneg : (-X : ℂ[X]) = C (-1) * X := by simp
  have hc := congrArg (fun p : ℂ[X] => p.coeff 1023) he
  rw [hneg, comp_C_mul_X_coeff] at hc
  norm_num at hc
  linear_combination -hc / 2

lemma centered_remainder (F : ℂ[X]) (n : ℕ) (hm : F.Monic)
    (hd : F.natDegree = n + 2) (hc : F.coeff (n + 1) = 0) :
    (F - X ^ (n + 2)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro k hk
  rw [coeff_sub]
  by_cases hkn : k = n + 1
  · subst k
    rw [hc]
    simp
  by_cases hkd : k = n + 2
  · subst k
    rw [← hd, coeff_natDegree, hm.leadingCoeff]
    simp
  have hkdeg : F.natDegree < k := by omega
  rw [coeff_eq_zero_of_natDegree_lt hkdeg]
  simp [coeff_X_pow, hkd]

lemma remainder_returnPoly (c : ℂ) :
    (returnPoly c - X ^ 1024).natDegree ≤ 1022 := by
  have h := centered_remainder (returnPoly c) 1022 (monic_returnPoly c)
    (natDegree_returnPoly c) (next_coeff_returnPoly c)
  norm_num only [Nat.reduceAdd] at h
  exact h

lemma eval_returnPoly (c w : ℂ) :
    (returnPoly c).eval w = (LeanEval.ComplexAnalysis.Tantibar c)^[10] w := by
  rw [returnPoly, iterate_comp_eval, eval_X, show (10 : ℕ) = 2 * 5 from rfl, iterate_two_mul]

lemma comp_iterate_commute (A : ℂ[X]) (n : ℕ) :
    A.comp (A.comp^[n] X) = (A.comp^[n] X).comp A := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', comp_assoc, ← ih]

lemma secondIterate_returnPoly_commute (c : ℂ) :
    (secondIterate c).comp (returnPoly c) = (returnPoly c).comp (secondIterate c) :=
  comp_iterate_commute _ 5

lemma cancel_comp_right {U V Q : ℂ[X]} (hQ : 0 < Q.natDegree)
    (h : U.comp Q = V.comp Q) : U = V := by
  have hz : (U - V).comp Q = 0 := by rw [sub_comp, h, sub_self]
  rcases comp_eq_zero_iff.mp hz with he | ⟨_, he⟩
  · exact sub_eq_zero.mp he
  · have hh := congrArg natDegree he
    simp at hh
    omega

lemma scalar_conjugacy {F G P Q₁ Q₂ : ℂ[X]} {a : ℂ}
    (hm : 0 < Q₁.natDegree) (h₁ : F.comp Q₁ = Q₁.comp P)
    (h₂ : G.comp Q₂ = Q₂.comp P) (hQ : Q₂ = C a * Q₁) :
    G.comp (C a * X) = C a * F := by
  apply cancel_comp_right hm
  calc
    (G.comp (C a * X)).comp Q₁ = G.comp Q₂ := by
      rw [comp_assoc, mul_comp, C_comp, X_comp, hQ]
    _ = Q₂.comp P := h₂
    _ = C a * Q₁.comp P := by rw [hQ, mul_comp, C_comp]
    _ = (C a * F).comp Q₁ := by rw [mul_comp, C_comp, h₁]

lemma conjugate_commutes (F G B : ℂ[X]) (a : ℂ) (ha : a ≠ 0)
    (hc : G.comp (C a * X) = C a * F) (hcomm : B.comp G = G.comp B) :
    let R := C a⁻¹ * B.comp (C a * X)
    R.comp F = F.comp R := by
  intro R
  have hR : C a * R = B.comp (C a * X) := by
    dsimp [R]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ ha, map_one, one_mul]
  apply mul_left_cancel₀ (show (C a : ℂ[X]) ≠ 0 from C_ne_zero.mpr ha)
  calc
    C a * R.comp F = (C a * R).comp F := by simp
    _ = (B.comp (C a * X)).comp F := by rw [hR]
    _ = B.comp (C a * F) := by simp only [comp_assoc, mul_comp, C_comp, X_comp]
    _ = B.comp (G.comp (C a * X)) := by rw [hc]
    _ = G.comp (B.comp (C a * X)) := by rw [← comp_assoc, hcomm, comp_assoc]
    _ = G.comp (C a * R) := by rw [hR]
    _ = (G.comp (C a * X)).comp R := by simp only [comp_assoc, mul_comp, C_comp, X_comp]
    _ = (C a * F).comp R := by rw [hc]
    _ = C a * F.comp R := by simp

end Submission.Obl.equal_degree_semiconjugacy_rigidity
