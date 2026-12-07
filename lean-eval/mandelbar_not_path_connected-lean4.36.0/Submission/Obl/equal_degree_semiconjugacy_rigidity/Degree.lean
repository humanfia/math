import Submission.Port.RealIrreducible
import Mathlib

open Polynomial

namespace Submission.Obl.equal_degree_semiconjugacy_rigidity

lemma degree_pow_sub (p q : ℂ[X]) (n : ℕ) (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : p.natDegree = q.natDegree) (hl : p.leadingCoeff = q.leadingCoeff)
    (hne : p ≠ q) :
    (p ^ (n + 1) - q ^ (n + 1)).natDegree = n * p.natDegree + (p - q).natDegree := by
  let S : ℂ[X] := ∑ i ∈ Finset.range (n + 1), p ^ i * q ^ (n - i)
  have hterm (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (p ^ i * q ^ (n - i)).natDegree = n * p.natDegree := by
    rw [natDegree_mul (pow_ne_zero _ hp) (pow_ne_zero _ hq), natDegree_pow,
      natDegree_pow, ← hd, ← Nat.add_mul]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  have hcoeff (i : ℕ) (hi : i ∈ Finset.range (n + 1)) :
      (p ^ i * q ^ (n - i)).coeff (n * p.natDegree) = p.leadingCoeff ^ n := by
    rw [← hterm i hi, coeff_natDegree, leadingCoeff_mul, leadingCoeff_pow,
      leadingCoeff_pow, ← hl, ← pow_add]
    congr 1
    have := Finset.mem_range.mp hi
    omega
  have hSc : S.coeff (n * p.natDegree) = (n + 1 : ℂ) * p.leadingCoeff ^ n := by
    simp only [S, finsetSum_coeff]
    rw [Finset.sum_congr rfl hcoeff]
    simp
  have hSc0 : S.coeff (n * p.natDegree) ≠ 0 := by
    rw [hSc]
    exact mul_ne_zero (by exact_mod_cast Nat.succ_ne_zero n)
      (pow_ne_zero _ (leadingCoeff_ne_zero.mpr hp))
  have hS : S.natDegree = n * p.natDegree :=
    natDegree_eq_of_le_of_coeff_ne_zero
      (natDegree_sum_le_of_forall_le _ _ (fun i hi => (hterm i hi).le)) hSc0
  have hS0 : S ≠ 0 := by
    intro h
    simp [h] at hSc0
  have hprod : S * (p - q) = p ^ (n + 1) - q ^ (n + 1) := by
    simpa [S] using geom_sum₂_mul p q (n + 1)
  rw [← hprod, natDegree_mul hS0 (sub_ne_zero.mpr hne), hS]

lemma eq_of_degree_bounds (p q P : ℂ[X]) (n : ℕ)
    (hm : 0 < p.natDegree) (hd : p.natDegree = q.natDegree)
    (hl : p.leadingCoeff = q.leadingCoeff) (hP : P.natDegree = n + 2)
    (hp : (p.comp P - p ^ (n + 2)).natDegree ≤ n * p.natDegree)
    (hq : (q.comp P - q ^ (n + 2)).natDegree ≤ n * p.natDegree) : p = q := by
  by_contra hne
  have hp0 : p ≠ 0 := ne_zero_of_natDegree_gt hm
  have hq0 : q ≠ 0 := ne_zero_of_natDegree_gt (hd ▸ hm)
  have hr : (p - q).natDegree < p.natDegree := by
    apply (natDegree_lt_iff_degree_lt (sub_ne_zero.mpr hne)).mpr
    rw [← degree_eq_natDegree hp0]
    exact degree_sub_lt_left
      (by rw [degree_eq_natDegree hp0, degree_eq_natDegree hq0, hd]) hp0 hl
  have hsmall :
      ((p.comp P - p ^ (n + 2)) - (q.comp P - q ^ (n + 2))).natDegree ≤
        n * p.natDegree := (natDegree_sub_le _ _).trans (max_le hp hq)
  have heq : p ^ (n + 2) - q ^ (n + 2) =
      (p - q).comp P - ((p.comp P - p ^ (n + 2)) - (q.comp P - q ^ (n + 2))) := by
    rw [sub_comp]
    ring
  have hbound := natDegree_sub_le ((p - q).comp P)
    ((p.comp P - p ^ (n + 2)) - (q.comp P - q ^ (n + 2)))
  rw [← heq, degree_pow_sub p q (n + 1) hp0 hq0 hd hl hne, natDegree_comp, hP] at hbound
  have hmul : (n + 1) * (p - q).natDegree < (n + 1) * p.natDegree :=
    Nat.mul_lt_mul_of_pos_left hr (by omega)
  have hleft : (p - q).natDegree * (n + 2) <
      (n + 1) * p.natDegree + (p - q).natDegree := by nlinarith
  have hright : n * p.natDegree <
      (n + 1) * p.natDegree + (p - q).natDegree := by nlinarith
  exact (not_lt_of_ge hbound) (max_lt hleft (lt_of_le_of_lt hsmall hright))

/-- Equal-degree semiconjugacies to monic centered polynomials are proportional. -/
lemma proportional_semiconjugacies (F G P Q₁ Q₂ : ℂ[X]) (n : ℕ)
    (hF : F.Monic) (hG : G.Monic)
    (hFd : F.natDegree = n + 2) (hGd : G.natDegree = n + 2)
    (hFr : (F - X ^ (n + 2)).natDegree ≤ n)
    (hGr : (G - X ^ (n + 2)).natDegree ≤ n)
    (hm : 0 < Q₁.natDegree) (hd : Q₁.natDegree = Q₂.natDegree)
    (h₁ : F.comp Q₁ = Q₁.comp P) (h₂ : G.comp Q₂ = Q₂.comp P) :
    ∃ a : ℂ, a ≠ 0 ∧ Q₂ = C a * Q₁ := by
  have hQ₁ : Q₁ ≠ 0 := ne_zero_of_natDegree_gt hm
  have hQ₂ : Q₂ ≠ 0 := ne_zero_of_natDegree_gt (hd ▸ hm)
  have hc₁ : Q₁.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ₁
  have hc₂ : Q₂.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hQ₂
  have hP : P.natDegree = n + 2 := by
    have he := congrArg natDegree h₁
    rw [natDegree_comp, natDegree_comp, hFd, Nat.mul_comm] at he
    exact (Nat.eq_of_mul_eq_mul_left hm he).symm
  have hc₁eq : Q₁.leadingCoeff ^ (n + 2) =
      Q₁.leadingCoeff * P.leadingCoeff ^ Q₁.natDegree := by
    have he := congrArg leadingCoeff h₁
    simpa [leadingCoeff_comp (ne_of_gt hm), leadingCoeff_comp (show P.natDegree ≠ 0 by omega),
      hF.leadingCoeff, hFd] using he
  have hc₂eq : Q₂.leadingCoeff ^ (n + 2) =
      Q₂.leadingCoeff * P.leadingCoeff ^ Q₁.natDegree := by
    have he := congrArg leadingCoeff h₂
    simpa [leadingCoeff_comp (show Q₂.natDegree ≠ 0 by omega),
      leadingCoeff_comp (show P.natDegree ≠ 0 by omega), hG.leadingCoeff, hGd, ← hd] using he
  let a := Q₂.leadingCoeff / Q₁.leadingCoeff
  have ha : a ≠ 0 := div_ne_zero hc₂ hc₁
  have hapow : a ^ (n + 2) = a := by
    dsimp [a]
    rw [div_pow, div_eq_div_iff (pow_ne_zero _ hc₁) hc₁, hc₁eq, hc₂eq]
    ring
  refine ⟨a, ha, ?_⟩
  have hSdeg : (C a * Q₁).natDegree = Q₁.natDegree := natDegree_C_mul ha
  have hSlc : (C a * Q₁).leadingCoeff = Q₂.leadingCoeff := by
    rw [leadingCoeff_mul, leadingCoeff_C]
    exact div_mul_cancel₀ _ hc₁
  have hsmall₁ : ((C a * Q₁).comp P - (C a * Q₁) ^ (n + 2)).natDegree ≤
      n * Q₂.natDegree := by
    have heq : (C a * Q₁).comp P - (C a * Q₁) ^ (n + 2) =
        C a * (F - X ^ (n + 2)).comp Q₁ := by
      simp only [mul_comp, C_comp, mul_pow, ← map_pow, hapow, sub_comp, pow_comp, X_comp]
      rw [← h₁]
      ring
    rw [heq, natDegree_C_mul ha, natDegree_comp, ← hd]
    exact Nat.mul_le_mul_right _ hFr
  have hsmall₂ : (Q₂.comp P - Q₂ ^ (n + 2)).natDegree ≤ n * Q₂.natDegree := by
    have heq : Q₂.comp P - Q₂ ^ (n + 2) = (G - X ^ (n + 2)).comp Q₂ := by
      rw [sub_comp, pow_comp, X_comp, h₂]
    rw [heq, natDegree_comp]
    exact Nat.mul_le_mul_right _ hGr
  exact eq_of_degree_bounds Q₂ (C a * Q₁) P n (hd ▸ hm)
    (hSdeg.trans hd).symm hSlc.symm hP hsmall₂ hsmall₁

end Submission.Obl.equal_degree_semiconjugacy_rigidity
