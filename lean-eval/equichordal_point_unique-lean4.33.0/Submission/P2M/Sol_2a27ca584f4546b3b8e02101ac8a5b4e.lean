import Submission.P2M.Context_d1a3c974df794695a83b24990987b57a
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic
                                                
                     

open Polynomial

private theorem factor_degree_zero (u v : ℂ[X]) (c : ℂ) (n : ℕ)
    (hc : c ≠ 0) (h : u * v = C c * X ^ n) (hu : u.eval 0 ≠ 0) :
    u.natDegree = 0 := by
  by_contra hd
  have hdeg : u.degree ≠ 0 := by
    intro hh
    exact hd (natDegree_eq_zero_iff_degree_le_zero.mpr hh.le)
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root u hdeg
  have he := congrArg (Polynomial.eval z) h
  simp only [eval_mul, eval_C, eval_pow, eval_X, IsRoot.def.mp hz, zero_mul] at he
  have hz0 : z = 0 := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp he.symm).resolve_left hc)
  subst z
  exact hu hz

private theorem factor_degree_difference (u v : ℂ[X]) (c : ℂ) (n : ℕ)
    (hc : c ≠ 0) (hn : 0 < n) (h : u * v = C c * X ^ n)
    (hu : u.eval 0 ≠ 0) : (v - u).natDegree = n := by
  have hright : C c * (X : ℂ[X]) ^ n ≠ 0 :=
    mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero)
  have huv : u * v ≠ 0 := h.trans_ne hright
  have hdu := factor_degree_zero u v c n hc h hu
  have hdv : v.natDegree = n := by
    have hh := congrArg Polynomial.natDegree h
    rw [natDegree_mul (mul_ne_zero_iff.mp huv).1 (mul_ne_zero_iff.mp huv).2,
      hdu, zero_add, natDegree_C_mul_X_pow n c hc] at hh
    exact hh
  rw [natDegree_sub_eq_left_of_natDegree_lt (by omega : u.natDegree < v.natDegree), hdv]

theorem _root_.P2M_Sol_2a27ca584f4546b3b8e02101ac8a5b4e.solution (p q : ℂ[X]) (c : ℂ) (n : ℕ)
    (hc : c ≠ 0) (hn : 0 < n) (hp : p.eval 0 ≠ 0)
    (heq : q ^ 2 = p ^ 2 + C c * X ^ n) : p.natDegree = n := by
  have hfac : (q - p) * (q + p) = C c * X ^ n := by
    linear_combination heq
  have hdiff : ((q + p) - (q - p)).natDegree = p.natDegree := by
    have hform : (q + p) - (q - p) = C (2 : ℂ) * p := by
      rw [C_ofNat]
      ring
    rw [hform, natDegree_C_mul (by norm_num : (2 : ℂ) ≠ 0)]
  by_cases hm : (q - p).eval 0 ≠ 0
  · rw [← hdiff]
    exact factor_degree_difference (q - p) (q + p) c n hc hn hfac hm
  · have hp' : (q + p).eval 0 ≠ 0 := by
      simp only [not_not, eval_sub] at hm
      simp only [eval_add]
      intro hh
      apply hp
      linear_combination (hh - hm) / 2
    have hh := factor_degree_difference (q + p) (q - p) c n hc hn
      (by simpa only [mul_comm] using hfac) hp'
    rw [← natDegree_neg, neg_sub, hdiff] at hh
    exact hh

