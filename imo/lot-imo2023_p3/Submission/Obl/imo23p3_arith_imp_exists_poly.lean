import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.imo23p3_arith_imp_exists_poly`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.imo23p3_arith_imp_exists_poly`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/imo23p3_arith_imp_exists_poly/`
belong to this obligation.
-/

namespace Submission.Obl.imo23p3_arith_imp_exists_poly

open Polynomial

/-- If `a` is the arithmetic progression `a_{m+1} = a₀ + d·m`, then
`P(X) = ∏_{i=1}^{k} (X + i·d)` satisfies `P(a_n) = a_{n+1}···a_{n+k}`. -/
noncomputable def progPoly (k d : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range k, (Polynomial.X + Polynomial.C (((i : ℤ) + 1) * (d : ℤ)))

theorem progPoly_monic (k d : ℕ) : (progPoly k d).Monic := by
  rw [progPoly]
  exact Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)

theorem progPoly_natDegree (k d : ℕ) : (progPoly k d).natDegree = k := by
  rw [progPoly, Polynomial.natDegree_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_add_C _)]
  rw [Finset.sum_congr rfl (fun x _ => Polynomial.natDegree_X_add_C _)]
  simp

theorem progPoly_degree (k d : ℕ) : (progPoly k d).degree = k := by
  rw [Polynomial.degree_eq_natDegree (progPoly_monic k d).ne_zero, progPoly_natDegree]

/-- A product of polynomials with non-negative coefficients has non-negative
coefficients. -/
theorem coeff_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, ∀ n : ℕ, 0 ≤ (f i).coeff n) :
    ∀ n : ℕ, 0 ≤ (∏ i ∈ s, f i).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro n
      simp only [Finset.prod_empty, Polynomial.coeff_one]
      split_ifs <;> norm_num
  | insert a s ha ih =>
      intro n
      rw [Finset.prod_insert ha, Polynomial.coeff_mul]
      refine Finset.sum_nonneg ?_
      intro x hx
      exact mul_nonneg (h a (Finset.mem_insert_self a s) x.1)
        (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)) x.2)

/-- The linear factor `X + c` has non-negative coefficients when `c ≥ 0`. -/
theorem coeff_X_add_C_nonneg (c : ℤ) (hc : 0 ≤ c) :
    ∀ n : ℕ, 0 ≤ (Polynomial.X + Polynomial.C c : Polynomial ℤ).coeff n := by
  intro n
  rw [Polynomial.coeff_add, Polynomial.coeff_X, Polynomial.coeff_C]
  split_ifs with h1 h2
  · omega
  · positivity
  · simpa using hc
  · positivity

theorem progPoly_coeff_nonneg (k d : ℕ) :
    ∀ n : ℕ, 0 ≤ (progPoly k d).coeff n := by
  rw [progPoly]
  refine coeff_prod_nonneg _ _ ?_
  intro i hi
  apply coeff_X_add_C_nonneg
  have hi0 : (0 : ℤ) ≤ (i : ℤ) := by exact_mod_cast Nat.zero_le i
  have hd0 : (0 : ℤ) ≤ (d : ℤ) := by exact_mod_cast Nat.zero_le d
  nlinarith

/-- Evaluation of `progPoly` on an arithmetic progression. -/
theorem progPoly_eval {k d : ℕ} {a : ℕ+ → ℕ+} {a₀ : ℕ}
    (ha : ∀ m : ℕ, (a ⟨m + 1, Nat.succ_pos m⟩).val = a₀ + d * m) :
    ∀ n : ℕ+, (progPoly k d).eval ((a n : ℕ+) : ℤ) =
      ((∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩ : ℕ+) : ℤ) := by
  intro n
  have hpos : 0 < (n : ℕ) := n.pos
  have hshift : ∀ i ∈ Finset.range k,
      (a ⟨n + i + 1, Nat.succ_pos _⟩).val = (a n).val + (i + 1) * d := by
    intro i hi
    have h1 : (a ⟨n + i + 1, Nat.succ_pos _⟩).val = a₀ + d * (n.val + i) := ha (n.val + i)
    have h2 : (a n).val = a₀ + d * (n.val - 1) := by
      have h := ha (n.val - 1)
      have e : (⟨(n.val - 1) + 1, Nat.succ_pos (n.val - 1)⟩ : ℕ+) = n := by
        apply Subtype.ext
        show (n.val - 1) + 1 = n.val
        omega
      rw [e] at h
      exact h
    rw [h1, h2]
    have hm : n.val + i = (n.val - 1) + (i + 1) := by omega
    rw [hm]
    ring
  have heval : (progPoly k d).eval ((a n : ℕ+) : ℤ)
      = ∏ i ∈ Finset.range k, (((a n).val : ℤ) + ((i : ℤ) + 1) * (d : ℤ)) := by
    rw [progPoly, Polynomial.eval_prod]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  have hprod1 : (∏ i ∈ Finset.range k, (((a n).val : ℤ) + ((i : ℤ) + 1) * (d : ℤ)))
      = ((∏ i ∈ Finset.range k, ((a n).val + (i + 1) * d) : ℕ) : ℤ) := by
    rw [Nat.cast_prod]
    apply Finset.prod_congr rfl
    intro i hi
    push_cast
    ring
  have hprod2 : ((∏ i ∈ Finset.range k, ((a n).val + (i + 1) * d) : ℕ) : ℤ)
      = ((∏ i ∈ Finset.range k, (a ⟨n + i + 1, Nat.succ_pos _⟩).val : ℕ) : ℤ) := by
    congr 1
    apply Finset.prod_congr rfl
    intro i hi
    exact (hshift i hi).symm
  have hprod3 : ((∏ i ∈ Finset.range k, (a ⟨n + i + 1, Nat.succ_pos _⟩).val : ℕ) : ℤ)
      = ((∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩ : ℕ+) : ℤ) := by
    have h := map_prod PNat.coeMonoidHom (fun i => a ⟨n + i + 1, Nat.succ_pos _⟩) (Finset.range k)
    exact (congrArg Nat.cast h).symm
  rw [heval, hprod1, hprod2, hprod3]

end Submission.Obl.imo23p3_arith_imp_exists_poly

theorem Submission.imo23p3_arith_imp_exists_poly : ∀ (k : ℕ) (hk : 2 ≤ k) (a : ℕ+ → ℕ+), a ∈ Imo2023P3.SolutionSet hk → ∃ P : Polynomial ℤ, P.Monic ∧ P.degree = k ∧ (∀ n, n ≤ k → 0 ≤ P.coeff n) ∧ (∀ n : ℕ+, P.eval ((a n) : ℤ) = ∏ i ∈ Finset.range k, a ⟨n + i + 1, Nat.succ_pos _⟩) := by
  intro k hk a ha
  obtain ⟨a₀, d, hd⟩ := ha
  refine ⟨Submission.Obl.imo23p3_arith_imp_exists_poly.progPoly k d,
    Submission.Obl.imo23p3_arith_imp_exists_poly.progPoly_monic k d,
    Submission.Obl.imo23p3_arith_imp_exists_poly.progPoly_degree k d, ?_,
    Submission.Obl.imo23p3_arith_imp_exists_poly.progPoly_eval hd⟩
  intro n hn
  exact Submission.Obl.imo23p3_arith_imp_exists_poly.progPoly_coeff_nonneg k d n
