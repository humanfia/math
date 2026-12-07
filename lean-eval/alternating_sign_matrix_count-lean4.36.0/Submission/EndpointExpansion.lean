import Submission.EndpointCount

open scoped BigOperators

namespace Submission.Helpers

noncomputable def endpointPolynomial (n : ℕ) : Polynomial ℚ :=
  restrictAt (Fin.last n)
    (generalizedTrianglePolynomialFin (n + 1))
    (Fin.snoc (consecutiveIntRow n) 0)

lemma replaceAt_last_endpoint
    (n : ℕ) (x : ℤ) :
    replaceAt (Fin.last n) x
        (Fin.snoc (consecutiveIntRow n) 0) =
      Fin.snoc (consecutiveIntRow n) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [replaceAt]
  · have hne : j.castSucc ≠ Fin.last n := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    simp [replaceAt, hne]

lemma endpointPolynomial_eval
    (n : ℕ) (x : ℤ) :
    (endpointPolynomial n).eval (x : ℚ) =
      (refinedEndpointValue n x : ℚ) := by
  rw [endpointPolynomial, restrictAt_eval,
    replaceAt_last_endpoint,
    generalizedTrianglePolynomialFin_eval]
  rfl

lemma multichoose_eq_inv_factorial_mul_eval
    (r : ℚ) (k : ℕ) :
    Ring.multichoose r k =
      (k.factorial : ℚ)⁻¹ *
        (ascPochhammer ℚ k).eval r := by
  have h :=
    Ring.factorial_nsmul_multichoose_eq_ascPochhammer r k
  rw [nsmul_eq_mul, Polynomial.ascPochhammer_smeval_eq_eval] at h
  have hfactorial : (k.factorial : ℚ) ≠ 0 := by
    exact_mod_cast Nat.factorial_ne_zero k
  calc
    Ring.multichoose r k =
        (k.factorial : ℚ)⁻¹ *
          ((k.factorial : ℚ) * Ring.multichoose r k) := by
      simp [hfactorial]
    _ = (k.factorial : ℚ)⁻¹ *
          (ascPochhammer ℚ k).eval r := by
      rw [h]

noncomputable def shiftedMultichoosePolynomial
    (n k : ℕ) : Polynomial ℚ :=
  Polynomial.C (k.factorial : ℚ)⁻¹ *
    (ascPochhammer ℚ k).comp
      (Polynomial.X - Polynomial.C (n : ℚ))

lemma shiftedMultichoosePolynomial_eval
    (n k : ℕ) (x : ℚ) :
    (shiftedMultichoosePolynomial n k).eval x =
      Ring.multichoose (x - n) k := by
  rw [shiftedMultichoosePolynomial, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_comp,
    Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C]
  exact (multichoose_eq_inv_factorial_mul_eval (x - n) k).symm

noncomputable def refinedEndpointNewtonPolynomial
    (n : ℕ) : Polynomial ℚ :=
  ∑ k : Fin (n + 1),
    Polynomial.C (topRefinedCount n k : ℚ) *
      shiftedMultichoosePolynomial n k.1

lemma refinedEndpointNewtonPolynomial_eval
    (n : ℕ) (x : ℚ) :
    (refinedEndpointNewtonPolynomial n).eval x =
      ∑ k : Fin (n + 1),
        (topRefinedCount n k : ℚ) *
          Ring.multichoose (x - n) k.1 := by
  rw [refinedEndpointNewtonPolynomial]
  change
    Polynomial.evalRingHom x
        (∑ k : Fin (n + 1),
          Polynomial.C (topRefinedCount n k : ℚ) *
            shiftedMultichoosePolynomial n k.1) = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [map_mul]
  change
    (Polynomial.C (topRefinedCount n k : ℚ)).eval x *
        (shiftedMultichoosePolynomial n k.1).eval x =
      (topRefinedCount n k : ℚ) *
        Ring.multichoose (x - n) k.1
  rw [Polynomial.eval_C, shiftedMultichoosePolynomial_eval]

lemma ring_multichoose_natCast_eq_nat_multichoose
    (N k : ℕ) :
    Ring.multichoose (N : ℚ) k = (Nat.multichoose N k : ℚ) := by
  cases N with
  | zero =>
      cases k with
      | zero => simp
      | succ k =>
          norm_num
  | succ N =>
      rw [ring_multichoose_nat_succ, Nat.multichoose_eq]
      congr 2
      omega

lemma endpointPolynomial_eq_newtonPolynomial (n : ℕ) :
    endpointPolynomial n = refinedEndpointNewtonPolynomial n := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.Infinite.mono ?_
    (Set.infinite_range_of_injective
      (f := fun R : ℕ => ((n + R + 1 : ℕ) : ℚ)) ?_)
  · intro x hx
    rcases hx with ⟨R, rfl⟩
    change
      (endpointPolynomial n).eval
          (((n + R + 1 : ℕ) : ℚ)) =
        (refinedEndpointNewtonPolynomial n).eval
          (((n + R + 1 : ℕ) : ℚ))
    have hcast :
        ((n + R + 1 : ℕ) : ℚ) =
          ((((n + R + 1 : ℕ) : ℕ) : ℤ) : ℚ) := by
      norm_num
    rw [hcast]
    rw [endpointPolynomial_eval,
      refinedEndpointNewtonPolynomial_eval]
    have hcount := refinedEndpointValue_nat_add n R
    have hcountQ :
        (refinedEndpointValue n
            ((n + R + 1 : ℕ) : ℤ) : ℚ) =
          ∑ k : Fin (n + 1),
            (topRefinedCount n k : ℚ) *
              (Nat.multichoose (R + 1) k.1 : ℚ) := by
      exact_mod_cast hcount
    rw [hcountQ]
    apply Finset.sum_congr rfl
    intro k _
    congr 1
    have harg :
        ((((n + R + 1 : ℕ) : ℤ) : ℚ)) - n =
          ((R + 1 : ℕ) : ℚ) := by
      push_cast
      ring
    rw [harg, ring_multichoose_natCast_eq_nat_multichoose]
  · intro a b hab
    change
      ((n + a + 1 : ℕ) : ℚ) =
        ((n + b + 1 : ℕ) : ℚ) at hab
    have habNat : n + a + 1 = n + b + 1 := by
      exact_mod_cast hab
    omega

theorem refinedEndpointExpansion :
    RefinedEndpointExpansion := by
  intro n x
  have hpoly := endpointPolynomial_eq_newtonPolynomial n
  have heval := congrArg
    (fun p : Polynomial ℚ => p.eval (x : ℚ)) hpoly
  rw [endpointPolynomial_eval,
    refinedEndpointNewtonPolynomial_eval] at heval
  exact heval

end Submission.Helpers
