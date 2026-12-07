import Submission.Lib.PrimeModularPolynomial
namespace Submission.Lib.PrimeModularDiscriminant
open Polynomial Submission.Lib.PrimeModularPolynomial
open scoped Polynomial
noncomputable section
/-- The resultant of the integral modular polynomial and its X-derivative. -/
def orbitResultant (p : ℕ) [Fact p.Prime] : Polynomial ℤ :=
  (phi p).resultant (phi p).derivative (p+1) p
theorem eval_derivative_linear_factors {K I : Type*} [Field K] [DecidableEq I]
    (s : Finset I) (a : I → K) {i : I} (hi : i ∈ s) :
    (∏ k ∈ s, (X - C (a k))).derivative.eval (a i) =
      ∏ k ∈ s.erase i, (a i - a k) := by
  rw [← s.mul_prod_erase (fun k => X-C (a k)) hi, derivative_mul]
  simp [eval_prod]
theorem resultant_linear_factors {K I : Type*} [Field K] [Fintype I] (a : I → K) (d : ℕ)
    (hd : (∏ i, (X - C (a i))).derivative.natDegree ≤ d) :
    (∏ i, (X-C (a i))).resultant (∏ i, (X-C (a i))).derivative (Fintype.card I) d =
      ∏ i, (∏ k, (X-C (a k))).derivative.eval (a i) := by
  have hdeg := natDegree_finsetProd_X_sub_C_eq_card Finset.univ a
  rw [← Finset.card_univ, ← hdeg, resultant_prod_left]
  · simp [resultant_X_sub_C_left _ _ _ hd]
  · simp
  · exact hd
theorem eval_orbitResultant (p : ℕ) [Fact p.Prime] (τ : UpperHalfPlane) :
    (orbitResultant p).eval₂ (Int.castRingHom ℂ) (j τ) =
      (∏ b : ZMod p, (f p none τ - f p (some b) τ)) *
      ∏ b : ZMod p, ((f p (some b) τ - f p none τ) *
        ∏ c ∈ Finset.univ.erase b, (f p (some b) τ - f p (some c) τ)) := by
  classical
  let u := f p none τ
  let a (b : ZMod p) := f p (some b) τ
  let G : Polynomial ℂ := ∏ b, (X - C (a b))
  have hfac : orbitPoly p τ = (X-C u)*G := Fintype.prod_option _
  have hdeg : (orbitPoly p τ).derivative.natDegree ≤ p := by
    refine (natDegree_derivative_le _).trans ?_
    rw [orbitPoly, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_option, ZMod.card]
    omega
  have hr := resultant_linear_factors (fun i => f p i τ) p hdeg
  change (orbitPoly p τ).resultant (orbitPoly p τ).derivative _ p =
    ∏ i, (orbitPoly p τ).derivative.eval (f p i τ) at hr
  have hsp := specialize_phi p τ
  change (phi p).map (eval₂RingHom (Int.castRingHom ℂ) (j τ)) = orbitPoly p τ at hsp
  change (eval₂RingHom _ (j τ)) (orbitResultant p) = _
  rw [orbitResultant, ← resultant_map_map, ← derivative_map, hsp]
  rw [Fintype.card_option, ZMod.card] at hr
  rw [hr, Fintype.prod_option, hfac, derivative_mul]
  have ha (b : ZMod p) : G.eval (a b) = 0 := by
    dsimp only [G]
    rw [eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ b) (by simp)
  change _ = (∏ b, (u - a b)) * ∏ b, ((a b - u) * _)
  congr 1
  · simp [u, G, eval_prod]
  · apply Finset.prod_congr rfl
    intro b _
    change (derivative (X-C u) * G + (X-C u)*derivative G).eval (a b) = _
    simp only [eval_add, eval_mul, ha, mul_zero, zero_add, eval_sub, eval_X, eval_C]
    dsimp only [G]
    rw [eval_derivative_linear_factors _ _ (Finset.mem_univ b)]
/-- The leading coefficient of j((τ+b)/p) in the parameter exp(2πiτ/p). -/
def branchRoot {p : ℕ} (b : ZMod p) : ℂ := (zetaM p)⁻¹ ^ b.val
private theorem primitive_inv_zeta (p : ℕ) [NeZero p] : IsPrimitiveRoot (zetaM p)⁻¹ p :=
  (Complex.isPrimitiveRoot_exp p (NeZero.ne p)).inv
theorem norm_branchRoot {p : ℕ} [NeZero p] (b : ZMod p) : ‖branchRoot b‖ = 1 := by
  simp [branchRoot, zetaM, Complex.norm_exp]
theorem branchRoot_factorization (p : ℕ) [NeZero p] :
    ∏ b : ZMod p, (X - C (branchRoot b)) = X^p - 1 := by
  classical
  have hp := NeZero.pos p
  have hz := primitive_inv_zeta p
  rw [X_pow_sub_one_eq_prod hp hz]
  apply Finset.prod_bij (fun b _ => branchRoot b)
  · intro b _
    apply (mem_nthRootsFinset hp 1).mpr
    rw [branchRoot, ← pow_mul, mul_comm, pow_mul, hz.pow_eq_one, one_pow]
  · intro a _ b _ he
    exact ZMod.val_injective p (hz.pow_inj (ZMod.val_lt a) (ZMod.val_lt b) he)
  · intro x hx
    obtain ⟨k,hk,hx⟩ := hz.eq_pow_of_pow_eq_one ((mem_nthRootsFinset hp 1).mp hx)
    exact ⟨k, Finset.mem_univ _, by simpa [branchRoot, ZMod.val_natCast_of_lt hk] using hx⟩
  · intros
    rfl
theorem norm_prod_branchRoot_sub {p : ℕ} [NeZero p] (b : ZMod p) :
    ‖∏ c ∈ Finset.univ.erase b, (branchRoot b - branchRoot c)‖ = p := by
  rw [← eval_derivative_linear_factors _ _ (Finset.mem_univ b), branchRoot_factorization]
  simp [norm_branchRoot, derivative_X_pow]
end
end Submission.Lib.PrimeModularDiscriminant
