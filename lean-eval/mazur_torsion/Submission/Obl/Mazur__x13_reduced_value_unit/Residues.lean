import Submission.Obl.Mazur__x13_reduced_value_unit.PolynomialData
namespace Submission.Obl.Mazur__x13_reduced_value_unit
open Polynomial Submission.Lib.LevelThirteenDescent
noncomputable section
private theorem no_cubic_root {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K]
    {x : K} {P : (ZMod p)[X]} (hP : Irreducible P) (hdeg : P.natDegree = 3)
    (hroot : aeval x P = 0) (U : ℤ[X]) (hu : U.IsPrimitive) (hd : U.natDegree ≤ 2) :
    aeval x U ≠ 0 := by
  let Q := U.map (algebraMap ℤ (ZMod p))
  have hn : Q ≠ 0 := primitive_mod_ne hu p Fact.out
  rcases hP.isCoprime_or_dvd Q with hc | h
  · intro he
    have hQ : aeval x Q = 0 := by dsimp only [Q]; rw [aeval_map_algebraMap, he]
    exact (show ¬ IsCoprime (0 : K) 0 from not_isCoprime_zero_zero) (by simpa [hroot, hQ] using hc.map (aeval x).toRingHom)
  · have := natDegree_le_of_dvd h hn
    have : Q.natDegree ≤ 2 := natDegree_map_le.trans hd
    omega
theorem no_root_at_two {K : Type*} [Field K] [CharP K 2] (x : K)
    (hr : aeval x curveZ = 0) (U : ℤ[X]) (hu : U.IsPrimitive) (hd : U.natDegree ≤ 2) :
    aeval x U ≠ 0 := by
  let := ZMod.algebra K 2
  let P : (ZMod 2)[X] := X^3 + X^2 + 1
  have hdeg : P.natDegree = 3 := by dsimp [P]; compute_degree!
  have hirr : Irreducible P := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg])
    intro a
    simpa only [P, IsRoot.def, eval_add, eval_pow, eval_X, eval_one] using
      (by decide : ∀ y : ZMod 2, y^3+y^2+1 ≠ 0) a
  apply no_cubic_root hirr hdeg _ U hu hd
  have h2 : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hs : (x^3+x^2+1)^2 = 0 := by
    simp only [curveZ, map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one] at hr
    linear_combination hr - (2*x^2+2*x)*h2
  simpa [P] using (pow_eq_zero_iff (n := 2) (by decide)).mp hs
theorem root_at_thirteen {K : Type*} [Field K] [CharP K 13] (x : K)
    (hr : aeval x curveZ = 0) (U : ℤ[X]) (hu : U.IsPrimitive) (hd : U.natDegree ≤ 2)
    (hx : aeval x U = 0) : x = 3 := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let := ZMod.algebra K 13
  let P : (ZMod 13)[X] := X^3 - 2*X^2 - 5*X - 1
  have hdeg : P.natDegree = 3 := by dsimp [P]; compute_degree!
  have hirr : Irreducible P := by
    apply irreducible_of_degree_le_three_of_not_isRoot (by simp [hdeg])
    intro a
    simpa only [P, IsRoot.def, eval_sub, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] using
      (by decide : ∀ y : ZMod 13, y^3-2*y^2-5*y-1 ≠ 0) a
  have h13 : (13 : K) = 0 := CharP.cast_eq_zero K 13
  have hprod : (x-3)^3 * (x^3-2*x^2-5*x-1) = 0 := by
    simp only [curveZ, map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one] at hr
    linear_combination hr + (2+8*x-6*x^2-3*x^3+3*x^4-x^5)*h13
  rcases mul_eq_zero.mp hprod with h | h
  · simpa [sub_eq_zero] using h
  · exact (no_cubic_root hirr hdeg (by simpa [P, map_ofNat] using h) U hu hd hx).elim
/-- A nonzero linear polynomial has the same root over every extension
of the prime field in which it vanishes. -/
theorem linear_residue {p : ℕ} [Fact p.Prime] (V : ℤ[X]) (hd : V.natDegree ≤ 1)
    (hn : V.map (Int.castRingHom (ZMod p)) ≠ 0) :
    ∃ a : ZMod p, ∀ {K : Type} [Field K] [Algebra (ZMod p) K] (x : K),
      aeval x V = 0 → x = algebraMap (ZMod p) K a := by
  let L := V.map (algebraMap ℤ (ZMod p))
  let a := L.coeff 1
  let b := L.coeff 0
  have hL : L = C a * X + C b := eq_X_add_C_of_natDegree_le_one (natDegree_map_le.trans hd)
  refine ⟨-b/a, ?_⟩
  intro K _ _ x hx
  have he : aeval x L = 0 := by dsimp only [L]; rw [aeval_map_algebraMap, hx]
  rw [hL, map_add, map_mul, aeval_C, aeval_X, aeval_C] at he
  have ha : a ≠ 0 := by
    rintro ha
    have hb : b = 0 := (algebraMap (ZMod p) K).injective (by simpa [ha] using he)
    exact hn (by change L = 0; simp [hL,ha,hb])
  rw [map_div₀, map_neg, eq_div_iff (by simpa only [map_zero] using (algebraMap (ZMod p) K).injective.ne ha)]
  linear_combination he
theorem ordinate_zero {K : Type*} [Field K] (x : K) {U V W : ℤ[X]} {D : ℕ}
    (he : C (D : ℤ)^2*curveZ - V^2 = U*W)
    (hf : aeval x curveZ = 0) (hu : aeval x U = 0) : aeval x V = 0 := by
  have h := congrArg (aeval x) he
  simpa [hf, hu] using h
/-- Resultant certificate for the only possible residual characteristics of a
multiple root. The integer 104 is 8 times 13. -/
theorem common_prime_characteristic {K : Type*} [Field K] (x : K) {U V W : ℤ[X]} {D : ℕ}
    (he : C (D : ℤ)^2*curveZ - V^2 = U*W)
    (hf : aeval x curveZ = 0) (hu : aeval x U = 0) (hw : aeval x W = 0) :
    (D : K) = 0 ∨ (104 : K) = 0 := by
  by_cases hD : (D : K) = 0
  · exact Or.inl hD
  right
  have hv := ordinate_zero x he hf hu
  have h' := congrArg (aeval x) (congrArg derivative he)
  simp [derivative_mul, derivative_pow, hD, hu, hw, hv, map_ofNat] at h'
  simp only [curveZ, map_add, map_mul, map_pow, map_ofNat, aeval_X, map_one] at hf
  simp [curveZ, derivative_add, derivative_pow, derivative_mul, map_ofNat] at h'
  linear_combination (548+252*x+54*x^2+416*x^3+300*x^4)*hf -
    (111+278*x+87*x^2+21*x^3+86*x^4+50*x^5)*h'
end
end Submission.Obl.Mazur__x13_reduced_value_unit
