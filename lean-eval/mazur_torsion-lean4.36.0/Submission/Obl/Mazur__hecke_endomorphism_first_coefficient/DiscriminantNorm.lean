import Submission.Lib.PrimeModularPolynomial
/-! Adapted from: here:o037
The multiplicative norm of the discriminant on the prime Hecke branches. -/
namespace Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
open UpperHalfPlane ModularForm Polynomial
open Submission.Lib.PrimeModularPolynomial
open scoped MatrixGroups
noncomputable section
private theorem prod_linear_primitive {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (x : ℂ) : (∏ b : ZMod p, (x - ζ^b.val)) = x^p - 1 := by
  classical
  have e := congrArg (Polynomial.eval x) (X_pow_sub_one_eq_prod (NeZero.pos p) hζ)
  simp only [eval_sub, eval_pow, eval_X, eval_one, eval_prod, eval_C] at e
  rw [e]
  apply Finset.prod_bij (fun b _ => ζ ^ b.val)
  · intro b _
    apply (mem_nthRootsFinset (NeZero.pos p) 1).mpr
    rw [← pow_mul, mul_comm, pow_mul, hζ.pow_eq_one, one_pow]
  · intro a _ b _ he
    exact ZMod.val_injective p (hζ.pow_inj a.val_lt b.val_lt he)
  · intro a ha
    obtain ⟨k, hk, h⟩ := hζ.eq_pow_of_pow_eq_one ((mem_nthRootsFinset (NeZero.pos p) 1).mp ha)
    exact ⟨k, Finset.mem_univ _, by simpa only [ZMod.val_natCast_of_lt hk] using h⟩
  · intros; rfl
private theorem prod_one_sub_primitive {p : ℕ} [NeZero p] {ζ : ℂ} (hζ : IsPrimitiveRoot ζ p)
    (x : ℂ) : (∏ b : ZMod p, (1 - ζ^b.val * x)) = 1 - x^p := by
  by_cases hx : x = 0
  · simp [hx, NeZero.ne p]
  have e (b : ZMod p) : 1 - ζ^b.val*x = (x⁻¹ - ζ^b.val)*x := by
    rw [sub_mul, inv_mul_cancel₀ hx]
  simp_rw [e]
  rw [Finset.prod_mul_distrib, prod_linear_primitive hζ, Finset.prod_const,
    Finset.card_univ, ZMod.card, sub_mul, ← mul_pow, inv_mul_cancel₀ hx, one_pow, one_mul]
private def eulerProduct (w : ℂ) := ∏' n : ℕ, (1 - w^(n+1))
private theorem hasProd_multiples {p : ℕ} (hp : 0 < p) {w : ℂ} (hw : ‖w^p‖ < 1) :
    HasProd (fun n : ℕ => if p ∣ n+1 then 1 - w^(n+1) else 1) (eulerProduct (w^p)) := by
  let e (k : ℕ) := p*(k+1)-1
  have he (k : ℕ) : e k + 1 = p*(k+1) := Nat.sub_add_cancel (Nat.mul_pos hp (Nat.succ_pos k))
  have hi : Function.Injective e := by
    intro k l h
    have := (he k).symm.trans ((congrArg (· + 1) h).trans (he l))
    exact Nat.succ.inj (Nat.eq_of_mul_eq_mul_left hp this)
  apply (hi.hasProd_iff ?_).mp
  · apply (multipliable_one_sub_pow hw).hasProd.congr_fun
    intro k
    simp only [Function.comp_apply, he, dvd_mul_right, ite_true, pow_mul]
  · intro n hn
    refine ite_eq_right fun ⟨j,hj⟩ => ?_
    cases j with
    | zero => simp at hj
    | succ k => exact hn ⟨k, by dsimp [e]; omega⟩
/-- On the disk with coordinate w, the product of the unit parts of η on all p+1
neighbors equals the (p+1)-st power of its unit part at w^p. -/
private theorem eulerProduct_neighbors {p : ℕ} [Fact p.Prime] (w : ℂ) (hw : ‖w‖ < 1) :
    (∏ b : ZMod p, eulerProduct (zetaM p ^ b.val * w)) * eulerProduct ((w^p)^p) =
      eulerProduct (w^p) ^ (p+1) := by
  have hp := (Fact.out : p.Prime)
  have hz : IsPrimitiveRoot (zetaM p) p := Complex.isPrimitiveRoot_exp p hp.ne_zero
  have hn (v : ℂ) (h : ‖v‖ < 1) : ‖v^p‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ (norm_nonneg _) h hp.ne_zero
  have hb (b : ZMod p) := multipliable_one_sub_pow (q := zetaM p^b.val * w)
    (by simpa only [norm_mul, norm_pow, norm_zetaM_eq_one, one_pow, one_mul] using hw)
  have hl := (hasProd_prod (s := Finset.univ) (fun b _ => (hb b).hasProd)).mul
    (hasProd_multiples hp.pos (hn _ (hn _ hw)))
  have hr := (multipliable_one_sub_pow (hn _ hw)).hasProd.mul
    ((hasProd_multiples hp.pos (hn _ hw)).pow p)
  rw [pow_succ', eulerProduct]
  apply hl.unique
  apply hr.congr_fun
  intro n
  let m := n + 1
  have pow_side (b : ZMod p) :
      (zetaM p ^ b.val * w)^m = (zetaM p ^ m)^b.val * w^m := by
    rw [mul_pow, ← pow_mul, ← pow_mul, Nat.mul_comm]
  change (∏ b : ZMod p, (1 - (zetaM p^b.val*w)^m)) *
    (if p ∣ m then 1 - (w^p)^m else 1) =
    (1 - (w^p)^m) * (if p ∣ m then 1 - w^m else 1)^p
  simp_rw [pow_side]
  by_cases hm : p ∣ m
  · simp [hm, (hz.pow_eq_one_iff_dvd m).mpr hm, mul_comm]
  · rw [ite_eq_right hm, ite_eq_right hm, one_pow, mul_one, mul_one,
      prod_one_sub_primitive (hz.pow_of_coprime m (hp.coprime_iff_not_dvd.mpr hm).symm),
      ← pow_mul, ← pow_mul, Nat.mul_comm]
/-- The points of the prime Hecke correspondence on the upper half-plane. -/
def modularNeighbor (p : ℕ) [NeZero p] : Option (ZMod p) → ℍ → ℍ
  | none, τ => AInf p • τ
  | some b, τ => Acol p b.val • τ
private theorem discriminant_euler (τ : ℍ) : discriminant τ = q τ * (eulerProduct (q τ))^24 := by
  rw [discriminant_eq_q_prod, eulerProduct, ← Multipliable.tprod_pow]
  · rfl
  · exact multipliable_one_sub_pow (τ.norm_qParam_lt_one 1)
/-- The signs from the translated nomes cancel the p+1 minus signs in the constant
coefficient of the modular polynomial. -/
theorem prod_neg_discriminant_neighbors (p : ℕ) [Fact p.Prime] (τ : ℍ) :
    (∏ i : Option (ZMod p), -discriminant (modularNeighbor p i τ)) =
      discriminant τ ^ (p+1) := by
  let w := wParam p τ
  have hw : w^p = q τ := wParam_pow_m τ
  have hwlt : ‖w‖ < 1 := (pow_lt_one_iff_of_nonneg (norm_nonneg w) (NeZero.ne p)).mp (by
    rw [← norm_pow, hw]; exact τ.norm_qParam_lt_one 1)
  have qp : q (AInf p • τ) = (w^p)^p := by rw [q_AInf_smul, pow_two, pow_mul]
  have qb (b : ZMod p) : q (Acol p b.val • τ) = zetaM p^b.val*w := by
    rw [q_Acol_smul, zpow_natCast]
  have sign : (∏ b : ZMod p, -(zetaM p^b.val)) = -1 := by
    simpa [NeZero.ne p, zetaM] using
      prod_linear_primitive (Complex.isPrimitiveRoot_exp p (NeZero.ne p)) (0 : ℂ)
  have normprod := eulerProduct_neighbors (p := p) w hwlt
  rw [Fintype.prod_option, discriminant_euler τ, ← hw, mul_pow]
  change -discriminant (AInf p • τ) * (∏ b : ZMod p, -discriminant (Acol p b.val • τ)) = _
  simp_rw [discriminant_euler, qb, qp]
  have negFactor (b : ZMod p) : -(zetaM p ^ b.val * w * eulerProduct (zetaM p^b.val*w)^24) =
      (-(zetaM p^b.val) * w) * eulerProduct (zetaM p ^ b.val * w)^24 := by ring
  simp_rw [negFactor, Finset.prod_mul_distrib]
  rw [Finset.prod_pow]
  rw [sign, Finset.prod_const, Finset.card_univ, ZMod.card, pow_succ (w^p)]
  linear_combination (w^p * (w^p)^p) *
    congrArg (fun x : ℂ => x^24) normprod
end
end Submission.Obl.Mazur__hecke_endomorphism_first_coefficient
