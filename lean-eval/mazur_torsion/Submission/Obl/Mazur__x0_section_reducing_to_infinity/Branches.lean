import Submission.Obl.Mazur__x0_section_reducing_to_infinity.Equation
namespace Submission.Obl.Mazur__x0_section_reducing_to_infinity
open Polynomial Submission.Lib.PrimeModularPolynomial Submission.Lib.ModularPolynomialChart
open Submission.Lib.ModularCuspChart IsLocalRing
noncomputable section
variable (p : ℕ) [Fact p.Prime]
private abbrev e := algebraMap BaseRing ℚ
private abbrev O := (@Rat.padicValuation 5 ⟨Nat.prime_five⟩).valuationSubring
theorem map_eval_cuspEquation {A B : Type*} [CommRing A] [CommRing B] (f : A →+* B) (t z : A) :
    f ((cuspEquation p t).eval z) = (cuspEquation p (f t)).eval (f z) := by
  rw [← map_cuspEquation p f, eval_map, eval₂_at_apply]
private theorem residual_root (hc : phiCoeff p p p = -1) {t z : BaseRing}
    (ht : t ∈ maximalIdeal BaseRing) (hz : (cuspEquation p t).eval z = 0)
    (h : residue BaseRing z ≠ 0) : residue BaseRing z = 1 := by
  have H := congrArg (residue BaseRing) hz
  rw [map_zero, map_eval_cuspEquation, (residue_eq_zero_iff _).mpr ht,
    cuspEquation_zero] at H
  simp only [hc, Int.cast_neg, Int.cast_one, map_neg, map_one, neg_mul, one_mul,
    eval_sub, eval_mul, eval_pow, eval_X, pow_succ, ← sub_eq_add_neg] at H
  exact (mul_eq_mul_left_iff.mp (show residue BaseRing z ^ p * residue BaseRing z =
    residue BaseRing z ^ p * 1 by rw [mul_one]; exact sub_eq_zero.mp H)).resolve_right (pow_ne_zero _ h)
private theorem normalized_relation {K : Type*} [Field K] {a b : K} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : bivarEval (phi p) a⁻¹ b⁻¹ = 0) :
    a^p * b⁻¹ + (phiCoeff p 0 (p+1) : K) * (b^p * a⁻¹) +
      ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p+1),
        (phiCoeff p i j : K) * a^(p-j) * b^(p-i) = 0 := by
  have cut {x : K} (hx : x ≠ 0) {k : ℕ} (hk : k ≤ p) : x^p * x⁻¹^k = x^(p-k) := by
    nth_rw 1 [← Nat.sub_add_cancel hk]
    rw [pow_add, mul_assoc, ← mul_pow, mul_inv_cancel₀ hx, one_pow, mul_one]
  have succInv {x : K} (hx : x ≠ 0) : x^p * x⁻¹^(p+1) = x⁻¹ := by
    rw [pow_succ, ← mul_assoc, cut hx le_rfl, Nat.sub_self, pow_zero, one_mul]
  have H := congrArg (fun x => (a^p * b^p) * x) h
  rw [eval_phi_box] at H
  simp only [mul_zero, mul_add, Finset.mul_sum] at H
  convert H using 2
  · simp only [mul_assoc, succInv hb]
    linear_combination -(phiCoeff p 0 (p+1) : K) * b^p * (succInv ha)
  · apply Finset.sum_congr rfl
    intro i hi
    apply Finset.sum_congr rfl
    intro j hj
    rw [← cut ha (Nat.le_of_lt_succ (Finset.mem_range.mp hj)),
        ← cut hb (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    ring
private theorem integral_of_cusp_root {t : BaseRing} {b : ℚ}
    (h : (cuspEquation p (e t)).eval b = 0) : ∃ z : BaseRing, e z = b := by
  apply IsIntegrallyClosed.isIntegral_iff.mp
  exact ⟨cuspEquation p t, cuspEquation_monic p t, by
    simpa only [aeval_def, eval₂_eq_eval_map, map_cuspEquation] using h⟩
/-- A rational point above a nonzero element of the maximal ideal can be
oriented so its V-coordinate has residue one. -/
theorem exists_oriented_root (hc : phiCoeff p p p = -1) {t z : BaseRing}
    (ht : t ≠ 0) (hm : t ∈ maximalIdeal BaseRing) (hz : (cuspEquation p t).eval z = 0) :
    ∃ a b : BaseRing, a ≠ 0 ∧ a ∈ maximalIdeal BaseRing ∧
      residue BaseRing b = 1 ∧ (cuspEquation p a).eval b = 0 := by
  classical
  by_cases hnon : residue BaseRing z ≠ 0
  · exact ⟨t, z, ht, hm, residual_root p hc hm hz hnon, hz⟩
  have hzero : residue BaseRing z = 0 := not_ne_iff.mp hnon
  have et : e t ≠ 0 := (map_ne_zero_iff e Subtype.val_injective).mpr ht
  let J' : ℚ := e z / e t ^ p
  have hv : e t ^ p * J' = e z := by change e t ^ p * (e z / e t ^ p) = e z; field_simp [et]
  have hp : bivarEval (phi p) (e t)⁻¹ J' = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero (p*(p+1)) et)
    rw [← eval_cuspEquation p et, hv, ← map_eval_cuspEquation, hz, map_zero]
  have hswap := phi_swap_rat hp
  have hout : J' ∉ O := by
    intro hJ
    let J : BaseRing := ⟨J', hJ⟩
    let P := (phi p).map (eval₂RingHom (Int.castRingHom BaseRing) J)
    have hi : IsIntegral BaseRing (e t)⁻¹ := by
      refine ⟨P, (phi_monic_natDegree p).1.map _, ?_⟩
      change P.eval₂ e _ = 0
      rw [show P = _ from rfl, eval₂_map]
      convert hswap using 1
      unfold bivarEval
      congr 1
      ext <;> simp [J]
    obtain ⟨w, hw⟩ := IsIntegrallyClosed.isIntegral_iff.mp hi
    have hn := (mem_nonunits_iff.mp ((mem_maximalIdeal _).mp hm))
    apply hn
    apply isUnit_iff_exists_inv.mpr
    exact ⟨w, Subtype.val_injective (show e (t*w) = e 1 by rw [map_mul, map_one, hw, mul_inv_cancel₀ et])⟩
  have hJ₀ : J' ≠ 0 := fun h => hout (h ▸ O.zero_mem)
  obtain ⟨hu, hm'⟩ := O.mem_nonunits_iff_exists_mem_maximalIdeal.mp
    (O.inv_mem_nonunits_iff.mpr (Or.inr hout))
  let a : BaseRing := ⟨J'⁻¹, hu⟩
  have ea : e a = J'⁻¹ := rfl
  have ha : a ≠ 0 := fun h => (inv_ne_zero hJ₀) (by rw [← ea, h, map_zero])
  let V := e a ^ p * (e t)⁻¹
  have hV : (cuspEquation p (e a)).eval V = 0 := by
    rw [eval_cuspEquation p (by simpa [ea]), ea, inv_inv, hswap, mul_zero]
  obtain ⟨b, eb⟩ := integral_of_cusp_root p hV
  have hb : (cuspEquation p a).eval b = 0 := Subtype.val_injective (show e _ = e 0 by
    rw [map_eval_cuspEquation, eb, map_zero, hV])
  refine ⟨a, b, ha, hm', residual_root p hc hm' hb ?_, hb⟩
  intro hzero'
  have heq : z + phiCoeff p 0 (p+1) * b +
      ∑ i ∈ Finset.range (p+1), ∑ j ∈ Finset.range (p+1),
        (phiCoeff p i j : BaseRing) * t^(p-j) * a^(p-i) = 0 := by
    apply (IsFractionRing.injective BaseRing ℚ)
    change e _ = e 0
    simp only [map_zero, map_add, map_sum, map_mul, map_pow, map_intCast, eb, V, ← hv]
    simpa only [ea, inv_inv] using normalized_relation p et (inv_ne_zero hJ₀) (by rwa [inv_inv])
  have hma : residue BaseRing a = 0 := (residue_eq_zero_iff _).mpr hm'
  have hh := congrArg (residue BaseRing) heq
  simp only [map_zero, map_add, map_sum, map_mul, map_pow, map_intCast, hzero, hzero',
    mul_zero, zero_add, (residue_eq_zero_iff _).mpr hm,
    hma] at hh
  rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_self p))] at hh
  · rw [Finset.sum_eq_single_of_mem p (Finset.mem_range.mpr (Nat.lt_succ_self p))] at hh
    · simp [hc] at hh
    · intro j hj hne
      have := Finset.mem_range.mp hj
      simp [zero_pow (show p-j ≠ 0 by omega)]
  · intro i hi hne
    have := Finset.mem_range.mp hi
    simp [zero_pow (show p-i ≠ 0 by omega)]
end
end Submission.Obl.Mazur__x0_section_reducing_to_infinity
