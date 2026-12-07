import Submission.Lib.LevelThirteenChartPairs
import Submission.Obl.Mazur__x13_affine_reduced_ideal.Pair
import Submission.Obl.Mazur__x13_reduced_ideal_half.HalfIdeal
namespace Submission.Obl.Mazur__x13_affine_two_separation
open Polynomial Submission.Lib.LevelThirteenDescent Submission.Lib.LevelThirteenChartPairs
open Submission.Obl.Mazur__x13_affine_reduced_ideal Submission.Obl.Mazur__x13_reduced_ideal_half
noncomputable section
private abbrev Poly := ℚ[X]
/-- Evaluation at the chosen ordinate identifies the quotient by a pair ideal with ℚ[X]/(u). -/
theorem colength_pairIdeal {u v : Poly} (hv : u ∣ curvePolynomial-v^2) :
    colength (pairIdeal u v) = u.natDegree := by
  let H : Ideal Poly := Ideal.span {u}
  let π := Ideal.Quotient.mk H
  have hz : π (curvePolynomial-v^2) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr
    (Ideal.mem_span_singleton.mpr hv)
  let z : {z : Poly ⧸ H // z*z = curvePolynomial • 1 + (0 : Poly) • z} :=
    ⟨π v, by
      rw [map_sub, map_pow, sub_eq_zero] at hz
      rw [zero_smul, add_zero]
      change π v * π v = π (curvePolynomial * 1)
      rw [mul_one]
      exact (pow_two (π v)).symm.trans hz.symm⟩
  let F : AffineRing →ₐ[Poly] Poly ⧸ H := QuadraticAlgebra.lift z
  have ev (c : AffineRing) : F c = π (c.re+c.im*v) := by
    simp [F, QuadraticAlgebra.lift_apply_apply, z, Algebra.smul_def, π]
  have hker : RingHom.ker F = pairIdeal u v := by
    apply le_antisymm
    · intro c hc
      have h0 : F c = 0 := hc
      rw [ev] at h0
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp h0)
      apply Ideal.mem_span_pair.mpr
      refine ⟨⟨s,0⟩, ⟨c.im,0⟩, ?_⟩
      apply QuadraticAlgebra.ext <;> simp
      linear_combination -hs
    · apply Ideal.span_le.mpr
      rintro c (rfl | rfl) <;> change F _ = 0 <;> rw [ev]
      · simp [π, H]
      · simp [π]
  have hsur : Function.Surjective F := by
    intro b
    obtain ⟨t,rfl⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨⟨t,0⟩, by simp [ev, π]⟩
  let e := ((Ideal.quotientEquivAlgOfEq Poly hker.symm).trans
    (Ideal.quotientKerAlgEquivOfSurjective hsur)).toLinearEquiv.restrictScalars ℚ
  exact e.finrank_eq.trans finrank_quotient_span_eq_natDegree
private lemma lift_root {s t : Poly} (ht : s ∣ curvePolynomial-t^2)
    (hc : IsCoprime s (2*t)) :
    ∃ z, s*s ∣ curvePolynomial-z^2 ∧ IsCoprime (s*s) (2*z) ∧
      (pairIdeal s t)^2 = pairIdeal (s*s) z := by
  obtain ⟨k, hk⟩ := ht
  obtain ⟨a,b,hab⟩ := hc
  let z := t+s*(b*k)
  have hz : s*s ∣ curvePolynomial-z^2 := by
    refine ⟨a*k-(b*k)^2, ?_⟩
    dsimp [z]
    linear_combination hk - s*k*hab
  have hcz : IsCoprime s (2*z) := by
    have hh : IsCoprime s (2*t) := ⟨a,b,hab⟩
    convert hh.add_mul_left_right (2*(b*k)) using 1
    dsimp [z]
    ring
  have heq : pairIdeal s t = pairIdeal s z :=
    pairIdeal_congr (v := t) (w := z) ⟨-(b*k), by dsimp [z]; ring⟩
  exact ⟨z, hz, hcz.mul_left hcz, by rw [heq, pow_two, pairIdeal_product hz hcz]⟩
private lemma pair_power_presentation {s t : Poly} (ht : s ∣ curvePolynomial-t^2)
    (hc : IsCoprime s (2*t)) (n : ℕ) :
    ∃ z, s^(2^n) ∣ curvePolynomial-z^2 ∧ IsCoprime (s^(2^n)) (2*z) ∧
      (pairIdeal s t)^(2^n) = pairIdeal (s^(2^n)) z := by
  induction n with
  | zero => exact ⟨t, by simpa, by simpa, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv, hcv, he⟩ := ih
    obtain ⟨z, hz, hcz, hz'⟩ := lift_root hv hcv
    simp only [pow_succ 2, pow_mul, pow_two, he] at ⊢
    exact ⟨z, by simpa [pow_two] using hz, hcz, by simpa [pow_two] using hz'⟩
theorem colength_pair_two_pow {u v : Poly} (hu : u.Monic) (hd : u.natDegree ≤ 2)
    (hv : u ∣ curvePolynomial-v^2) (n : ℕ) :
    colength ((pairIdeal u v)^(2^n)) = 2^n * colength (pairIdeal u v) := by
  have hcop : IsCoprime u curvePolynomial := by
    apply IsCoprime.symm
    apply curvePolynomial_irreducible.coprime_iff_not_dvd.mpr
    intro h
    have hh := natDegree_le_of_dvd h hu.ne_zero
    rw [curvePolynomial_degree] at hh
    omega
  obtain ⟨a,b,hab⟩ := hcop
  obtain ⟨k,hk⟩ := hv
  have h2 : IsUnit (2 : Poly) :=
    isUnit_C.mpr (isUnit_iff_ne_zero.mpr (by norm_num : (2:ℚ) ≠ 0))
  have hv : u ∣ curvePolynomial - v^2 := ⟨k, hk⟩
  have hcv : IsCoprime u v := ⟨a+b*k, b*v, by linear_combination hab-b*hk⟩
  have hc := (isCoprime_one_right (x := u)).of_isCoprime_of_dvd_right h2.dvd
  obtain ⟨z, hz, _, heq⟩ := pair_power_presentation hv (hc.mul_right hcv) n
  rw [heq, colength_pairIdeal hz, colength_pairIdeal hv, natDegree_pow]
private abbrev B := Chart ℤ
private abbrev reduce := mapChart (Int.castRingHom (ZMod 2))
private lemma two_dvd_iff (w : B) : (2 : B) ∣ w ↔ reduce w = 0 := by
  have test (c : ℤ[X]) :
      C (2 : ℤ) ∣ c ↔ c.map (Int.castRingHom (ZMod 2)) = 0 := by
    have he (p : (ZMod 2)[X]) : p = 0 ↔ ∀ i, p.coeff i = 0 := by
      constructor
      · rintro rfl i
        simp
      · intro h
        ext i
        simpa using h i
    rw [C_dvd_iff_dvd_coeff, he]
    simp only [coeff_map, Int.coe_castRingHom, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rfl
  change algebraMap ℤ[X] B (C (2 : ℤ)) ∣ w ↔ _
  rw [QuadraticAlgebra.algebraMap_dvd_iff, test, test]
  rw [QuadraticAlgebra.ext_iff]
  rfl
private lemma square_zero_mod_two (v : Chart (ZMod 2)) (h : v^2 = 0) : v = 0 := by
  have hi := congrArg QuadraticAlgebra.im h
  simp only [pow_two, QuadraticAlgebra.im_mul, QuadraticAlgebra.im_zero] at hi
  rw [mul_comm v.im v.re, ← two_mul, show (2 : (ZMod 2)[X]) = 0 from CharP.cast_eq_zero _ 2,
    zero_mul, zero_add] at hi
  have hh : hPoly (ZMod 2) ≠ 0 := by
    intro h0
    have he := congrArg (Polynomial.eval 0) h0
    simp [hPoly] at he
  have him : v.im = 0 := by simpa [mul_eq_zero, hh] using hi
  have hr := congrArg QuadraticAlgebra.re h
  simp [pow_two, him] at hr
  exact QuadraticAlgebra.ext hr him
private lemma primitive_pow {u : B} (hu : ¬(2 : B) ∣ u) (n : ℕ) : ¬(2 : B) ∣ u^(2^n) := by
  rw [two_dvd_iff] at *
  induction n with
  | zero => simpa using hu
  | succ n ih =>
    rw [pow_succ 2, pow_mul, map_pow]
    exact fun hz ↦ ih (square_zero_mod_two _ hz)
private lemma match_pow {a b : B} (hab : (2 : B) ∣ a-b) (n : ℕ) :
    (2 : B)^(n+1) ∣ a^(2^n)-b^(2^n) := by
  induction n with
  | zero => simpa using hab
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    rw [pow_succ 2 n, pow_mul, pow_mul]
    refine ⟨t * (2^n * t + b^(2^n)), ?_⟩
    calc
      _ = (a^(2^n)-b^(2^n)) * ((a^(2^n)-b^(2^n))+2*b^(2^n)) := by ring
      _ = _ := by rw [ht]; ring
/-- Powers of a primitive pair for a reduced ideal gain one digit per squaring. -/
theorem power_chart_pair {s t : Poly} (hs : s.Monic) (hd : s.natDegree ≤ 2)
    (ht : s ∣ curvePolynomial-t^2) {u w : B} {m : ℕ}
    (h : ChartPair (pairIdeal s t) 1 u w m) (n : ℕ) :
    ChartPair ((pairIdeal s t)^(2^n)) (n+1) (u^(2^n)) (w^(2^n)) (m * 2^n) := by
  obtain ⟨hu, hw, hp, hm, hdeg⟩ := h
  refine ⟨?_, ?_, primitive_pow hp n, ?_, ?_⟩
  · rw [map_pow]
    exact Ideal.pow_mem_pow hu _
  · rw [map_pow]
    exact Ideal.pow_mem_pow hw _
  · simpa only [mul_pow, ← pow_mul] using match_pow (a := w) (b := x^m*u) (by simpa using hm) n
  · rw [map_pow, natDegree_pow, colength_pair_two_pow hs hd ht]
    exact (Nat.mul_le_mul_left (2^n) hdeg).trans_eq (by ring)
end
end Submission.Obl.Mazur__x13_affine_two_separation
