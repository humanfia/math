import Submission.Obl.Mazur__x1_eleven_rational_ordinates.Units
import Submission.Lib.TwoDescentArithmetic
namespace Submission.Obl.Mazur__x1_eleven_rational_ordinates
open NumberField
noncomputable section
private def linearFactor (a b : ℤ) : 𝓞 K := a + 2*pi*b^2
private def cofactor (a b : ℤ) : 𝓞 K :=
  a^2 - (4+2*pi)*a*b^2 + (4*pi^2+8*pi)*b^4
private theorem factorization (a b : ℤ) :
    linearFactor a b * cofactor a b = a^3 - 4*a^2*b^2 + 16*b^6 := by
  dsimp [linearFactor, cofactor]
  linear_combination 8*(b : 𝓞 K)^6 * pi_relation
/-- A primitive point of square norm cannot reduce to a repeated root at an odd prime. -/
private theorem no_singular_reduction {R : Type*} [CommRing R] [IsDomain R]
    (a b m : ℤ) (hc : IsCoprime a b) (he : m^2 = a^3 - 4*a^2*b^2 + 16*b^6)
    (h2 : (2 : R) ≠ 0) (hm : (m : R) = 0)
    (hD : (a : R) * (3*a-8*b^2) = 0) : False := by
  have hF : (a:R)^3 - 4*a^2*b^2 + 16*b^6 = 0 := by
    have H := congrArg (Int.castRingHom R) he
    simpa [hm] using H.symm
  have hb : (b:R) ≠ 0 := by
    intro h
    have ha : (a:R) = 0 := by simpa [h] using hF
    have H := hc.map (Int.castRingHom R)
    exact not_isCoprime_zero_zero (by simpa [h,ha] using H)
  have ha : (a:R) ≠ 0 := by
    intro h
    rw [h] at hF
    have h16 : (16:R) ≠ 0 := by rw [show (16:R) = 2^4 by norm_num]; exact pow_ne_zero _ h2
    simp [h16, hb] at hF
  have hd := (mul_eq_zero.mp hD).resolve_left ha
  have hdisc : (2:R)^4 * 11 * b^6 = 0 := by
    linear_combination 27*hF - (9*(a:R)^2-12*a*b^2-32*b^4)*hd
  have h11 : (11:R) = 0 := by simpa [h2,hb] using hdisc
  let : CharP R 11 := (CharP.charP_iff_prime_eq_zero (by decide)).mpr h11
  have h3 : (3:R) ≠ 0 := by
    exact (CharP.cast_eq_zero_iff R 11 3).not.mpr (by decide)
  have ha11 : ((a+b^2 : ℤ) : R) = 0 := by
    suffices 3 * ((a+b^2 : ℤ) : R) = 0 from (mul_eq_zero.mp this).resolve_left h3
    push_cast
    linear_combination hd + (b:R)^2*h11
  obtain ⟨k,hk⟩ := (CharP.intCast_eq_zero_iff R 11 _).mp ha11
  obtain ⟨l,hl⟩ := (CharP.intCast_eq_zero_iff R 11 _).mp hm
  norm_num at hk hl
  have ha' : a = 11*k - b^2 := by linarith
  rw [ha',hl] at he
  have hb6 : b^6 = 11*(l^2-k*b^4+7*k^2*b^2-11*k^3) := by linarith only [he]
  have H := congrArg (Int.castRingHom R) hb6
  simp [h11, hb] at H
private theorem res_of_odd {a : ℤ} (ha : Odd a) : residue (a : 𝓞 K) = 1 := by
  obtain ⟨k,rfl⟩ := ha
  push_cast
  simp only [map_add, map_mul, map_ofNat, map_one, res_two, zero_mul, zero_add]
private theorem four_dvd_of_even {a b m : ℤ} (he : m^2 = a^3 - 4*a^2*b^2 + 16*b^6)
    (ha : Even a) : 4 ∣ a := by
  obtain ⟨k,hk⟩ := ha
  rcases Int.even_or_odd k with ⟨n,hn⟩ | ⟨n,hn⟩
  · exact ⟨n,by omega⟩
  · have h : a = 4*n+2 := by omega
    rw [h] at he
    have H := congrArg (Int.castRingHom (ZMod 16)) he
    simp only [map_pow,map_add,map_sub,map_mul,map_ofNat] at H
    have hm : (m : ZMod 16)^2 = 8 := by
      convert H using 1
      ring_nf
      simp [show (16:ZMod 16) = 0 by decide, show (48:ZMod 16) = 0 by decide,
        show (64:ZMod 16) = 0 by decide, show (96:ZMod 16) = 0 by decide]
    exact False.elim ((show ∀ z : ZMod 16, z^2 ≠ 8 by decide) _ hm)
/-- Divide out the square over 2, leaving an element congruent to 1 modulo π². -/
private theorem normalize_at_two {a b m : ℤ} (hc : IsCoprime a b)
    (he : m^2 = a^3 - 4*a^2*b^2 + 16*b^6) :
    ∃ t s : 𝓞 K, linearFactor a b = t*s^2 ∧ s ∣ 2 ∧ residue t = 1 := by
  rcases Int.even_or_odd a with ha | ha
  · obtain ⟨c, rfl⟩ := four_dvd_of_even he ha
    have hb : Odd b := by
      rcases Int.even_or_odd b with h | h
      · have := hc.isUnit_of_dvd' ha.two_dvd h.two_dvd
        norm_num [Int.isUnit_iff] at this
      · exact h
    let s := pi^2 * (1+pi)
    have hs : s^2 = 2*pi := by
      dsimp [s]
      linear_combination -pi*two_factor
    have hs' : pi^2*(1+pi)^2*s^2 = 4 := by
      calc
        _ = (pi^3*(1+pi)^2)^2 := by dsimp [s]; ring
        _ = _ := by rw [← two_factor]; norm_num
    refine ⟨(b : 𝓞 K)^2 + pi^2*(1+pi)^2*c, s, ?_, ?_, ?_⟩
    · dsimp [linearFactor]
      push_cast
      linear_combination -(b:𝓞 K)^2*hs - (c:𝓞 K)*hs'
    · refine ⟨pi*(1+pi), ?_⟩
      dsimp [s]
      linear_combination two_factor
    · simp only [map_add, map_mul, map_pow, res_pi_sq, zero_mul, add_zero, res_of_odd hb, one_pow]
  · refine ⟨linearFactor a b, 1, by simp, one_dvd _, ?_⟩
    simp only [linearFactor, map_add, map_mul, map_ofNat, res_of_odd ha, res_two, zero_mul, add_zero]
private theorem normalized_coprime {a b m : ℤ} (hc : IsCoprime a b)
    (he : m^2 = a^3 - 4*a^2*b^2 + 16*b^6) {t s : 𝓞 K}
    (hf : linearFactor a b = t*s^2) (hs : s ∣ 2) (ht : residue t = 1) :
    IsCoprime t (s^2 * cofactor a b) := by
  rw [← Ideal.isCoprime_span_singleton_iff]
  apply Ideal.coprime_of_no_prime_ge
  intro P hP hQ hPrime
  let R := (𝓞 K) ⧸ P
  let φ : 𝓞 K →+* R := Ideal.Quotient.mk P
  have h0 : φ t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp hP)
  have hQ0 : φ (s^2 * cofactor a b) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr ((Ideal.span_singleton_le_iff_mem _).mp hQ)
  by_cases h2 : (2:R) = 0
  · have hpi : φ pi = 0 := by
      have H := congrArg φ pi_relation
      simpa [map_ofNat, h2] using H
    have hsub : pi^2 ∣ t-1 := by
      apply Ideal.mem_span_singleton.mp
      apply Ideal.Quotient.eq_zero_iff_mem.mp
      change residue (t-1) = 0
      simp [ht]
    have H := map_dvd φ hsub
    simp [hpi,h0] at H
  · have hs0 : φ s ≠ 0 := by
      intro h
      have H := map_dvd φ hs
      simp [map_ofNat, h, h2] at H
    have hq : φ (cofactor a b) = 0 := by simpa [hs0] using hQ0
    have hh : φ (linearFactor a b) = 0 := by simp [hf,h0]
    have hprod : linearFactor a b * cofactor a b = (m:𝓞 K)^2 := by
      rw [factorization]
      exact_mod_cast he.symm
    have hm : (m:R) = 0 := by
      have H := congrArg φ hprod
      simpa [hh, eq_comm (a := (0:R))] using H
    apply no_singular_reduction a b m hc he h2 hm
    have hd : (a:𝓞 K) * (3*a-8*b^2) =
        cofactor a b + linearFactor a b * (2*a-(4+2*pi)*b^2) := by
      dsimp [linearFactor,cofactor]; ring
    simpa [map_ofNat, hq,hh] using congrArg φ hd
private theorem signed_square {a b m : ℤ} (hc : IsCoprime a b)
    (he : m^2 = a^3 - 4*a^2*b^2 + 16*b^6) :
    ∃ z : 𝓞 K, linearFactor a b = z^2 ∨ linearFactor a b = -(z^2) := by
  obtain ⟨t,s,hf,hs,ht⟩ := normalize_at_two hc he
  have hprod : t * (s^2 * cofactor a b) = (m:𝓞 K)^2 := by
    rw [← mul_assoc, ← hf, factorization]
    exact_mod_cast he.symm
  obtain ⟨g, u, hu⟩ :=
    exists_associated_pow_of_mul_eq_pow' (normalized_coprime hc he hf hs ht) hprod
  have H := congrArg residue hu
  rw [map_mul, map_pow, ht] at H
  have hu1 : residue (u:𝓞 K) = 1 := by
    rcases res_sq g with h | h
    · simp [h] at H
    · simpa [h] using H
  obtain ⟨v, hv | hv⟩ := signed_square_of_unit u hu1
  · refine ⟨g*(v:𝓞 K)*s, Or.inl ?_⟩
    rw [hf, ← hu, hv]; push_cast; ring
  · refine ⟨g*(v:𝓞 K)*s, Or.inr ?_⟩
    rw [hf, ← hu, hv]; push_cast; ring
/-- The two-descent map on the level-eleven cubic is trivial. -/
theorem rational_square (x y : ℚ) (he : y^2+y=x^3-x^2) :
    IsSquare (algebraMap ℚ K (4*x) + 2*rho) := by
  let X := 4*x
  let Y := 8*y+4
  have hXY : Y^2 = X^3 - 4*X^2 + 16 := by dsimp [X,Y]; linear_combination 64*he
  obtain ⟨n, hn, hXden, hYden⟩ := Submission.Lib.TwoDescentArithmetic.cubic_denominators
    (-4) 0 16 (x := X) (y := Y) (by norm_num; linear_combination hXY)
  let a := X.num
  let b : ℤ := n
  let m := Y.num
  have hb : (b:ℚ) ≠ 0 := by dsimp [b]; exact_mod_cast hn.ne'
  have hbK : (b:K) ≠ 0 := by dsimp [b]; exact_mod_cast hn.ne'
  have hx : X = (a:ℚ) / (b:ℚ)^2 := by
    rw [← X.num_div_den, hXden]; push_cast; rfl
  have hy : Y = (m:ℚ) / (b:ℚ)^3 := by
    rw [← Y.num_div_den, hYden]; push_cast; rfl
  have hc : IsCoprime a b := by
    have H : IsCoprime a (b^2) := by
      dsimp only [a,b]
      rw [← Nat.cast_pow, ← hXden]
      exact Int.isCoprime_iff_nat_coprime.mpr X.reduced
    exact H.of_isCoprime_of_dvd_right (dvd_pow_self b (by decide : 2 ≠ 0))
  have he' : m^2 = a^3 - 4*a^2*b^2 + 16*b^6 := by
    rw [hx, hy] at hXY
    field_simp at hXY
    exact_mod_cast (show (m:ℚ)^2 = (a:ℚ)^3 - 4*a^2*b^2 + 16*b^6 by
      linear_combination hXY)
  obtain ⟨g,hg⟩ := signed_square hc he'
  let H := algebraMap ℚ K X + 2*rho
  have hnorm : Algebra.norm ℚ H = Y^2 := by
    have h := norm_linear X 2
    simp only [map_ofNat] at h
    dsimp [H]; rw [h, hXY]; ring
  have hnum : H * (b:K)^2 = (linearFactor a b : K) := by
    dsimp only [H,linearFactor]
    rw [hx]
    push_cast
    change (a / (b:K)^2 + 2*rho) * (b:K)^2 = (a:K) + 2*rho*(b:K)^2
    field_simp
  let v : K := (g:K) / b
  have hV : H = v^2 ∨ H = -(v^2) := by
    rcases hg with hg | hg
    · left
      rw [hg] at hnum
      dsimp [v]; field_simp; exact hnum
    · right
      rw [hg] at hnum
      dsimp [v]; field_simp; exact hnum
  change IsSquare H
  rcases hV with h | h
  · exact ⟨v, by simpa only [← sq] using h⟩
  · have hminus : Algebra.norm ℚ (-1:K) = -1 := by
      have h := Algebra.norm_algebraMap (S := K) (-1 : ℚ)
      norm_num [finrank_K] at h
      exact h
    rw [h, neg_eq_neg_one_mul, map_mul, hminus, map_pow] at hnorm
    have hv : Algebra.norm ℚ v = 0 := by nlinarith [sq_nonneg Y, sq_nonneg (Algebra.norm ℚ v)]
    have hv0 : v = 0 := Algebra.norm_eq_zero_iff.mp hv
    exact ⟨0, by simpa [hv0] using h⟩
end
end Submission.Obl.Mazur__x1_eleven_rational_ordinates
