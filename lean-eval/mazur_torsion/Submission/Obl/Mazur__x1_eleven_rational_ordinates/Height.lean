import Submission.Lib.TwoDescentArithmetic
namespace Submission.Obl.Mazur__x1_eleven_rational_ordinates
open Submission.Lib.TwoDescentArithmetic
private def dupNum (s n : ℤ) := s^4 - 2*s*n^3 + n^4
private def dupDen (s n : ℤ) := 4*s^3*n - 4*s^2*n^2 + n^4
private lemma den_identity (s n : ℤ) :
    27 * dupDen s n = 4*n*(3*s - 2*n)^2*(3*s+n) + 11*n^4 := by
  unfold dupDen
  ring
/-- The only candidate for cancellation is the singular residue class at 11.
The denominator has valuation one there, so it cannot be a square. -/
private lemma dup_coprime {s n : ℤ} (hc : IsCoprime s n) (hsq : IsSquare (dupDen s n)) :
    IsCoprime (dupNum s n) (dupDen s n) := by
  rw [Int.isCoprime_iff_nat_coprime]
  by_contra hn
  obtain ⟨p, hp, hA, hD⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  let _ : Fact p.Prime := ⟨hp⟩
  have cast_zero (v : ℤ) (hv : p ∣ v.natAbs) : (v : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd v p).mpr
      (Int.natAbs_dvd_natAbs.mp (by simpa using hv))
  have hF : (s : ZMod p)^4 - 2*s*n^3 + n^4 = 0 := by
    simpa [dupNum] using cast_zero _ hA
  have hB : 4*(s : ZMod p)^3*n - 4*s^2*n^2 + n^4 = 0 := by
    simpa [dupDen] using cast_zero _ hD
  have hnz : (n : ZMod p) ≠ 0 := by
    intro hz
    have hs : (s : ZMod p) = 0 := by simpa [hz] using hF
    obtain ⟨c, d, h⟩ := hc
    have := congrArg (Int.castRingHom (ZMod p)) h
    simp [hs, hz] at this
  have hB' : 4*(s : ZMod p)^3 - 4*s^2*n + n^3 = 0 := by
    apply (mul_eq_zero.mp (_ : (n : ZMod p)*(4*s^3-4*s^2*n+n^3) = 0)).resolve_left hnz
    linear_combination hB
  have hsz : (s : ZMod p) ≠ 0 := by
    intro hz
    exact hnz (by simpa [hz] using hB')
  have hlin : 3*(s : ZMod p) - 2*n = 0 := by
    have h : ((s : ZMod p)*(3*s-2*n))^2 = 0 := by
      linear_combination hF - ((n:ZMod p)-2*s) * hB'
    exact (mul_eq_zero.mp (by simpa using h)).resolve_left hsz
  have h11 : (11 : ZMod p) = 0 := by
    apply (mul_eq_zero.mp (_ : (11 : ZMod p)*n^4 = 0)).resolve_right (pow_ne_zero _ hnz)
    linear_combination 27*hB - 4*(n:ZMod p)*(3*s-2*n)*(3*s+n)*hlin
  have hpd : p ∣ 11 := (ZMod.natCast_eq_zero_iff 11 p).mp (by simpa using h11)
  have heq : p = 11 := (Nat.dvd_prime (by decide : Nat.Prime 11)).mp hpd |>.resolve_left hp.ne_one
  subst p
  obtain ⟨v, hv⟩ := hsq
  have hd11 : (11:ℤ) ∣ dupDen s n :=
    (Int.natAbs_dvd_natAbs.mp (by simpa using hD))
  have hpz : Prime (11:ℤ) := by norm_num
  have hv11 : (11:ℤ) ∣ v := hpz.dvd_of_dvd_pow (n := 2) (by simpa [hv, pow_two] using hd11)
  have ht11 : (11:ℤ) ∣ 3*s-2*n :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mp (by simpa using hlin)
  obtain ⟨r, hr⟩ := hv11
  obtain ⟨t, ht⟩ := ht11
  have hn4 : (11:ℤ) ∣ n^4 := by
    refine ⟨27*r^2 - 4*n*t^2*(3*s+n), ?_⟩
    apply mul_left_cancel₀ (show (11:ℤ) ≠ 0 by decide)
    have h := den_identity s n
    rw [hv, hr, ht] at h
    linear_combination -h
  exact hnz ((ZMod.intCast_zmod_eq_zero_iff_dvd _ 11).mpr (hpz.dvd_of_dvd_pow hn4))
private lemma large_dup {s n : ℤ} (hn : 0 < n) (hs : s ≠ 0) (hsn : s ≠ n) :
    max |s| n < max |dupNum s n| (dupDen s n) := by
  rcases lt_or_gt_of_ne hs with h | h
  · apply lt_of_lt_of_le _ (le_max_left ..)
    rw [abs_of_neg h]
    have h1 : 1 ≤ -s := by omega
    have h2 : 1 ≤ n := by omega
    have hs4 : -s ≤ (-s)^4 := le_self_pow₀ h1 (by decide)
    have hn4 : n ≤ n^4 := le_self_pow₀ h2 (by decide)
    have hf : max (-s) n < dupNum s n := by
      unfold dupNum
      apply max_lt <;> nlinarith [mul_neg_of_neg_of_pos h (pow_pos hn 3)]
    exact hf.trans_le (le_abs_self _)
  · rcases lt_or_gt_of_ne hsn with hlt | hgt
    · apply lt_of_lt_of_le _ (le_max_right ..)
      rw [abs_of_pos h, max_eq_right hlt.le]
      have hn2 : 2 ≤ n := by omega
      have hp : 0 ≤ 4*n*(3*s-2*n)^2*(3*s+n) := by positivity
      have hn3 : 8 ≤ n^3 := by exact_mod_cast (pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) hn2 3)
      nlinarith [den_identity s n, mul_nonneg (sub_nonneg.mpr hn3) hn.le]
    · apply lt_of_lt_of_le _ (le_max_right ..)
      rw [abs_of_pos h, max_eq_left hgt.le]
      have hv : 1 ≤ n*(s-n) := mul_pos hn (sub_pos.mpr hgt)
      have hs2 : s ≤ s^2 := le_self_pow₀ (by omega) (by decide)
      unfold dupDen
      nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sq_nonneg s), pow_nonneg hn.le 4]
private lemma height_duplicate {z w x : ℚ} (hz : z ≠ 0) (hz' : z ≠ 1)
    (hw : w^2+w = z^3-z^2) (hx : z^4-2*z+1 = x*(4*z^3-4*z^2+1)) :
    ratHeight z < ratHeight x := by
  let s := z.num
  let n : ℤ := z.den
  have hn : 0 < n := Int.natCast_pos.mpr z.den_pos
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hzq : z = (s : ℚ)/n := z.num_div_den.symm
  have hc : IsCoprime s n := Int.isCoprime_iff_nat_coprime.mpr z.reduced
  have hB : IsSquare (dupDen s n) := Rat.isSquare_intCast_iff.mp (by
    refine ⟨(2*w+1)*n^2, ?_⟩
    dsimp only [dupDen]
    push_cast
    rw [hzq] at hw
    field_simp at hw
    linear_combination -4*(n:ℚ)*hw)
  have hcop := dup_coprime hc hB
  have hAD : (dupNum s n : ℚ) = x*(dupDen s n : ℤ) := by
    dsimp only [dupNum, dupDen]
    push_cast
    rw [hzq] at hx
    field_simp at hx
    linear_combination hx
  have hpos : 0 < dupDen s n := by
    obtain ⟨v, hv⟩ := hB
    apply lt_of_le_of_ne (hv ▸ mul_self_nonneg v)
    intro h
    have hA : dupNum s n = 0 := by exact_mod_cast (show (dupNum s n : ℚ) = 0 by simp [h.symm] at hAD ⊢; assumption)
    obtain ⟨i,j,hij⟩ := hcop
    simp [h.symm, hA] at hij
  have hq : x = (dupNum s n : ℚ)/(dupDen s n : ℤ) :=
    (eq_div_iff (by exact_mod_cast hpos.ne')).mpr hAD.symm
  have hred := Int.isCoprime_iff_nat_coprime.mp hcop
  have hs : s ≠ 0 := Rat.num_ne_zero.mpr hz
  have hsn : s ≠ n := by
    intro h
    exact hz' (by simpa [h, hnq] using hzq)
  change max |s| n < max |x.num| x.den
  rw [hq, Rat.num_div_eq_of_coprime hpos hred, Rat.den_div_eq_of_coprime hpos hred]
  exact large_dup hn hs hsn
/-- On this model, a rational predecessor for each abscissa suffices for the
ordinate bound. Outside the two-cycle 0,1 the integer height drops strictly. -/
theorem ordinates_of_predecessors
    (lift : ∀ x y : ℚ, y^2+y = x^3-x^2 → ∃ z w : ℚ,
      w^2+w = z^3-z^2 ∧ z^4-2*z+1 = x*(4*z^3-4*z^2+1)) :
    ∀ x y : ℚ, y^2+y = x^3-x^2 → y = 0 ∨ y = -1 := by
  have abscissas (x y : ℚ) (h : y^2+y = x^3-x^2) : x = 0 ∨ x = 1 := by
    induction hN : (ratHeight x).toNat using Nat.strong_induction_on generalizing x y with
    | ind k ih =>
      obtain ⟨z,w,hw,hx⟩ := lift x y h
      by_cases h0 : z = 0
      · exact Or.inr (by simpa [h0] using hx.symm)
      by_cases h1 : z = 1
      · exact Or.inl (by norm_num [h1] at hx; exact hx.symm)
      have hlt := height_duplicate h0 h1 hw hx
      have hzpos : 0 ≤ ratHeight z := (abs_nonneg _).trans (le_max_left ..)
      have hlt' : (ratHeight z).toNat < k := by omega
      exact False.elim ((ih _ hlt' z w hw rfl).elim h0 h1)
  intro x y h
  have hz : y * (y + 1) = 0 := by
    rcases abscissas x y h with rfl | rfl <;> linear_combination h
  exact (mul_eq_zero.mp hz).imp_right (by intro h; linarith)
end Submission.Obl.Mazur__x1_eleven_rational_ordinates
