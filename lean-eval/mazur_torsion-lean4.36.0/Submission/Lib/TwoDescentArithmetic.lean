import Mathlib
namespace Submission.Lib.TwoDescentArithmetic
/-- On an integral model with a monic cubic right side, the reduced
x-denominator is a square and the y-denominator is the corresponding cube. -/
theorem cubic_denominators (a b c : ℤ) {x y : ℚ}
    (he : y^2 = x^3 + a*x^2 + b*x + c) :
    ∃ v : ℕ, 0 < v ∧ x.den = v^2 ∧ y.den = v^3 := by
  let m := x.num
  let n : ℤ := x.den
  let f := m^3 + n*(a*m^2 + b*m*n + c*n^2)
  have hn : 0 < n := Int.natCast_pos.mpr x.den_pos
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcop : IsCoprime m n := Int.isCoprime_iff_nat_coprime.mpr x.reduced
  have hfc : IsCoprime f (n^3) :=
    (hcop.pow_left.add_mul_left_left (a*m^2 + b*m*n + c*n^2)).pow_right
  have hxy : x = (m : ℚ)/n := x.num_div_den.symm
  have hr : y^2 = (f : ℚ)/(n^3 : ℤ) := by
    rw [he,hxy]
    dsimp only [f]; push_cast; field_simp; ring
  have hd := Rat.den_div_eq_of_coprime (pow_pos hn 3)
    (Int.isCoprime_iff_nat_coprime.mp hfc)
  rw [← hr, Rat.den_pow] at hd
  have hd' : (y.den : ℚ)^2 = n^3 := by exact_mod_cast hd
  have hs : IsSquare (x.den : ℚ) := by
    refine ⟨(y.den : ℚ)/n, ?_⟩
    change (n : ℚ) = _
    field_simp
    linear_combination -hd'
  obtain ⟨v,hv⟩ := Rat.isSquare_natCast_iff.mp hs
  have hdv : x.den = v^2 := by simpa [pow_two] using hv
  have hy : y.den^2 = (v^3)^2 := by
    calc
      y.den^2 = x.den^3 := by dsimp only [n] at hd; exact_mod_cast hd
      _ = _ := by rw [hdv]; ring
  exact ⟨v, Nat.pos_of_ne_zero (by rintro rfl; simp at hdv),
    hdv, Nat.pow_left_injective (by decide : 2 ≠ 0) hy⟩
/-- A rational point with nonzero x on y² = x(x²+ax+b) yields the classical
quartic covering equation for a signed squarefree divisor d of b. The ratio
u/v is in lowest terms. -/
theorem quartic_cover (a b : ℤ) {x y : ℚ} (hx : x ≠ 0)
    (he : y^2 = x*(x^2 + a*x + b)) :
    ∃ d e u v w : ℤ, Squarefree d ∧ b = d*e ∧ u ≠ 0 ∧ v ≠ 0 ∧
      IsCoprime u v ∧ x = d*((u : ℚ)/v)^2 ∧
      w^2 = d*u^4+a*u^2*v^2+e*v^4 := by
  obtain ⟨v,hv,hn,_⟩ := cubic_denominators a b 0 (x := x) (y := y)
    (by push_cast; linear_combination he)
  obtain ⟨u,d,hm,hsf⟩ := exists_sq_mul_squarefree x.num
  have hu : u ≠ 0 := by
    rintro rfl; exact Rat.num_ne_zero.mpr hx (by simpa using hm.symm)
  have hd := hsf.ne_zero
  have hv' : (v : ℤ) ≠ 0 := by exact_mod_cast hv.ne'
  have huv : IsCoprime (u^2*d) ((v : ℤ)^2) := by
    rw [hm, ← Nat.cast_pow, ← hn]
    exact Int.isCoprime_iff_nat_coprime.mpr x.reduced
  have hxu : x = d*((u : ℚ)/v)^2 := by
    rw [← x.num_div_den, ← hm, hn]
    push_cast; ring
  let f := d^2*u^4 + a*d*u^2*(v:ℤ)^2 + b*(v:ℤ)^4
  have hs : IsSquare (d*f) := Rat.isSquare_intCast_iff.mp (by
    refine ⟨y*v^3/u,?_⟩
    dsimp only [f]
    push_cast
    have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
    have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
    rw [hxu] at he
    field_simp at he
    linear_combination -he)
  have hdf := hsf.dvd_of_isSquare_mul hs
  have hdb : d ∣ b := by
    apply huv.of_mul_left_right.pow_right.dvd_of_dvd_mul_right (z := ((v:ℤ)^2)^2)
    rw [show ((v:ℤ)^2)^2 = v^4 by ring]
    have hg : d ∣ d^2*u^4 + a*d*u^2*(v:ℤ)^2 :=
      ⟨d*u^4 + a*u^2*(v:ℤ)^2, by ring⟩
    exact (dvd_add_right hg).mp hdf
  obtain ⟨e,hde⟩ := hdb
  have hw : IsSquare (d*u^4 + a*u^2*(v:ℤ)^2 + e*(v:ℤ)^4) := Rat.isSquare_intCast_iff.mp (by
    refine ⟨y*v^3/(d*u),?_⟩
    push_cast
    have huq : (u : ℚ) ≠ 0 := by exact_mod_cast hu
    have hdq : (d : ℚ) ≠ 0 := by exact_mod_cast hd
    have hvq : (v : ℚ) ≠ 0 := by exact_mod_cast hv.ne'
    field_simp
    rw [hxu,hde] at he
    push_cast at he
    field_simp at he
    linear_combination -he)
  obtain ⟨w,hw⟩ := hw
  rw [pow_two, pow_two] at huv
  exact ⟨d,e,u,v,w,hsf,hde,hu,hv',huv.of_mul_left_left.of_mul_left_left.of_mul_right_left,
    hxu,by simpa [pow_two w] using hw.symm⟩
/-- A nonzero square x-coordinate on the quotient curve lifts through the
two-isogeny over the ground field. The choice of sign for s chooses a lift. -/
theorem square_preimage (a b : ℚ) (hb : b ≠ 0) {x y s : ℚ} (hs : s ≠ 0) (hxs : x = s^2)
    (he : y^2 = x*(x^2-2*a*x+(a^2-4*b))) :
    ∃ u w : ℚ, u ≠ 0 ∧ w^2 = u*(u^2+a*u+b) ∧
      x = u+a+b/u ∧ y = w*(1-b/u^2) := by
  let u := (x-a+y/s)/2
  have hu : u^2+(a-x)*u+b = 0 := by
    dsimp only [u]
    field_simp
    rw [hxs] at *
    linear_combination he
  have h0 : u ≠ 0 := by rintro hz; simp [hz,hb] at hu
  refine ⟨u, s*u,h0,?_,?_,?_⟩
  · rw [mul_pow, ← hxs]
    linear_combination -u*hu
  · field_simp; linear_combination -hu
  · have hys : y = s*(2*u-x+a) := by dsimp only [u]; field_simp; ring
    rw [hys]
    field_simp
    linear_combination hu
/-- The integer version of the multiplicative height of a rational number. -/
def ratHeight (x : ℚ) : ℤ := max |x.num| x.den
theorem cast_ratHeight (x : ℚ) : (ratHeight x : ℝ) = Height.mulHeight₁ x := by
  rw [Rat.mulHeight₁_eq_max]
  simp only [ratHeight, Int.abs_eq_natAbs, Int.cast_max, Int.cast_natCast, Nat.cast_max]
private theorem height_pair_bound (a b m n f t : ℤ) (hb : b ≠ 0) (hn : 0 ≤ n)
    (hf : f = m^2 + a*(m*n) + b*n^2) (hf' : |f| ≤ t) (hmn : |m*n| ≤ t) :
    (max |m| n)^2 ≤ (|a|+|b|+2)*t := by
  have ht := (abs_nonneg f).trans hf'
  have hb' : 1 ≤ |b| := by have := abs_pos.mpr hb; omega
  rw [abs_mul, abs_of_nonneg hn] at hmn
  have hmn' : |a| * (|m| * n) ≤ |a| * t := mul_le_mul_of_nonneg_left hmn (abs_nonneg _)
  rcases le_total n |m| with h | h
  · rw [max_eq_left h]
    have hn' : n^2 ≤ t := le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h) hn]) hmn
    have hh : |m^2| ≤ |f| + |a*(m*n)| + |b*n^2| := calc
      |m^2| = |f-a*(m*n)-b*n^2| := by apply congrArg abs; linarith
      _ ≤ _ := (abs_sub (f-a*(m*n)) (b*n^2)).trans (add_le_add_left (abs_sub f (a*(m*n))) _)
    simp only [abs_mul, abs_pow, abs_of_nonneg hn] at hh
    nlinarith [mul_le_mul_of_nonneg_left hn' (abs_nonneg b)]
  · rw [max_eq_right h]
    have hm' : |m|^2 ≤ t := le_trans (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (abs_nonneg m)]) hmn
    have hh : |b*n^2| ≤ |f|+|a*(m*n)|+|m^2| := calc
      |b*n^2| = |f-a*(m*n)-m^2| := by apply congrArg abs; linarith
      _ ≤ _ := (abs_sub (f-a*(m*n)) (m^2)).trans (add_le_add_left (abs_sub f (a*(m*n))) _)
    simp only [abs_mul, abs_pow, abs_of_nonneg hn] at hh
    nlinarith [mul_nonneg (sub_nonneg.mpr hb') (sq_nonneg n), mul_nonneg (abs_nonneg b) ht]
/-- Explicit lower height bound for the degree-two map on x-coordinates.
The unreduced homogeneous coordinates can have common factor at most |b|. -/
theorem height_two_isogeny (a b : ℤ) (hb : b ≠ 0) {x : ℚ} (hx : x ≠ 0) :
    ratHeight x ^ 2 ≤ (|a|+|b|+2)*|b| * ratHeight (x + a + b/x) := by
  let m := x.num
  let n : ℤ := x.den
  let f := m^2+a*(m*n)+b*n^2
  let q := x+a+b/x
  have hn : 0 < n := Int.natCast_pos.mpr x.den_pos
  have hm : m ≠ 0 := Rat.num_ne_zero.mpr hx
  have hc : IsCoprime m n := Int.isCoprime_iff_nat_coprime.mpr x.reduced
  have hfc : IsCoprime f n := by
    have h := hc.pow_left (m := 2) |>.add_mul_right_left (a*m+b*n)
    convert h using 1; dsimp only [f]; ring
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hq : q = (f : ℚ)/(m*n : ℤ) := by
    dsimp only [q,f]; push_cast
    rw [show x = (m : ℚ)/n from x.num_div_den.symm]
    field_simp
  obtain ⟨k,hk₁,hk₂⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den f (mul_ne_zero hm hn.ne')
  rw [← hq] at hk₁ hk₂
  have hkn : IsCoprime k n := hfc.of_isCoprime_of_dvd_left ⟨_,hk₁⟩
  have hkm : k ∣ m := hkn.dvd_of_dvd_mul_right ⟨_,hk₂⟩
  have hkb : k ∣ b := by
    apply hkn.pow_right.dvd_of_dvd_mul_right (z := n^2)
    have hdiv : k ∣ m^2 + a*(m*n) := by
      exact dvd_add (hkm.trans (dvd_pow_self m two_ne_zero))
        (dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hkm n) a)
    exact (dvd_add_right hdiv).mp ⟨_,hk₁⟩
  have hkb' : |k| ≤ |b| := by
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast (Nat.le_of_dvd (Int.natAbs_pos.mpr hb) (Int.natAbs_dvd_natAbs.mpr hkb))
  have hpos : 0 ≤ ratHeight q := (abs_nonneg _).trans (le_max_left ..)
  have h1 : |f| ≤ |k| * ratHeight q := by
    rw [hk₁,abs_mul]
    exact mul_le_mul_of_nonneg_left (le_max_left ..) (abs_nonneg _)
  have h2 : |m*n| ≤ |k| * ratHeight q := by
    rw [hk₂,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (le_max_right ..) (abs_nonneg _)
  calc
    ratHeight x ^ 2 ≤ (|a|+|b|+2)*(|k| * ratHeight q) :=
      height_pair_bound a b m n f _ hb hn.le rfl h1 h2
    _ ≤ _ := by
      change _ ≤ _ * ratHeight q
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkb' hpos) (by positivity)
end Submission.Lib.TwoDescentArithmetic
