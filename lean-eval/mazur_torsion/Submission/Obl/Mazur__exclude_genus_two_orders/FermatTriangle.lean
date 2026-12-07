import Mathlib
namespace Submission.Obl.Mazur__exclude_genus_two_orders
/-- Each positive factor of a square, coprime to the complementary factor,
is the square of a positive integer. -/
theorem positive_square_factor {a b : ℤ} (ha : 0 < a) (h : IsCoprime a b)
    (hh : IsSquare (a*b)) : ∃ t : ℤ, 0 < t ∧ a = t^2 := by
  obtain ⟨q,hq⟩ := (isSquare_iff_exists_sq _).mp hh
  obtain ⟨v,hv | hv⟩ := Int.sq_of_gcd_eq_one (Int.isCoprime_iff_gcd_eq_one.mp h) hq
  · exact ⟨|v|, abs_pos.mpr (fun e => by simp_all), by simpa using hv⟩
  · linarith [sq_nonneg v]
private theorem triangle_parameters {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : PythagoreanTriple x y z) (hprim : x.gcd y = 1) :
    ∃ m n : ℤ, 0 < n ∧ n < m ∧ z = m^2+n^2 ∧ x*y = 2*((m+n)*(m-n)*m*n) ∧
      IsCoprime m n ∧ (m+n)%2 = 1 := by
  wlog hodd : x % 2 = 1 generalizing x y
  · have ho : y % 2 = 1 := ((ht.even_odd_of_coprime hprim).resolve_right
        (fun e => hodd e.1)).2
    simpa only [mul_comm y x] using this hy hx ht.symm (Int.gcd_comm x y ▸ hprim) ho
  obtain ⟨m,n,ex,ey,ez,g,par,mpos⟩ := ht.coprime_classification' hprim hodd hz
  have hn : 0 < n := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos mpos hn]
  have hmn : n < m := by
    by_contra! he
    nlinarith [sq_le_sq' (by omega : -n ≤ m) he]
  refine ⟨m,n,hn,hmn,ez,by rw [ex,ey]; ring,Int.isCoprime_iff_gcd_eq_one.mpr g,?_⟩
  omega
private theorem primitive_descent {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : PythagoreanTriple x y z) (hprim : x.gcd y = 1)
    (ha : IsSquare ((x : ℚ)*y/2)) :
    ∃ X Y Z : ℤ, 0 < X ∧ 0 < Y ∧ 0 < Z ∧ Z < z ∧ PythagoreanTriple X Y Z ∧
      IsSquare ((X : ℚ)*Y/2) := by
  obtain ⟨m,n,hn,hmn,ez,e,g,par⟩ := triangle_parameters hx hy hz ht hprim
  have hs : IsSquare ((m+n)*(m-n)*m*n) := by
    apply Rat.isSquare_intCast_iff.mp
    convert ha using 1
    have ee := congrArg (Int.cast : ℤ → ℚ) e
    push_cast at *
    linarith
  have sm : IsCoprime (m+n) m := by simpa using g.symm.mul_add_left_left 1
  have sn : IsCoprime (m+n) n := by simpa using g.add_mul_left_left 1
  have dm : IsCoprime (m-n) m := by simpa [sub_eq_add_neg] using g.symm.neg_left.mul_add_left_left 1
  have dn : IsCoprime (m-n) n := by simpa [sub_eq_add_neg] using g.add_mul_right_left (-1)
  have sd : IsCoprime (m+n) (m-n) := by
    have odd : Odd (m+n) := Int.odd_iff.mpr par
    have h := (odd.isCoprime_two.mul_right sn).neg_right.add_mul_left_right 1
    convert h using 1; ring
  have square (a b : ℤ) (ha : 0 < a) (hab : IsCoprime a b)
      (he : a*b = (m+n)*(m-n)*m*n) : ∃ v : ℤ, 0 < v ∧ a = v^2 :=
    positive_square_factor ha hab (he ▸ hs)
  obtain ⟨t,ht0,et⟩ := square (m+n) ((m-n)*m*n) (by omega) ((sd.mul_right sm).mul_right sn) (by ring)
  obtain ⟨u,hu,eu⟩ := square (m-n) ((m+n)*m*n) (by omega) ((sd.symm.mul_right dm).mul_right dn) (by ring)
  obtain ⟨p,hp,ep⟩ := square m ((m+n)*(m-n)*n) (by omega) ((sm.symm.mul_right dm.symm).mul_right g) (by ring)
  obtain ⟨q,_,eq⟩ := square n ((m+n)*(m-n)*m) hn ((sn.symm.mul_right dn.symm).mul_right g.symm) (by ring)
  have hut : u < t := by
    by_contra! htu
    nlinarith [sq_le_sq' (by omega : -u ≤ t) htu]
  have hsmaller : 2*p < z := by
    have hm : 2 ≤ m := by omega
    have hpm := Int.le_self_sq p
    nlinarith [mul_nonneg (show 0 ≤ m-2 by omega) (show 0 ≤ m by omega), sq_pos_of_pos hn]
  refine ⟨t+u,t-u,2*p,by omega,by omega,by omega,hsmaller,?_,?_⟩
  · dsimp [PythagoreanTriple]
    linear_combination -2*et - 2*eu + 4*ep
  · refine (isSquare_iff_exists_sq _).mpr ⟨q,?_⟩
    push_cast
    have ee : (t+u)*(t-u) = 2*q^2 := by linear_combination -et + eu + 2*eq
    exact_mod_cast (show ((t : ℚ)+u)*(t-u)/2 = (q : ℚ)^2 by
      apply (div_eq_iff (by norm_num)).mpr
      exact_mod_cast (ee.trans (mul_comm _ _)))
/-- Fermat's right triangle theorem, by descent on the integral hypotenuse. -/
theorem no_square_area {x y z : ℤ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (ht : PythagoreanTriple x y z) (ha : IsSquare ((x : ℚ)*y/2)) : False := by
  by_cases hg : x.gcd y = 1
  · obtain ⟨X,Y,Z,hX,hY,hZ,hlt,ht',ha'⟩ := primitive_descent hx hy hz ht hg ha
    exact no_square_area hX hY hZ ht' ha'
  · let g : ℤ := x.gcd y
    have hg0 : 0 < x.gcd y := Nat.pos_of_ne_zero (fun e => by
      have := (Int.gcd_eq_zero_iff.mp e).1; omega)
    have hg2 : 1 < g := by dsimp [g]; omega
    have dx : x / g * g = x := Int.ediv_mul_cancel (Int.gcd_dvd_left ..)
    have dy : y / g * g = y := Int.ediv_mul_cancel (Int.gcd_dvd_right ..)
    have dz : z / g * g = z := Int.ediv_mul_cancel ht.gcd_dvd
    have pos {a : ℤ} (hp : 0 < a) (eq : a / g * g = a) : 0 < a / g := by
      by_contra! hn
      linarith [mul_nonpos_of_nonpos_of_nonneg hn (by omega : 0 ≤ g)]
    have hz' := pos hz dz
    have hlt : z/g < z := by nlinarith [mul_pos hz' (show 0 < g-1 by omega)]
    obtain ⟨q,hq⟩ := (isSquare_iff_exists_sq _).mp ha
    have ha' : IsSquare (((x/g : ℤ) : ℚ)*(y/g : ℤ)/2) := by
      refine (isSquare_iff_exists_sq _).mpr ⟨q/g,?_⟩
      have X : ((x / g : ℤ) : ℚ) * g = x := by exact_mod_cast dx
      have Y : ((y / g : ℤ) : ℚ) * g = y := by exact_mod_cast dy
      rw [← X, ← Y] at hq
      have hn : (g : ℚ) ≠ 0 := by exact_mod_cast (show g ≠ 0 by omega)
      field_simp
      linear_combination 2*hq
    exact no_square_area (pos hx dx) (pos hy dy) hz' ht.normalize ha'
termination_by z.toNat
decreasing_by all_goals apply (Int.toNat_lt_toNat (by omega)).mpr; exact hlt
/-- Two integral fourth powers with twice-square sum are equal. -/
theorem fourth_powers_eq_of_sum_twice_square {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (h : a^4+b^4 = 2*c^2) : a^4 = b^4 := by
  by_contra hne
  let u := a^4+b^4
  let v := 2*a^2*b^2
  have hdiff : u^2-v^2 = (a^4-b^4)^2 := by dsimp [u,v]; ring
  refine no_square_area (x := u^2-v^2) (y := 2*u*v) (z := u^2+v^2)
    (hdiff ▸ sq_pos_of_ne_zero (sub_ne_zero.mpr hne)) (by dsimp [u,v]; positivity)
    (by dsimp [u,v]; positivity) (by dsimp [PythagoreanTriple]; ring) ?_
  refine (isSquare_iff_exists_sq _).mpr ⟨((a^4-b^4)*2*a*b*c : ℤ),?_⟩
  have he : (u^2-v^2)*(2*u*v) = 2*((a^4-b^4)*2*a*b*c)^2 := by
    rw [hdiff]
    dsimp [u,v]
    linear_combination 4*a^2*b^2*(a^4-b^4)^2*h
  apply (div_eq_iff (by norm_num)).mpr
  exact_mod_cast (he.trans (mul_comm _ _))
end Submission.Obl.Mazur__exclude_genus_two_orders
