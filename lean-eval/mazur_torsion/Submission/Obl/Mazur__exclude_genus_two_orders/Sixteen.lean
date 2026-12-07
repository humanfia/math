import Submission.Obl.Mazur__exclude_genus_two_orders.FermatTriangle
namespace Submission.Obl.Mazur__exclude_genus_two_orders
/-- The squarefree part of m²+n² divides 2 when the homogenized level-16
quintic is a square. -/
private theorem square_class_of_sum {m n : ℤ} (hn : 0 < n) (g : IsCoprime m n)
    (h : IsSquare (m*n*(m^2+n^2)*(n^2+2*m*n-m^2))) :
    ∃ e : ℤ, m^2+n^2 = e^2 ∨ m^2+n^2 = 2*e^2 := by
  let F := m^2+n^2
  let G := n^2+2*m*n-m^2
  have hF : 0 < F := by dsimp [F]; positivity
  obtain ⟨e,d,hed,hd⟩ := exists_sq_mul_squarefree F
  have he : e ≠ 0 := by intro hz; simp [hz] at hed; omega
  have dpos : 0 < d := by
    by_contra! hneg
    linarith [mul_nonpos_of_nonneg_of_nonpos (sq_nonneg e) hneg]
  have dvdF : d ∣ F := ⟨e^2, hed.symm.trans (mul_comm _ _)⟩
  have cop := (Int.isCoprime_of_sq_sum' g).of_isCoprime_of_dvd_left dvdF
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  change m*n*F*G = w^2 at hw
  have dh : IsSquare (d*(m*n*G)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨(w : ℚ)/e,?_⟩
    have he' := Int.cast_ne_zero (α := ℚ).mpr he
    push_cast
    field_simp
    exact_mod_cast (show d*m*n*G*e^2 = w^2 by
      rw [← hed] at hw
      linear_combination hw)
  have dvdG := cop.dvd_of_dvd_mul_left (hd.dvd_of_isSquare_mul dh)
  have dvd8 : d ∣ (2:ℤ)^3 := by
    apply (IsCoprime.mul_right_iff.mp cop).2.pow_right.dvd_of_dvd_mul_right (z := n^4)
    convert dvd_sub (dvdF.mul_left (4*n^2)) ((dvd_add dvdF dvdG).mul_right (2*n*(m-n))) using 1
    dsimp [F,G]
    ring
  have d2 := hd.dvd_pow_iff_dvd (by decide : 3 ≠ 0) |>.mp dvd8
  have hdle := Int.le_of_dvd (by decide : (0:ℤ) < 2) d2
  refine ⟨e,?_⟩
  rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
  · exact Or.inl (by simpa [F] using hed.symm)
  · exact Or.inr (by simpa [F, mul_comm] using hed.symm)
private theorem level16_integral {m n : ℤ} (hm : m ≠ 0) (hn : 0 < n) (hcop : IsCoprime m n)
    (h : IsSquare (m*n*(m^2+n^2)*(n^2+2*m*n-m^2))) : m^2 = n^2 := by
  let F := m^2+n^2
  let G := n^2+2*m*n-m^2
  have fm : IsCoprime F m := Int.isCoprime_of_sq_sum hcop.symm
  have fn : IsCoprime F n := by simpa [F,add_comm] using Int.isCoprime_of_sq_sum hcop
  have gm : IsCoprime m G := by
    convert (hcop.pow_right (n := 2)).add_mul_left_right (2*n-m) using 1
    dsimp [G]
    ring
  have gn : IsCoprime n G := by
    convert (hcop.symm.pow_right (n := 2)).neg_right.add_mul_left_right (n+2*m) using 1
    dsimp [G]
    ring
  have h₁ := (hcop.mul_right fm.symm).mul_right gm
  have h₂ := (hcop.symm.mul_right fn.symm).mul_right gn
  obtain ⟨w,hw⟩ := (isSquare_iff_exists_sq _).mp h
  change m*n*F*G = w^2 at hw
  obtain ⟨a,ea⟩ := Int.sq_of_isCoprime h₁ (show m*(n*F*G) = w^2 by linear_combination hw)
  obtain ⟨b,eb⟩ := Int.sq_of_isCoprime h₂ (show n*(m*F*G) = w^2 by linear_combination hw)
  have ha : a ≠ 0 := by rintro rfl; simp_all
  have hb : b ≠ 0 := by rintro rfl; simp_all
  have em : m^2 = a^4 := by rcases ea with e | e <;> rw [e] <;> ring
  have en : n^2 = b^4 := by rcases eb with e | e <;> rw [e] <;> ring
  obtain ⟨c,hs | hs⟩ := square_class_of_sum hn hcop h
  · exact (not_fermat_42 ha hb (em ▸ en ▸ hs)).elim
  · rw [em,en]
    exact fourth_powers_eq_of_sum_twice_square ha hb (em ▸ en ▸ hs)
/-- Affine rational points on y²=x(x²+1)(1+2x−x²) have x in {0,1,−1}. -/
theorem level16_rational_points (x y : ℚ)
    (h : y^2 = x*(x^2+1)*(1+2*x-x^2)) : x = 0 ∨ x = 1 ∨ x = -1 := by
  let m := x.num
  let n : ℤ := x.den
  have hn : 0 < n := by dsimp [n]; exact_mod_cast x.den_pos
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have ex : (m : ℚ)/n = x := x.num_div_den
  by_cases hm : m = 0
  · left; simpa [hm] using ex.symm
  have hh : IsSquare (m*n*(m^2+n^2)*(n^2+2*m*n-m^2)) := by
    apply Rat.isSquare_intCast_iff.mp
    refine (isSquare_iff_exists_sq _).mpr ⟨y*(n : ℚ)^3,?_⟩
    push_cast
    rw [← ex] at h
    field_simp at h
    linear_combination -(n : ℚ)*h
  rcases eq_or_eq_neg_of_sq_eq_sq _ _
    (level16_integral hm hn x.isCoprime_num_den hh) with he | he
  · right; left; rw [← ex,he]; exact div_self hn'
  · right; right; rw [← ex,he]; simp [hn']
end Submission.Obl.Mazur__exclude_genus_two_orders
