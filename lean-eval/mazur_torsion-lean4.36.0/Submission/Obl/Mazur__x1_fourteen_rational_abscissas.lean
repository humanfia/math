import Submission.Lib.TwoDescentArithmetic
namespace Submission.Obl.Mazur__x1_fourteen_rational_abscissas
open Submission.Lib.TwoDescentArithmetic
private lemma ht_mul (a x : ℚ) : ratHeight (a*x) ≤ ratHeight a * ratHeight x := by
  have h := Height.mulHeight₁_mul_le a x
  simp only [← cast_ratHeight, ← Int.cast_mul, Int.cast_le] at h
  exact h
private lemma primal_class {x y : ℚ} (hx : x ≠ 0) (he : y^2 = x*(x^2-11*x+32)) :
    IsSquare x ∨ IsSquare (32/x) := by
  obtain ⟨d,e,u,v,w,hd,hde,hu,hv,hcop,hx',hw⟩ := quartic_cover (-11) 32 (y := y) hx
    (by push_cast; linear_combination he)
  have hxpos : 0 < x := by
    have : 0 < x^2-11*x+32 := by nlinarith [sq_nonneg (2*x-11)]
    exact lt_of_le_of_ne ((mul_nonneg_iff_of_pos_right this).mp (he ▸ sq_nonneg y)) (Ne.symm hx)
  have hdpos : 0 < d := by
    have : (0:ℚ) < d := pos_of_mul_pos_left (hx' ▸ hxpos) (sq_nonneg _)
    exact_mod_cast this
  have hdiv : d ∣ 2 := (hd.dvd_pow_iff_dvd (by decide : 5 ≠ 0)).mp ⟨e,hde⟩
  have hle := Int.le_of_dvd (by decide : (0:ℤ)<2) hdiv
  have hu' : (u:ℚ) ≠ 0 := by exact_mod_cast hu
  have hv' : (v:ℚ) ≠ 0 := by exact_mod_cast hv
  interval_cases d
  · exact Or.inl ⟨(u:ℚ)/v,by simpa [pow_two] using hx'⟩
  · refine Or.inr ⟨4*v/u,?_⟩
    rw [hx']; push_cast; field_simp; ring
private lemma no_negative_cover {u v w : ℤ} (hc : IsCoprime u v)
    (h : w^2 = -u^4 + 22*u^2*v^2 + 7*v^4) : False := by
  have test : ∀ U V W : ZMod 16, W^2 = -U^4+22*U^2*V^2+7*V^4 →
      8*U = 0 ∧ 8*V = 0 := by decide
  obtain ⟨hu,hv⟩ := test u v w (by simpa using congrArg (Int.castRingHom (ZMod 16)) h)
  obtain ⟨p,q,hh⟩ := hc
  have hb : (p : ZMod 16)*u + q*v = 1 := by simpa using congrArg (Int.castRingHom (ZMod 16)) hh
  have hh' : (8:ZMod 16) = 0 := by linear_combination -8*hb+(p:ZMod 16)*hu+(q:ZMod 16)*hv
  exact (by decide : (8:ZMod 16) ≠ 0) hh'
private lemma dual_class {x y : ℚ} (hx : x ≠ 0) (he : y^2 = x*(x^2+22*x-7)) :
    IsSquare x ∨ IsSquare (-7/x) := by
  obtain ⟨d,e,u,v,w,hd,hde,hu,hv,hcop,hx',hw⟩ := quartic_cover 22 (-7) (y := y) hx
    (by push_cast; linear_combination he)
  have hdiv : d ∣ 7 := by simpa using (show d ∣ (-7:ℤ) from ⟨e,hde⟩)
  have hp := Int.le_of_dvd (by decide : (0:ℤ)<7) hdiv
  have hn := Int.le_of_dvd (by decide : (0:ℤ)<7) ((neg_dvd).mpr hdiv)
  have hu' : (u:ℚ) ≠ 0 := by exact_mod_cast hu
  have hv' : (v:ℚ) ≠ 0 := by exact_mod_cast hv
  have hlow : -7 ≤ d := by omega
  have hd' : d = 1 ∨ d = -7 ∨ d = -1 ∨ d = 7 := by
    interval_cases d <;> norm_num at *
  rcases hd' with rfl | rfl | rfl | rfl
  · exact Or.inl ⟨(u:ℚ)/v,by simpa [pow_two] using hx'⟩
  · refine Or.inr ⟨(v:ℚ)/u,?_⟩
    rw [hx']; push_cast; field_simp
  · have hh : e = 7 := by linarith
    subst e
    exact (no_negative_cover (w := w) hcop (by linear_combination hw)).elim
  · have hh : e = -1 := by linarith
    subst e
    exact (no_negative_cover (w := w) hcop.symm (by linear_combination hw)).elim
private lemma square_rep (a b : ℚ) (hb : b ≠ 0) {x y : ℚ} (hx : x ≠ 0)
    (he : y^2 = x*(x^2+a*x+b)) (hs : IsSquare x ∨ IsSquare (b/x)) :
    ∃ u w : ℚ, u ≠ 0 ∧ w^2 = u*(u^2+a*u+b) ∧ IsSquare u ∧
      u+a+b/u = x+a+b/x ∧ (u = x ∨ u = b/x) := by
  rcases hs with hs | hs
  · exact ⟨x,y,hx,he,hs,rfl,.inl rfl⟩
  refine ⟨b/x,b*y/x^2,div_ne_zero hb hx,?_,hs,?_,.inr rfl⟩
  · rw [div_pow,mul_pow,he]; field_simp; ring
  · field_simp; ring
/-- A square x-coordinate can be lifted through both two-isogenies,
retaining square coordinates by interchanging the two points in each fiber. -/
private theorem smaller_candidate {x y : ℚ} (hx : x ≠ 0) (hs : IsSquare x)
    (he : y^2 = x*(x^2-11*x+32)) :
    ∃ u w : ℚ, u ≠ 0 ∧ w^2 = u*(u^2-11*u+32) ∧ IsSquare u ∧
      ratHeight u ^ 4 ≤ 1799884800 * ratHeight x ∧
      (u = 4 ∨ u = 8 → x = 4) := by
  obtain ⟨s,hs⟩ := hs
  have hs' : s ≠ 0 := by intro h; simp [h] at hs; contradiction
  obtain ⟨z,v,hz,hev,hi,_⟩ := square_preimage 22 (-7) (by decide) (x := 4*x) (y := 8*y)
    (s := 2*s) (mul_ne_zero (by decide) hs') (by rw [hs]; ring) (by linear_combination 64*he)
  have hev' : v^2 = z*(z^2+22*z-7) := by linear_combination hev
  obtain ⟨q,p,hq,hpq,hsq,hiq,_⟩ := square_rep 22 (-7) (by decide) hz hev (dual_class hz hev')
  obtain ⟨s,hs⟩ := hsq
  obtain ⟨j,k,hj,hkj,hqi,_⟩ := square_preimage (-11) 32 (by decide) (x := q) (y := p)
    (s := s) (by rintro rfl; simp at hs; contradiction) (by rw [hs]; ring)
    (by linear_combination hpq)
  have hkj' : k^2 = j*(j^2-11*j+32) := by linear_combination hkj
  obtain ⟨u,w,hu,hwu,hsu,hiu,_⟩ := square_rep (-11) 32 (by decide) hj hkj (primal_class hj hkj')
  have h₁ : u+(-11)+32/u = q := hiu.trans hqi.symm
  have h₂ : q+22+-7/q = 4*x := hiq.trans hi.symm
  have hU := height_two_isogeny (-11) 32 (by decide) hu
  have hQ := height_two_isogeny 22 (-7) (by decide) hq
  norm_num only [Int.cast_ofNat,Int.cast_neg,Int.reduceAbs,Int.reduceAdd,Int.reduceMul] at hU hQ
  rw [h₁] at hU
  rw [h₂] at hQ
  have hX := ht_mul 4 x
  rw [show ratHeight 4 = 4 by rfl] at hX
  refine ⟨u,w,hu,by linear_combination hwu,hsu,?_,?_⟩
  · have hh := pow_le_pow_left₀ (sq_nonneg _) hU 2
    nlinarith
  · rintro (h|h) <;> rw [h] at h₁ <;> norm_num at h₁ <;> rw [← h₁] at h₂ <;>
      norm_num at h₂ <;> linarith
private def coverValue (m n : ℕ) : ℤ := (m:ℤ)^4 - 11*(m:ℤ)^2*(n:ℤ)^2+32*(n:ℤ)^4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem small_covers :
    ∀ m n : Fin 36, n.val ≠ 0 →
      (coverValue m n).sqrt ^ 2 = coverValue m n → m.val^2 = 4*n.val^2 := by
  decide +kernel
private lemma square_of_small_height {x y : ℚ} (he : y^2 = x*(x^2-11*x+32))
    (hx : x ≠ 0) (hs : IsSquare x) (hh : ratHeight x ≤ 1225) : x = 4 := by
  obtain ⟨r,hr⟩ := hs
  rw [← sq] at hr
  have h0 : r ≠ 0 := by rintro rfl; simp at hr; contradiction
  have hh' := Height.mulHeight₁_pow r 2
  rw [← hr, ← cast_ratHeight, ← cast_ratHeight, ← Int.cast_pow, Int.cast_inj] at hh'
  have hl : ratHeight r ≤ 35 := by nlinarith
  have hm : (r.num.natAbs : ℤ) ≤ 35 := by
    rw [← Int.abs_eq_natAbs]; exact (le_max_left ..).trans hl
  have hn : (r.den : ℤ) ≤ 35 := (le_max_right ..).trans hl
  have hnq : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  have hsq : IsSquare (coverValue r.num.natAbs r.den) := Rat.isSquare_intCast_iff.mp (by
    refine ⟨(y/r)*r.den^2,?_⟩
    unfold coverValue
    simp only [← Int.abs_eq_natAbs, ← abs_pow, abs_of_nonneg (sq_nonneg r.num),
      abs_of_nonneg (show 0 ≤ r.num^4 by positivity)]
    push_cast
    have he' : (y/r)^2 = r^4-11*r^2+32 := by
      rw [div_pow,he,hr]; field_simp
    rw [← sq, mul_pow, he']
    rw [← (eq_div_iff hnq).mp r.num_div_den.symm]
    ring)
  obtain ⟨w, hw⟩ := hsq
  have hv := (Int.exists_mul_self _).mp ⟨w,hw.symm⟩
  have htest := small_covers ⟨r.num.natAbs,by omega⟩ ⟨r.den,by omega⟩ r.den_ne_zero
    (by simpa [pow_two] using hv)
  change r.num.natAbs^2 = 4*r.den^2 at htest
  rw [hr, ← r.num_div_den]
  field_simp
  have hpow : (r.num.natAbs:ℤ)^2 = 4*(r.den:ℤ)^2 := by exact_mod_cast htest
  rw [← Int.abs_eq_natAbs, ← abs_pow, abs_of_nonneg (sq_nonneg _)] at hpow
  rw [mul_comm] at hpow
  exact_mod_cast hpow
private theorem primal_points_square (x y : ℚ) (he : y^2 = x*(x^2-11*x+32))
    (hx : x ≠ 0) (hs : IsSquare x) : x = 4 ∨ x = 8 := by
  generalize hn : (ratHeight x).toNat = n
  induction n using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases hsmall : ratHeight x ≤ 1225
    · exact .inl (square_of_small_height he hx hs hsmall)
    obtain ⟨u,w,hu,hwu,hsu,hb,hback⟩ := smaller_candidate hx hs he
    have hpos : 0 < ratHeight u := lt_of_lt_of_le (Int.natCast_pos.mpr u.den_pos) (le_max_right ..)
    have hlt : ratHeight u < ratHeight x := by
      by_contra! hh
      have hsq := pow_le_pow_left₀ (by omega : 0 ≤ ratHeight x) hh 4
      have hcube := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 1225) (lt_of_not_ge hsmall).le 3
      nlinarith [mul_le_mul_of_nonneg_right hcube (by omega : 0 ≤ ratHeight x)]
    have hrec := ih (ratHeight u).toNat (by omega) u w hwu hu hsu rfl
    exact .inl (hback hrec)
/-- Rational x-coordinates on the conductor 14 model, obtained by elementary
descent through the isogenies in both directions. -/
theorem model_fourteen_points (x y : ℚ) (he : y^2 = x*(x^2-11*x+32)) :
    x = 0 ∨ x = 4 ∨ x = 8 := by
  by_cases hx : x = 0
  · exact .inl hx
  have he' : y^2 = x*(x^2+(-11)*x+32) := by linear_combination he
  obtain ⟨u,w,hu,hw,hs,_,heq⟩ := square_rep (-11) 32 (by decide) hx he' (primal_class hx he)
  have hh := primal_points_square u w (by linear_combination hw) hu hs
  right
  rcases heq with rfl | heq
  · exact hh
  · rw [heq] at hh
    rcases hh with hh | hh <;> field_simp at hh
    · right; linarith
    · left; linarith
end Submission.Obl.Mazur__x1_fourteen_rational_abscissas
theorem Submission.Mazur.x1_fourteen_rational_abscissas :
    ∀ x y : ℚ, y^2 = x*(x^2-11*x+32) → x = 0 ∨ x = 4 ∨ x = 8 :=
  Submission.Obl.Mazur__x1_fourteen_rational_abscissas.model_fourteen_points
