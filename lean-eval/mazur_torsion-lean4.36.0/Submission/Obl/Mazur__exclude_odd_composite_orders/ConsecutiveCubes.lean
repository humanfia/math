import Mathlib
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
/-- A point on the affine cubic (with equation `w³ = d(d-1)`) yields a sum of
two integer cubes.  The three factors obtained by clearing denominators are
pairwise coprime. -/
theorem consecutive_product_ne_cube {d : ℚ} (h₀ : d ≠ 0) (h₁ : d ≠ 1) (w : ℚ) :
    d * (d - 1) ≠ w ^ 3 := by
  intro he
  let a := d.num
  let b : ℤ := d.den
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hd : d * (b : ℚ) = a := by
    simp [a, b]
  let z : ℚ := w * b
  have hprod : z ^ 3 = ((a * (a - b) * b : ℤ) : ℚ) := by
    push_cast
    dsimp [z]
    rw [← hd, mul_pow, ← he]
    ring
  have hz : z.den = 1 := by
    have hh := congrArg Rat.den hprod
    rw [Rat.den_pow, Rat.den_intCast] at hh
    exact Nat.dvd_one.mp (hh ▸ dvd_pow_self z.den (by decide : 3 ≠ 0))
  have hprod' : a * (a - b) * b = z.num ^ 3 := by
    exact_mod_cast (show ((a * (a - b) * b : ℤ) : ℚ) = (z.num : ℚ) ^ 3 by
      rw [(Rat.den_eq_one_iff z).mp hz, hprod])
  have hab : IsCoprime a b := d.isCoprime_num_den
  obtain ⟨u,v,huv⟩ := hab
  have h₁₂ : IsCoprime a (a-b) :=
    ⟨u+v,-v,by linear_combination huv⟩
  have h₂₃ : IsCoprime (a-b) b :=
    ⟨u,u+v,by linear_combination huv⟩
  obtain ⟨⟨t, ht⟩, k, hk⟩ := Int.eq_pow_of_mul_eq_pow_odd
    ((show IsCoprime a b from ⟨u,v,huv⟩).mul_left h₂₃) (by decide : Odd 3) hprod'
  obtain ⟨⟨i, hi⟩, j, hj⟩ := Int.eq_pow_of_mul_eq_pow_odd h₁₂ (by decide : Odd 3) ht
  have ha : a ≠ 0 := Rat.num_ne_zero.mpr h₀
  have hab' : a ≠ b := by
    intro hab
    apply h₁
    apply mul_right_cancel₀ (show (b : ℚ) ≠ 0 by exact_mod_cast hb)
    simp [hd, hab]
  apply fermatLastTheoremFor_iff_int.mp fermatLastTheoremThree j k i
    (fun h => sub_ne_zero.mpr hab' (by simpa [h] using hj))
    (fun h => hb (by simpa [h] using hk))
    (fun h => ha (by simpa [h] using hi))
  linear_combination hi - hj - hk
end Submission.Obl.Mazur__exclude_odd_composite_orders
