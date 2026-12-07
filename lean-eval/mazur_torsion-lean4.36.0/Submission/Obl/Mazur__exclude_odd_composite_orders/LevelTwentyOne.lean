import Submission.Obl.Mazur__exclude_odd_composite_orders.ThreeSeven
namespace Submission.Obl.Mazur__exclude_odd_composite_orders
private theorem reduced_mod {p : ℕ} [Fact p.Prime] (s : ℚ) :
    (s.num : ZMod p) ≠ 0 ∨ (s.den : ZMod p) ≠ 0 := by
  obtain ⟨u,v,huv⟩ := s.isCoprime_num_den
  have h : (u : ZMod p)*s.num + (v : ZMod p)*s.den = 1 := by simpa using congrArg (Int.cast : ℤ → ZMod p) huv
  by_contra! hn
  simp [hn.1,hn.2] at h
private theorem polynomials_ne (s : ℚ) :
    s^2+5*s+1 ≠ 0 ∧ s^4+14*s^3+63*s^2+70*s-7 ≠ 0 := by
  let a := s.num
  let b : ℤ := s.den
  have hb : (b : ℚ) ≠ 0 := by dsimp [b]; positivity
  have he : s = (a : ℚ)/b := s.num_div_den.symm
  have hmod : (a : ZMod 2) ≠ 0 ∨ (b : ZMod 2) ≠ 0 := reduced_mod s
  constructor <;> intro h <;> rw [he] at h <;> field_simp [hb] at h
  · have hh : a^2+5*a*b+b^2 = 0 := by
      apply Int.cast_injective (α := ℚ); push_cast; linear_combination h
    have hf : ∀ u v : ZMod 2, u ≠ 0 ∨ v ≠ 0 → u^2+5*u*v+v^2 ≠ 0 := by decide
    exact hf _ _ hmod (by simpa using congrArg (Int.cast : ℤ → ZMod 2) hh)
  · have hh : a^4+14*a^3*b+63*a^2*b^2+70*a*b^3-7*b^4 = 0 := by
      exact_mod_cast (show (a : ℚ)^4+14*(a : ℚ)^3*b+63*(a : ℚ)^2*b^2+70*(a : ℚ)*b^3-7*b^4 = 0 by
        linear_combination h)
    have hf : ∀ u v : ZMod 2, u ≠ 0 ∨ v ≠ 0 →
        u^4+14*u^3*v+63*u^2*v^2+70*u*v^3-7*v^4 ≠ 0 := by decide
    exact hf _ _ hmod (by simpa using congrArg (Int.cast : ℤ → ZMod 2) hh)
private theorem quartic_twentyOne {s t : ℚ} (hs : s ≠ 0)
    (hj : (t+27)*(t+3)^3*s = (s^2+13*s+49)*(s^2+5*s+1)^3*t) :
    ∃ X : ℚ, X ≠ 0 ∧ X^4-7*X^3-3*s*X^2-s^2*X+s^2 = 0 := by
  obtain ⟨B, hB_def⟩ : ∃ B : ℚ, B = s^4+14*s^3+63*s^2+70*s-7 := ⟨_, rfl⟩
  have hB : B ≠ 0 := hB_def ▸ (polynomials_ne s).2
  obtain ⟨r, hr_def⟩ : ∃ r : ℚ, r = (t^2+18*t-27)/B := ⟨_, rfl⟩
  have hr : r*B = t^2+18*t-27 := by rw [hr_def]; exact div_mul_cancel₀ _ hB
  have ht : t = s*r^2 := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hB)
    calc
      t*B^2 = s*(t^2+18*t-27)^2 := by rw [hB_def]; linear_combination -hj
      _ = _ := by rw [← hr]; ring
  have hG : s^2*r^4+18*s*r^2-B*r-27 = 0 := by rw [ht] at hr; linear_combination -hr
  have hden : s+4-r ≠ 0 := by
    intro he
    rw [show r = s+4 by linarith, hB_def] at hG
    apply pow_ne_zero 3 (polynomials_ne s).1
    linear_combination hG
  obtain ⟨X, hX_def⟩ : ∃ X : ℚ, X = (s*r+s+1)/(s+4-r) := ⟨_, rfl⟩
  have hX : X^4-7*X^3-3*s*X^2-s^2*X+s^2 = 0 := by
    rw [hX_def]; field_simp [hden]
    rw [hB_def] at hG
    linear_combination (s^2+5*s+1)*hG
  exact ⟨X,fun he => hs (by simpa [he] using hX),hX⟩
private theorem seven_lift_mod_five {s d : ℚ} (h : s*(d*(d-1)) = d^3-8*d^2+5*d+1)
    (hex : s = -8 ∨ 8*s = -49 ∨ 2*s = -49 ∨ s = -2) : False := by
  obtain ⟨c,k,hk,he⟩ : ∃ c k : ℤ, (k : ℚ)*s = c ∧
      ((c = -8 ∧ k = 1) ∨ (c = -49 ∧ k = 8) ∨ (c = -49 ∧ k = 2) ∨ (c = -2 ∧ k = 1)) := by
    rcases hex with hh | hh | hh | hh
    · exact ⟨-8,1,by simpa using hh,by decide⟩
    · exact ⟨-49,8,by simpa using hh,by decide⟩
    · exact ⟨-49,2,by simpa using hh,by decide⟩
    · exact ⟨-2,1,by simpa using hh,by decide⟩
  let a := d.num
  let b : ℤ := d.den
  have hb : (b : ℚ) ≠ 0 := by dsimp [b]; positivity
  have hd : d = (a : ℚ)/b := d.num_div_den.symm
  have hf : k*(a^3-8*a^2*b+5*a*b^2+b^3) - c*a*(a-b)*b = 0 := by
    rw [hd] at h
    field_simp [hb] at h
    apply Int.cast_injective (α := ℚ)
    push_cast
    linear_combination -k*h + a*(a-b)*b*hk
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hmod : (a : ZMod 5) ≠ 0 ∨ (b : ZMod 5) ≠ 0 := reduced_mod d
  have htest : ∀ C K a b : ZMod 5, (a ≠ 0 ∨ b ≠ 0) →
      ((C = -8 ∧ K = 1) ∨ (C = -49 ∧ K = 8) ∨ (C = -49 ∧ K = 2) ∨ (C = -2 ∧ K = 1)) →
      K*(a^3-8*a^2*b+5*a*b^2+b^3) - C*a*(a-b)*b ≠ 0 := by decide
  apply htest c k a b hmod _ (by simpa using congrArg (Int.cast : ℤ → ZMod 5) hf)
  rcases he with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
theorem level_twentyOne (E : WeierstrassCurve ℚ) [E.IsElliptic] (P : E.toAffine.Point)
    (ho : addOrderOf P = 21) :
    ∃ u v : ℚ, v^2 = u*(u+9)*(u+16) ∧ u ∉ ({0,-9,-16,12,-12} : Finset ℚ) := by
  obtain ⟨d,s,t,_,_,hs,_,hd,hj⟩ := three_seven_parameters E P ho
  obtain ⟨X,hX,hf⟩ := quartic_twentyOne hs hj
  refine ⟨4*X-16,12*X+8*s*(X-1)/X,?_,?_⟩
  · field_simp [hX]
    linear_combination -64*(X-1)*hf
  · intro he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    apply seven_lift_mod_five hd
    rcases he with h | h | h | h | h
    · left
      rw [show X = 4 by linarith] at hf
      nlinarith only [hf, sq_nonneg (s+8)]
    · right; left
      rw [show X = 7/4 by linarith] at hf
      nlinarith only [hf, sq_nonneg (8*s+49)]
    · exact (hX (by linarith)).elim
    · right; right; left
      rw [show X = 7 by linarith] at hf
      have hh : s*(2*s+49) = 0 := by linear_combination (-1/3)*hf
      linarith [(mul_eq_zero.mp hh).resolve_left hs]
    · right; right; right
      rw [show X = 1 by linarith] at hf
      linarith
end Submission.Obl.Mazur__exclude_odd_composite_orders
