import Mathlib
namespace Submission.Obl.Mazur__level_twentyFive_quintic
local instance localFivePrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private def plane {R : Type*} [CommRing R] (h z : R) : R :=
  let N := z^2 - (h^3+h+1)*z+h
  let D := (h^2-h+1)*z-h
  h^3*z*N^2 + ((1-h^5)*z-h)*N*D - h*z*(z-h)*D^2
/-- Bihomogenization in the parameter and the root coordinates. -/
private def homogeneous {R : Type*} [CommRing R] (a b x y : R) : R :=
  let N := b^3*x^2 - (a^3+a*b^2+b^3)*x*y + a*b^2*y^2
  let D := (a^2-a*b+b^2)*x-a*b*y
  a^3*b*x*N^2 + ((b^5-a^5)*x-a*b^4*y)*N*D*y - a*x*(b*x-a*y)*D^2*b^4*y
private theorem homogeneous_scale {R : Type*} [CommRing R] (h b z y : R) :
    homogeneous (h*b) b (z*y) y = b^10*y^5*plane h z := by
  unfold homogeneous plane
  ring
private theorem mod_five (a z : ZMod 5) (h : plane a z = 0) :
    a = 0 ∨ a = 3 ∧ z = 4 := by
  exact (by decide : ∀ c v : ZMod 5, plane c v = 0 → c = 0 ∨ c = 3 ∧ v = 4) a z h
private theorem lift_value (a w : ZMod 125) :
    plane (3+5*a) (4+5*w) = 75 := by
  unfold plane
  ring_nf
  reduce_mod_char
private theorem no_unit_root (a z : ZMod 125) (ha : IsUnit a) : plane a z ≠ 0 := by
  intro h
  let f := ZMod.castHom (by decide : 5 ∣ 125) (ZMod 5)
  have h0 : plane (f a) (f z) = 0 := by
    simpa [plane,f] using congrArg f h
  obtain h₁ | ⟨h₁,h₂⟩ := mod_five (f a) (f z) h0
  · exact (ha.map f).ne_zero h₁
  obtain ⟨a',rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨z',rfl⟩ := ZMod.intCast_surjective z
  change f (a' : ZMod 125) = 3 at h₁
  rw [map_intCast] at h₁ h₂
  obtain ⟨k,hk⟩ : (5:ℤ) ∣ a'-3 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by simp [h₁])
  obtain ⟨l,hl⟩ : (5:ℤ) ∣ z'-4 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by simp [h₂])
  rw [show a' = 3+5*k by omega,show z' = 4+5*l by omega] at h
  push_cast at h
  rw [lift_value] at h
  exact (by decide : (75 : ZMod 125) ≠ 0) h
private theorem unit_mod {r : ℤ} (hr : ¬(5:ℤ) ∣ r) : IsUnit (r : ZMod 125) := by
  have hc := (show Prime (5 : ℤ) by norm_num).coprime_iff_not_dvd.mpr hr
  obtain ⟨u,v,e⟩ := hc.symm.pow_right (n := 3)
  have h : (u : ZMod 125)*r = 1 := by
    have t := congrArg (Int.cast : ℤ → ZMod 125) e
    push_cast at t
    change (u : ZMod 125)*r + (v : ZMod 125)*125 = 1 at t
    simpa [show (125 : ZMod 125) = 0 from rfl] using t
  exact isUnit_iff_dvd_one.mpr ⟨u, by rw [mul_comm]; exact h.symm⟩
/-- In a primitive parameter for a rational root, five divides the numerator
or the denominator. The unique unit-parameter residue modulo five fails to
lift modulo 125. -/
theorem five_dvd_num_or_den {h z : ℚ}
    (hf : let N := z^2-(h^3+h+1)*z+h
          let D := (h^2-h+1)*z-h
          h^3*z*N^2+((1-h^5)*z-h)*N*D = h*z*(z-h)*D^2) :
    (5:ℤ) ∣ h.num ∨ (5:ℤ) ∣ (h.den:ℤ) := by
  let a := h.num
  let b : ℤ := h.den
  let x := z.num
  let y : ℤ := z.den
  have he : homogeneous a b x y = 0 := by
    apply Int.cast_injective (α := ℚ)
    have ht := homogeneous_scale h (b : ℚ) z (y : ℚ)
    have h1 : h*b = (a:ℚ) := by simp [a,b]
    have h2 : z*y = (x:ℚ) := by simp [x,y]
    rw [h1,h2] at ht
    have hp : plane h z = 0 := sub_eq_zero.mpr hf
    rw [hp,mul_zero] at ht
    simpa [homogeneous] using ht
  by_contra! hc
  have ha : ¬(5:ℤ) ∣ a := hc.1
  have hb : ¬(5:ℤ) ∣ b := hc.2
  have hy : ¬(5:ℤ) ∣ y := by
    intro hy
    have h₁ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 5).mpr hy
    have h₂ := congrArg (Int.cast : ℤ → ZMod 5) he
    have hA : (a : ZMod 5) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ha
    have hB : (b : ZMod 5) ≠ 0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
    have hX : (x : ZMod 5) = 0 := by
      by_contra hn
      simp [homogeneous,h₁,hA,hB,hn] at h₂
    exact (show Prime (5 : ℤ) by norm_num).not_isUnit
      (z.isCoprime_num_den.isUnit_of_dvd' ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hX) hy)
  obtain ⟨B,hB⟩ := unit_mod hb
  obtain ⟨Y,hY⟩ := unit_mod hy
  have hcast : homogeneous (a : ZMod 125) (b : ZMod 125) (x : ZMod 125) (y : ZMod 125) = 0 := by
    simpa [homogeneous] using congrArg (Int.cast : ℤ → ZMod 125) he
  rw [← hB,← hY] at hcast
  let c := (a : ZMod 125)*(↑B⁻¹ : ZMod 125)
  let t := (x : ZMod 125)*(↑Y⁻¹ : ZMod 125)
  have h₁ : c*B = (a : ZMod 125) := by simp [c,mul_assoc]
  have h₂ : t*Y = (x : ZMod 125) := by simp [t,mul_assoc]
  have hs := homogeneous_scale c (B : ZMod 125) t (Y : ZMod 125)
  rw [h₁,h₂,hcast] at hs
  exact no_unit_root c t ((unit_mod ha).mul B⁻¹.isUnit)
    (((B.isUnit.pow 10).mul (Y.isUnit.pow 5)).mul_right_eq_zero.mp hs.symm)
end Submission.Obl.Mazur__level_twentyFive_quintic
