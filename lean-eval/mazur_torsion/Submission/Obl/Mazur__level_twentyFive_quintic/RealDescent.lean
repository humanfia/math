import Submission.Obl.Mazur__level_twentyFive_quintic.FifthPowers
import Submission.Obl.Mazur__level_twentyFive_quintic.GoldenIntegers
namespace Submission.Obl.Mazur__level_twentyFive_quintic
open QuadraticAlgebra
local instance realDescentPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
/-- The two cyclically conjugate factors of the primitive quartic are
coprime, and the unit ambiguity vanishes modulo five. -/
theorem golden_factor_fifth {m n v : ℤ} (hc : IsCoprime m n) (h5 : (5:ℤ) ∣ m)
    (hB : quarticB m n = v^5) :
    ∃ r s : ℤ, (⟨r,s⟩ : GoldenInt)^5 = ⟨n^2+m*n+m^2,m^2⟩ := by
  let L : GoldenInt := ⟨n^2+m*n+m^2,m^2⟩
  have hprod : L*star L=(v:GoldenInt)^5 := by
    rw [← algebraMap_norm_eq_mul_star]
    have hnorm : L.norm = quarticB m n := by dsimp [L,norm_def,quarticB]; ring
    rw [hnorm,hB,map_pow]
    rfl
  have hmL : IsCoprime L (m : GoldenInt) := by
    have hx := ((hc.symm.intCast (R := GoldenInt)).pow_left (m := 2)).add_mul_left_left
      (⟨n+m,m⟩ : GoldenInt)
    convert hx using 1
    ext <;> simp [L,pow_two]; ring
  obtain ⟨k,hk⟩ := h5
  have hd : (star L-L)^2 ∣ (m:GoldenInt)^5 := by
    use (k:GoldenInt)
    rw [hk]
    ext <;> simp [L,hk,pow_succ] <;> ring_nf; simp
  have hcL : IsCoprime L (star L) := by
    have hh := (hmL.pow_right (n := 5)).of_isCoprime_of_dvd_right hd
    rw [pow_two] at hh
    simpa using hh.of_mul_right_left.add_mul_right_right (1:GoldenInt)
  obtain ⟨g,u,hu⟩ := golden_associated_fifth hcL hprod
  have hg : (5:ℤ) ∣ (g^5).im := by
    refine ⟨g.im*quarticA (-g.re) g.im,?_⟩
    simp [pow_succ,quarticA]
    ring
  have hn : (n:ZMod 5) ≠ 0 := by
    intro he
    exact (show Prime (5:ℤ) by norm_num).not_isUnit
      (hc.isUnit_of_dvd' ⟨k,hk⟩ ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he))
  have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (show (5:ℤ) ∣ m from ⟨k,hk⟩)
  have hi := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hg
  have hre := congrArg (fun w : GoldenInt => (w.re : ZMod 5)) hu
  have him := congrArg (fun w : GoldenInt => (w.im : ZMod 5)) hu
  simp [L,hi,hm] at hre him
  have hgn : ((g^5).re : ZMod 5) ≠ 0 := by
    intro he
    exact (pow_ne_zero 2 hn) (by simpa [he] using hre.symm)
  have hu' : (5:ℤ) ∣ (u:GoldenInt).im :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (him.resolve_left hgn)
  obtain ⟨w,hw⟩ := golden_unit_fifth u u.isUnit hu'
  refine ⟨(g*w).re,(g*w).im,?_⟩
  change (g*w)^5 = L
  rwa [mul_pow,← hw]
/-- Coefficients of the fifth power in the golden-ratio basis. -/
private theorem coefficients {r s m n : ℤ}
    (h : (⟨r,s⟩ : GoldenInt)^5 = ⟨n^2+m*n+m^2,m^2⟩) :
    r^5+10*r^3*s^2+10*r^2*s^3+10*r*s^4+3*s^5 = n^2+m*n+m^2 ∧
    5*s*quarticA (-r) s=m^2 := by
  have h₁ := congrArg QuadraticAlgebra.re h
  have h₂ := congrArg QuadraticAlgebra.im h
  simp [pow_succ] at h₁ h₂
  constructor
  · linear_combination h₁
  · unfold quarticA
    linear_combination h₂
/-- The coefficient of φ is five times a square, and the residual quartic is
a square. -/
theorem golden_factor_coefficients {m n v : ℤ} (hm : m ≠ 0) (hc : IsCoprime m n)
    (h5 : (5:ℤ) ∣ m) (hB : quarticB m n = v^5) :
    ∃ r s k l : ℤ, IsCoprime r s ∧ k ≠ 0 ∧ s = 5*k^2 ∧ quarticA (-r) s = l^2 ∧
      (2*n+m)^2 = 4*r^5-15*r^4*s+10*r^3*s^2-20*r^2*s^3-5*r*s^4-3*s^5 := by
  obtain ⟨r,s,he⟩ := golden_factor_fifth hc h5 hB
  obtain ⟨h₁,h₂⟩ := coefficients he
  have hs : s ≠ 0 := by rintro rfl; exact pow_ne_zero 2 hm (by simpa using h₂.symm)
  let K := quarticA (-r) s
  have hK : 0 < K := quartic_pos hs
  have hpos : 0 < 5*s := pos_of_mul_pos_left (h₂ ▸ sq_pos_of_ne_zero hm) hK.le
  have hcop : IsCoprime r s := by
    apply Int.isCoprime_iff_nat_coprime.mpr
    apply Nat.coprime_of_dvd
    intro p hp hr hs
    have : Fact p.Prime := ⟨hp⟩
    have hr' := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr (Int.ofNat_dvd_left.mpr hr)
    have hs' := (ZMod.intCast_zmod_eq_zero_iff_dvd s p).mpr (Int.ofNat_dvd_left.mpr hs)
    have hm' : (m:ZMod p) = 0 := by
      simpa [hs'] using (congrArg (Int.cast : ℤ → ZMod p) h₂).symm
    have hn' : (n:ZMod p) = 0 := by
      simpa [hr',hs',hm'] using (congrArg (Int.cast : ℤ → ZMod p) h₁).symm
    exact (Nat.prime_iff_prime_int.mp hp).not_isUnit (hc.isUnit_of_dvd'
      ((ZMod.intCast_zmod_eq_zero_iff_dvd m p).mp hm') ((ZMod.intCast_zmod_eq_zero_iff_dvd n p).mp hn'))
  have hKs : IsCoprime K s := by
    have hh := (hcop.pow_left (m := 4)).add_mul_left_left
      (2*r^3+4*r^2*s+3*r*s^2+s^3)
    convert hh using 1
    dsimp [K,quarticA]; ring
  have hK5 : IsCoprime (5:ℤ) K := by
    apply (show Prime (5:ℤ) by norm_num).coprime_iff_not_dvd.mpr
    intro hd
    have hm' := (ZMod.intCast_zmod_eq_zero_iff_dvd m 5).mpr h5
    have hK' := (ZMod.intCast_zmod_eq_zero_iff_dvd K 5).mpr hd
    have he₁ := congrArg (Int.cast : ℤ → ZMod 5) h₁
    simp only [K,quarticA] at hK'
    push_cast at hK' he₁
    have hx : ((r:ZMod 5)+3*s)^4=0 := by
      linear_combination (norm := (ring_nf; reduce_mod_char)) hK'
    have hx' := eq_zero_of_pow_eq_zero hx
    have hn' : (n:ZMod 5)^2 = 0 := by
      rw [hm'] at he₁
      linear_combination (norm := (ring_nf; reduce_mod_char)) -he₁ +
        ((r:ZMod 5)+3*s)^4*hx'
    exact (show Prime (5:ℤ) by norm_num).not_isUnit
      (hc.isUnit_of_dvd' h5 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (eq_zero_of_pow_eq_zero hn')))
  have hc' := hK5.mul_left hKs.symm
  obtain ⟨j,hj | hj⟩ := Int.sq_of_isCoprime hc' h₂
  · obtain ⟨l,hl | hl⟩ := Int.sq_of_isCoprime hc'.symm ((mul_comm ..).trans h₂)
    · obtain ⟨k,hk⟩ := (show Prime (5 : ℤ) by norm_num).dvd_of_dvd_pow
        (show (5:ℤ) ∣ j^2 from ⟨s,hj.symm⟩)
      have hs' : s = 5*k^2 := by rw [hk] at hj; nlinarith only [hj]
      have hk' : k ≠ 0 := by rintro rfl; simp [hs] at hs'
      refine ⟨r,s,k,l,hcop,hk',hs',hl,?_⟩
      unfold quarticA at h₂
      linear_combination -4*h₁ + 3*h₂
    · nlinarith only [hK,hl,sq_nonneg l]
  · nlinarith only [hpos,hj,sq_nonneg j]
/-- Choose the primitive orientation of the quartic for which five divides its first argument. -/
theorem quintic_primitive_fifth {h z : ℚ} (hh : h ≠ 0)
    (hf : let N := z^2-(h^3+h+1)*z+h
          let D := (h^2-h+1)*z-h
          h^3*z*N^2+((1-h^5)*z-h)*N*D = h*z*(z-h)*D^2) :
    ∃ m n t : ℤ, m ≠ 0 ∧ IsCoprime m n ∧ (5:ℤ) ∣ m ∧ quarticB m n = t^5 := by
  obtain ⟨u,v,hA,hB⟩ := quintic_quartic_fifths hh hf
  rcases five_dvd_num_or_den hf with H|H
  · exact ⟨h.num,h.den,v,Rat.num_ne_zero.mpr hh,h.isCoprime_num_den,H,hB⟩
  · refine ⟨h.den,-h.num,u,by positivity,h.isCoprime_num_den.symm.neg_right,H,?_⟩
    rw [← hA]
    unfold quarticA quarticB
    ring
end Submission.Obl.Mazur__level_twentyFive_quintic
