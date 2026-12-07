import Submission.Obl.Mazur__level_twentyFive_quintic.GeneratorTen
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
noncomputable section
local instance independenceDecidableEq : DecidableEq K := Classical.decEq K
local instance : CharZero LocalFive := ⟨fun _ _ h => Nat.cast_injective (R := K) (by simpa using congrArg intoK h)⟩
private def integralModel : Tangent.IntegralModel intoK curve.toAffine where
  h1 := rfl
  h3 := rfl
  A := intoLocal (-(a+b+c))
  B := intoLocal (a*b+b*c+c*a)
  C := intoLocal (-a*b*c)
  hA := by rw [intoK_local]; change -((a:K)+b+c)=_; push_cast; rfl
  hB := by rw [intoK_local]; change (a:K)*b+(b:K)*c+(c:K)*a=_; push_cast; rfl
  hC := by rw [intoK_local]; change -(a:K)*b*c=_; push_cast; rfl
private theorem rational_disk (x : ℚ) (hd : 5 ∣ x.den) :
    ∃ r : LocalFive, intoK (5*r)*(x:K)=1 := by
  have hd' : (5:ℤ) ∣ (x.den:ℤ) := by exact_mod_cast hd
  have hn : ¬(5:ℤ) ∣ x.num := fun hn =>
    (show ¬IsUnit (5:ℤ) by decide) (x.isCoprime_num_den.isUnit_of_dvd' hn hd')
  obtain ⟨k,hk⟩ := hd
  obtain ⟨r,hr⟩ := (show (x.num:LocalFive) ∣ (k:LocalFive) from (local_int_unit _ hn).dvd)
  refine ⟨r,?_⟩
  have hi := congrArg intoK hr
  simp only [map_natCast,map_mul,map_intCast] at hi
  have hx : (x:K)*(x.den:K) = (x.num:K) := by
    exact_mod_cast ((div_eq_iff (show (x.den:ℚ) ≠ 0 by exact_mod_cast x.den_nz)).mp x.num_div_den).symm
  have hdk : (x.den:K) = 5*(k:K) := by exact_mod_cast hk
  apply mul_right_cancel₀ (show (x.den:K) ≠ 0 by exact_mod_cast x.den_nz)
  rw [mul_assoc,hx,one_mul,map_mul,map_ofNat,hdk]
  linear_combination -5*hi
private theorem avoids_same_reciprocal {z : ℚ} {v j k : LocalFive}
    (h : (z:K)*intoK (1+5*j)=intoK ((1-lambdaLocal^3+5*v)*(1+5*k))) : False := by
  let s := 1-lambdaLocal^3+5*v
  obtain ⟨u,hu⟩ := (show (1+5*j) ∣ 1 from (local_one_add j).dvd)
  let e := -j*u
  have he : 1+5*e = u := by dsimp only [e]; linear_combination hu
  let w := v+s*k+s*(1+5*k)*e
  have hw : s*(1+5*k)*(1+5*e) = 1-lambdaLocal^3+5*w := by dsimp only [s,w]; ring
  apply rational_avoids_direction z w
  rw [← hw,he,map_mul,← h]
  rw [mul_assoc,← map_mul,← hu,map_one,mul_one]
/-- A rational abscissa in the disk above infinity gives a point independent of G. -/
theorem independent_of_generator (x : ℚ) (hd : 5 ∣ x.den) (y : K)
    (hp : curve.toAffine.Nonsingular (x:K) y) {m n : ℤ} (hm : m ≠ 0) :
    m • (WeierstrassCurve.Affine.Point.some _ _ hp) ≠ n • generator := by
  let P : curve.toAffine.Point := .some (x:K) y hp
  intro h
  change m • P = n • generator at h
  let M := 10*m
  have hM : M ≠ 0 := mul_ne_zero (by decide : (10:ℤ) ≠ 0) hm
  have he : M • P = n • ((10:ℤ) • generator) := by
    dsimp only [M]
    rw [mul_zsmul,h,← mul_zsmul,← mul_zsmul,mul_comm (10:ℤ)]
  obtain ⟨r,hr⟩ := rational_disk x hd
  have hrP : Tangent.Reciprocal P (intoK (5*r)) := hr
  obtain ⟨j,hj⟩ := Tangent.reciprocal_zsmul local_one_add intoK_inj integralModel local_nat_unit hrP hM
  rw [he] at hj
  by_cases hn : n = 0
  · rw [hn,zero_zsmul] at hj
    exact hj
  obtain ⟨v,hv⟩ := ten_generator_direction
  let s := 1-lambdaLocal^3+5*v
  change Tangent.Reciprocal ((10:ℤ) • generator) (intoK (5*s)) at hv
  obtain ⟨k,hk⟩ := Tangent.reciprocal_zsmul local_one_add intoK_inj integralModel local_nat_unit hv hn
  have H := Tangent.reciprocal_unique hj hk
  have hxn : (x:K) ≠ 0 := right_ne_zero_of_mul (hr.trans_ne one_ne_zero)
  have hnk : (n:K) ≠ 0 := by exact_mod_cast hn
  rw [show intoK (5*r) = 1/(x:K) from (eq_div_iff hxn).mpr hr,map_mul intoK (5:LocalFive),map_ofNat] at H
  let z : ℚ := (M:ℚ)^2/((n:ℚ)^2*5*x)
  apply avoids_same_reciprocal (z := z) (v := v) (j := j) (k := k)
  change (z:K)*intoK (1+5*j) = intoK (s*(1+5*k))
  dsimp only [z]
  push_cast
  rw [map_mul]
  field_simp [hxn,hnk] at H ⊢
  linear_combination H
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
