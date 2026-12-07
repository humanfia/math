import Submission.Obl.Mazur__level_twentyFive_quintic.EllipticModel
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo.Coordinates
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
noncomputable section
local instance coordinatesDecidableEq : DecidableEq K := Classical.decEq K
/-- The nonsingular affine coordinates of a specified elliptic point. -/
def pointAt (P : curve.toAffine.Point) (x y : K) : Prop :=
  ∃ h : curve.toAffine.Nonsingular x y, P = .some x y h
private theorem addCoords {P Q : curve.toAffine.Point} {x y z w s X Y : K}
    (hP : pointAt P x y) (hQ : pointAt Q z w)
    (hne : ¬(x=z ∧ y=curve.toAffine.negY z w))
    (hs : curve.toAffine.slope x z y w=s) (hX : s^2-curve.a₂-x-z=X)
    (hY : s*(x-X)-y=Y) : pointAt (P+Q) X Y := by
  obtain ⟨hp,hp'⟩ := hP
  obtain ⟨hq,hq'⟩ := hQ
  have hx : curve.toAffine.addX x z (curve.toAffine.slope x z y w)=X := by
    rw [hs,addX]
    simpa only [show curve.a₁=0 by rfl,zero_mul,add_zero] using hX
  have hy : curve.toAffine.addY x z y (curve.toAffine.slope x z y w)=Y := by
    rw [addY,negY,negAddY,hx,hs]
    change -(s*(X-x)+y)-0*X-0=Y
    linear_combination hY
  rw [← hx,← hy]
  exact ⟨nonsingular_add hp hq hne,by rw [hp',hq',add_some hne]⟩
private theorem doubleCoords {P : curve.toAffine.Point} {x y s X Y : K}
    (hP : pointAt P x y) (hy : y ≠ 0)
    (hs : s*(2*y)=3*x^2+2*curve.a₂*x+curve.a₄)
    (hX : s^2-curve.a₂-x-x=X) (hY : s*(x-X)-y=Y) : pointAt (P+P) X Y := by
  have hneg : y ≠ curve.toAffine.negY x y := by
    change y ≠ -y-0*x-0
    intro h
    exact hy (by linear_combination h/2)
  apply addCoords hP hP (fun h => hneg h.2) _ hX hY
  rw [slope_of_Y_ne rfl hneg]
  apply (div_eq_iff (sub_ne_zero.mpr hneg)).mpr
  change 3*x^2+2*curve.a₂*x+curve.a₄-0*y=s*(y-(-y-0*x-0))
  linear_combination -hs
private theorem secantCoords {P Q : curve.toAffine.Point} {x y z w s X Y : K}
    (hP : pointAt P x y) (hQ : pointAt Q z w) (hx : x-z ≠ 0)
    (hs : s*(x-z)=y-w) (hX : s^2-curve.a₂-x-z=X)
    (hY : s*(x-X)-y=Y) : pointAt (P+Q) X Y := by
  apply addCoords hP hQ (fun h => hx (sub_eq_zero.mpr h.1)) _ hX hY
  rw [slope_of_X_ne (sub_ne_zero.mp hx)]
  exact (div_eq_iff hx).mpr hs.symm
/-- Arithmetic in the power basis 1, ζ, ζ², ζ³. -/
structure PowerBasisValue where
  p : ℚ
  q : ℚ
  r : ℚ
  s : ℚ
deriving DecidableEq
abbrev V := PowerBasisValue
def valK (u : V) : K := (u.p:K)+(u.q:K)*t+(u.r:K)*t^2+(u.s:K)*t^3
def ratCoeffs (p q r s : ℤ) (d : ℕ) : V :=
  ⟨(p:ℚ)/d,(q:ℚ)/d,(r:ℚ)/d,(s:ℚ)/d⟩
scoped instance (n : ℕ) : OfNat V n := ⟨⟨n,0,0,0⟩⟩
scoped instance : Add V := ⟨fun a b => ⟨a.p+b.p,a.q+b.q,a.r+b.r,a.s+b.s⟩⟩
scoped instance : Sub V := ⟨fun a b => ⟨a.p-b.p,a.q-b.q,a.r-b.r,a.s-b.s⟩⟩
scoped instance : Mul V := ⟨fun a b =>
  let k := a.q*b.s+a.r*b.r+a.s*b.q
  ⟨a.p*b.p-k+a.r*b.s+a.s*b.r,
   a.p*b.q+a.q*b.p-k+a.s*b.s,
   a.p*b.r+a.q*b.q+a.r*b.p-k,
   a.p*b.s+a.q*b.r+a.r*b.q+a.s*b.p-k⟩⟩
theorem valK_nat (n : ℕ) : valK (OfNat.ofNat n)=(n:K) := by
  change valK ⟨(n:ℚ),0,0,0⟩=(n:K)
  simp [valK]
theorem valK_add (a b : V) : valK (a+b)=valK a+valK b := by
  change valK ⟨a.p + b.p,a.q + b.q,a.r + b.r,a.s + b.s⟩ = valK a+valK b
  simp only [valK]
  push_cast
  ring
theorem valK_sub (a b : V) : valK (a-b)=valK a-valK b := by
  change valK ⟨a.p - b.p,a.q - b.q,a.r - b.r,a.s - b.s⟩ = valK a-valK b
  simp only [valK]
  push_cast
  ring
theorem valK_mul (a b : V) : valK (a*b)=valK a*valK b := by
  change valK ⟨a.p*b.p-(a.q*b.s+a.r*b.r+a.s*b.q)+a.r*b.s+a.s*b.r,a.p*b.q+a.q*b.p-(a.q*b.s+a.r*b.r+a.s*b.q)+a.s*b.s,a.p*b.r+a.q*b.q+a.r*b.p-(a.q*b.s+a.r*b.r+a.s*b.q),a.p*b.s+a.q*b.r+a.r*b.q+a.s*b.p-(a.q*b.s+a.r*b.r+a.s*b.q)⟩ = valK a*valK b
  simp only [valK]
  push_cast
  linear_combination (-((a.q:K)*b.s+a.r*b.r+a.s*b.q)+(1-(t:K))*((a.r:K)*b.s+a.s*b.r)+(t-(t:K)^2)*((a.s:K)*b.s))*t_relation_K
def modelA : V := ⟨2,1,0,1⟩
def modelB : V := ⟨2,1,-1,0⟩
theorem valK_A : valK modelA=curve.a₂ := by
  change _ = -((a:K)+b+c)
  dsimp only [valK,modelA,a,b,c]
  push_cast
  ring
theorem valK_B : valK modelB=curve.a₄ := by
  change _ = (a:K)*b+(b:K)*c+(c:K)*a
  dsimp only [valK,modelB,a,b,c]
  push_cast
  linear_combination t_relation_K
theorem verifyChord {P Q : curve.toAffine.Point} {x y z w s X Y inv : V}
    (hP : pointAt P (valK x) (valK y)) (hQ : pointAt Q (valK z) (valK w))
    (h : (x-z)*inv=1 ∧ s*(x-z)=y-w ∧ s*s-modelA-x-z=X ∧ s*(x-X)-y=Y) :
    pointAt (P+Q) (valK X) (valK Y) := by
  obtain ⟨hne,hS,hX,hY⟩ := h
  have hn := congrArg valK hne
  have hs := congrArg valK hS
  have hx := congrArg valK hX
  have hy := congrArg valK hY
  simp only [valK_mul,valK_sub,valK_nat 1,valK_A,Nat.cast_one] at hn hs hx hy
  exact secantCoords hP hQ (left_ne_zero_of_mul (hn.trans_ne one_ne_zero)) hs
    (by simpa only [sq] using hx) hy
theorem verifyTangent {P : curve.toAffine.Point} {x y s X Y inv : V}
    (hP : pointAt P (valK x) (valK y))
    (h : y*inv=1 ∧ s*(2*y)=3*(x*x)+2*modelA*x+modelB ∧ s*s-modelA-x-x=X ∧ s*(x-X)-y=Y) :
    pointAt (P+P) (valK X) (valK Y) := by
  obtain ⟨hne,hS,hX,hY⟩ := h
  have hn := congrArg valK hne
  have hs := congrArg valK hS
  have hx := congrArg valK hX
  have hy := congrArg valK hY
  simp only [valK_mul,valK_sub,valK_add,valK_nat 1,valK_nat 2,valK_nat 3,valK_A,valK_B,Nat.cast_ofNat,Nat.cast_one] at hn hs hx hy
  exact doubleCoords hP (left_ne_zero_of_mul (hn.trans_ne one_ne_zero))
    (by simpa only [sq] using hs) (by simpa only [sq] using hx) hy
abbrev multipleAt (n : ℕ) (x y : K) := pointAt (n • generator) x y
theorem verifyChordMultiple {n k : ℕ} {x y z w s X Y inv : V}
    (hP : multipleAt n (valK x) (valK y)) (hQ : multipleAt k (valK z) (valK w))
    (h : (x-z)*inv=1 ∧ s*(x-z)=y-w ∧ s*s-modelA-x-z=X ∧ s*(x-X)-y=Y) :
    multipleAt (n+k) (valK X) (valK Y) := by
  simpa only [multipleAt,add_nsmul] using verifyChord hP hQ h
theorem verifyTangentMultiple {n : ℕ} {x y s X Y inv : V}
    (hP : multipleAt n (valK x) (valK y))
    (h : y*inv=1 ∧ s*(2*y)=3*(x*x)+2*modelA*x+modelB ∧ s*s-modelA-x-x=X ∧ s*(x-X)-y=Y) :
    multipleAt (n+n) (valK X) (valK Y) := by
  simpa only [multipleAt,add_nsmul] using verifyTangent hP h
def gx : V := ⟨1,1,0,0⟩
def gy : V := ⟨1,1,0,-2⟩
theorem generatorAt : multipleAt 1 (valK gx) (valK gy) := by
  have hx : valK gx=1+(t:K) := by norm_num [valK,gx]
  have hy : valK gy=1+(t:K)-2*t^3 := by norm_num [valK,gy]; ring
  rw [hx,hy]
  exact ⟨_,one_nsmul _⟩
def x2 : V := ratCoeffs (-3) 0 0 0 4
def y2 : V := ratCoeffs 1 4 2 (-4) 8
private def s2 : V := ratCoeffs (-1) 0 (-2) (-4) 2
private def inv2 : V := ratCoeffs 0 1 (-2) 1 5
theorem multiple2 : multipleAt 2 (valK x2) (valK y2) :=
  verifyTangentMultiple (s := s2) (inv := inv2) generatorAt (by decide +kernel)
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo.Coordinates
