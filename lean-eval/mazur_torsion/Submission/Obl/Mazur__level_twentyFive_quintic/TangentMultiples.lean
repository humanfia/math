import Submission.Obl.Mazur__level_twentyFive_quintic.TangentLaw
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Tangent
open WeierstrassCurve WeierstrassCurve.Affine WeierstrassCurve.Affine.Point
variable {R F : Type*} [CommRing R] [IsDomain R] [CharZero R]
variable [Field F] [DecidableEq F] [CharZero F] {i : R →+* F} {W : Affine F}
structure IntegralModel (i : R →+* F) (W : Affine F) where
  h1 : W.a₁=0
  h3 : W.a₃=0
  A : R
  B : R
  C : R
  hA : W.a₂=i A
  hB : W.a₄=i B
  hC : W.a₆=i C
/-- A nonzero point in the disk, expressed using its own parameter. -/
structure Near (i : R →+* F) (P : W.Point) (q : F) : Prop where
  ne : q ≠ 0
  small : ∃ d : R, q^2=i (5*d)
  coords : ∃ v : R, Scaled i q P 1 v
variable (hu : ∀ r : R, IsUnit (1+5*r)) (hin : Function.Injective i)
variable (M : IntegralModel i W)
private theorem coeff_of_small {q : F} {d : R} (h : q^2=i (5*d)) :
    Coeff (W := W) i q (d*M.A) (d^2*M.B) (d^3*M.C) := by
  have hh : q^2=5*i d := by simpa only [map_mul,map_ofNat] using h
  constructor
  · rw [M.hA, hh]; simp only [map_mul,map_ofNat]; ring
  · rw [M.hB,show q^4=(q^2)^2 by ring, hh]; simp only [map_mul,map_pow,map_ofNat]; ring
  · rw [M.hC,show q^6=(q^2)^3 by ring, hh]; simp only [map_mul,map_pow,map_ofNat]; ring
include hu hin M in
private theorem all_multiples_log {P : W.Point} {q : F} (hq : Near i P q)
    {A B C : R} (hc : Coeff (W := W) i q A B C) (n : ℕ) :
    ∃ t u : R, Scaled i q (n • P) t u ∧ 25 ∣ (3*t+5*A*t^3)-n*(3+5*A) := by
  obtain ⟨v,hv⟩ := hq.coords
  induction n with
  | zero => exact ⟨0,0,by simp [Scaled,Chart,zero_def],by simp⟩
  | succ n ih =>
    obtain ⟨t,u,hP,hlog⟩ := ih
    obtain ⟨w,o,hw,hadd⟩ := scaled_add hu hin hq.ne M.h1 M.h3 hc hP hv
    refine ⟨w,o,(show Scaled i q ((n+1) • P) w o by simpa only [succ_nsmul] using hw),?_⟩
    convert dvd_add hadd hlog using 1 <;> push_cast <;> ring
omit [IsDomain R] [CharZero R] in
private theorem five_linear {u A : R} {n : ℕ} (h : 25 ∣ (3*u+5*A*u^3)-n*(3+5*A)) :
    5 ∣ u-(n:R) := by
  obtain ⟨j,hj⟩ := h
  exact ⟨10*j-2*A*(u^3-n)-(u-n),by linear_combination 2*hj⟩
private theorem five_five {u A : R} (h : 25 ∣ (3*u+5*A*u^3)-5*(3+5*A)) :
    ∃ k : R, u=5*(1+5*k) := by
  obtain ⟨z,hz⟩ := five_linear (n := 5) h
  norm_num at hz
  obtain ⟨v,hv⟩ : ∃ v : R, u=5*v := ⟨z+1,by linear_combination hz⟩
  obtain ⟨j,hj⟩ := h
  have H : 3*v+125*A*v^3-(3+5*A) = 5*j := by
    apply mul_left_cancel₀ (show (5:R) ≠ 0 by norm_num)
    rw [hv] at hj
    linear_combination hj
  exact ⟨2*j+2*A-50*A*v^3-v+1,by rw [hv]; linear_combination 10*H⟩
include hu hin M in
private theorem one_step {P : W.Point} {q : F} (h : Near i P q)
    {n : ℕ} (hn : 0<n) (hn' : IsUnit (n:R) ∨ n=5) :
    ∃ k : R, Near i (n • P) ((n:F)*q*i (1+5*k)) := by
  obtain ⟨d,hd⟩ := h.small
  have hc := coeff_of_small M hd
  obtain ⟨u,v,hP,hlog⟩ := all_multiples_log hu hin M h hc n
  obtain ⟨k,hk⟩ : ∃ k : R, u = n*(1+5*k) := by
    rcases hn' with hnu|rfl
    · obtain ⟨e,he⟩ := five_linear hlog
      obtain ⟨k,hk⟩ := (show (n:R) ∣ e from hnu.dvd)
      exact ⟨k,by rw [hk] at he; linear_combination he⟩
    · exact five_five hlog
  obtain ⟨l,hl⟩ := normalized_ordinate hu hin h.ne M.h1 M.h3 hc hP
  have he : (n:F)*q*i (1+5*k) = q*i u := by rw [hk,map_mul,map_natCast]; ring
  refine ⟨k,?_⟩
  rw [he]
  constructor
  · refine mul_ne_zero h.ne (fun hh => ?_)
    have hu0 := hin (hh.trans i.map_zero.symm)
    rw [hk] at hu0
    exact mul_ne_zero (Nat.cast_ne_zero.mpr hn.ne') (hu k).ne_zero hu0
  · refine ⟨d*u^2,?_⟩
    rw [mul_pow,hd]; simp only [map_mul,map_ofNat,map_pow]; ring
  · refine ⟨1+5*l,?_⟩
    dsimp only [Scaled] at hP ⊢
    rw [hl,map_mul,map_pow] at hP
    simpa only [map_one,mul_one,mul_pow,mul_assoc] using hP
include hu hin M in
/-- Every nonzero integer multiple in the disk preserves the normalized
parameter modulo five, including arbitrary powers of five. -/
theorem nsmul_near (hnunit : ∀ n : ℕ, ¬5 ∣ n → IsUnit (n:R))
    {P : W.Point} {q : F} (h : Near i P q) {n : ℕ} (hn : n ≠ 0) :
    ∃ k : R, Near i (n • P) ((n:F)*q*i (1+5*k)) := by
  induction n using Nat.strong_induction_on generalizing P q with
  | ind n ih =>
    by_cases h5 : 5 ∣ n
    · obtain ⟨l,rfl⟩ := h5
      have hl : l ≠ 0 := fun h0 => hn (by rw [h0,mul_zero])
      obtain ⟨k₀,h₀⟩ := one_step hu hin M h (by decide : 0<5) (Or.inr rfl)
      obtain ⟨k₁,h₁⟩ := ih l (by omega) h₀ hl
      refine ⟨k₀+k₁+5*k₀*k₁,?_⟩
      rw [mul_comm 5 l,mul_nsmul]
      have he : (((l*5:ℕ):F)*q*i (1+5*(k₀+k₁+5*k₀*k₁))) =
          (l:F)*((5:F)*q*i (1+5*k₀))*i (1+5*k₁) := by
        simp only [Nat.cast_mul,Nat.cast_ofNat,map_add,map_one,map_mul,map_ofNat]
        ring
      simpa only [he,Nat.cast_ofNat,smul_comm l 5 P] using h₁
    · exact one_step hu hin M h (Nat.pos_of_ne_zero hn) (Or.inl (hnunit _ h5))
/-- The affine point has the indicated reciprocal abscissa. -/
def Reciprocal (P : W.Point) (r : F) : Prop :=
  match P with
  | .zero => False
  | .some x _ _ => r*x=1
theorem reciprocal_unique {P : W.Point} {r s : F} (hr : Reciprocal P r) (hs : Reciprocal P s) : r=s := by
  cases P with
  | zero => exact hr.elim
  | some x y h =>
    change r*x=1 at hr
    change s*x=1 at hs
    exact mul_right_cancel₀ (fun hx => by simp [hx] at hr) (hr.trans hs.symm)
include hin M hu in
private theorem near_reciprocal {P : W.Point} {q : F} (h : Near i P q) :
    ∃ v : R, Reciprocal P (q^2*i (1+5*v)) := by
  obtain ⟨d,hd⟩ := h.small
  obtain ⟨u,hu'⟩ := h.coords
  obtain ⟨j,hj⟩ := normalized_ordinate hu hin h.ne M.h1 M.h3 (coeff_of_small M hd) hu'
  simp only [one_pow,one_mul] at hj
  subst u
  refine ⟨j,?_⟩
  cases P with
  | zero =>
    have e := hu'.1
    simp [h.ne] at e
  | some x y _ =>
    have e := hu'.1
    simp only [map_one,mul_one] at e
    apply mul_left_cancel₀ h.ne
    change q*(q^2*i (1+5*j)*x) = q*1
    linear_combination e
include hu M in
private theorem near_of_reciprocal {P : W.Point} {r : R} (h : Reciprocal P (i (5*r))) :
    ∃ q : F, Near i P q := by
  cases P with
  | zero => exact h.elim
  | some x y hp =>
    change i (5*r)*x=1 at h
    have hx : x ≠ 0 := fun hx => by simp [hx] at h
    let s := 5*r
    let l := M.A*r+5*M.B*r^2+25*M.C*r^3
    let v := 1+5*l
    have e₀ : v=1+M.A*s+M.B*s^2+M.C*s^3 := by dsimp only [v,l,s]; ring
    have hv : i v ≠ 0 := ((hu l).map i).ne_zero
    have hsr : i s*x=1 := h
    have ey := hp.1
    rw [Affine.equation_iff,M.h1,M.h3,M.hA,M.hB,M.hC] at ey
    have e : y^2=x^3*i v := by
      rw [e₀]; simp only [map_add,map_one,map_mul,map_pow]
      linear_combination ey -
        (x^2*i M.A + x*i M.B*(x*i s+1)+i M.C*((x*i s)^2+x*i s+1))*hsr
    have hy : y ≠ 0 := fun hy => by simp [hy,hx,hv] at e
    let q := -x/y
    have hq : q ≠ 0 := div_ne_zero (neg_ne_zero.mpr hx) hy
    obtain ⟨d,hd⟩ := (show v ∣ r from (hu l).dvd)
    have hmul : i (5*d)*i v = i s := by rw [← map_mul]; congr 1; dsimp [s]; rw [hd]; ring
    have hsmall : q^2=i (5*d) := by
      dsimp only [q]
      field_simp
      rw [e]
      linear_combination -x^3*hmul-x^2*hsr
    refine ⟨q,hq,⟨d,hsmall⟩,v,?_⟩
    change q^3*i v*x=q*i 1 ∧ q^3*i v*y= -1
    dsimp only [q]
    rw [map_one]
    constructor <;> field_simp <;> first | linear_combination x*e | linear_combination e
private theorem ratio_one (k l v : R) (hv : IsUnit (1+5*v)) :
    ∃ j : R, (1+5*k)^2*(1+5*l) = (1+5*v)*(1+5*j) := by
  obtain ⟨a,ha⟩ := (show 1+5*v ∣ 2*k+5*k^2+l*(1+5*k)^2-v from hv.dvd)
  exact ⟨a,by linear_combination 5*ha⟩
include hu hin M in
theorem reciprocal_nsmul (hnunit : ∀ n : ℕ, ¬5 ∣ n → IsUnit (n:R))
    {P : W.Point} {r : R} (h : Reciprocal P (i (5*r))) {n : ℕ} (hn : n ≠ 0) :
    ∃ j : R, Reciprocal (n • P) ((n:F)^2*i (5*r)*i (1+5*j)) := by
  obtain ⟨q,hq⟩ := near_of_reciprocal hu M h
  obtain ⟨v,hv⟩ := near_reciprocal hu hin M hq
  have hv' := reciprocal_unique h hv
  obtain ⟨k,hk⟩ := nsmul_near hu hin M hnunit hq hn
  obtain ⟨l,hl⟩ := near_reciprocal hu hin M hk
  obtain ⟨j,hj⟩ := ratio_one k l v (hu v)
  refine ⟨j,?_⟩
  rw [hv']
  convert hl using 1
  have e := congrArg i hj
  simp only [map_mul,map_pow] at e
  linear_combination -(n:F)^2*q^2*e
theorem reciprocal_neg (h1 : W.a₁=0) (h3 : W.a₃=0) (P : W.Point) (x : F) :
    Reciprocal (-P) x ↔ Reciprocal P x := by
  cases P <;> rfl
include hu hin M in
theorem reciprocal_zsmul (hnunit : ∀ n : ℕ, ¬5 ∣ n → IsUnit (n:R))
    {P : W.Point} {r : R} (h : Reciprocal P (i (5*r))) {n : ℤ} (hn : n ≠ 0) :
    ∃ j : R, Reciprocal (n • P) ((n:F)^2*i (5*r)*i (1+5*j)) := by
  obtain ⟨j,hj⟩ := reciprocal_nsmul hu hin M hnunit h (Int.natAbs_ne_zero.mpr hn)
  use j
  cases n with
  | ofNat n => simpa using hj
  | negSucc n =>
    rw [show ((Int.negSucc n : ℤ) : F) = -((n:F)+1) by simp, neg_sq]
    simpa [negSucc_zsmul,reciprocal_neg M.h1 M.h3] using hj
end Submission.Obl.Mazur__level_twentyFive_quintic.Tangent
