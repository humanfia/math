import Submission.Obl.Mazur__level_twentyFive_quintic.EllipticModel
import Submission.Obl.Mazur__level_twentyFive_quintic.RealDescent
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
noncomputable section
local instance ellipticCoverPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
private theorem factorization (r s : O) :
    (r-a*s)*(r-b*s)*(r-c*s)*(r-d*s) = quarticA (-r) s := by
  have hab : a+b = -1 := by dsimp [a,b]; ring
  have hcd : c+d = -1 := by dsimp [c,d]; ring
  have hs : a*b+c*d=3 := by
    dsimp [a,b,c,d]
    linear_combination (-3+t-t^2)*rel
  have hp : a*b*(c*d)=1 := by
    dsimp [a,b,c,d]
    linear_combination (-1+t+t^2+2*t^3+2*t^4+t^5+t^6)*rel
  have pair (x y : O) (h : x+y= -1) :
      (r-x*s)*(r-y*s)=r^2+r*s+x*y*s^2 := by linear_combination -r*s*h
  rw [mul_assoc ((r-a*s)*(r-b*s)),pair a b hab,pair c d hcd]
  unfold quarticA
  linear_combination (r^2*s^2+r*s^3)*hs+s^4*hp
private theorem lam_dvd_five : lam ∣ (5:O) := by
  refine ⟨4+3*t+2*t^2+t^3,?_⟩
  dsimp only [lam]
  linear_combination rel
private theorem factor_coprime {r s : ℤ} (hrs : IsCoprime r s) (h5 : (5:ℤ) ∣ s)
    (p q : O) (hdif : p-q ∣ lam) : IsCoprime ((r:O)-p*s) ((r:O)-q*s) := by
  have hd : p-q ∣ (s:O) := hdif.trans (lam_dvd_five.trans (by
    obtain ⟨j,hj⟩ := h5
    exact ⟨(j:O),by exact_mod_cast hj⟩))
  have hc : IsCoprime ((r:O)-p*s) (s:O) := by simpa using hrs.intCast (R := O)
  have hprod := hc.mul_right (hc.of_isCoprime_of_dvd_right hd)
  convert hprod.add_mul_right_right (1:O) using 1; ring
private theorem signed_cubic {r s k l w : ℤ} (hrs : IsCoprime r s) (hs : s=5*k^2)
    (hl : quarticA (-r) s=l^2)
    (hw : w^2=4*r^5-15*r^4*s+10*r^3*s^2-20*r^2*s^3-5*r*s^4-3*s^5) :
    ∃ g : O, ((r:O)-a*s)*(r-b*s)*(r-c*s)=g^2 ∨
      ((r:O)-a*s)*(r-b*s)*(r-c*s)= -(g^2) := by
  let _ := pid
  let V := ((r:O)-a*s)*(r-b*s)*(r-c*s)
  have h5 : (5:ℤ) ∣ s := ⟨k^2,hs⟩
  obtain ⟨_,_,_,hda,hdb,hdc⟩ := differences
  have hcop : IsCoprime V ((r:O)-d*s) :=
    (((factor_coprime hrs h5 d a hda).mul_right (factor_coprime hrs h5 d b hdb)).mul_right
      (factor_coprime hrs h5 d c hdc)).symm
  have hp : V*((r:O)-d*s)=(l:O)^2 := by
    rw [show V*((r:O)-d*s)=quarticA (-(r:O)) s from factorization ..]
    unfold quarticA at hl ⊢
    exact_mod_cast hl
  obtain ⟨g,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hp
  have hs0 : (s : ZMod 5)=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h5
  have hr0 : (r : ZMod 5)≠0 := by
    intro he
    exact (show Prime (5:ℤ) by norm_num).not_isUnit (hrs.isUnit_of_dvd'
      ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp he) h5)
  have hV : red V = (r:ZMod 5)^3 := by simp [V,hs0,pow_succ]
  have hw' := congrArg (Int.cast : ℤ → ZMod 5) hw
  push_cast at hw'
  simp [hs0] at hw'
  have hsq : IsSquare ((r:ZMod 5)^3) := (show ∀ v z : ZMod 5,
    z^2=4*v → IsSquare (v^3) by decide) _ _ hw'
  have hgu := congrArg red hu
  simp only [map_mul,map_pow,hV] at hgu
  have hg0 : red g ≠ 0 := by
    intro hg
    exact pow_ne_zero 3 hr0 (by simpa [hg] using hgu.symm)
  have hu' : IsSquare (red u) := (show ∀ x y : ZMod 5, x≠0 → IsSquare (x^2*y) →
    IsSquare y by decide) _ _ hg0 (hgu ▸ hsq)
  obtain ⟨v,he|he⟩ := unit_signed_square u hu'
  all_goals
    refine ⟨g*v,?_⟩
    rw [← show g^2*(u:O)=((r:O)-a*s)*(r-b*s)*(r-c*s) from hu,he]
    simp [mul_pow]
def conj : K ≃ₐ[ℚ] K := (IsCyclotomicExtension.Rat.galEquivZMod 5 K).symm (-1)
theorem conj_t : conj (t:K)=(t:K)^4 := by
  have h : (t:K)^5=1 := (IsCyclotomicExtension.zeta_spec 5 ℚ K).pow_eq_one
  rw [IsCyclotomicExtension.Rat.galEquivZMod_apply_of_pow_eq 5 K conj h]
  congr 1
  change (((IsCyclotomicExtension.Rat.galEquivZMod 5 K)
    ((IsCyclotomicExtension.Rat.galEquivZMod 5 K).symm (-1))).val.val) = 4
  rw [MulEquiv.apply_symm_apply]
  decide
theorem conj_roots : conj (a:K)= -1-a ∧ conj (b:K)= -1-b ∧ conj (c:K)= -1-c := by
  dsimp only [a,b,c]
  push_cast
  simp only [map_add,map_pow,map_sub,map_neg,map_one,conj_t]
  refine ⟨?_,?_,?_⟩
  · linear_combination (1-(t:K)^3+t^4)*t_relation_K
  · linear_combination (-1+(t:K)^3-t^4)*t_relation_K
  · linear_combination (-1+(t:K)^2-t^3+t^7-t^8)*t_relation_K
/-- A root of the original quintic gives a cyclotomic elliptic point with
rational abscissa whose reduced denominator is divisible by five. -/
theorem quintic_elliptic_point {h z : ℚ} (hh : h ≠ 0)
    (hf : let N := z^2-(h^3+h+1)*z+h
          let D := (h^2-h+1)*z-h
          h^3*z*N^2+((1-h^5)*z-h)*N*D = h*z*(z-h)*D^2) :
    ∃ x : ℚ, 5 ∣ x.den ∧ ∃ y : K, curve.toAffine.Equation (x:K) y := by
  obtain ⟨m,n,v,hm,hc,h5,hB⟩ := quintic_primitive_fifth hh hf
  obtain ⟨r,s,k,l,hrs,hk,hs,hl,hw⟩ := golden_factor_coefficients hm hc h5 hB
  obtain ⟨g,hg⟩ := signed_cubic hrs hs hl hw
  let U : K := (2*(phi:K)-1)*k
  have hphi : (phi:K)^2=phi+1 := by exact_mod_cast phi_sq
  have hU : U^2=(s:K) := by
    change ((2*(phi:K)-1)*k)^2 = (s:K)
    rw [hs,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
    linear_combination 4*(k:K)^2*hphi
  have hspos : 0 < s := by rw [hs]; positivity
  have hs0 : (s:K) ≠ 0 := by exact_mod_cast hspos.ne'
  have hu0 : U ≠ 0 := by rintro he; exact hs0 (by simpa [he] using hU.symm)
  let x : ℚ := (r:ℚ)/s
  let y : K := (g:K)/(U*s)
  have hx : ↑x = (r:K)/s := by dsimp [x]; push_cast; rfl
  have hden (j : ℤ) (hj : IsCoprime j s) : 5 ∣ ((j:ℚ)/s).den := by
    apply Int.natCast_dvd_natCast.mp
    rw [Rat.den_div_eq_of_coprime hspos (Int.isCoprime_iff_nat_coprime.mp hj)]
    exact ⟨k^2,hs⟩
  have he (e : K) (hval : ((r:K)-a*s)*(r-b*s)*(r-c*s)=e*(g:K)^2) :
      ((x:K)-a)*(x-b)*(x-c)=e*y^2 := by
    dsimp only [y]
    rw [hx]
    field_simp
    linear_combination U^2*hval+e*(g:K)^2*hU
  rcases hg with hg|hg
  · refine ⟨x,hden r hrs,y,(equation_iff ..).mpr ?_⟩
    have hval : ((r:K)-a*s)*(r-b*s)*(r-c*s)=(g:K)^2 := by
      simpa using congrArg (algebraMap O K) hg
    simpa using (he 1 (by simpa using hval)).symm
  · refine ⟨-1-x,?_,conj y,(equation_iff ..).mpr ?_⟩
    · have hx' : -1-x = ((-r-s:ℤ):ℚ)/s := by
        dsimp [x]; push_cast; field_simp; ring
      rw [hx']
      apply hden
      rw [show -r-s = -(r+s*1) by ring]
      exact (hrs.add_mul_left_left 1).neg_left
    · have hval : ((r:K)-a*s)*(r-b*s)*(r-c*s)= -((g:K)^2) := by
        simpa using congrArg (algebraMap O K) hg
      have hc' := congrArg conj (he (-1) (by simpa using hval))
      obtain ⟨ha,hb,hc⟩ := conj_roots
      push_cast
      simp only [map_mul,map_sub,map_ratCast,map_neg,map_one,map_pow,ha,hb,hc] at hc'
      linear_combination hc'
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
