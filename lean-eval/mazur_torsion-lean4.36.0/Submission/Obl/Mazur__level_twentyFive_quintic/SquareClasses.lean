import Submission.Obl.Mazur__level_twentyFive_quintic.EllipticModel
namespace Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
noncomputable section
open UniqueFactorizationMonoid
local instance squareClassesPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩
local instance : IsPrincipalIdealRing O := pid
theorem lam_prime : Prime lam := by
  simpa only [lam,neg_sub] using (IsCyclotomicExtension.zeta_spec 5 ℚ K).zeta_sub_one_prime'.neg
/-- A square in the fraction field that belongs to the integers has an integral square root. -/
theorem integral_square {v : O} {y : K} (h : (v:K)=y^2) : ∃ w : O, v=w^2 := by
  obtain ⟨w,hw⟩ := IsIntegrallyClosedIn.exists_algebraMap_eq_of_isIntegral_pow
    (R := O) (by decide : 0 < 2) (by rw [← h]; exact isIntegral_algebraMap (A := K) (x := v))
  change (w:K)=y at hw
  exact ⟨w, Subtype.ext (by change (v:K)=(w:K)^2; rwa [hw])⟩
/-- Primitive square-denominator coordinates for any affine point. -/
theorem integral_coordinates {x y : K} (h : curve.toAffine.Equation x y) :
    ∃ p q v : O, q ≠ 0 ∧ IsCoprime p q ∧ x=(p:K)/q^2 ∧
      (p-a*q^2)*(p-b*q^2)*(p-c*q^2)=v^2 := by
  let m := IsFractionRing.num O x
  let n : O := IsFractionRing.den O x
  have hmn : IsCoprime m n := (IsFractionRing.num_den_reduced O x).isCoprime
  have hn : n ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den O x).property
  have hnf : (n:K) ≠ 0 := by exact_mod_cast hn
  have hx : x=(m:K)/n := (IsFractionRing.mk'_num_den' O x).symm
  let V := (m-a*n)*(m-b*n)*(m-c*n)
  have hc : IsCoprime n V := by
    apply IsCoprime.mul_right
    · apply IsCoprime.mul_right <;> simpa using hmn.symm
    · simpa using hmn.symm
  have hcurve := (equation_iff ..).mp h
  rw [hx] at hcurve
  have hval : ((n*V:O):K)=(y*n^2)^2 := by
    dsimp only [V]
    push_cast
    field_simp at hcurve
    linear_combination -(n:K)*hcurve
  obtain ⟨w,hw⟩ := integral_square hval
  obtain ⟨q,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hc hw
  have hq : q ≠ 0 := by rintro rfl; exact hn (by simpa using hu.symm)
  have hqf : (q:K) ≠ 0 := by exact_mod_cast hq
  let p := m*(↑u⁻¹:O)
  have hqn : q ∣ n := hu ▸ (dvd_pow_self q two_ne_zero).trans (dvd_mul_right ..)
  have hpq : IsCoprime p q :=
    (hmn.of_isCoprime_of_dvd_right hqn).mul_left ⟨(u:O),0,by simp⟩
  have hmul : p*n=m*q^2 := by
    rw [← hu]
    calc p*(q^2*(u:O)) = m*q^2*((↑u⁻¹:O)*u) := by dsimp [p]; ring
         _ = _ := by simp
  have hx' : x=(p:K)/q^2 := by
    rw [hx]
    field_simp
    exact_mod_cast (hmul.symm.trans (mul_comm p n))
  have hcurve' := (equation_iff ..).mp h
  rw [hx'] at hcurve'
  have he : (((p-a*q^2)*(p-b*q^2)*(p-c*q^2):O):K)=(y*(q:K)^3)^2 := by
    push_cast
    field_simp at hcurve'
    linear_combination -hcurve'
  obtain ⟨v,hv⟩ := integral_square he
  exact ⟨p,q,v,hq,hpq,hx',hv⟩
/-- Unit classes in the integral cyclotomic ring have representatives ±1 and ±φ. -/
theorem unit_classes (u : Oˣ) : ∃ i j : Fin 2, ∃ w : O,
    (u:O)=(-1)^i.val*phi^j.val*w^2 := by
  by_cases hs : IsSquare (red u)
  · obtain ⟨w,he|he⟩ := unit_signed_square u hs
    · exact ⟨0,0,w,by simpa using he⟩
    · exact ⟨1,0,w,by simpa using he⟩
  · let e := phi_unit.unit
    have hp : red e=3 := by simpa [e,phi_unit.unit_spec] using red_phi
    have hprod : red (u*e⁻¹ : Oˣ)*3 = red u := by
      rw [← hp,← map_mul]
      simp
    have hu0 := (u.isUnit.map red).ne_zero
    have hsq : IsSquare (red (u*e⁻¹ : Oˣ)) := (show ∀ x y : ZMod 5, y≠0 →
      ¬ IsSquare y → x*3=y → IsSquare x by decide) _ _ hu0 hs hprod
    obtain ⟨w,he|he⟩ := unit_signed_square _ hsq
    all_goals
      have H := congrArg (fun z : O => z*(e:O)) he
      simp [e,mul_assoc] at H
      first
      | exact ⟨0,1,w,by simpa [mul_comm] using H⟩
      | exact ⟨1,1,w,by change (u:O)=(-1)^1*phi^1*w^2; linear_combination H⟩
/-- At a prime distinct from λ at most one nonzero numerator factor is divisible by it.
Removing λ leaves a square up to a unit. -/
private theorem one_factor {α β γ p q v : O} (hαβ : α-β ∣ lam) (hαγ : α-γ ∣ lam)
    (hc : IsCoprime p q) (ha : p-α*q^2 ≠ 0)
    (he : (p-α*q^2)*(p-β*q^2)*(p-γ*q^2)=v^2) :
    ∃ i j k : Fin 2, ∃ g : O, p-α*q^2 = (-1)^i.val*phi^j.val*lam^k.val*g^2 := by
  let A := p-α*q^2
  let B := p-β*q^2
  let C := p-γ*q^2
  have hA : IsCoprime A q := by
    rw [show A=p-(α*q)*q by dsimp [A]; ring]
    simpa using hc
  have bad (δ : O) (hδ : α-δ ∣ lam) {w : O} (hw : Prime w)
      (hwA : w ∣ A) (hwB : w ∣ p-δ*q^2) : w ∣ lam := by
    have hd : w ∣ (α-δ)*q^2 := by
      convert dvd_sub hwB hwA using 1
      dsimp only [A]; ring
    exact ((hw.dvd_mul.mp hd).resolve_right (fun hq => hw.not_isUnit
      (hA.isUnit_of_dvd' hwA (hw.dvd_of_dvd_pow hq)))).trans hδ
  let m := multiplicity lam A
  obtain ⟨f,hf,hn⟩ := (lam_prime.finiteMultiplicity_iff_ne_zero.mpr ha).exists_eq_pow_mul_and_not_dvd
  change A=lam^m*f at hf
  have hf0 : f ≠ 0 := fun h => hn (h ▸ dvd_zero _)
  have hcop : IsCoprime f (lam^m*B*C) := by
    apply IsRelPrime.isCoprime ((isRelPrime_iff_no_prime_factors hf0).mpr ?_)
    intro w hwf hwP hw
    have hwA := hwf.trans (hf ▸ dvd_mul_left f _)
    apply hn
    have hwlam : w ∣ lam := by
      rcases hw.dvd_mul.mp hwP with H|H
      · rcases hw.dvd_mul.mp H with H|H
        · exact hw.dvd_of_dvd_pow H
        · exact bad β hαβ hw hwA H
      · exact bad γ hαγ hw hwA H
    exact (hw.irreducible.associated_of_dvd lam_prime.irreducible hwlam).dvd_iff_dvd_left.mp hwf
  have hfprod : f*(lam^m*B*C)=v^2 := by
    change A*B*C=v^2 at he
    rw [hf] at he
    linear_combination he
  obtain ⟨d,u,hu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hfprod
  obtain ⟨i,j,w,hw⟩ := unit_classes u
  let k : Fin 2 := ⟨m%2,Nat.mod_lt _ (by decide)⟩
  refine ⟨i,j,k,lam^(m/2)*d*w,?_⟩
  change A=_
  rw [hf,← hu,hw]
  conv_lhs => lhs; rw [show m=k.val+(m/2)*2 by dsimp [k]; omega,pow_add,pow_mul]
  ring
def squareClass (i j k : Fin 2) : O := (-1)^i.val*phi^j.val*lam^k.val
/-- All three numerator factors of a point away from the two-torsion have
squareclasses supported at λ. -/
theorem supported_classes {p q v : O} (hc : IsCoprime p q) (hv : v ≠ 0)
    (he : (p-a*q^2)*(p-b*q^2)*(p-c*q^2)=v^2) :
    ∃ i j k : Fin 3 → Fin 2, ∃ u w z : O,
      p-a*q^2 = squareClass (i 0) (j 0) (k 0)*u^2 ∧
      p-b*q^2 = squareClass (i 1) (j 1) (k 1)*w^2 ∧
      p-c*q^2 = squareClass (i 2) (j 2) (k 2)*z^2 := by
  have ⟨hab,hac,hbc,_⟩ := differences
  have hh := he.trans_ne (pow_ne_zero 2 hv)
  have hA := left_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hB := right_ne_zero_of_mul (left_ne_zero_of_mul hh)
  have hC := right_ne_zero_of_mul hh
  have rev (x y : O) (h : x-y ∣ lam) : y-x ∣ lam := by rwa [← neg_sub x y,neg_dvd]
  obtain ⟨i,j,k,u,hu⟩ := one_factor hab hac hc hA he
  obtain ⟨i',j',k',w,hw⟩ := one_factor (rev a b hab) hbc hc hB (by
    convert he using 1; ring)
  obtain ⟨i'',j'',k'',z,hz⟩ := one_factor (rev a c hac) (rev b c hbc) hc hC (by
    convert he using 1; ring)
  exact ⟨![i,i',i''],![j,j',j''],![k,k',k''],u,w,z,hu,hw,hz⟩
/-- The squareclass representative indexed by the three binary exponents. -/
def classRep (I : Fin 8) : O :=
  (-1)^(I.val/4)*phi^(I.val/2%2)*lam^(I.val%2)
namespace Eight
def code (i j k : Fin 2) : Fin 8 := ⟨4*i.val+2*j.val+k.val,by omega⟩
def allowed (i j : Fin 8) : Prop :=
  (i=0 ∧ (j=0 ∨ j=4)) ∨ (i=2 ∧ (j=1 ∨ j=5)) ∨
  (i=5 ∧ (j=0 ∨ j=4)) ∨ (i=7 ∧ (j=1 ∨ j=5))
scoped instance (i j : Fin 8) : Decidable (allowed i j) := by
  unfold allowed
  infer_instance
def xorCode (i j : Fin 8) : Fin 8 := ⟨(i.val ^^^ j.val)%8, Nat.mod_lt _ (by decide)⟩
theorem classRep_code (i j k : Fin 2) :
    classRep (code i j k)=squareClass i j k := by
  dsimp only [classRep,squareClass,code]
  rw [show (4*i.val+2*j.val+k.val)/4=i.val by omega,
    show (4*i.val+2*j.val+k.val)/2%2=j.val by omega,
    show (4*i.val+2*j.val+k.val)%2=k.val by omega]
end Eight
end
end Submission.Obl.Mazur__level_twentyFive_quintic.Cyclo
