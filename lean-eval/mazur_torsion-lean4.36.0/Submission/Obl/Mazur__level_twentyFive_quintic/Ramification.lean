import Mathlib
namespace Submission.Obl.Mazur__level_twentyFive_quintic
def quarticA {R : Type*} [CommRing R] (a b : R) : R :=
  a^4 - 2*a^3*b + 4*a^2*b^2 - 3*a*b^3 + b^4
def quarticB {R : Type*} [CommRing R] (a b : R) : R :=
  a^4 + 3*a^3*b + 4*a^2*b^2 + 2*a*b^3 + b^4
def coeffZero {R : Type*} [CommRing R] (a b : R) : R :=
  -4*a^23 + a^22*b + 12*a^21*b^2 + 83*a^20*b^3 + 60*a^19*b^4 + 240*a^18*b^5 + 65*a^17*b^6 + 500*a^16*b^7 - 575*a^15*b^8 + 885*a^14*b^9 - 1180*a^13*b^10 + 1925*a^12*b^11 - 2915*a^11*b^12 + 3520*a^10*b^13 - 3805*a^9*b^14 + 3537*a^8*b^15 - 2783*a^7*b^16 + 1904*a^6*b^17 - 1144*a^5*b^18 + 580*a^4*b^19 - 247*a^3*b^20 + 88*a^2*b^21 - 24*a*b^22 + 4*b^23
def coeffOne {R : Type*} [CommRing R] (a b : R) : R :=
  -15*a^16 + 105*a^13*b^3 - 105*a^12*b^4 + 225*a^11*b^5 - 235*a^10*b^6 + 495*a^9*b^7 - 910*a^8*b^8 + 1170*a^7*b^9 - 1110*a^6*b^10 + 960*a^5*b^11 - 660*a^4*b^12 + 360*a^3*b^13 - 165*a^2*b^14 + 60*a*b^15 - 15*b^16
def coeffTwo {R : Type*} [CommRing R] (a b : R) : R :=
  -20*a^9 - 5*a^8*b - 30*a^7*b^2 + 30*a^6*b^3 - 110*a^5*b^4 + 140*a^4*b^5 - 125*a^3*b^6 + 80*a^2*b^7 - 40*a*b^8 + 20*b^9
def coeffThree {R : Type*} [CommRing R] (a b : R) : R :=
  -10*a^6 + 15*a^5*b - 45*a^4*b^2 + 55*a^3*b^3 - 50*a^2*b^4 + 30*a*b^5 - 10*b^6
/-- Translating and scaling the plane quintic gives a monic equation whose
coefficients display the ramification at the two quartics. -/
theorem monic_twentyFive {a b : ℤ} {h z : ℚ} (hb : b ≠ 0) (hr : h = a / (b : ℚ))
    (hf : let N := z^2-(h^3+h+1)*z+h
          let D := (h^2-h+1)*z-h
          h^3*z*N^2+((1-h^5)*z-h)*N*D = h*z*(z-h)*D^2) :
    ∃ W : ℤ, let A := quarticA a b
             let B := quarticB a b
             W^5 + A*B*coeffThree a b*W^3 +
               A^2*B*(coeffTwo a b*W^2+coeffOne a b*W+coeffZero a b) = 0 := by
  obtain ⟨A, hA_def⟩ : ∃ A : ℤ, A = quarticA a b := ⟨_, rfl⟩
  obtain ⟨B, hB_def⟩ : ∃ B : ℤ, B = quarticB a b := ⟨_, rfl⟩
  obtain ⟨c₃, hc₃⟩ : ∃ c₃ : ℤ, c₃ = A*B*coeffThree a b := ⟨_, rfl⟩
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℤ, c₂ = A^2*B*coeffTwo a b := ⟨_, rfl⟩
  obtain ⟨c₁, hc₁⟩ : ∃ c₁ : ℤ, c₁ = A^2*B*coeffOne a b := ⟨_, rfl⟩
  obtain ⟨c₀, hc₀⟩ : ∃ c₀ : ℤ, c₀ = A^2*B*coeffZero a b := ⟨_, rfl⟩
  obtain ⟨q, hq_def⟩ : ∃ q : ℚ, q = 5*a^3*(b : ℚ)^4*z +
    (-a^7 - a^6*b - 2*a^5*b^2 - 5*a^3*b^4 + 3*a^2*b^5 - 2*a*b^6 + b^7 : ℤ) := ⟨_, rfl⟩
  have hq : q^5+(c₃ : ℚ)*q^3+(c₂ : ℚ)*q^2+(c₁ : ℚ)*q+c₀ = 0 := by
    dsimp only at hf
    rw [hr] at hf
    have hb' : (b : ℚ) ≠ 0 := by exact_mod_cast hb
    field_simp [hb'] at hf
    rw [hq_def, hc₃, hc₂, hc₁, hc₀, hA_def, hB_def]
    dsimp only [quarticA,quarticB,coeffThree,coeffTwo,coeffOne,coeffZero]
    push_cast
    linear_combination 3125*(a:ℚ)^12*(b:ℚ)^13*hf
  obtain ⟨m, hm_def⟩ : ∃ m : ℤ, m = q.num := ⟨_, rfl⟩
  obtain ⟨n, hn_def⟩ : ∃ n : ℤ, n = q.den := ⟨_, rfl⟩
  have hn : (n : ℚ) ≠ 0 := by rw [hn_def]; positivity
  have heq := hq
  rw [show q = (m : ℚ)/n by rw [hm_def, hn_def]; exact q.num_div_den.symm] at hq
  field_simp [hn] at hq
  have hm : m^5 = n*(-c₃*m^3*n-c₂*m^2*n^2-c₁*m*n^3-c₀*n^4) := by
    apply Int.cast_injective (α := ℚ); push_cast; linear_combination hq
  have h1 : IsUnit n := isUnit_of_dvd_one <|
    (by rw [hm_def, hn_def]; exact q.isCoprime_num_den.symm.pow_right (n := 5) : IsCoprime n (m^5)).dvd_of_dvd_mul_left
      (show n ∣ m^5*1 by rw [mul_one]; exact ⟨_,hm⟩)
  have hden : q.den = 1 := by
    rcases Int.isUnit_iff.mp h1 with hh|hh <;> rw [hn_def] at hh <;> omega
  refine ⟨m,?_⟩
  dsimp only
  apply Int.cast_injective (α := ℚ)
  push_cast
  have he : (m : ℚ) = q := by rw [hm_def]; exact (Rat.den_eq_one_iff q).mp hden
  rw [he, ← hA_def, ← hB_def]
  rw [hc₃, hc₂, hc₁, hc₀] at heq
  push_cast at heq
  linear_combination heq
/-- A root of a quintic with a one-segment Newton polygon has valuation
one fifth of the valuation of its constant coefficient. -/
theorem quintic_order {p : ℕ} (hprime : p.Prime) {A B W c₃ c₂ c₁ c₀ : ℤ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hc : ¬(p : ℤ) ∣ c₀)
    (he : W^5+A*B*c₃*W^3+A^2*B*(c₂*W^2+c₁*W+c₀)=0) :
    5*multiplicity (p : ℤ) W = 2*multiplicity (p : ℤ) A + multiplicity (p : ℤ) B := by
  let P := (p : ℤ)
  have hp : Prime P := Nat.prime_iff_prime_int.mp hprime
  have hW : W ≠ 0 := by
    rintro rfl
    simp [hA,hB] at he
    exact hc (he ▸ dvd_zero _)
  have split {x : ℤ} (hx : x ≠ 0) :
      ∃ u : ℤ, x = P^(multiplicity P x)*u ∧ ¬P ∣ u := by
    obtain ⟨u,hu⟩ := pow_multiplicity_dvd P x
    refine ⟨u,hu,?_⟩
    rintro ⟨v,hv⟩
    have hf : FiniteMultiplicity P x := Int.finiteMultiplicity_iff.mpr
      ⟨by change (p : ℤ).natAbs ≠ 1; simpa using hprime.ne_one,hx⟩
    have hh : P^(multiplicity P x+1) ∣ x := ⟨v,by
      conv_lhs => rw [hu,hv]
      rw [pow_succ,mul_assoc]⟩
    exact Nat.not_succ_le_self _ (hf.pow_dvd_iff_le_multiplicity.mp hh)
  let a := multiplicity P A
  let b := multiplicity P B
  let k := multiplicity P W
  obtain ⟨u,hu,hu'⟩ := split hA
  obtain ⟨v,hv,hv'⟩ := split hB
  obtain ⟨w,hw,hw'⟩ := split hW
  change A = P^a*u at hu
  change B = P^b*v at hv
  change W = P^k*w at hw
  let t₅ := w^5
  let t₃ := u*v*c₃*w^3
  let t₂ := u^2*v*c₂*w^2
  let t₁ := u^2*v*c₁*w
  let t₀ := u^2*v*c₀
  have h : P^(5*k)*t₅ + P^(a+b+3*k)*t₃ + P^(2*a+b+2*k)*t₂ +
      P^(2*a+b+k)*t₁ + P^(2*a+b)*t₀ = 0 := by
    rw [hu,hv,hw] at he
    simp only [pow_add,pow_mul',t₅,t₃,t₂,t₁,t₀]
    linear_combination he
  have term {j i : ℕ} (t : ℤ) (hij : j < i) : P^(j+1) ∣ P^i*t :=
    dvd_mul_of_dvd_left (pow_dvd_pow _ hij) _
  have cancel {j : ℕ} {t : ℤ} (hd : P^(j+1) ∣ P^j*t) : P ∣ t := by
    rwa [pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ hp.ne_zero)] at hd
  change 5*k = 2*a+b
  rcases lt_trichotomy (5*k) (2*a+b) with hl|heq|hg
  · exfalso
    apply hw' ∘ hp.dvd_of_dvd_pow
    apply cancel (j := 5*k)
    rw [show P^(5*k)*w^5 = -(P^(a+b+3*k)*t₃ + P^(2*a+b+2*k)*t₂ +
      P^(2*a+b+k)*t₁+P^(2*a+b)*t₀) by change P^(5*k)*t₅ = _; linarith only [h], dvd_neg]
    exact dvd_add (dvd_add (dvd_add (term _ (by omega)) (term _ (by omega)))
      (term _ (by omega))) (term _ hl)
  · exact heq
  · exfalso
    have h₀ : ¬P ∣ t₀ := by
      dsimp [t₀]
      rw [hp.dvd_mul, hp.dvd_mul]
      exact fun hh => hh.elim (fun hh => hh.elim (fun e => hu' (hp.dvd_of_dvd_pow e)) hv') hc
    apply h₀
    apply cancel (j := 2*a+b)
    rw [show P^(2*a+b)*t₀ = -(P^(5*k)*t₅ + P^(a+b+3*k)*t₃ +
      P^(2*a+b+2*k)*t₂+P^(2*a+b+k)*t₁) by linarith only [h], dvd_neg]
    exact dvd_add (dvd_add (dvd_add (term _ hg) (term _ (by omega)))
      (term _ (by omega))) (term _ (by omega))
theorem quartic_bezout (a b : ℤ) :
    25*b^7 = (7*a^3 + 22*a^2*b + 29*a*b^2 + 11*b^3)*quarticA a b + (-7*a^3 + 13*a^2*b - 24*a*b^2 + 14*b^3)*quarticB a b := by
  delta quarticA quarticB
  ring
theorem constant_bezout_A (a b : ℤ) :
    625*b^26 = (987*a^3 - 1220*a^2*b + 2817*a*b^2 - 610*b^3)*coeffZero a b +
      (3948*a^22 + 2029*a^21*b - 11090*a^20*b^2 - 90990*a^19*b^3 - 126635*a^18*b^4 - 314780*a^17*b^5 - 274645*a^16*b^6 - 632765*a^15*b^7 + 156165*a^14*b^8 - 609610*a^13*b^9 + 701605*a^12*b^10 - 1240460*a^11*b^11 + 1817180*a^10*b^12 - 1862440*a^9*b^13 + 2019155*a^8*b^14 - 1647039*a^7*b^15 + 1152648*a^6*b^16 - 745930*a^5*b^17 + 386565*a^4*b^18 - 167505*a^3*b^19 + 63769*a^2*b^20 - 16713*a*b^21 + 3065*b^22)*quarticA a b := by
  delta coeffZero quarticA
  ring
theorem constant_bezout_B (a b : ℤ) :
    625*b^26 = (-610*a^3 - 1453*a^2*b - 1220*a*b^2 + 377*b^3)*coeffZero a b +
      (-2440*a^22 + 2118*a^21*b + 7299*a^20*b^2 + 45305*a^19*b^3 + 4555*a^18*b^4 + 118715*a^17*b^5 - 41995*a^16*b^6 + 266335*a^15*b^7 - 508440*a^14*b^8 + 715125*a^13*b^9 - 926185*a^12*b^10 + 1424785*a^11*b^11 - 2245795*a^10*b^12 + 2880555*a^9*b^13 - 3070385*a^8*b^14 + 2778000*a^7*b^15 - 2095284*a^6*b^16 + 1301433*a^5*b^17 - 668815*a^4*b^18 + 276920*a^3*b^19 - 84500*a^2*b^20 + 15694*a*b^21 - 883*b^22)*quarticB a b := by
  delta coeffZero quarticB
  ring
theorem quartic_pos {a b : ℤ} (hb : b ≠ 0) : 0 < quarticA a b := by
  have he : 4*quarticA a b = 4*(a^2-a*b)^2+3*(2*a-b)^2*b^2+b^4 := by delta quarticA; ring
  nlinarith only [he,sq_nonneg (a^2-a*b),mul_nonneg (sq_nonneg (2*a-b)) (sq_nonneg b),
    pow_pos (sq_pos_of_ne_zero hb) 2,show (b^2)^2 = b^4 by ring]
theorem orders_five {a b : ℤ} (hab : IsCoprime a b) :
    multiplicity (5 : ℤ) (quarticA a b) = multiplicity (5 : ℤ) (quarticB a b) := by
  have hcop : (5 : ZMod 25)*a ≠ 0 ∨ (5 : ZMod 25)*b ≠ 0 := by
    by_contra! he
    obtain ⟨u,v,h⟩ := hab
    have hh : (u : ZMod 25)*a + (v : ZMod 25)*b = 1 := by simpa using congrArg (Int.cast : ℤ → ZMod 25) h
    have hz : (5 : ZMod 25) = 0 := by linear_combination -5*hh+u*he.1+v*he.2
    contradiction
  have ht : ∀ m n : ZMod 25, 5*m ≠ 0 ∨ 5*n ≠ 0 →
      quarticA m n ≠ 0 ∧ quarticB m n ≠ 0 := by decide
  obtain ⟨hA,hB⟩ := ht _ _ hcop
  have hnA : ¬(5 : ℤ)^2 ∣ quarticA a b := by
    intro h; apply hA
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr h
    dsimp only [quarticA] at e ⊢
    simpa using e
  have hnB : ¬(5 : ℤ)^2 ∣ quarticB a b := by
    intro h; apply hB
    have e := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 25).mpr h
    dsimp only [quarticB] at e ⊢
    simpa using e
  have hiff : (5:ℤ) ∣ quarticA a b ↔ 5 ∣ quarticB a b := by
    have he : quarticB a b = quarticA a b+5*(a*b*(a^2+b^2)) := by delta quarticA quarticB; ring
    simp [he]
  have hfa : FiniteMultiplicity (5:ℤ) (quarticA a b) := ⟨1,hnA⟩
  have hfb : FiniteMultiplicity (5:ℤ) (quarticB a b) := ⟨1,hnB⟩
  have h1 := hfa.multiplicity_lt_iff_not_dvd.mpr hnA
  have h2 := hfb.multiplicity_lt_iff_not_dvd.mpr hnB
  have hx := hfa.pow_dvd_iff_le_multiplicity (k := 1)
  have hy := hfb.pow_dvd_iff_le_multiplicity (k := 1)
  simp only [pow_one] at hx hy
  omega
theorem other_orders {a b W : ℤ} (hab : IsCoprime a b) {p : ℕ}
    (hprime : p.Prime) (h5 : p ≠ 5) (hA : quarticA a b ≠ 0) (hB : quarticB a b ≠ 0)
    (he : let A := quarticA a b
          let B := quarticB a b
          W^5+A*B*coeffThree a b*W^3+A^2*B*(coeffTwo a b*W^2+coeffOne a b*W+coeffZero a b)=0) :
    5 ∣ multiplicity (p : ℤ) (quarticA a b) + 4*multiplicity (p : ℤ) (quarticB a b) := by
  let P := (p : ℤ)
  have hp : Prime P := Nat.prime_iff_prime_int.mp hprime
  have hp5 : ¬P ∣ 5 := by
    intro hh
    change (p:ℤ) ∣ 5 at hh
    apply h5
    exact (Nat.prime_dvd_prime_iff_eq hprime (by decide : Nat.Prime 5)).mp (by exact_mod_cast hh)
  have cop (HA : P ∣ quarticA a b ∨ P ∣ quarticB a b) : ¬P ∣ b := by
    intro hb
    have hA' : P ∣ a^4 := by
      rcases hb with ⟨v,hv⟩
      rcases HA with ⟨k,hk⟩|⟨k,hk⟩
      · refine ⟨k+v*(2*a^3-4*a^2*b+3*a*b^2-b^3),?_⟩
        dsimp only [quarticA] at hk
        linear_combination hk + (2*a^3-4*a^2*b+3*a*b^2-b^3)*hv
      · refine ⟨k-v*(3*a^3+4*a^2*b+2*a*b^2+b^3),?_⟩
        dsimp only [quarticB] at hk
        linear_combination hk - (3*a^3+4*a^2*b+2*a*b^2+b^3)*hv
    exact hp.not_isUnit (hab.isUnit_of_dvd' (hp.dvd_of_dvd_pow hA') hb)
  have nonzeroConst (HA : P ∣ quarticA a b ∨ P ∣ quarticB a b) : ¬P ∣ coeffZero a b := by
    have hb := cop HA
    intro hc
    have hh : P ∣ 625*b^26 := by
      rcases HA with ha|ha
      · rw [constant_bezout_A]; exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right ha _)
      · rw [constant_bezout_B]; exact dvd_add (dvd_mul_of_dvd_right hc _) (dvd_mul_of_dvd_right ha _)
    rcases hp.dvd_mul.mp hh with hf|hf
    · exact hp5 (hp.dvd_of_dvd_pow (show P ∣ 5^4 from hf))
    · exact hb (hp.dvd_of_dvd_pow hf)
  have disj (ha : P ∣ quarticA a b) (hb : P ∣ quarticB a b) : False := by
    have hh : P ∣ 25*b^7 := by
      rw [quartic_bezout]; exact dvd_add (dvd_mul_of_dvd_right ha _) (dvd_mul_of_dvd_right hb _)
    rcases hp.dvd_mul.mp hh with hf|hf
    · exact hp5 (hp.dvd_of_dvd_pow (show P ∣ 5^2 from hf))
    · exact cop (Or.inl ha) (hp.dvd_of_dvd_pow hf)
  by_cases h : P ∣ quarticA a b ∨ P ∣ quarticB a b
  · have hh := quintic_order hprime hA hB (nonzeroConst h) he
    rcases h with ha|hb
    · have hh' := multiplicity_eq_zero_of_not_dvd (disj ha)
      change multiplicity (p:ℤ) _ = 0 at hh'
      omega
    · have hh' := multiplicity_eq_zero_of_not_dvd (fun ha => disj ha hb)
      change multiplicity (p:ℤ) _ = 0 at hh'
      omega
  · push Not at h
    rw [multiplicity_eq_zero_of_not_dvd h.1, multiplicity_eq_zero_of_not_dvd h.2]
    decide
/-- A rational point on the plane quintic forces the ratio of the two
branch quartics to be a rational fifth power. -/
theorem quintic_quartic_ratio {h z : ℚ} (hh : h ≠ 0)
    (hf : let N := z^2-(h^3+h+1)*z+h
          let D := (h^2-h+1)*z-h
          h^3*z*N^2+((1-h^5)*z-h)*N*D = h*z*(z-h)*D^2) :
    ∃ u : ℚ, u^5 = quarticA h 1 / quarticB h 1 := by
  let a : ℤ := h.num
  let b : ℤ := h.den
  let A := quarticA a b
  let B := quarticB a b
  have ha : a ≠ 0 := by simpa [a] using hh
  have hb : b ≠ 0 := by dsimp [b]; positivity
  have hA : 0 < A := quartic_pos hb
  have hB : 0 < B := by
    have he : B = quarticA b (-a) := by dsimp only [B,quarticB,quarticA]; ring
    rw [he]
    exact quartic_pos (neg_ne_zero.mpr ha)
  have hr : h = a / (b : ℚ) := h.num_div_den.symm
  obtain ⟨W,he⟩ := monic_twentyFive hb hr hf
  let M := A.natAbs * B.natAbs^4
  have hA' : A.natAbs ≠ 0 := by simpa using hA.ne'
  have hB' : B.natAbs ≠ 0 := by simpa using hB.ne'
  have hM : M ≠ 0 := mul_ne_zero hA' (pow_ne_zero _ hB')
  have val (p : ℕ) (hp : p.Prime) : 5 ∣ M.factorization p := by
    dsimp only [M]
    rw [Nat.factorization_mul hA' (pow_ne_zero _ hB'), Finsupp.add_apply,
      Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
      ← Nat.multiplicity_eq_factorization hp, ← Nat.multiplicity_eq_factorization hp,
      Int.multiplicity_natAbs, Int.multiplicity_natAbs]
    by_cases hp5 : p = 5
    · subst p
      have hval := orders_five h.isCoprime_num_den
      change multiplicity (5 : ℤ) A = multiplicity (5 : ℤ) B at hval
      norm_num at *
      omega
    · exact other_orders h.isCoprime_num_den hp hp5 hA.ne' hB.ne' he
  let g := ∏ p ∈ M.primeFactors, p^(M.factorization p / 5)
  have hg : g^5 = M := by
    calc
      g^5 = ∏ p ∈ M.primeFactors, p ^ M.factorization p := by
        dsimp only [g]
        rw [← Finset.prod_pow]
        apply Finset.prod_congr rfl
        intro p hp
        rw [← pow_mul, Nat.div_mul_cancel (val _ (Nat.prime_of_mem_primeFactors hp))]
      _ = M := (Nat.prod_primeFactors_pow_factorization hM).symm
  have heq : (g : ℤ)^5 = A*B^4 := by
    have hcast := congrArg (Nat.cast : ℕ → ℤ) hg
    simp only [M,Nat.cast_pow,Nat.cast_mul,← Int.abs_eq_natAbs,abs_of_pos hA,abs_of_pos hB] at hcast
    exact hcast
  have heq' : (g : ℚ)^5 = (A : ℚ)*(B : ℚ)^4 := by exact_mod_cast heq
  have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb
  have hBq : (B : ℚ) ≠ 0 := by exact_mod_cast hB.ne'
  have homA : quarticA h 1 = (A : ℚ)/b^4 := by
    rw [hr]; dsimp only [A,quarticA]; push_cast; field_simp
  have homB : quarticB h 1 = (B : ℚ)/b^4 := by
    rw [hr]; dsimp only [B,quarticB]; push_cast; field_simp
  refine ⟨(g : ℚ)/B,?_⟩
  rw [div_pow,heq',homA,homB]
  field_simp
end Submission.Obl.Mazur__level_twentyFive_quintic
