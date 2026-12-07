import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic
namespace Submission.Lib.EisensteinWeakDescent.RationalKummer
private theorem nat_eq_pow {a n : ℕ} (ha : a ≠ 0)
    (h : ∀ p, p.Prime → n ∣ a.factorization p) : ∃ b : ℕ, a = b^n := by
  refine ⟨∏ p ∈ a.primeFactors, p^(a.factorization p / n), ?_⟩
  calc
    a = ∏ p ∈ a.primeFactors, p^a.factorization p := Nat.prod_primeFactors_pow_factorization ha
    _ = _ := by
      rw [← Finset.prod_pow]
      apply Finset.prod_congr rfl
      intro p hp
      rw [← pow_mul, Nat.div_mul_cancel (h p (Nat.prime_of_mem_primeFactors hp))]
/-- If all finite valuations are multiples of n, the absolute value is an nth power. -/
theorem abs_eq_pow_of_valuations {a : ℚ} (ha : a ≠ 0) {n : ℕ}
    (h : ∀ p, p.Prime → (n:ℤ) ∣ padicValRat p a) : ∃ x : ℚ, |a| = x^n := by
  have hnd (p : ℕ) (hp : p.Prime) : n ∣ a.num.natAbs.factorization p ∧ n ∣ a.den.factorization p := by
    have H := h p hp
    rw [padicValRat_def] at H
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp]
    change n ∣ padicValInt p a.num ∧ n ∣ multiplicity p a.den
    rcases Rat.num_or_den_zero_padicVal a hp with hn | hd
    · simp [hn] at H ⊢
      exact_mod_cast H
    · simp [hd] at H ⊢
      exact_mod_cast H
  obtain ⟨u, hu⟩ := nat_eq_pow (show a.num.natAbs ≠ 0 by simpa using Rat.num_ne_zero.mpr ha)
    fun p hp => (hnd p hp).1
  obtain ⟨v,hv⟩ := nat_eq_pow a.den_ne_zero fun p hp => (hnd p hp).2
  refine ⟨(u:ℚ)/v, ?_⟩
  calc
    |a| = (a.num.natAbs:ℚ)/a.den := by
      conv_lhs => rw [← Rat.num_div_den a]
      simp [abs_div, Nat.cast_natAbs]
    _ = _ := by rw [hu,hv,Nat.cast_pow,Nat.cast_pow,div_pow]
private theorem val_other_prime {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hne : q ≠ p) :
    padicValRat q (p:ℚ) = 0 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact p.Prime := ⟨hp⟩
  simpa using congrArg (Nat.cast : ℕ → ℤ) (multiplicity_primes hne)
/-- Classes with valuations divisible by n outside the single prime p are
represented by a signed power of p with exponent in the range 0,…,n−1. -/
theorem single_prime_representative {a : ℚ} (ha : a ≠ 0) {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (h : ∀ q, q.Prime → q ≠ p → (n:ℤ) ∣ padicValRat q a) :
    ∃ (k : Fin n) (x : ℚ), a = (p:ℚ)^k.val*x^n ∨ a = -((p:ℚ)^k.val*x^n) := by
  let d := padicValRat p a % (n:ℤ)
  have h₀ : 0 ≤ d := Int.emod_nonneg _ (by exact_mod_cast hn.ne')
  have h₁ : d < n := Int.emod_lt_of_pos _ (by exact_mod_cast hn)
  let k : Fin n := ⟨d.toNat, by omega⟩
  have hk : (k.val:ℤ) = d := Int.toNat_of_nonneg h₀
  have hpow : (p:ℚ)^k.val ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.ne_zero)
  let b := a / (p:ℚ)^k.val
  have hb : b ≠ 0 := div_ne_zero ha hpow
  obtain ⟨x,hx⟩ := abs_eq_pow_of_valuations hb (n := n) fun q hq => by
    have : Fact q.Prime := ⟨hq⟩
    rw [show b = _ from rfl, padicValRat.div ha hpow, padicValRat.pow]
    by_cases he : q = p
    · subst q
      rw [padicValRat.self hp.one_lt, mul_one,hk]
      refine ⟨padicValRat p a / (n:ℤ), ?_⟩
      have H := Int.emod_add_mul_ediv (padicValRat p a) (n:ℤ)
      dsimp [d]
      omega
    · simpa [val_other_prime hp hq he] using h q hq he
  refine ⟨k,x,?_⟩
  rcases le_total 0 b with hb' | hb'
  · left
    rw [abs_of_nonneg hb'] at hx
    exact (div_eq_iff hpow).mp hx |>.trans (mul_comm ..)
  · right
    rw [abs_of_nonpos hb'] at hx
    have H := (div_eq_iff hpow).mp (neg_eq_iff_eq_neg.mp hx)
    simpa [mul_comm] using H
/-- Rational multiplicative classes modulo nth powers. -/
abbrev Classes (n : ℕ) := ℚˣ ⧸ (powMonoidHom n : ℚˣ →* ℚˣ).range
/-- Passage to the rational power class. -/
def classOf (n : ℕ) : ℚˣ →* Classes n := QuotientGroup.mk' _
/-- The class of the positive level prime. -/
def primeClass (n : ℕ) {p : ℕ} (hp : p.Prime) : Classes n :=
  classOf n (Units.mk0 (p:ℚ) (by exact_mod_cast hp.ne_zero))
theorem class_pow (n : ℕ) (x : ℚˣ) : classOf n (x^n) = 1 :=
  (QuotientGroup.eq_one_iff _).mpr ⟨x,rfl⟩
/-- A level prime has exact order n among rational power classes. -/
theorem orderOf_primeClass (n : ℕ) {p : ℕ} (hp : p.Prime) : orderOf (primeClass n hp) = n := by
  let u := Units.mk0 (p:ℚ) (by exact_mod_cast hp.ne_zero)
  let d := orderOf (primeClass n hp)
  have he : (classOf n) (u^d) = 1 := (map_pow _ _ _).trans (pow_orderOf_eq_one _)
  obtain ⟨b,hb⟩ := (QuotientGroup.eq_one_iff (N := (powMonoidHom n : ℚˣ →* ℚˣ).range) (u^d)).mp he
  have hval := congrArg (fun z : ℚˣ => padicValRat p (z:ℚ)) hb
  have : Fact p.Prime := ⟨hp⟩
  change padicValRat p ((b:ℚ)^n) = padicValRat p ((p:ℚ)^d) at hval
  rw [padicValRat.pow, padicValRat.pow, padicValRat.self hp.one_lt, mul_one] at hval
  apply Nat.dvd_antisymm
  · apply orderOf_dvd_of_pow_eq_one
    exact (map_pow (classOf n) u n).symm.trans (class_pow n u)
  · have hd : (n:ℤ) ∣ (d:ℤ) := ⟨_, hval.symm⟩
    exact_mod_cast hd
/-- Units whose valuations outside the level prime are divisible by n. -/
def admissibleUnits (n p : ℕ) : Subgroup ℚˣ where
  carrier := {a | ∀ q, q.Prime → q ≠ p → (n:ℤ) ∣ padicValRat q (a:ℚ)}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb q hq hqp
    have : Fact q.Prime := ⟨hq⟩
    simpa only [Units.val_mul, padicValRat.mul a.ne_zero b.ne_zero] using dvd_add (ha q hq hqp) (hb q hq hqp)
  inv_mem' := by
    intro a ha q hq hqp
    have : Fact q.Prime := ⟨hq⟩
    simpa using ha q hq hqp
/-- The subgroup of rational Kummer classes supported at the single level p. -/
def unramifiedOutside (n p : ℕ) : Subgroup (Classes n) := (admissibleUnits n p).map (classOf n)
private theorem primeClass_mem (n : ℕ) {p : ℕ} (hp : p.Prime) :
    primeClass n hp ∈ unramifiedOutside n p := by
  refine ⟨Units.mk0 (p:ℚ) (by exact_mod_cast hp.ne_zero), ?_,rfl⟩
  intro q hq hqp
  simpa only [Units.val_mk0,val_other_prime hp hq hqp] using (dvd_zero (n:ℤ))
/-- At odd exponent, the rational Kummer group supported at p is generated by p. -/
theorem unramifiedOutside_eq_zpowers {n p : ℕ} (hn : Odd n) (hp : p.Prime) :
    unramifiedOutside n p = Subgroup.zpowers (primeClass n hp) := by
  apply le_antisymm _ (Subgroup.zpowers_le.mpr (primeClass_mem n hp))
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨k,x,hx⟩ := single_prime_representative a.ne_zero hn.pos hp ha
  have H : ∃ y : ℚ, (a:ℚ) = (p:ℚ)^k.val*y^n := by
    rcases hx with hx | hx
    · exact ⟨x,hx⟩
    · exact ⟨-x,by rw [hn.neg_pow, mul_neg, hx]⟩
  obtain ⟨y,hy⟩ := H
  have hy' : y ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.pos.ne'] at hy
  let v := Units.mk0 y hy'
  let u := Units.mk0 (p:ℚ) (by exact_mod_cast hp.ne_zero)
  have e : a = u^k.val * v^n := Units.ext hy
  rw [e, map_mul, map_pow, class_pow, mul_one]
  exact (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) k.val
/-- In particular the single-prime rational Selmer bound has precisely n classes
for odd n, including odd composite exponents. -/
theorem card_unramifiedOutside {n p : ℕ} (hn : Odd n) (hp : p.Prime) :
    Nat.card (unramifiedOutside n p) = n := by
  rw [unramifiedOutside_eq_zpowers hn hp,Nat.card_zpowers,orderOf_primeClass]
private theorem negClass_mem (n p : ℕ) : classOf n (-1) ∈ unramifiedOutside n p := by
  refine ⟨-1,?_,rfl⟩
  intro q hq hqp
  change (n:ℤ) ∣ padicValRat q (-(1:ℚ))
  simp
private theorem even_negClass_not_mem {n p : ℕ} (hn : Even n) (hp : p.Prime) :
    classOf n (-1) ∉ Subgroup.zpowers (primeClass n hp) := by
  rintro ⟨k,hk⟩
  change primeClass n hp ^ k = classOf n (-1) at hk
  let u := Units.mk0 (p:ℚ) (by exact_mod_cast hp.ne_zero)
  have hz : classOf n ((-1)*u^k) = 1 := by
    rw [map_mul,map_zpow,show classOf n u = primeClass n hp from rfl,hk, ← map_mul]
    simp
  obtain ⟨v,hv⟩ := (QuotientGroup.eq_one_iff (N := (powMonoidHom n : ℚˣ →* ℚˣ).range) _).mp hz
  have e : (v:ℚ)^n = -((p:ℚ)^k) := by
    simpa [u] using congrArg (fun y : ℚˣ => (y:ℚ)) hv
  have hpos : 0 < (p:ℚ)^k := zpow_pos (by exact_mod_cast hp.pos) _
  linarith [hn.pow_nonneg (v:ℚ)]
private theorem signed_classes {n p : ℕ} (hn : 0 < n) (hp : p.Prime)
    (z : Classes n) (hz : z ∈ unramifiedOutside n p) :
    ∃ y : Subgroup.zpowers (primeClass n hp), z = y.val ∨ z = classOf n (-1)*y.val := by
  obtain ⟨a,ha,rfl⟩ := hz
  obtain ⟨k,x,hx⟩ := single_prime_representative a.ne_zero hn hp ha
  let u := Units.mk0 (p:ℚ) (by exact_mod_cast hp.ne_zero)
  have hx' : x ≠ 0 := by
    rintro rfl
    simp [zero_pow hn.ne'] at hx
  let v := Units.mk0 x hx'
  refine ⟨⟨(primeClass n hp)^k.val, (Subgroup.zpowers _).pow_mem (Subgroup.mem_zpowers _) _⟩,?_⟩
  rcases hx with hx | hx
  · left
    have e : a = u^k.val * v^n := Units.ext hx
    simp only [e, map_mul, map_pow (classOf n) u, class_pow,mul_one]
    rfl
  · right
    have e : a = (-1) * (u^k.val * v^n) := Units.ext (by simpa [u,v] using hx)
    simp only [e, map_mul, map_pow (classOf n) u, class_pow,mul_one]
    rfl
/-- At positive even exponent the real sign and the level prime are independent.
The whole single-prime Kummer group then has exactly 2n classes. -/
theorem card_unramifiedOutside_even {n p : ℕ} (hn : 0 < n) (he : Even n) (hp : p.Prime) :
    Nat.card (unramifiedOutside n p) = 2*n := by
  let H := Subgroup.zpowers (primeClass n hp)
  let U := unramifiedOutside n p
  let ε := classOf n (-1)
  have hε : ε ∈ U := negClass_mem n p
  have hH : H ≤ U := Subgroup.zpowers_le.mpr (primeClass_mem n hp)
  let f : Bool × H → U := fun ⟨s,y⟩ =>
    if s then ⟨ε*y.val,U.mul_mem hε (hH y.property)⟩ else ⟨y.val,hH y.property⟩
  have hi : Function.Injective f := by
    rintro ⟨s,x⟩ ⟨t,y⟩ eq
    have e := congrArg Subtype.val eq
    have hne (u v : H) (h : u.val = ε*v.val) : False := by
      have hd : u.val/v.val = ε := by simp [h]
      apply even_negClass_not_mem he hp
      change ε ∈ H
      rw [← hd]
      exact H.div_mem u.property v.property
    cases s <;> cases t
    · exact Prod.ext rfl (Subtype.ext e)
    · exact (hne _ _ e).elim
    · exact (hne _ _ e.symm).elim
    · exact Prod.ext rfl (Subtype.ext (mul_left_cancel (show ε*x.val = ε*y.val from e)))
  have hs : Function.Surjective f := by
    rintro ⟨z,hz⟩
    obtain ⟨y,e | e⟩ := signed_classes hn hp z hz
    · exact ⟨⟨false,y⟩, Subtype.ext e.symm⟩
    · exact ⟨⟨true,y⟩, Subtype.ext e.symm⟩
  rw [← Nat.card_congr (Equiv.ofBijective f ⟨hi,hs⟩), Nat.card_prod, Nat.card_zpowers, orderOf_primeClass]
  simp
end Submission.Lib.EisensteinWeakDescent.RationalKummer
