-- Adapted from: here:o087
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.RingTheory.Ideal.IdempotentFG
import Mathlib.RingTheory.Ideal.Quotient.HasFiniteQuotients.Basic
import Mathlib.Order.Preorder.Finite
import Mathlib.Tactic
import Mathlib.RingTheory.Finiteness.Nakayama
import Mathlib.GroupTheory.Index
import Mathlib.RingTheory.Noetherian.Defs
import Mathlib.GroupTheory.Torsion
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.GroupTheory.Descent
import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.Height.Northcott
import Mathlib.NumberTheory.Height.MvPolynomial
import Mathlib.RingTheory.Nullstellensatz
import Submission.Lib.PrimaryHeckeDescent
import Submission.Lib.EisensteinWeakDescent.FieldKernel
section
namespace Submission.Lib.ScalarPointDescent.PrimaryOrder
open NumberField
open scoped nonZeroDivisors
private theorem idempotent_power {M : Type*} [Monoid M] [Finite M] (x : M) :
    ∃ n : ℕ, 0 < n ∧ IsIdempotentElem (x ^ n) := by
  obtain ⟨i, j, hij, h⟩ := Set.finite_univ.exists_lt_map_eq_of_forall_mem
    (f := fun n : ℕ ↦ x ^ n) fun _ ↦ Set.mem_univ _
  let d := j - i
  have hd : 0 < d := Nat.sub_pos_of_lt hij
  have step (k : ℕ) (hk : i ≤ k) : x ^ k * x ^ d = x ^ k := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [← pow_add, add_right_comm, show i + d = j by dsimp [d]; omega, pow_add, ← h, ← pow_add]
  let n := d * (i + 1)
  have hn : i ≤ n := by dsimp [n]; nlinarith
  have iter (k : ℕ) : x ^ n * (x ^ d) ^ k = x ^ n := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, ← mul_assoc, ih, step n hn]
  exact ⟨n, Nat.mul_pos hd (Nat.succ_pos _), by
    change x ^ n * x ^ (d * (i + 1)) = x ^ n
    simpa only [← pow_mul] using iter (i+1)⟩
private theorem idempotent_eq_of_span_eq {S : Type*} [CommRing S] {a b : S}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (hab : Ideal.span {a} = Ideal.span {b}) : a = b := by
  have ha' : a ∈ Ideal.span {b} := hab ▸ Ideal.mem_span_singleton_self a
  have hb' : b ∈ Ideal.span {a} := hab.symm ▸ Ideal.mem_span_singleton_self b
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.mp ha'
  obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hb'
  calc
    a = a * b := by
      conv_rhs => rw [hr, mul_right_comm, hb.eq]
      exact hr
    _ = b := by
      conv_lhs => rw [hs, ← mul_assoc, ha.eq]
      exact hs.symm
private theorem power_in_finite_image {C S : Type*} [CommRing C] [CommRing S]
    [Finite C] [Finite S] (f : C →+* S) (I : Ideal C) {a : S}
    (h : I.map f = Ideal.span {a}) : ∃ n : ℕ, 0 < n ∧ a ^ n ∈ f.range := by
  classical
  have : Finite (Ideal C) := Finite.of_injective (fun J : Ideal C ↦ (J : Set C))
    SetLike.coe_injective
  obtain ⟨n, hn, hid⟩ := idempotent_power (a, I)
  have ha : IsIdempotentElem (a^n) := congrArg Prod.fst hid.eq
  have hI : IsIdempotentElem (I^n) := congrArg Prod.snd hid.eq
  obtain ⟨e, he, hgen⟩ := ((I^n).isIdempotentElem_iff_of_fg Submodule.FG.of_finite).mp hI
  have hspan : Ideal.span {a^n} = Ideal.span {f e} := by
    rw [← Ideal.span_singleton_pow, ← h, ← Ideal.map_pow, hgen, Ideal.map_span, Set.image_singleton]
  exact ⟨n, hn, e, (idempotent_eq_of_span_eq ha (he.map f) hspan).symm⟩
/-- A principal extended ideal has a generator with a positive power
in the original ring, provided the image contains an ideal of finite index. -/
theorem power_in_range {R S : Type*} [CommRing R] [CommRing S] (i : R →+* S)
    (D : Ideal S) [Finite (S ⧸ D)] (hd : ∀ x ∈ D, x ∈ i.range)
    (I : Ideal R) {a : S} (h : I.map i = Ideal.span {a}) :
    ∃ n : ℕ, 0 < n ∧ a ^ n ∈ i.range := by
  let q := Ideal.Quotient.mk D
  let f := q.comp i
  let J := I.map f.rangeRestrict
  have hJ : J.map f.range.subtype = Ideal.span {q a} := by
    change (I.map f.rangeRestrict).map f.range.subtype = _
    rw [Ideal.map_map]
    change I.map (q.comp i) = _
    rw [← Ideal.map_map, h, Ideal.map_span, Set.image_singleton]
  obtain ⟨n, hn, y, hy⟩ := power_in_finite_image _ J hJ
  obtain ⟨z, hz⟩ := y.property
  have he : q (a^n) = q (i z) := (map_pow q a n).trans (hy.symm.trans hz.symm)
  have hm := hd _ (Ideal.Quotient.eq.mp he)
  exact ⟨n, hn, sub_add_cancel (a^n) (i z) ▸ i.range.add_mem hm ⟨z,rfl⟩⟩
private theorem contract_radical {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] [Algebra.IsIntegral R S] (hi : Function.Injective (algebraMap R S)) (I : Ideal R) :
    ((I.map (algebraMap R S)).radical).comap (algebraMap R S) = I.radical := by
  let f := algebraMap R S
  apply le_antisymm
  · rw [Ideal.radical_eq_sInf I]
    apply le_sInf
    rintro P ⟨hIP, hP⟩
    obtain ⟨Q, hQ, hQP⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain
      (S := S) P (by rw [(RingHom.injective_iff_ker_eq_bot _).mp hi]; exact bot_le)
    change Q.comap f = P at hQP
    have hIQ : I.map f ≤ Q := Ideal.map_le_iff_le_comap.mpr (hQP.symm ▸ hIP)
    exact hQP ▸ Ideal.comap_mono (f := f) (hQ.radical_le_iff.mpr hIQ)
  · rw [Ideal.comap_radical]
    exact Ideal.radical_mono Ideal.le_comap_map
/-- Principalization up to radical descends through an integral extension
when the smaller ring contains an ideal of finite index in the larger ring. -/
theorem descends_principal_radical {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsDomain S] [Algebra.IsIntegral R S] (hi : Function.Injective (algebraMap R S))
    (D : Ideal S) [Finite (S ⧸ D)] (hd : ∀ x ∈ D, x ∈ (algebraMap R S).range)
    (I : Ideal R) {k : ℕ} (hk : 0 < k) (a : S) (ha : (I.map (algebraMap R S)) ^ k = Ideal.span {a}) :
    ∃ b : R, (Ideal.span {b}).radical = I.radical := by
  let f := algebraMap R S
  obtain ⟨n, hn, b, hb⟩ := power_in_range f D hd (I^k) ((Ideal.map_pow _ _ _).trans ha)
  refine ⟨b, ?_⟩
  rw [← contract_radical hi (Ideal.span {b}), ← contract_radical hi I]
  congr 1
  rw [Ideal.map_span, Set.image_singleton, hb, ← Ideal.span_singleton_pow,
    Ideal.radical_pow _ hn.ne', ← ha, Ideal.radical_pow _ hk.ne']
/-- The class number principalizes the same power of every nonzero ideal. -/
theorem principal_power {O : Type*} [CommRing O] [IsDedekindDomain O]
    [Fintype (ClassGroup O)] (I : Ideal O) (hI : I ≠ ⊥) :
    (I ^ Fintype.card (ClassGroup O)).IsPrincipal := by
  let J : (Ideal O)⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  apply (ClassGroup.mk0_eq_one_iff (pow_mem J.property _)).mp
  exact (map_pow ClassGroup.mk0 J _).trans pow_card_eq_one
/-- In a ring between a Dedekind domain with finite class group and its
fraction field, each element admits a denominator which is a unit of
the intermediate ring. -/
theorem unit_denominator {O S : Type*} [CommRing O] [IsDedekindDomain O]
    [Fintype (ClassGroup O)] [CommRing S] [IsDomain S]
    (f : O →+* S) (hi : Function.Injective f) (x : S)
    {a b : O} (hb : b ≠ 0) (hx : f b * x = f a) :
    ∃ d : O, IsUnit (f d) ∧ f d * x ∈ f.range := by
  let P : Ideal O := Ideal.span {a}
  let Q : Ideal O := Ideal.span {b}
  let G := P ⊔ Q
  obtain ⟨V, hV⟩ := (Ideal.dvd_iff_le (I := G) (J := Q)).mpr le_sup_right
  have hbS : f b ≠ 0 := (map_ne_zero_iff f hi).mpr hb
  have hmQ : Q.map f = Ideal.span {f b} := by simp [Q, Ideal.map_span]
  have hmG : G.map f = Ideal.span {f b} := by
    rw [show G = P ⊔ Q from rfl, Ideal.map_sup, hmQ, sup_eq_right]
    change (Ideal.span {a}).map f ≤ _
    rw [Ideal.map_span, Set.image_singleton, Ideal.span_singleton_le_iff_mem, Ideal.mem_span_singleton]
    exact ⟨x, hx.symm⟩
  have htop : V.map f = ⊤ := by
    apply (Ideal.span_singleton_mul_right_inj hbS).mp
    rw [← hmG, ← Ideal.map_mul, ← hV, hmQ, hmG, ← Ideal.one_eq_top, mul_one]
  have hne : V ≠ ⊥ := by rintro rfl; simp at htop
  let h := Fintype.card (ClassGroup O)
  have hpos : 0 < h := Fintype.card_pos
  obtain ⟨d, hd⟩ := (principal_power V hne).principal
  change V ^ h = Ideal.span {d} at hd
  have hdV : d ∈ V := (Ideal.pow_le_self hpos.ne') (hd.symm ▸ Ideal.mem_span_singleton_self d)
  have hdU : IsUnit (f d) := by
    apply Ideal.span_singleton_eq_top.mp
    have eqn := congrArg (Ideal.map f) hd
    rw [Ideal.map_pow, htop, Ideal.top_pow, Ideal.map_span, Set.image_singleton] at eqn
    exact eqn.symm
  refine ⟨d, hdU, ?_⟩
  have hmem : a * d ∈ Q := hV ▸ Ideal.mul_mem_mul
    (le_sup_left (α := Ideal O) (b := Q) (Ideal.mem_span_singleton_self a)) hdV
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hmem
  refine ⟨c, mul_left_cancel₀ hbS ?_⟩
  calc f b * f c = f a * f d := by simpa only [map_mul] using congrArg f hc.symm
       _ = f b * (f d * x) := by rw [← hx]; ring
end Submission.Lib.ScalarPointDescent.PrimaryOrder
end
section
namespace Submission.Lib.ScalarPointDescent.PrimaryOrder
open NumberField
open scoped nonZeroDivisors
noncomputable section
section Localization
variable {O S : Type*} [CommRing O] [CommRing S] (i : O →+* S)
    (den : ∀ x : S, ∃ d : O, IsUnit (i d) ∧ i d * x ∈ i.range)
include den in
private theorem extend_contraction (I : Ideal S) : (I.comap i).map i = I := by
  apply le_antisymm Ideal.map_comap_le
  intro x hx
  obtain ⟨d, hu, c, hc⟩ := den x
  apply ((I.comap i |>.map i).unit_mul_mem_iff_mem hu).mp
  rw [← hc]
  exact Ideal.mem_map_of_mem i (show i c ∈ I from hc.symm ▸ I.mul_mem_left _ hx)
include den in
private theorem finite_quotients_of_denominators [Ring.HasFiniteQuotients O] :
    Ring.HasFiniteQuotients S where
  finiteQuotient := by
    intro I hI
    let q := Ideal.Quotient.mk I
    let f := q.comp i
    have hker : (RingHom.ker f) ≠ ⊥ := by
      rw [show RingHom.ker f = I.comap i by
        ext z
        exact Ideal.Quotient.eq_zero_iff_mem]
      intro h
      apply hI
      rw [← extend_contraction i den I, h, Ideal.map_bot]
    have : Finite (O ⧸ (RingHom.ker f)) := Ring.HasFiniteQuotients.finiteQuotient hker
    have : Finite f.range := Finite.of_equiv _ f.quotientKerEquivRange.toEquiv
    apply Finite.of_surjective f.range.subtype
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨d, hu, c, hc⟩ := den x
    have hd : IsUnit (f.rangeRestrict d) := by
      apply IsLeftRegular.isUnit_of_finite
      intro u v h
      exact Subtype.ext (((hu.map q).isRegular.left) (congrArg Subtype.val h))
    obtain ⟨t, ht⟩ := hd.exists_left_inv
    have htx : t.val * q (i d) = 1 := congrArg Subtype.val ht
    refine ⟨t * f.rangeRestrict c, ?_⟩
    change t.val * q (i c) = q x
    rw [hc, map_mul, ← mul_assoc, htx, one_mul]
/-- Localizing a ring with finite nonzero ideal quotients preserves this property. -/
theorem finite_quotients_localization {R : Type*} [CommRing R] [Ring.HasFiniteQuotients R]
    (D : Submonoid R) (L : Type*) [CommRing L] [Algebra R L] [IsLocalization D L] :
    Ring.HasFiniteQuotients L := by
  apply finite_quotients_of_denominators (algebraMap R L)
  intro z
  obtain ⟨⟨r,d⟩,he⟩ := IsLocalization.surj D z
  exact ⟨d, IsLocalization.map_units L d, r, he.symm.trans (mul_comm _ _)⟩
end Localization
private theorem finite_quotients_of_conductor {R S : Type*} [CommRing R] [CommRing S]
    [IsDomain S] [Ring.HasFiniteQuotients S] (i : R →+* S) (hi : Function.Injective i)
    (d : S) (hne : d ≠ 0) (hd : ∀ x : S, d * x ∈ i.range) :
    Ring.HasFiniteQuotients R where
  finiteQuotient := by
    intro I hI
    obtain ⟨a, ha, hne'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
    let J : Ideal S := Ideal.span {i a * d}
    let f := (Ideal.Quotient.mk J).comp i
    have : Finite (S ⧸ J) := Ring.HasFiniteQuotients.finiteQuotient
      (Ideal.span_singleton_eq_bot.not.mpr (mul_ne_zero ((map_ne_zero_iff i hi).mpr hne') hne))
    have : Finite (R ⧸ (RingHom.ker f)) := Finite.of_injective _ f.quotientKerEquivRange.injective
    have hle : (RingHom.ker f) ≤ I := by
      intro b hb
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hb : i b ∈ J)
      obtain ⟨r, hr⟩ := hd s
      rw [mul_assoc, ← hr, ← map_mul] at hs
      exact hi hs ▸ I.mul_mem_right _ ha
    exact Finite.of_surjective _ (Ideal.Quotient.factor_surjective hle)
section Arithmetic
variable (R K : Type*) [CommRing R] [IsDomain R] [Field K] [NumberField K]
    [Algebra R K] [IsFractionRing R K]
private abbrev overring := Algebra.adjoin R (Set.range (integralBasis K))
omit [IsDomain R] [IsFractionRing R K] in
private theorem finite_overring : (overring R K).toSubmodule.FG :=
  fg_adjoin_of_finite (Set.finite_range _) (by
    rintro _ ⟨j, rfl⟩
    rw [integralBasis_apply]
    exact (RingOfIntegers.basis K j).property.tower_top)
private def inclusion : 𝓞 K →+* overring R K :=
  (algebraMap (𝓞 K) K).codRestrict (overring R K).toSubring (by
    intro x
    have hx : (x : K) ∈ Submodule.span ℤ (Set.range (integralBasis K)) :=
      (mem_span_integralBasis (K := K)).mpr ⟨x,rfl⟩
    exact (Submodule.span_le (p := ((overring R K).toSubmodule.restrictScalars ℤ))).mpr
      (fun _ h ↦ Algebra.subset_adjoin h) hx)
omit [IsDomain R] [IsFractionRing R K] in
private theorem inclusion_injective : Function.Injective (inclusion R K) :=
  fun _ _ h ↦ (IsFractionRing.injective (𝓞 K) K) (congrArg (fun s : overring R K ↦ s.val) h)
omit [IsDomain R] [IsFractionRing R K] in
private theorem overring_denominator (x : overring R K) :
    ∃ d : 𝓞 K, IsUnit (inclusion R K d) ∧ inclusion R K d * x ∈ (inclusion R K).range := by
  obtain ⟨a, b, hb, h⟩ := IsFractionRing.div_surjective (𝓞 K) x.val
  have hb0 := mem_nonZeroDivisors_iff_ne_zero.mp hb
  apply unit_denominator _ (inclusion_injective R K) x (a := a) hb0
  apply Subtype.ext
  change (b : K) * x.val = a
  rw [mul_comm]
  exact (eq_div_iff (map_ne_zero_iff _ (IsFractionRing.injective (𝓞 K) K) |>.mpr hb0)).mp h.symm
include K in
/-- A subring having a number field as its fraction field has finite
quotients by nonzero ideals. Every such ideal has principal radical. -/
theorem arithmetic_ideals : Ring.HasFiniteQuotients R ∧
    ∀ I : Ideal R, I ≠ ⊥ → ∃ b : R, b ≠ 0 ∧ (Ideal.span {b}).radical = I.radical := by
  let S := overring R K
  let i := inclusion R K
  let f := algebraMap R S
  have hfi : Function.Injective f := fun _ _ e ↦ IsFractionRing.injective R K (congrArg Subtype.val e)
  have hden := overring_denominator R K
  have : Ring.HasFiniteQuotients S := finite_quotients_of_denominators i hden
  have : Module.Finite R S := Module.Finite.of_fg (finite_overring R K)
  obtain ⟨c, hc, hcx⟩ := FractionalIdeal.isFractional_of_fg (S := R⁰) (finite_overring R K)
  have hc0 := nonZeroDivisors.coe_ne_zero (⟨c, hc⟩ : R⁰)
  have hd (x : S) : f c * x ∈ f.range := by
    obtain ⟨z, hz⟩ := hcx x.val x.property
    refine ⟨z, Subtype.ext ?_⟩
    change algebraMap R K z = algebraMap R K c * x.val
    simpa only [Algebra.smul_def] using hz
  let D : Ideal S := Ideal.span {f c}
  have hne : f c ≠ 0 := (map_ne_zero_iff f hfi).mpr hc0
  have : Finite (S ⧸ D) := Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.mpr hne)
  have hD (x : S) (hx : x ∈ D) : x ∈ f.range := by
    obtain ⟨s, rfl⟩ := Ideal.mem_span_singleton.mp hx
    exact hd s
  refine ⟨finite_quotients_of_conductor f hfi (f c) hne hd, ?_⟩
  intro I hI
  let J := I.map f
  have hJ : J ≠ ⊥ := (Ideal.map_eq_bot_iff_of_injective hfi).not.mpr hI
  let L := J.comap i
  have hext := extend_contraction i hden J
  have hL : L ≠ ⊥ := by
    intro hz
    apply hJ
    change L.map i = J at hext
    simpa only [hz, Ideal.map_bot] using hext.symm
  let k := Fintype.card (ClassGroup (𝓞 K))
  obtain ⟨a, ha⟩ := (principal_power L hL).principal
  have hap : J ^ k = Ideal.span {i a} := by
    rw [← hext, ← Ideal.map_pow, ha, Ideal.submodule_span_eq, Ideal.map_span, Set.image_singleton]
  obtain ⟨b, hb⟩ := descends_principal_radical hfi D hD I Fintype.card_pos (i a) hap
  refine ⟨b, ?_, hb⟩
  rintro rfl
  apply hI
  apply le_bot_iff.mp
  exact Ideal.le_radical.trans (by simpa using hb.ge)
end Arithmetic
/-- A nonzero ideal of a subring of a number field has the radical of
a principal ideal, including when the subring is unbounded at finite places. -/
theorem subring_ideals {K : Type*} [Field K] [NumberField K] (A : Subring K) :
    Ring.HasFiniteQuotients A ∧
      ∀ I : Ideal A, I ≠ ⊥ → ∃ a : A, a ≠ 0 ∧ (Ideal.span {a}).radical = I.radical := by
  let L := FractionRing A
  let e : L →+* K := IsFractionRing.lift A.subtype_injective
  have : CharZero L := e.charZero
  have : FiniteDimensional ℚ L := FiniteDimensional.of_injective e.toRatAlgHom.toLinearMap e.injective
  have : NumberField L := {}
  exact arithmetic_ideals A L
/-- A prime of a coefficient ring over ℓ can be cut out by a single
endomorphism scalar. Its kernel is killed by a power of ℓ and by a power
of this particular prime, even if there are other primes above ℓ. -/
theorem exists_primary_scalar {K : Type*} [Field K] [NumberField K] (A : Subring K)
    (P : Ideal A) [P.IsPrime] {ℓ : ℕ} (hℓ : ℓ ≠ 0) (hP : (ℓ : A) ∈ P) :
    ∃ a : A, a ≠ 0 ∧ a ∈ P ∧ (Ideal.span {a}).radical = P ∧
      (∃ n : ℕ, a ∣ (ℓ : A) ^ n) ∧ ∃ k : ℕ, P ^ k ≤ Ideal.span {a} := by
  obtain ⟨_, hp⟩ := subring_ideals A
  have hP0 : P ≠ ⊥ := fun h ↦ (Nat.cast_ne_zero.mpr hℓ : (ℓ : A) ≠ 0) (show (ℓ : A) ∈ (⊥ : Ideal A) from h ▸ hP)
  obtain ⟨a, ha, e⟩ := hp P hP0
  rw [Ideal.IsPrime.radical (inferInstance : P.IsPrime)] at e
  refine ⟨a, ha, e ▸ Ideal.le_radical (Ideal.mem_span_singleton_self a), e, ?_, ?_⟩
  · obtain ⟨n, hn⟩ := Ideal.mem_radical_iff.mp (e.symm ▸ hP)
    exact ⟨n, Ideal.mem_span_singleton.mp hn⟩
  · obtain ⟨k, hk⟩ := (Ideal.span {a}).exists_radical_pow_le_of_fg (IsNoetherian.noetherian _)
    exact ⟨k, e ▸ hk⟩
end
end Submission.Lib.ScalarPointDescent.PrimaryOrder
end
section
namespace Submission.Lib.ScalarPointDescent.PrimaryIndex
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
private theorem map_finite_index (f : M →+ M) [f.range.FiniteIndex] (H : AddSubgroup M)
    [H.FiniteIndex] : (H.map f).FiniteIndex := by
  have := AddSubgroup.finiteIndex_of_le (H := H) (K := H ⊔ f.ker) le_sup_left
  constructor
  rw [AddSubgroup.index_map]
  exact mul_ne_zero AddSubgroup.FiniteIndex.index_ne_zero AddSubgroup.FiniteIndex.index_ne_zero
private theorem image_eq_of_disjoint (f : M →+ M) (H : AddSubgroup M) [H.FiniteIndex]
    [f.range.FiniteIndex] [Finite f.ker] (hs : H.map f ≤ H) (hd : Disjoint H f.ker)
    (hb : f.range.index ≤ Nat.card f.ker) : H.map f = H := by
  have : (H.map f).FiniteIndex := map_finite_index f H
  have hrel : H.relIndex (H ⊔ f.ker) = Nat.card f.ker := by
    rw [AddSubgroup.relIndex_sup_left, ← AddSubgroup.inf_relIndex_right, hd.eq_bot,
      AddSubgroup.relIndex_bot_left]
  have heq := AddSubgroup.relIndex_mul_index (H := H) (K := H ⊔ f.ker) le_sup_left
  rw [hrel, Nat.mul_comm] at heq
  have hle : (H.map f).index ≤ H.index := by rw [AddSubgroup.index_map, ← heq]; gcongr
  have hge := Nat.le_of_dvd (AddSubgroup.FiniteIndex.index_ne_zero (H := H.map f)).pos
    (AddSubgroup.index_dvd_of_le hs)
  exact AddSubgroup.eq_of_index_dvd_index hs ((le_antisymm hle hge) ▸ dvd_refl _)
theorem finite_of_primary_index [IsNoetherian R M] (a : R) (ha : ¬ IsUnit a)
    (hf : ∀ r : R, r ≠ 0 → Finite (LinearMap.ker (LinearMap.lsmul R M r)))
    (ha0 : a ≠ 0) (f : M →+ M) (hsmul : ∀ x, f x = a • x)
    [f.range.FiniteIndex] (hb : f.range.index ≤ Nat.card f.ker) : Finite M := by
  let t := LinearMap.lsmul R M a
  have H (x : M) : t x = f x := (hsmul x).symm
  have : Finite f.ker := by
    have := hf a ha0
    exact Finite.of_injective (fun z : f.ker ↦ (⟨z.val, (H z.val).trans z.property⟩ : LinearMap.ker t))
      (fun _ _ h ↦ Subtype.ext (congrArg (fun k : LinearMap.ker t ↦ k.val) h))
  let N (k : ℕ) := LinearMap.range (t^k)
  have step (k : ℕ) : (N k).toAddSubgroup.map f = (N (k+1)).toAddSubgroup := by
    ext x
    change (∃ z ∈ LinearMap.range (t^k), f z = x) ↔ ∃ z, (t^(k+1)) z = x
    rw [pow_succ']
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      exact ⟨w, H _⟩
    · rintro ⟨w, rfl⟩
      exact ⟨(t^k) w, ⟨w,rfl⟩, (H _).symm⟩
  have idx (k) : (N k).toAddSubgroup.FiniteIndex := by
    induction k with
    | zero =>
      rw [show N 0 = ⊤ by dsimp only [N]; rw [pow_zero]; exact LinearMap.range_id]
      exact inferInstanceAs ((⊤ : AddSubgroup M).FiniteIndex)
    | succ k ih => rw [← step]; exact map_finite_index f _
  obtain ⟨k, hk⟩ := Filter.eventually_atTop.mp (Module.End.eventually_disjoint_ker_pow_range_pow t)
  let n := k+1
  have hn := hk n (Nat.le_succ _)
  have hd : Disjoint (N n).toAddSubgroup f.ker := by
    rw [disjoint_iff_inf_le]
    intro z hz
    exact (disjoint_iff_inf_le.mp hn)
      (show z ∈ LinearMap.ker (t^n) ⊓ N n from ⟨by
        change (t^(k+1)) z = 0
        rw [pow_succ]
        change (t^k) (t z) = 0
        rw [H, (show f z = 0 from hz.2), map_zero], hz.1⟩)
  have hs : (N n).toAddSubgroup.map f ≤ (N n).toAddSubgroup := by
    rintro _ ⟨_, ⟨u,rfl⟩, rfl⟩
    exact ⟨t u, by rw [← H]; exact DFunLike.congr_fun (Commute.self_pow t n).eq.symm u⟩
  have := idx n
  have he := image_eq_of_disjoint f _ hs hd hb
  let I : Ideal R := Ideal.span {a}
  obtain ⟨r, hr, hz⟩ := Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul
    I (N n) (IsNoetherian.noetherian _) (by
      intro x hx
      obtain ⟨y,hy,hxy⟩ := he.ge hx
      rw [← hxy, hsmul]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) hy)
  have hr0 : r ≠ 0 := by
    rintro rfl
    have ht : (-1 : R) ∈ I := by simpa using hr
    exact ha (Ideal.span_singleton_eq_top.mp ((Ideal.eq_top_iff_one I).mpr (by simpa using I.neg_mem ht)))
  have := hf r hr0
  have : Finite (N n) := Finite.of_injective
    (fun z : N n ↦ (⟨z.val, hz z.val z.property⟩ : LinearMap.ker (LinearMap.lsmul R M r)))
    (fun _ _ h ↦ Subtype.ext (congrArg (fun k : LinearMap.ker (LinearMap.lsmul R M r) ↦ k.val) h))
  exact Finite.of_injective (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := (N n).toAddSubgroup))
    (Equiv.injective _)
end Submission.Lib.ScalarPointDescent.PrimaryIndex
end
section
namespace Submission.Lib.ScalarPointDescent.ScalarSaturation
variable {M : Type*} [AddCommGroup M]
/-- A homomorphism with finite kernel reflects finite order. -/
theorem torsion_of_image {G : Type*} [AddCommGroup G] (f : M →+ G) [Finite f.ker]
    (x : M) (hx : IsOfFinAddOrder (f x)) : IsOfFinAddOrder x := by
  obtain ⟨n, hn, he⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hx
  let z : f.ker := ⟨n • x, by rw [AddMonoidHom.mem_ker, map_nsmul, he]⟩
  have hz : IsOfFinAddOrder (n • x) := f.ker.subtype.isOfFinAddOrder (isOfFinAddOrder_of_finite z)
  obtain ⟨m, hm, h⟩ := isOfFinAddOrder_iff_nsmul_eq_zero.mp hz
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m*n, Nat.mul_pos hm hn, by rwa [mul_smul]⟩
private theorem finite_index_eq_kernel {G : Type*} [AddCommGroup G] [Finite G] (f : G →+ G) :
    f.range.index = Nat.card f.ker := by
  apply Nat.eq_of_mul_eq_mul_left (Nat.card_pos (α := f.range))
  rw [AddSubgroup.card_mul_index, ← AddSubgroup.card_ker_mul_card_range f]
  exact Nat.mul_comm .. |>.symm
/-- The rational cokernel is represented by torsion whenever its cardinality
is at most that of the rational kernel. This applies to arbitrary scalar maps. -/
theorem weak_descent (f : M →+ M) [Finite f.ker] [f.range.FiniteIndex]
    [Finite (AddCommGroup.torsion M)] (hb : f.range.index ≤ Nat.card f.ker) (x : M) :
    ∃ y : M, IsOfFinAddOrder (x - f y) := by
  let T := AddCommGroup.torsion M
  let r : T →+ T := (f.comp T.subtype).codRestrict T fun z ↦ f.isOfFinAddOrder z.property
  let q := QuotientAddGroup.mk' f.range
  let j := q.comp T.subtype
  have hk : f.ker ≤ T := fun z hz ↦ torsion_of_image f z (by rw [show f z = 0 from hz]; exact (AddCommGroup.torsion M).zero_mem)
  have hi : j.ker = r.range := by
    ext z
    change q z.val = 0 ↔ _
    rw [QuotientAddGroup.mk'_apply, QuotientAddGroup.eq_zero_iff]
    constructor
    · rintro ⟨u, hu⟩
      exact ⟨⟨u, torsion_of_image f u (hu.symm ▸ z.property)⟩, Subtype.ext hu⟩
    · rintro ⟨y, rfl⟩
      exact ⟨y.val,rfl⟩
  have hr : r.ker = f.ker.addSubgroupOf T := by
    ext z
    change r z = 0 ↔ f z.val = 0
    exact ⟨congrArg Subtype.val, fun e ↦ Subtype.ext e⟩
  have hcard : Nat.card j.range = Nat.card f.ker := by
    rw [← AddSubgroup.index_ker, hi, finite_index_eq_kernel, hr]
    exact Nat.card_congr (AddSubgroup.addSubgroupOfEquivOfLe hk).toEquiv
  have htop : j.range = ⊤ := AddSubgroup.eq_of_le_of_card_ge le_top (by
    rw [AddSubgroup.card_top, hcard]
    exact hb)
  obtain ⟨z,hz⟩ := (AddMonoidHom.range_eq_top.mp htop) (q x)
  obtain ⟨y, hy⟩ := QuotientAddGroup.eq_iff_sub_mem.mp (show q x = q z.val from hz.symm)
  refine ⟨y, ?_⟩
  rw [show f y = x - z.val from hy, sub_sub_cancel]
  exact z.property
variable {R : Type*} [CommRing R] [Module R M]
/-- Multiplying by the order of the torsion subgroup removes torsion and
makes the scalar an automorphism of the resulting submodule. -/
theorem exists_bijective_submodule (a : R) (f : M →+ M) (hs : ∀ x, f x = a • x)
    [Finite f.ker] [f.range.FiniteIndex] [Finite (AddCommGroup.torsion M)]
    (hb : f.range.index ≤ Nat.card f.ker) :
    ∃ N : Submodule R M, (∀ x : N, IsOfFinAddOrder x.val → x = 0) ∧
      Function.Bijective (fun x : N ↦ a • x) ∧ (N = ⊥ → Finite M) := by
  let T := AddCommGroup.torsion M
  let m := Nat.card T
  have hm : 0 < m := Nat.card_pos
  let g := (m • (LinearMap.id : M →ₗ[R] M))
  let N := LinearMap.range g
  have g_eq (x : M) : g x = m • x := rfl
  have kill (x : M) (hx : IsOfFinAddOrder x) : g x = 0 :=
    congrArg (fun z : T ↦ z.val) (card_nsmul_eq_zero' (x := (⟨x,hx⟩ : T)))
  have free (x : N) (h : IsOfFinAddOrder x.val) : x = 0 := by
    obtain ⟨y,hy⟩ := x.property
    have ht := isOfFinAddOrder_iff_nsmul_eq_zero.mp (hy ▸ h : IsOfFinAddOrder (g y))
    obtain ⟨n,hn,he⟩ := ht
    have hy' : IsOfFinAddOrder y := isOfFinAddOrder_iff_nsmul_eq_zero.mpr
      ⟨n*m, Nat.mul_pos hn hm, by rw [mul_smul]; exact he⟩
    exact Subtype.ext (hy.symm.trans (kill y hy'))
  refine ⟨N,free,⟨?_,?_⟩,?_⟩
  · intro x y h
    apply sub_eq_zero.mp
    apply free
    apply torsion_of_image f
    have e : a • x.val = a • y.val := congrArg Subtype.val h
    rw [hs, Submodule.coe_sub, smul_sub, e, sub_self]
    exact (AddCommGroup.torsion M).zero_mem
  · rintro ⟨_,y,rfl⟩
    obtain ⟨z,hz⟩ := weak_descent f hb y
    have eq := kill (y - f z) hz
    rw [map_sub, sub_eq_zero] at eq
    refine ⟨⟨g z, z, rfl⟩, Subtype.ext ?_⟩
    rw [hs, map_smul] at eq
    exact eq.symm
  · intro hN
    apply Finite.of_injective (fun x : M ↦ (⟨x, ?_⟩ : T)) (fun _ _ h ↦ congrArg Subtype.val h)
    apply isOfFinAddOrder_iff_nsmul_eq_zero.mpr
    exact ⟨m,hm,show g x ∈ (⊥ : Submodule R M) from hN ▸ LinearMap.mem_range_self g x⟩
end Submission.Lib.ScalarPointDescent.ScalarSaturation
end
section
namespace Submission.Lib.ScalarPointDescent.PrimaryHeight
noncomputable section
variable {R M : Type*} [CommRing R] [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R]
  [AddCommGroup M] [Module R M]
private theorem fg_of_height_embedding {S : Type*} [CommRing S] [CharZero S]
    [Ring.HasFiniteQuotients S] (j : S →+ M) (hj : Function.Injective j)
    (h : M → ℝ) [Northcott h] (hn : ∀ x, 0 ≤ h x) {C : ℝ}
    (hp : ∀ x y, |h (x+y) + h (x-y) - 2*(h x+h y)| ≤ C) : AddGroup.FG S := by
  let w := h ∘ j
  have : Northcott w := ⟨fun b ↦ (Northcott.finite_le (h := h) b).preimage hj.injOn⟩
  let I := Ideal.span {(2 : S)}
  have hi : I ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr (by norm_num)
  have e : (nsmulAddMonoidHom 2 : S →+ S).range = I.toAddSubgroup := by
    ext s
    change (∃ x : S, 2 • x = s) ↔ s ∈ I
    rw [Ideal.mem_span_singleton]
    simp only [two_nsmul, dvd_def, two_mul, eq_comm]
  apply AddCommGroup.fg_of_descent' (h := w) (C := C) (e ▸ Ideal.finiteIndex hi) (fun x ↦ hn (j x))
  intro x y
  simpa only [w, Function.comp_apply, map_add, map_sub] using hp (j x) (j y)
omit [IsDomain R] [CharZero R] [Ring.HasFiniteQuotients R] in
private theorem localized_orbit {a : R} {N : Submodule R M}
    (hN : Function.Bijective (fun x : N ↦ a • x))
    (z : N) (hg : Function.Injective (LinearMap.toSpanSingleton R N z)) :
    ∃ j : Localization.Away a →+ M, Function.Injective j := by
  let D := Submonoid.powers a
  let S := Localization.Away a
  let g := LinearMap.toSpanSingleton R N z
  have hu : ∀ d : D, IsUnit (algebraMap R (Module.End R N) d.val) := by
    rintro ⟨_,n,rfl⟩
    rw [map_pow]
    exact ((Module.End.isUnit_iff _).mpr hN).pow n
  let i := Algebra.linearMap R S
  let l := IsLocalizedModule.lift D i g hu
  have hl : Function.Injective l := by
    apply LinearMap.ker_eq_bot.mp
    apply bot_unique
    intro y hy
    obtain ⟨⟨b,d⟩,hd⟩ := IsLocalization.surj D y
    have he : d.val • y = i b := by
      rw [Algebra.smul_def]
      exact (mul_comm _ _).trans hd
    have hb : b = 0 := by
      apply hg
      change g b = g 0
      rw [← IsLocalizedModule.lift_apply D i g hu b, ← he, map_smul, (show l y = 0 from hy), smul_zero, map_zero]
    rw [hb, map_zero] at hd
    exact ((IsLocalization.map_units S d).isRegular.right (show y * _ = 0 * _ by simpa only [zero_mul] using hd))
  exact ⟨N.subtype.toAddMonoidHom.comp l.toAddMonoidHom, Subtype.val_injective.comp hl⟩
/-- A nonunit scalar whose rational cokernel is bounded by its rational kernel
forces finiteness in the presence of a nonnegative Northcott height with bounded
parallelogram defect. No weak Mordell–Weil bound on the ambient group is needed. -/
theorem finite_of_scalar_index (a : R) (ha0 : a ≠ 0) (ha : ¬ IsUnit a)
    (hk : ∀ r : R, r ≠ 0 → Finite (LinearMap.ker (LinearMap.lsmul R M r)))
    (f : M →+ M) (hs : ∀ x, f x = a • x) [f.range.FiniteIndex]
    (hb : f.range.index ≤ Nat.card f.ker) (h : M → ℝ) [Northcott h]
    (hn : ∀ x, 0 ≤ h x) {C : ℝ} (hp : ∀ x y, |h (x+y) + h (x-y) - 2*(h x+h y)| ≤ C) :
    Finite M := by
  have : Finite f.ker := by
    let K := LinearMap.ker (LinearMap.lsmul R M a)
    have : Finite K := hk a ha0
    exact Finite.of_injective (fun x : f.ker ↦ (⟨x.val, (hs x.val).symm.trans x.property⟩ : K))
      (fun _ _ e ↦ Subtype.ext (congrArg (fun y : K ↦ y.val) e))
  have : Finite (AddCommGroup.torsion M) := AddCommGroup.finite_torsion_of_descent' hp
  obtain ⟨N, hfree, hN, hfin⟩ := ScalarSaturation.exists_bijective_submodule a f hs hb
  apply hfin
  apply bot_unique
  intro z hz
  change z = 0
  by_contra hne
  let w : N := ⟨z,hz⟩
  have hg : Function.Injective (LinearMap.toSpanSingleton R N w) := by
    intro r s e
    apply sub_eq_zero.mp
    by_contra hrs
    have := hk (r-s) hrs
    have e' : (r-s) • z = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr (congrArg Subtype.val e)
    let K := LinearMap.ker (LinearMap.lsmul R M (r-s))
    have ht : IsOfFinAddOrder z := K.subtype.toAddMonoidHom.isOfFinAddOrder
      (isOfFinAddOrder_of_finite (⟨z,e'⟩ : K))
    exact hne (congrArg Subtype.val (hfree w ht))
  obtain ⟨j,hj⟩ := localized_orbit hN w hg
  let S := Localization.Away a
  have hinj : Function.Injective (algebraMap R S) := IsLocalization.injective S
    (powers_le_nonZeroDivisors_of_noZeroDivisors ha0)
  have : CharZero S := charZero_of_injective_algebraMap hinj
  have : Ring.HasFiniteQuotients S := PrimaryOrder.finite_quotients_localization (Submonoid.powers a) S
  have : AddGroup.FG S := fg_of_height_embedding j hj h hn hp
  have : Module.Finite ℤ S := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : Module.Finite R S := Module.Finite.of_restrictScalars_finite ℤ _ _
  have : IsLocalHom (algebraMap R S) := (algebraMap_isIntegral_iff.mpr (Algebra.IsIntegral.of_finite R S)).isLocalHom hinj
  exact ha (IsUnit.of_map (algebraMap R S) a (IsLocalization.Away.algebraMap_isUnit a))
end
end Submission.Lib.ScalarPointDescent.PrimaryHeight
end
section
namespace Submission.Lib.ScalarPointDescent.ProjectiveHeight
open Height
variable {K ι : Type*} [Field K] [AdmissibleAbsValues K] [Finite ι]
/-- Over a field with the Northcott property, the usual logarithmic height on every
finite-dimensional projective space has finite sublevel sets. -/
theorem northcott [Northcott (logHeight₁ (K := K))] :
    Northcott (Projectivization.logHeight (K := K) (ι := ι)) := by
  classical
  constructor
  intro B
  let X := {x : Projectivization K (ι → K) // x.logHeight ≤ B}
  let S := {a : K // logHeight₁ a ≤ B}
  have : Finite S := (Northcott.finite_le (h := logHeight₁ (K := K)) B).to_subtype
  have pivot (x : X) : ∃ j : ι, x.val.rep j ≠ 0 := Function.ne_iff.mp x.val.rep_ne_zero
  choose k hk using pivot
  let d (x : X) := x.val.rep (k x)
  have hh (x : X) (i : ι) : logHeight₁ (x.val.rep i / d x) ≤ B := by
    rw [logHeight₁_div_eq_logHeight]
    have e : ![x.val.rep i, d x] = x.val.rep ∘ ![i, k x] := by ext j; fin_cases j <;> rfl
    rw [e]
    refine (logHeight_comp_le _ _).trans ?_
    rw [← Projectivization.logHeight_mk x.val.rep_ne_zero, x.val.mk_rep]
    exact x.property
  let code (x : X) (i : ι) : S := ⟨_, hh x i⟩
  have hinj : Function.Injective code := by
    intro x y e
    apply Subtype.ext
    rw [← x.val.mk_rep, ← y.val.mk_rep, Projectivization.mk_eq_mk_iff']
    refine ⟨d x / d y, funext fun i ↦ ?_⟩
    have he := congrArg Subtype.val (congrFun e i)
    change x.val.rep i / d x = y.val.rep i / d y at he
    change d x / d y * y.val.rep i = x.val.rep i
    have hx : d x ≠ 0 := hk x
    have hy : d y ≠ 0 := hk y
    field_simp at he ⊢
    linear_combination -he
  have : Finite X := Finite.of_injective code hinj
  exact Set.toFinite _
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
private theorem component_mul_right {k : Type*} [Field k] {σ : Type*}
    (r p : MvPolynomial σ k) {n : ℕ} (hp : p.IsHomogeneous n) (m : ℕ) :
    homogeneousComponent (m+n) (r*p) = homogeneousComponent m r * p :=
  by
    have e := DirectSum.coe_decompose_mul_add_of_right_mem (homogeneousSubmodule σ k) (i := m) (j := n)
      (a := r) (b := p) hp
    rw [← MvPolynomial.decomposition.decompose'_apply (r*p) (m+n),
      ← MvPolynomial.decomposition.decompose'_apply r m]
    exact e
/-- A basepoint-free system of homogeneous forms has a homogeneous Bézout
identity modulo the equations of the projective variety, uniformly in the point. -/
theorem exists_coordinate_identity {k : Type*} [Field k] {σ τ : Type*} [Fintype σ] [Fintype τ]
    (I : Ideal (MvPolynomial σ k)) (hI : I.IsHomogeneous (homogeneousSubmodule σ k))
    (p : τ → MvPolynomial σ k) {d : ℕ} (hp : ∀ j, (p j).IsHomogeneous d)
    (hzero : ∀ v ∈ zeroLocus (AlgebraicClosure k) I, (∀ j, aeval v (p j) = 0) → v = 0) :
    ∃ n : ℕ, ∃ q : σ × τ → MvPolynomial σ k, (∀ t, (q t).IsHomogeneous n) ∧
      ∀ v ∈ zeroLocus k I, ∀ i, ∑ j, (q (i,j)).eval v * (p j).eval v = (v i)^(n+d) := by
  classical
  let J := I ⊔ Ideal.span (Set.range p)
  have hrad (i : σ) : X i ∈ J.radical := by
    rw [← vanishingIdeal_zeroLocus_eq_radical (K := AlgebraicClosure k)]
    intro v hv
    have hvI : v ∈ zeroLocus (AlgebraicClosure k) I := zeroLocus_anti_mono (show I ≤ J from le_sup_left) hv
    have hvp (j : τ) : aeval v (p j) = 0 := hv _ (show p j ∈ J from (show Ideal.span (Set.range p) ≤ J from le_sup_right) (Ideal.subset_span ⟨j,rfl⟩))
    rw [aeval_X, hzero v hvI hvp]
    rfl
  choose e he using fun i ↦ Ideal.mem_radical_iff.mp (hrad i)
  let n := Finset.univ.sup e
  have hpow (i : σ) : X i ^ (n+d) ∈ J := J.pow_mem_of_pow_mem (he i)
    (le_trans (Finset.le_sup (Finset.mem_univ i)) (Nat.le_add_right n d))
  have coefs (i : σ) : ∃ u ∈ I, ∃ b : τ → MvPolynomial σ k,
      u + ∑ j, b j * p j = X i ^ (n+d) := by
    obtain ⟨u, hu, w, hw, hw'⟩ := Submodule.mem_sup.mp (hpow i)
    obtain ⟨b,hb⟩ := Ideal.mem_span_range_iff_exists_fun.mp hw
    exact ⟨u,hu,b, by rwa [hb]⟩
  choose u hu b hb using coefs
  refine ⟨n,fun ij ↦ homogeneousComponent n (b ij.1 ij.2),fun _ ↦ homogeneousComponent_isHomogeneous ..,?_⟩
  intro v hv i
  have e := congrArg (homogeneousComponent (n+d)) (hb i)
  rw [map_add, map_sum, homogeneousComponent_eq_self (isHomogeneous_X_pow ..)] at e
  simp_rw [fun j ↦ component_mul_right (b i j) (p j) (hp j) n] at e
  have ev := congrArg (eval v) e
  have hvan : eval v (homogeneousComponent (n+d) (u i)) = 0 := hv _ (homogeneousComponent_mem_of_mem hI (hu i) _)
  simpa only [map_add, map_sum, map_mul, map_pow, eval_X, hvan, zero_add] using ev
/-- The logarithmic height of the image by basepoint-free degree-d coordinates on
a projective subvariety differs uniformly from d times the source height. -/
theorem bounded_height_difference {σ τ : Type*} [Fintype σ] [Fintype τ]
    (I : Ideal (MvPolynomial σ K)) (hI : I.IsHomogeneous (homogeneousSubmodule σ K))
    (p : τ → MvPolynomial σ K) {d : ℕ} (hp : ∀ j, (p j).IsHomogeneous d)
    (hzero : ∀ v ∈ zeroLocus (AlgebraicClosure K) I, (∀ j, aeval v (p j) = 0) → v = 0) :
    ∃ C : ℝ, ∀ v ∈ zeroLocus K I, |logHeight (fun j ↦ (p j).eval v) - d * logHeight v| ≤ C := by
  obtain ⟨n,q,hq,he⟩ := exists_coordinate_identity I hI p hp hzero
  obtain ⟨U,hU⟩ := logHeight_eval_le' hp
  obtain ⟨L,hL⟩ := logHeight_eval_ge' (N := d) hq
  refine ⟨max U (-L),fun v hv ↦ abs_sub_le_iff.mpr ⟨?_,?_⟩⟩
  · linarith [hU v, le_max_left U (-L)]
  · linarith [hL p (he v hv), le_max_right U (-L)]
end Submission.Lib.ScalarPointDescent.ProjectiveHeight
end
section
namespace Submission.Lib.ScalarPointDescent.FieldFactorIndex
open AlgebraicGeometry CategoryTheory MonObj
open Submission.Lib.PointedAlbanese Submission.Lib.PrimeEisensteinQuotient
open Submission.Lib.GeometricDivisors Submission.Lib.PrimaryHeckeDescent
open scoped Submission.Lib.PrimaryHeckeDescent
noncomputable section
variable {p : ℕ} {M : Model p} (D : FieldFactor M)
abbrev sectionMap {A : AbelianScheme baseQ} (h : A.group ⟶ A.group) :=
  IsMonHom.monoidHom h.hom.hom (Over.mk (𝟙 baseQ))
private def rationalGroup (A : AbelianScheme baseQ) : AddCommGrpCat := by
  letI := A.commutative
  exact AddCommGrpCat.of (Additive (Over.mk (𝟙 baseQ) ⟶ A.group.X))
private def extension (A : AbelianScheme baseQ) : rationalGroup A →+ geometricGroup A :=
  let j : Over.mk (geometricPoint ℚ) ⟶ Over.mk (𝟙 baseQ) :=
    Over.homMk (geometricPoint ℚ) (Category.comp_id _)
  ((yonedaGrpObj A.group.X).map j.op).hom.toAdditive
private theorem extension_injective (A : AbelianScheme baseQ) : Function.Injective (extension A) := by
  have : Epi (geometricPoint ℚ) := Flat.epi_of_flat_of_surjective _
  intro x y h
  apply Over.OverMorphism.ext
  exact (cancel_epi (geometricPoint ℚ)).mp
    (congrArg (fun z : geometricGroup A ↦ (z.toMul : Points A.group.X).left) h)
private theorem extension_post {A : AbelianScheme baseQ} (h : A.group ⟶ A.group) (x : rationalGroup A) :
    extension A ((sectionMap h).toAdditive x) = onPoints h (extension A x) := by
  apply Over.OverMorphism.ext
  exact (Category.assoc _ _ _).symm
private abbrev sectionEnd (t : M.T) : AddMonoid.End (rationalGroup D.A) :=
  (sectionMap (D.endomorphism t).choose).toAdditive
private theorem extension_end (t : M.T) (x : rationalGroup D.A) :
    extension D.A (sectionEnd D t x) = D.action t (extension D.A x) := by
  rw [(D.endomorphism t).choose_spec]
  exact extension_post _ x
private def sectionAction : M.T →+* AddMonoid.End (rationalGroup D.A) where
  toFun := sectionEnd D
  map_one' := AddMonoidHom.ext fun x ↦ extension_injective D.A <| by
    change extension D.A (sectionEnd D 1 x) = extension D.A x
    rw [extension_end, map_one]
    rfl
  map_mul' s t := AddMonoidHom.ext fun x ↦ extension_injective D.A <| by
    change extension D.A (sectionEnd D (s*t) x) = extension D.A (sectionEnd D s (sectionEnd D t x))
    rw [extension_end, extension_end, extension_end, map_mul]
    rfl
  map_zero' := AddMonoidHom.ext fun x ↦ extension_injective D.A <| by
    change extension D.A (sectionEnd D 0 x) = extension D.A 0
    rw [extension_end, map_zero, map_zero]
    rfl
  map_add' s t := AddMonoidHom.ext fun x ↦ extension_injective D.A <| by
    change extension D.A (sectionEnd D (s+t) x) = extension D.A (sectionEnd D s x + sectionEnd D t x)
    rw [extension_end, map_add, map_add, extension_end, extension_end]
    rfl
private def coefficientAction : D.character.range →+* AddMonoid.End (rationalGroup D.A) :=
  D.character.rangeRestrict.liftOfSurjective D.character.rangeRestrict_surjective
    ⟨sectionAction D, by
      intro t ht
      have hz := (D.exact_kernel t).mpr (congrArg Subtype.val (show D.character.rangeRestrict t = 0 from ht))
      apply AddMonoidHom.ext
      intro x
      apply extension_injective D.A
      change extension D.A (sectionEnd D t x) = extension D.A 0
      rw [extension_end, hz, map_zero]
      rfl⟩
private theorem coefficientAction_spec (t : M.T) :
    coefficientAction D (D.character.rangeRestrict t) = sectionEnd D t :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _
private theorem finite_scalar_kernel (r : D.character.range) (hr : r ≠ 0) :
    let := Module.compHom (rationalGroup D.A) (coefficientAction D)
    Finite (LinearMap.ker (LinearMap.lsmul D.character.range (rationalGroup D.A) r)) := by
  let G := rationalGroup D.A
  let A := D.character.range
  let := Module.compHom G (coefficientAction D)
  have hr' : (r : D.F) ≠ 0 := fun h ↦ hr (Subtype.ext h)
  obtain ⟨u,n,hn,hu⟩ := D.lift_multiple (r : D.F)⁻¹
  have he : D.character.rangeRestrict u * r = (n : A) := by
    apply Subtype.ext
    change D.character u * (r : D.F) = (n : D.F)
    rw [← hu, mul_right_comm, inv_mul_cancel₀ hr', _root_.one_mul]
  let := D.A.commutative
  have := D.A.smooth
  have := D.A.proper
  let f := powMonoidHom n (α := (Over.mk (𝟙 baseQ) ⟶ D.A.group.X))
  have : Finite f.ker := Submission.Lib.EisensteinWeakDescent.FieldKernel.finite_power_kernel
    ℚ D.A.group.X n (Nat.cast_ne_zero.mpr hn.ne')
  let K := LinearMap.ker (LinearMap.lsmul A G r)
  have killed (z : K) : n • z.val = 0 := by
    have hz : r • z.val = 0 := z.property
    rw [← Nat.cast_smul_eq_nsmul A, ← he, mul_smul, hz, smul_zero]
  exact Finite.of_injective (fun z : K ↦ (⟨z.val.toMul, killed z⟩ : f.ker))
    (fun x y h ↦ Subtype.ext (congrArg (fun w : f.ker ↦ w.val) h))
private theorem section_scalar (t : M.T) (h : D.A.group ⟶ D.A.group) (hh : D.action t = onPoints h) :
    let := Module.compHom (rationalGroup D.A) (coefficientAction D)
    ∀ x : rationalGroup D.A, (sectionMap h).toAdditive x = D.character.rangeRestrict t • x := by
  intro _ x
  change (sectionMap h).toAdditive x = coefficientAction D (D.character.rangeRestrict t) x
  rw [coefficientAction_spec]
  apply extension_injective D.A
  exact (extension_post h x).trans ((hh ▸ extension_end D t x).symm)
theorem finite_of_scalar_index [Group.FG (Over.mk (𝟙 baseQ) ⟶ D.A.group.X)]
    (t : M.T) (h : D.A.group ⟶ D.A.group) (hh : D.action t = onPoints h)
    (ht : D.character t ≠ 0) (hu : ¬ IsUnit (D.character.rangeRestrict t))
    [(sectionMap h).range.FiniteIndex]
    (hb : (sectionMap h).range.index ≤ Nat.card (sectionMap h).ker) :
    Finite (Over.mk (𝟙 baseQ) ⟶ D.A.group.X) := by
  let A := D.character.range
  let G := rationalGroup D.A
  let := Module.compHom G (coefficientAction D)
  have : AddGroup.FG G := inferInstanceAs (AddGroup.FG (Additive (Over.mk (𝟙 baseQ) ⟶ D.A.group.X)))
  have : Module.Finite ℤ G := Module.Finite.iff_addGroup_fg.mpr inferInstance
  have : IsNoetherian A G := isNoetherian_of_tower ℤ inferInstance
  let f : AddMonoid.End G := (sectionMap h).toAdditive
  have : f.range.FiniteIndex := (Subgroup.finiteIndex_toAddSubgroup_iff (H := (sectionMap h).range)).mpr inferInstance
  change Finite G
  exact PrimaryIndex.finite_of_primary_index (D.character.rangeRestrict t) hu (finite_scalar_kernel D)
    (fun e ↦ ht (congrArg Subtype.val e)) f (section_scalar D t h hh)
    ((Subgroup.index_toAddSubgroup (H := (sectionMap h).range)).trans_le hb)
theorem finite_of_primary_index {ℓ : ℕ} (I : PrimaryIsogeny D ℓ)
    [Group.FG (Over.mk (𝟙 baseQ) ⟶ D.A.group.X)] [(sectionMap I.h).range.FiniteIndex]
    (hb : (sectionMap I.h).range.index ≤ Nat.card (sectionMap I.h).ker) :
    Finite (Over.mk (𝟙 baseQ) ⟶ D.A.group.X) := by
  exact finite_of_scalar_index D I.t I.h I.realizes I.nonzero
    (fun hu ↦ I.maximal.ne_top (I.prime.eq_top_of_isUnit_mem I.in_prime hu)) hb
/-- A nonnegative quadratic Northcott height on the rational points of the quotient
suffices for primary descent with no hypothesis on its Mordell–Weil group. -/
theorem finite_of_primary_index_height {ℓ : ℕ} (I : PrimaryIsogeny D ℓ)
    [(sectionMap I.h).range.FiniteIndex] (hb : (sectionMap I.h).range.index ≤ Nat.card (sectionMap I.h).ker)
    (height : (Over.mk (𝟙 baseQ) ⟶ D.A.group.X) → ℝ) [Northcott height]
    (hn : ∀ x, 0 ≤ height x) {C : ℝ}
    (hp : ∀ x y, |height (x*y) + height (x/y) - 2*(height x+height y)| ≤ C) :
    Finite (Over.mk (𝟙 baseQ) ⟶ D.A.group.X) := by
  let A := D.character.range
  let G := rationalGroup D.A
  let := Module.compHom G (coefficientAction D)
  have : Ring.HasFiniteQuotients A := (PrimaryOrder.subring_ideals A).1
  let f : AddMonoid.End G := (sectionMap I.h).toAdditive
  have : f.range.FiniteIndex := (Subgroup.finiteIndex_toAddSubgroup_iff (H := (sectionMap I.h).range)).mpr inferInstance
  let w : G → ℝ := fun x ↦ height x.toMul
  have : Northcott w := ‹Northcott height›
  change Finite G
  exact PrimaryHeight.finite_of_scalar_index (D.character.rangeRestrict I.t)
    (fun he ↦ I.nonzero (congrArg Subtype.val he))
    (fun hu ↦ I.maximal.ne_top (I.prime.eq_top_of_isUnit_mem I.in_prime hu)) (finite_scalar_kernel D)
    f (section_scalar D I.t I.h I.realizes) ((Subgroup.index_toAddSubgroup (H := (sectionMap I.h).range)).trans_le hb)
    w hn hp
end
end Submission.Lib.ScalarPointDescent.FieldFactorIndex
end
