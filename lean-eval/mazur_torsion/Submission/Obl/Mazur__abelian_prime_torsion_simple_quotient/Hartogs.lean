import Mathlib
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.Hartogs
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open IsLocalRing TensorProduct
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open scoped nonZeroDivisors
/-- For a flat algebra over a factorial domain, a fraction with a regular
denominator is integral if scalars outside each principal prime can clear it. -/
private theorem dvd_of_flat_ufd {R T : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing T] [Algebra R T] [Module.Flat R T]
    {a b : T} (hb : b ∈ T⁰)
    (good : ∀ (P : Ideal R) [P.IsPrime], P.IsPrincipal →
      ∃ t ∉ P, b ∣ algebraMap R T t * a) : b ∣ a := by
  let j := algebraMap R T
  obtain ⟨t, ht, hclear⟩ := good ⊥ inferInstance
  induction t using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact (ht rfl).elim
  | h₂ t hu =>
    exact (IsUnit.dvd_mul_left (hu.map j)).mp hclear
  | h₃ t p ht0 hp ih =>
    let P := Ideal.span {p}
    have : P.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
    obtain ⟨v, hv, e, he⟩ := good P inferInstance
    obtain ⟨c, hc⟩ := hclear
    have hbc : j v * c = j p * (j t * e) := by
      apply (mul_cancel_left_mem_nonZeroDivisors hb).mp
      calc
        b * (j v * c) = j v * (b * c) := by ring
        _ = j p * j t * (j v * a) := by rw [← hc, map_mul]; ring
        _ = b * (j p * (j t * e)) := by rw [he]; ring
    let eP := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T P).symm.toLinearEquiv
    let l := (eP.restrictScalars R).toLinearMap.comp (TensorProduct.mk R T (R ⧸ P) 1)
    have hvreg : IsSMulRegular (R ⧸ P) v :=
      isSMulRegular_iff_right_eq_zero_of_smul.mpr fun z hz =>
        (mul_eq_zero.mp hz).resolve_left (fun h => hv (Ideal.Quotient.eq_zero_iff_mem.mp h))
    have hreg := hvreg.of_flat_of_isBaseChange (IsBaseChange.of_equiv (f := l) eP (fun _ => rfl))
    have hcP : c ∈ P.map j :=
      (isSMulRegular_quotient_iff_mem_of_smul_mem (P.map j) (j v)).mp hreg c (by
        change j v * c ∈ P.map j
        rw [hbc, show P = Ideal.span {p} from rfl, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
        exact dvd_mul_right ..)
    rw [show P = Ideal.span {p} from rfl, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] at hcP
    obtain ⟨w, rfl⟩ := hcP
    apply ih ht0
    refine ⟨w, ?_⟩
    have hcancel : IsSMulRegular T (j p) := IsSMulRegular.of_flat (S := T)
      (show IsSMulRegular R p from mul_right_injective₀ hp.ne_zero)
    apply hcancel
    change j p * (j t * a) = j p * (b * w)
    rw [← mul_assoc, ← map_mul]
    exact hc.trans (by ring)
private theorem regular_of_nilpotent_difference {T : Type*} [CommRing T]
    {b t : T} (ht : t ∈ T⁰) (hn : IsNilpotent (t - b)) : b ∈ T⁰ := by
  obtain ⟨n, hn⟩ := hn
  apply mem_nonZeroDivisors_iff_left.mpr
  intro c hc
  have e (i : ℕ) : t ^ i * c = (t-b)^i * c := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ', pow_succ', mul_assoc, ih, ← mul_assoc, sub_mul]
      linear_combination (t-b)^i * hc
  exact (mem_nonZeroDivisors_iff_left.mp (pow_mem ht n)) _ (by simpa [hn] using e n)
/-- At a point over a principal prime of a factorial base, the local ring of
an étale domain is a field or a discrete valuation ring. -/
theorem valuationRing_of_principal_contraction (R A : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra R A]
    [Algebra.Etale R A] (Q : Ideal A) [Q.IsPrime] (P : Ideal R) [P.IsPrime] (hP : P.IsPrincipal)
    (hle : Q.under R ≤ P) : ValuationRing (Localization.AtPrime Q) := by
  let p := Q.under R
  have hpr : p.IsPrincipal := by
    by_cases hp : p = ⊥
    · rw [hp]; infer_instance
    obtain ⟨t, ht, htp⟩ := (Ideal.IsPrime.exists_mem_prime_of_ne_bot (I := p) inferInstance hp)
    obtain ⟨v, hv⟩ := hP
    change P = Ideal.span {v} at hv
    have ht' : v ∣ t := Ideal.mem_span_singleton.mp (hv ▸ hle ht)
    have hvu : ¬ IsUnit v := fun e => (inferInstance : P.IsPrime).ne_top (hv.trans (Ideal.span_singleton_eq_top.mpr e))
    have hv' : t ∣ v := ((htp.irreducible.dvd_iff.mp ht').resolve_left hvu).dvd
    exact ⟨v, le_antisymm (hle.trans_eq hv) ((Ideal.span_singleton_le_iff_mem p).mpr (p.mem_of_dvd hv' ht))⟩
  let := Localization.AtPrime.algebraOfLiesOver p Q
  have e := Algebra.IsUnramifiedAt.map_eq R p Q
  have : (maximalIdeal (Localization.AtPrime Q)).IsPrincipal := by
    rw [← e]
    infer_instance
  exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime Q)).out 5 2).mp this
/-- Regularity along a smooth section can be checked over the valuative
points of an étale chart over a factorial ring. -/
theorem regular_along_section (R : Type*) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {A C : Type*} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra R A] [Algebra.Etale R A]
    [CommRing C] [IsDomain C] [IsNoetherianRing C] [Algebra A C] [Algebra.FormallySmooth A C]
    (s : C →ₐ[A] A) (z : FractionRing C)
    (good : ∀ (p : Ideal A) [p.IsPrime], ValuationRing (Localization.AtPrime p) →
      IsLocalization.IsInteger (Localization.AtPrime (p.comap s)) z) (x : PrimeSpectrum A) :
    IsLocalization.IsInteger (Localization.AtPrime (x.asIdeal.comap s)) z := by
  classical
  let F := FractionRing C
  let j := algebraMap C F
  let I : Ideal C := (Algebra.linearMap C F).range.comap (LinearMap.toSpanSingleton C F z)
  have hI {c : C} : c ∈ I ↔ ∃ d, j d = j c * z := by
    change (∃ d : C, algebraMap C F d = c • z) ↔ _
    simp only [Algebra.smul_def, j]
    rfl
  have avoid (p : Ideal A) [p.IsPrime] (hv : ValuationRing (Localization.AtPrime p)) :
      ¬ I ≤ p.comap s := by
    obtain ⟨y, hy⟩ := good p hv
    let Q := p.comap s
    let L := Localization.AtPrime Q
    obtain ⟨b, a, ha⟩ := IsLocalization.exists_integer_multiple' Q.primeCompl y
    have hb : (b : C) ∈ I := by
      apply hI.mpr
      refine ⟨a, ?_⟩
      have eq := congrArg (algebraMap L F) ha
      change algebraMap L F (algebraMap C L a) = algebraMap L F (y * algebraMap C L b) at eq
      change algebraMap L F y = z at hy
      rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, hy, mul_comm] at eq
      exact eq
    exact fun h => b.2 (h hb)
  have clear (P : Ideal R) [P.IsPrime] (hP : P.IsPrincipal) :
      ∃ t ∉ P, ∃ c ∈ I, s c = algebraMap R A t := by
    have hs : Function.Surjective s := fun a ↦ ⟨algebraMap A C a,s.commutes a⟩
    have h : ¬ (I.map s).comap (algebraMap R A) ≤ P := by
      intro hle
      obtain ⟨Q,hQ,hprime,hunder⟩ := Ideal.exists_ideal_comap_le_prime P (I.map s) hle
      exact avoid Q (valuationRing_of_principal_contraction R A Q P hP hunder)
        (Ideal.map_le_iff_le_comap.mp hQ)
    obtain ⟨t, ht, ht'⟩ := IsConcreteLE.not_le_iff_exists.mp h
    exact ⟨t, ht', (Ideal.mem_map_iff_of_surjective s hs).mp ht⟩
  obtain ⟨b, hb, hb'⟩ := IsConcreteLE.not_le_iff_exists.mp (avoid ⊥ (by
    apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (Localization.AtPrime (⊥ : Ideal A))).out 5 2).mp
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
    infer_instance))
  have hsb : s b ≠ 0 := hb'
  obtain ⟨a, ha⟩ := hI.mp hb
  let p := x.asIdeal.comap s
  let L := Localization.AtPrime p
  have hl : algebraMap C L b ∣ algebraMap C L a := by
    apply local_dvd_of_dvd_mod_powers (RingHom.ker s) p (fun c hc => by
      change s c ∈ x.asIdeal
      rw [show s c = 0 from hc]; exact x.asIdeal.zero_mem)
    intro n
    let T := C ⧸ RingHom.ker s ^ (n+1)
    let q := Ideal.Quotient.mk (RingHom.ker s ^ (n+1))
    let := flat_section_thickening s n
    let : Algebra R T := (algebraMap A T).comp (algebraMap R A) |>.toAlgebra
    have : IsScalarTower R A T := IsScalarTower.of_algebraMap_eq' rfl
    have : Module.Flat R T := Module.Flat.trans R A T
    have nil (c : C) : (algebraMap A T (s c) - q c)^(n+1) = 0 := by
      change (q (algebraMap A C (s c)) - q c)^_ = 0
      rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
      apply Ideal.pow_mem_pow
      simp [RingHom.mem_ker]
    have reg : algebraMap A T (s b) ∈ T⁰ := by
      apply mem_nonZeroDivisors_iff_left.mpr
      exact isSMulRegular_iff_right_eq_zero_of_smul.mp (IsSMulRegular.of_flat (S := T)
        (show IsSMulRegular A (s b) from mul_right_injective₀ hsb))
    apply dvd_of_flat_ufd (R := R) (regular_of_nilpotent_difference reg ⟨_, nil b⟩)
    intro P _ hP
    obtain ⟨t,ht,c,hc,he⟩ := clear P hP
    obtain ⟨d, hd⟩ := hI.mp hc
    have e : c*a = b*d := IsFractionRing.injective C F (by
      change j (c*a) = j (b*d)
      rw [map_mul, map_mul, ha, hd]; ring)
    refine ⟨t^(n+1), fun h => ht (‹P.IsPrime›.mem_of_pow_mem _ h), ?_⟩
    let D := denominatorIdeal (q a) (q b)
    have mem {w : T} : w ∈ D ↔ q b ∣ w * q a := by
      simp [D, denominatorIdeal, Submodule.mem_colon, Ideal.mem_span_singleton]
    have hqc : q c ∈ D := mem.mpr ⟨q d, by simpa only [map_mul] using congrArg q e⟩
    apply mem.mp
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    let v := Ideal.Quotient.mk D
    have hh : v (algebraMap A T (s c) - q c) = v (algebraMap R T t) := by
      rw [map_sub, Ideal.Quotient.eq_zero_iff_mem.mpr hqc, sub_zero, he, IsScalarTower.algebraMap_apply R A T t]
    change v (algebraMap R T (t^(n+1))) = 0
    rw [map_pow, map_pow, ← hh, ← map_pow, nil, map_zero]
  obtain ⟨d,hd⟩ := hl
  refine ⟨d, ?_⟩
  apply mul_left_cancel₀ (show j b ≠ 0 from fun e => hsb
    ((IsFractionRing.injective C F (e.trans j.map_zero.symm)) ▸ map_zero s))
  rw [← ha]
  simpa only [map_mul, ← IsScalarTower.algebraMap_apply] using (congrArg (algebraMap L F) hd).symm
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
