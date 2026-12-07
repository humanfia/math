import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.PrincipalParts
namespace Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open TensorProduct
private theorem flat_cancel_divisibility {A T : Type*} [CommRing A] [IsDomain A]
    [CommRing T] [Algebra A T] [Module.Flat A T] {π v : A} (hp : Prime π) (hv : ¬ π ∣ v)
    (n : ℕ) {z : T}
    (h : algebraMap A T (π ^ n) ∣ algebraMap A T v * z) :
    algebraMap A T (π ^ n) ∣ z := by
  let I := Ideal.span {π ^ n}
  have hr : IsSMulRegular (A ⧸ I) v :=
    (isSMulRegular_quotient_iff_mem_of_smul_mem I v).mpr fun x hx =>
      Ideal.mem_span_singleton.mpr (hp.pow_dvd_of_dvd_mul_left n hv (Ideal.mem_span_singleton.mp hx))
  let e := (Algebra.TensorProduct.quotIdealMapEquivTensorQuot T I).symm.toLinearEquiv
  let f := (e.restrictScalars A).toLinearMap.comp (TensorProduct.mk A T (A ⧸ I) 1)
  have H := hr.of_flat_of_isBaseChange (IsBaseChange.of_equiv (f := f) e (fun _ => rfl))
  have hz := (isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp H z
  simpa only [I, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
    smul_eq_mul] using hz (by
      simpa only [I, Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton,
        smul_eq_mul] using h)
private theorem regular_of_nilpotent_sub {T : Type*} [CommRing T] {x y : T}
    (hx : IsSMulRegular T x) (hxy : IsNilpotent (x-y)) : IsSMulRegular T y := by
  rw [isSMulRegular_iff_right_eq_zero_of_smul]
  intro z hz
  change y * z = 0 at hz
  obtain ⟨n, hn⟩ := hxy
  have he (k : ℕ) : x^k * z = (x-y)^k * z := by
    induction k with
    | zero => simp
    | succ k ih =>
      simp only [pow_succ']
      rw [mul_assoc, ih, mul_assoc, sub_mul]
      have hy : y * ((x-y)^k * z) = 0 := by rw [mul_left_comm, hz, mul_zero]
      rw [hy, sub_zero]
  apply (isSMulRegular_iff_right_eq_zero_of_smul.mp (hx.pow n))
  change x ^ n * z = 0
  rw [he, hn, zero_mul]
/-- The ideal of denominators clearing the fraction `a/b`. -/
def denominatorIdeal {C : Type*} [CommRing C] (a b : C) : Ideal C :=
  (Ideal.span {b}).colon {a}
private lemma denominator_mem {C : Type*} [CommRing C] {a b r : C} :
    r ∈ denominatorIdeal a b ↔ b ∣ r * a := by
  simp [denominatorIdeal, Submodule.mem_colon, Ideal.mem_span_singleton]
private theorem divides_mod_section_power {A C : Type*} [CommRing A] [IsDomain A]
    [CommRing C] [Algebra A C] [Algebra.FormallySmooth A C]
    (s : C →ₐ[A] A) {π : A} (hp : Prime π) {a b : C} (hb : s b ≠ 0)
    (hπ : π ∈ ((denominatorIdeal a b).map s).radical)
    (hv : ¬ (denominatorIdeal a b).map s ≤ Ideal.span {π}) (n : ℕ) :
    Ideal.Quotient.mk (RingHom.ker s ^ (n+1)) b ∣
      Ideal.Quotient.mk (RingHom.ker s ^ (n+1)) a := by
  classical
  let T := C ⧸ RingHom.ker s ^ (n+1)
  let q := Ideal.Quotient.mk (RingHom.ker s ^ (n+1))
  let j := algebraMap A T
  have := flat_section_thickening s n
  have hsur : Function.Surjective s := fun z => ⟨algebraMap A C z, s.commutes z⟩
  obtain ⟨k, hk⟩ := hπ
  obtain ⟨u, hu, hus⟩ := (Ideal.mem_map_iff_of_surjective s hsur).mp hk
  obtain ⟨r, hr, hnr⟩ := IsConcreteLE.not_le_iff_exists.mp hv
  obtain ⟨v, hv, rfl⟩ := (Ideal.mem_map_iff_of_surjective s hsur).mp hr
  have hnil (c : C) : (j (s c) - q c) ^ (n+1) = 0 := by
    change (q (algebraMap A C (s c)) - q c) ^ _ = 0
    rw [← map_sub, ← map_pow, Ideal.Quotient.eq_zero_iff_mem]
    apply Ideal.pow_mem_pow
    simp [RingHom.mem_ker]
  have hreg (z : A) (hz : z ≠ 0) : IsSMulRegular T (j z) :=
    IsSMulRegular.of_flat ((mul_right_injective₀ hz) : IsSMulRegular A z)
  have hrb : IsSMulRegular T (q b) :=
    regular_of_nilpotent_sub (hreg _ hb) ⟨_, hnil b⟩
  have clear (c : C) (hc : c ∈ denominatorIdeal a b) :
      q b ∣ j (s c) ^ (n+1) * q a := by
    let D := denominatorIdeal (q a) (q b)
    have hq : q c ∈ D := denominator_mem.mpr (by
      simpa only [map_mul] using map_dvd q (denominator_mem.mp hc))
    apply denominator_mem.mp
    change j (s c) ^ (n+1) ∈ D
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh : Ideal.Quotient.mk D (j (s c) - q c) = Ideal.Quotient.mk D (j (s c)) := by
      simp [Ideal.Quotient.eq_zero_iff_mem.mpr hq]
    rw [map_pow, ← hh, ← map_pow, hnil, map_zero]
  obtain ⟨d, hd⟩ := clear u hu
  obtain ⟨e, he⟩ := clear v hv
  let N := k * (n+1)
  have hd' : j (π^N) * q a = q b * d := by simpa [N, hus, pow_mul] using hd
  have he' : j (s v ^ (n+1)) * q a = q b * e := by simpa using he
  have H : j (s v ^ (n+1)) * d = j (π^N) * e := by
    apply hrb
    change q b * _ = q b * _
    linear_combination j (π^N) * he' - j (s v ^ (n+1)) * hd'
  have hnd : ¬π ∣ s v ^ (n+1) :=
    fun h => hnr (Ideal.mem_span_singleton.mpr (hp.dvd_of_dvd_pow h))
  obtain ⟨d', hdv⟩ := flat_cancel_divisibility hp hnd N ⟨e, H⟩
  refine ⟨d', hreg _ (pow_ne_zero N hp.ne_zero) ?_⟩
  change j (π ^ N) * q a = j (π ^ N) * (q b * d')
  rw [hd', hdv, mul_left_comm]
/-- If a denominator clears modulo every power of an ideal, it clears in the
local ring at any prime containing that ideal. -/
theorem local_dvd_of_dvd_mod_powers {C : Type*} [CommRing C] [IsNoetherianRing C]
    (I : Ideal C) (p : Ideal C) [p.IsPrime] (hIp : I ≤ p) {a b : C}
    (h : ∀ n : ℕ, Ideal.Quotient.mk (I^(n+1)) b ∣ Ideal.Quotient.mk (I^(n+1)) a) :
    algebraMap C (Localization.AtPrime p) b ∣ algebraMap C (Localization.AtPrime p) a := by
  let L := Localization.AtPrime p
  let l := algebraMap C L
  let B := Ideal.span {l b}
  let q := Ideal.Quotient.mk B
  by_cases hB : B = ⊤
  · exact Ideal.mem_span_singleton.mp (show l a ∈ B from hB ▸ Submodule.mem_top)
  let D := I.map (q.comp l)
  have ht : I.map l ≤ IsLocalRing.maximalIdeal L := Ideal.map_le_iff_le_comap.mpr <| by
    exact hIp.trans_eq (IsLocalization.AtPrime.under_maximalIdeal L p).symm
  have : Nontrivial (L ⧸ B) := Ideal.Quotient.nontrivial_iff.mpr hB
  have : IsLocalRing (L ⧸ B) := IsLocalRing.of_surjective' q Ideal.Quotient.mk_surjective
  have : IsLocalHom q := IsLocalHom.of_surjective q Ideal.Quotient.mk_surjective
  have hD : D ≠ ⊤ := by
    apply ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal (L ⧸ B)).ne_top
    change I.map (q.comp l) ≤ _
    rw [← Ideal.map_map]
    exact (Ideal.map_mono ht).trans (IsLocalRing.map_maximalIdeal_le q)
  have hmem (n : ℕ) : q (l a) ∈ D^n := by
    obtain ⟨c, hc⟩ := h n
    obtain ⟨d, rfl⟩ := Ideal.Quotient.mk_surjective c
    rw [← map_mul, Ideal.Quotient.eq] at hc
    have H := Ideal.mem_map_of_mem (q.comp l) (Ideal.pow_le_pow_right n.le_succ hc)
    have hb : q (l b) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
    simpa only [D, Ideal.map_pow, RingHom.comp_apply, map_sub, map_mul, hb, zero_mul,
      sub_zero] using H
  have hzero : q (l a) = 0 := by
    have hh := Ideal.iInf_pow_smul_eq_bot_of_le_jacobson (M := L ⧸ B) D
      ((IsLocalRing.le_maximalIdeal hD).trans (IsLocalRing.ringJacobson_eq_maximalIdeal _).symm.le)
    apply (show (⨅ i : ℕ, D^i) ≤ ⊥ by simpa using hh.le)
    exact Ideal.mem_iInf.mpr hmem
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hzero)
/-- On a formally smooth section, regularity of a fraction along the generic fiber
and at the generic point of the special fiber suffices for regularity along the
entire section. The base is a domain and its special fiber is cut out by a prime element. -/
theorem local_dvd_along_section {A C : Type*} [CommRing A] [IsDomain A]
    [CommRing C] [IsNoetherianRing C] [Algebra A C] [Algebra.FormallySmooth A C]
    (s : C →ₐ[A] A) {π : A} (hp : Prime π) {a b : C} (hb : s b ≠ 0)
    (good : ∀ (p : Ideal A) [p.IsPrime], π ∉ p ∨ p = Ideal.span {π} →
      ¬ denominatorIdeal a b ≤ p.comap s) (x : PrimeSpectrum A) :
    algebraMap C (Localization.AtPrime (x.asIdeal.comap s)) b ∣
      algebraMap C (Localization.AtPrime (x.asIdeal.comap s)) a := by
  have hπ : π ∈ ((denominatorIdeal a b).map s).radical := by
    rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
    intro p ⟨hle, hpr⟩
    by_contra h
    exact good p (Or.inl h) (Ideal.map_le_iff_le_comap.mp hle)
  have : (Ideal.span {π}).IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hp
  apply local_dvd_of_dvd_mod_powers (RingHom.ker s) _ (fun z hz => by
    change s z ∈ x.asIdeal
    rw [show s z = 0 from hz]
    exact x.asIdeal.zero_mem)
  exact divides_mod_section_power s hp hb hπ (fun h =>
    good _ (Or.inr rfl) (Ideal.map_le_iff_le_comap.mp h))
/-- Regularity of a rational function at a prime, tested by clearing a denominator
outside that prime. -/
private theorem isInteger_iff_denominator {C : Type*} [CommRing C] [IsDomain C]
    (p : Ideal C) [p.IsPrime] {a b : C} (hb : b ≠ 0) :
    IsLocalization.IsInteger (Localization.AtPrime p)
      (algebraMap C (FractionRing C) a / algebraMap C _ b) ↔ ¬ denominatorIdeal a b ≤ p := by
  let L := Localization.AtPrime p
  let F := FractionRing C
  have hb' := (map_ne_zero_iff _ (IsFractionRing.injective C F)).mpr hb
  rw [IsConcreteLE.not_le_iff_exists]
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨c, d, rfl⟩ := IsLocalization.exists_mk'_eq p.primeCompl y
    refine ⟨d, denominator_mem.mpr ⟨c, ?_⟩, d.2⟩
    have h := congrArg (algebraMap L F) (IsLocalization.mk'_spec L c d)
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
    apply IsFractionRing.injective C F
    simp only [map_mul]
    change algebraMap C F a / algebraMap C F b * algebraMap C F d = algebraMap C F c at h
    rw [div_mul_eq_mul_div, div_eq_iff hb'] at h
    simpa only [mul_comm] using h
  · rintro ⟨d, hd, hdp⟩
    obtain ⟨c, hc⟩ := denominator_mem.mp hd
    let u : p.primeCompl := ⟨d, hdp⟩
    refine ⟨IsLocalization.mk' L c u, (eq_div_iff hb').mpr ?_⟩
    have h := congrArg (algebraMap L F) (IsLocalization.mk'_spec L c u)
    rw [map_mul, ← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply] at h
    have hd' : algebraMap C F d ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective C F)).mpr
      (fun e => hdp (e ▸ p.zero_mem))
    apply mul_right_cancel₀ hd'
    change algebraMap L F _ * _ * algebraMap C F d = _
    rw [mul_right_comm, h]
    simpa only [map_mul, mul_comm] using congrArg (algebraMap C F) hc.symm
/-- Extension of affine coordinates along the entire section. -/
theorem isInteger_along_section {A C : Type*} [CommRing A] [IsDomain A]
    [CommRing C] [IsDomain C] [IsNoetherianRing C] [Algebra A C] [Algebra.FormallySmooth A C]
    (s : C →ₐ[A] A) {π : A} (hp : Prime π) (z : FractionRing C)
    (good : ∀ (p : Ideal A) [p.IsPrime], π ∉ p ∨ p = Ideal.span {π} →
      IsLocalization.IsInteger (Localization.AtPrime (p.comap s)) z) (x : PrimeSpectrum A) :
    IsLocalization.IsInteger (Localization.AtPrime (x.asIdeal.comap s)) z := by
  let P := (⊥ : Ideal A).comap s
  obtain ⟨y, rfl⟩ := good ⊥ (Or.inl (by simpa using hp.ne_zero))
  obtain ⟨a, b, rfl⟩ := IsLocalization.exists_mk'_eq P.primeCompl y
  have hsb : s b ≠ 0 := b.2
  have hb : (b : C) ≠ 0 := fun h => hsb (h ▸ map_zero s)
  have he : algebraMap (Localization.AtPrime P) (FractionRing C)
        (IsLocalization.mk' (Localization.AtPrime P) a b) =
      algebraMap C _ a / algebraMap C _ b := by
    apply (eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective C _)).mpr hb)).mpr
    simpa only [map_mul, ← IsScalarTower.algebraMap_apply] using
      congrArg (algebraMap (Localization.AtPrime P) (FractionRing C))
        (IsLocalization.mk'_spec (Localization.AtPrime P) a b)
  rw [he] at good ⊢
  have hh := local_dvd_along_section s hp hsb (a := a)
    (fun p _ h => (isInteger_iff_denominator _ hb).mp (good p h)) x
  let Q := x.asIdeal.comap s
  have hm : algebraMap C (Localization.AtPrime Q) a ∈
      (Ideal.span {(b:C)}).map (algebraMap C _) := by
    simpa only [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton] using hh
  obtain ⟨d, hd, hd'⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff Q.primeCompl _ _ _).mp hm
  exact (isInteger_iff_denominator _ hb).mpr fun H =>
    hd (H (denominator_mem.mpr (Ideal.mem_span_singleton.mp hd')))
end Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
