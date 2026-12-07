import Mathlib.RingTheory.Localization.Ideal
import Mathlib.RingTheory.Localization.NumDen
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
import Mathlib.Tactic.Ring
import Mathlib.Algebra.GCDMonoid.Finset
import Mathlib.RingTheory.Ideal.IsPrincipal
import Mathlib.RingTheory.Noetherian.Basic
import Submission.Lib.CurvePicardDiagonal.Conormal
namespace Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Denominators
open scoped Pointwise nonZeroDivisors
noncomputable section
variable {ι : Type*} {F : Type*} [Field F] (A : Type*) [CommRing A] [Algebra A F]
def ideal (f : ι → F) : Ideal A where
  carrier := {a | ∀ i, ∃ t : A, algebraMap A F t = algebraMap A F a * f i}
  zero_mem' i := ⟨0,by simp⟩
  add_mem' {a b} ha hb i := by
    obtain ⟨s,hs⟩ := ha i
    obtain ⟨t,ht⟩ := hb i
    exact ⟨s+t,by rw [map_add,hs,ht,← add_mul,map_add]⟩
  smul_mem' r a ha i := by
    obtain ⟨t,ht⟩ := ha i
    exact ⟨r*t,by simp only [map_mul,ht,smul_eq_mul,mul_assoc]⟩
theorem localize (B : Type*) [CommRing B] [Algebra A B] [Algebra B F] [IsScalarTower A B F]
    (M : Submonoid A) [IsLocalization M B] [Finite ι] (f : ι → F) :
    (ideal A f).map (algebraMap A B) = ideal B f := by
  refine le_antisymm (Ideal.map_le_iff_le_comap.mpr fun a ha i ↦ ?_) (fun b hb ↦ ?_)
  · obtain ⟨t,ht⟩ := ha i
    exact ⟨algebraMap A B t,by simpa only [← IsScalarTower.algebraMap_apply] using ht⟩
  · choose y hy using hb
    let z := Option.elim' b y
    obtain ⟨s,hs⟩ := IsLocalization.exist_integer_multiples_of_finite M z
    obtain ⟨a,ha⟩ := hs none
    change algebraMap A B a = s.val • b at ha
    have am : a ∈ ideal A f := by
      intro i
      obtain ⟨v,hv⟩ := hs (some i)
      change algebraMap A B v = s.val • y i at hv
      refine ⟨v,?_⟩
      simp only [IsScalarTower.algebraMap_apply A B F,ha,hv,Algebra.smul_def,map_mul,hy,mul_assoc]
    apply (IsLocalization.mem_map_algebraMap_iff M B).mpr
    exact ⟨⟨⟨a,am⟩,s⟩,by rw [ha,Algebra.smul_def,mul_comm]⟩
private theorem den_dvd [IsDomain A] [UniqueFactorizationMonoid A] [IsFractionRing A F]
    (a : A) (f : F) : (∃ t : A, algebraMap A F t = algebraMap A F a * f) ↔ (IsFractionRing.den A f : A) ∣ a := by
  let d := (IsFractionRing.den A f : A)
  let v := IsFractionRing.num A f
  have h : f * algebraMap A F d = algebraMap A F v := IsFractionRing.num_mul_den_eq_num_iff_eq.mpr rfl
  constructor
  · rintro ⟨t,ht⟩
    apply (IsFractionRing.num_den_reduced A f).symm.dvd_of_dvd_mul_right
    refine ⟨t,IsFractionRing.injective A F ?_⟩
    change algebraMap A F (a*v) = algebraMap A F (d*t)
    rw [map_mul,map_mul,← h,ht]
    ring
  · rintro ⟨t,rfl⟩
    refine ⟨v*t,?_⟩
    rw [map_mul,map_mul,← h]
    ring
theorem generator [IsDomain A] [UniqueFactorizationMonoid A] [IsFractionRing A F]
    [Fintype ι] (f : ι → F) : ∃ g : A, g ≠ 0 ∧ ideal A f = Ideal.span {g} := by
  classical
  let : StrongNormalizationMonoid A := UniqueFactorizationMonoid.strongNormalizationMonoid
  let := UniqueFactorizationMonoid.toNormalizedGCDMonoid A
  let d (i : ι) := (IsFractionRing.den A (f i) : A)
  refine ⟨Finset.univ.lcm d,Finset.lcm_ne_zero_iff.mpr (fun i _ ↦
    mem_nonZeroDivisors_iff_ne_zero.mp (IsFractionRing.den A (f i)).prop),?_⟩
  ext a
  change (∀ i, ∃ t, algebraMap A F t = algebraMap A F a * f i) ↔ _
  simp only [Ideal.mem_span_singleton,Finset.lcm_dvd_iff,Finset.mem_univ,true_implies,den_dvd,d]
omit [Algebra A F] in
theorem spread_generator (I : Ideal A) (hfg : I.FG) (M : Submonoid A)
    (B : Type*) [CommRing B] [Algebra A B] [IsLocalization M B] (h : (I.map (algebraMap A B)).IsPrincipal) :
    ∃ (g : A) (_ : g ∈ I) (r : M), r.val • I ≤ Ideal.span {g} := by
  classical
  obtain ⟨d,hd⟩ := h
  change I.map (algebraMap A B) = Ideal.span {d} at hd
  obtain ⟨⟨g,s⟩,hs⟩ := (IsLocalization.mem_map_algebraMap_iff M B).mp
    (show d ∈ I.map (algebraMap A B) from hd.symm ▸ Ideal.subset_span rfl)
  let J := Ideal.span {g.val}
  have hle : I.map (algebraMap A B) ≤ J.map (algebraMap A B) := by
    rw [hd,show J = Ideal.span {g.val} from rfl,Ideal.map_span,Set.image_singleton,← hs,
      Ideal.span_singleton_mul_right_unit (IsLocalization.map_units B s)]
  obtain ⟨t,ht⟩ := hfg
  have hmem (a : t) : ∃ r : M, r.val*a.val ∈ J := by
    have ha : a.val ∈ I := ht ▸ Submodule.subset_span a.prop
    obtain ⟨r,hr,hm⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff M B J a.val).mp
      (hle (Ideal.mem_map_of_mem _ ha))
    exact ⟨⟨r,hr⟩,hm⟩
  choose s hs using hmem
  let r := ∏ a, s a
  refine ⟨g,g.prop,r,?_⟩
  change r.val • I ≤ J
  rw (occs := .pos [1]) [← ht]
  rw [Submodule.smul_span]
  apply Submodule.span_le.mpr
  rintro _ ⟨a,ha,rfl⟩
  let z : t := ⟨a,ha⟩
  have hmul : (s z).val ∣ (r : A) := map_dvd M.subtype (Finset.dvd_prod_of_mem s (Finset.mem_univ z))
  obtain ⟨v,hv⟩ := hmul
  change r.val*a ∈ J
  rw [hv,mul_right_comm]
  exact J.mul_mem_right _ (hs z)
end
end Submission.Obl.Mazur__hecke_field_factor_rational_point_height.Denominators
