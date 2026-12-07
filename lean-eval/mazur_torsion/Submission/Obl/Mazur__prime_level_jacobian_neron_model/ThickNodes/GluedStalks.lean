-- Adapted from this LOT tree, o098/x0234 at 8636fda, Submission/Obl/Mazur__prime_level_jacobian_split_toric_reduction/ThickNodes/GluedStalks.lean.
import Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard.GluedModules
import Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes.Factorial
namespace Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model
open Submission.Obl.Mazur__prime_level_jacobian_toric_identity_model.NodalPicard
open IsLocalRing
open NodalPicard
noncomputable section
def ValuativeOrNodal (A : Type*) [CommRing A] [IsLocalRing A] : Prop :=
  (IsDomain A ∧ PreValuationRing A) ∨
    ∃ x y : A, x ≠ 0 ∧ y ≠ 0 ∧ x*y=0 ∧ maximalIdeal A = Ideal.span {x,y}
theorem valuativeOrNodal_of_equiv {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) (h : ValuativeOrNodal A) : ValuativeOrNodal B := by
  rcases h with ⟨hd,hv⟩ | ⟨x,y,hx,hy,hxy,hm⟩
  · exact Or.inl ⟨e.toMulEquiv.isDomain_iff.mp hd,e.surjective.preValuationRing e.toMulEquiv.toMulHom⟩
  · refine Or.inr ⟨e x,e y,(map_ne_zero_iff _ e.injective).mpr hx,(map_ne_zero_iff _ e.injective).mpr hy,
      (map_mul e _ _).symm.trans ((congrArg e hxy).trans (map_zero e)),?_⟩
    rw [← map_maximalIdeal_of_surjective e.toRingHom e.surjective,hm,Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
    rfl
private theorem principal_branch {S A : Type*} [CommRing S] [CommRing A] [IsPrincipalIdealRing A]
    (f : S →+* A) (onto : Function.Surjective f) (P : Ideal S) [P.IsPrime] {s : S} (hs : s ∉ P)
    (kill : ∀ z : S, f z = 0 → s*z=0) : IsPrincipalIdealRing (Localization.AtPrime P) := by
  let T := Localization.AtPrime P
  let q := algebraMap S T
  have unit : IsUnit (q s) := IsLocalization.map_units T (⟨s,hs⟩ : P.primeCompl)
  constructor
  intro I
  let J := I.under S
  obtain ⟨w,hw⟩ := (IsPrincipalIdealRing.principal (J.map f)).principal
  have hw' : w ∈ J.map f := hw.symm ▸ Ideal.mem_span_singleton_self _
  obtain ⟨b,hb,rfl⟩ := (Ideal.mem_map_iff_of_surjective f onto).mp hw'
  refine ⟨q b,le_antisymm ?_ ((Ideal.span_singleton_le_iff_mem _).mpr hb)⟩
  rw [← IsLocalization.map_under P.primeCompl T I,Ideal.map_le_iff_le_comap]
  intro a ha
  have mem := Ideal.mem_map_of_mem f ha
  obtain ⟨v,hv⟩ := Ideal.mem_span_singleton.mp (hw ▸ mem)
  obtain ⟨c,rfl⟩ := onto v
  have eq := kill (a-b*c) (by rw [map_sub,map_mul,hv,sub_self])
  have hq : q s * q (a-b*c) = q s*0 := by rw [← map_mul,eq,map_zero,mul_zero]
  obtain h := unit.mul_right_inj.mp hq
  rw [map_sub,map_mul,sub_eq_zero] at h
  exact Ideal.mem_span_singleton.mpr ⟨q c,h⟩
private theorem domain_of_reduced_principal (S : Type*) [CommRing S] [IsLocalRing S]
    [IsPrincipalIdealRing S] [IsReduced S] : IsDomain S := by
  obtain ⟨t,ht⟩ := (IsPrincipalIdealRing.principal (maximalIdeal S)).principal
  change maximalIdeal S = Ideal.span {t} at ht
  have prime : (⊥ : Ideal S).IsPrime := by
    by_cases h : t = 0
    · rw [h,Ideal.span_singleton_zero] at ht
      exact ht ▸ (maximalIdeal.isMaximal S).isPrime
    · have ex : ∃ Q : Ideal S, Q.IsPrime ∧ t ∉ Q := by
        by_contra! hn
        apply h
        apply IsNilpotent.eq_zero
        change t ∈ nilradical S
        rw [nilradical_eq_sInf,Ideal.mem_sInf]
        exact fun Q hQ ↦ hn _ hQ
      obtain ⟨Q,hQ,htQ⟩ := ex
      exact prime_eq_bot ht Q htQ ▸ hQ
  have : NoZeroDivisors S := ⟨fun {a b} h ↦ prime.mem_or_mem (show a*b ∈ (⊥ : Ideal S) from h)⟩
  exact NoZeroDivisors.to_isDomain S
variable {A B k ι : Type*} [CommRing A] [CommRing B] [Field k]
    [IsDomain A] [IsDomain B] [IsPrincipalIdealRing A] [IsPrincipalIdealRing B]
/-- Common value on the two branches at the gluing locus. -/
def gluedEvaluation (f : A →+* (ι → k)) (g : B →+* (ι → k)) : gluedPair f g →+* (ι → k) :=
  f.comp ((RingHom.fst A B).comp (gluedPair f g).subtype)
/-- The localization is a principal local domain off the conductor. On the conductor
the two nonzero branch parameters have zero product and generate the whole maximal ideal. -/
theorem glued_local_structure (f : A →+* (ι → k)) (g : B →+* (ι → k))
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {l : A} {r : B} (hl : l ≠ 0) (hr : r ≠ 0)
    (kf : ∀ a, f a = 0 ↔ l ∣ a) (kg : ∀ b, g b=0 ↔ r ∣ b)
    (P : Ideal (gluedPair f g)) [P.IsPrime] :
    let C := Localization.AtPrime P
    (IsDomain C ∧ IsPrincipalIdealRing C) ∨
      (RingHom.ker (gluedEvaluation f g) ≤ P ∧
        ∃ x y : C, x ≠ 0 ∧ y ≠ 0 ∧ x*y = 0 ∧ maximalIdeal C = Ideal.span {x,y}) := by
  let S := gluedPair f g
  let L := (RingHom.fst A B).comp S.subtype
  let H := (RingHom.snd A B).comp S.subtype
  let F := f.comp L
  have comm (a : S) : f (L a) = g (H a) := a.prop
  have ontoL : Function.Surjective L := fun a ↦ ⟨⟨(a,(hg (f a)).choose), (hg (f a)).choose_spec.symm⟩,rfl⟩
  have ontoH : Function.Surjective H := fun b ↦ ⟨⟨((hf (g b)).choose,b),(hf (g b)).choose_spec⟩,rfl⟩
  have el : f l = 0 := (kf l).mpr dvd_rfl
  have er : g r = 0 := (kg r).mpr dvd_rfl
  let x : S := ⟨(l,0),el.trans (map_zero g).symm⟩
  let y : S := ⟨(0,r),(map_zero f).trans er.symm⟩
  let T := Localization.AtPrime P
  let q := algebraMap S T
  have hsred : IsReduced S := ⟨fun z ⟨n,hn⟩ ↦ Subtype.ext (Prod.ext
    (IsNilpotent.eq_zero (x := L z) ⟨n,(map_pow L z n).symm.trans ((congrArg L hn).trans (map_zero L))⟩)
    (IsNilpotent.eq_zero (x := H z) ⟨n,(map_pow H z n).symm.trans ((congrArg H hn).trans (map_zero H))⟩))⟩
  have : IsReduced T := isReduced_localizationPreserves P.primeCompl T hsred
  have xtest (a : S) (ha : L a = 0) : x*a = 0 := by
    apply Subtype.ext; apply Prod.ext
    · change l*L a=0; rw [ha,mul_zero]
    · exact zero_mul _
  have ytest (a : S) (ha : H a = 0) : y*a = 0 := by
    apply Subtype.ext; apply Prod.ext
    · exact zero_mul _
    · change r*H a=0; rw [ha,mul_zero]
  by_cases hx : x ∈ P
  swap
  · have := principal_branch L ontoL P hx xtest
    exact Or.inl ⟨domain_of_reduced_principal T,this⟩
  by_cases hy : y ∈ P
  swap
  · have := principal_branch H ontoH P hy ytest
    exact Or.inl ⟨domain_of_reduced_principal T,this⟩
  let J : Ideal S := Ideal.span {x,y}
  have ker (a : S) (ha : F a = 0) : a ∈ J := by
    obtain ⟨c,hc⟩ := (kf _).mp ha
    obtain ⟨d,hd⟩ := (kg _).mp ((comm _).symm.trans ha)
    obtain ⟨u,hu⟩ := ontoL c
    obtain ⟨v,hv⟩ := ontoH d
    apply Ideal.mem_span_pair.mpr
    refine ⟨u,v,Subtype.ext (Prod.ext ?_ ?_)⟩
    · change L u*l+L v*0 = L a; rw [hu,hc,mul_zero,add_zero,mul_comm]
    · change H u*0+H v*r = H a; rw [hv,hd,mul_zero,zero_add,mul_comm]
  have Jle : J ≤ P := Ideal.span_le.mpr (by rintro a (rfl | rfl) <;> assumption)
  have x0 : q x ≠ 0 := by
    intro e
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl T x).mp e
    have ha : L s.val = 0 := (mul_eq_zero.mp (by simpa only [map_mul,map_zero,show L x=l from rfl] using congrArg L hs : L s.val*l=0)).resolve_right hl
    exact s.prop (Jle (ker s.val (by change f (L s.val)=0; rw [ha,map_zero])))
  have y0 : q y ≠ 0 := by
    intro e
    obtain ⟨s,hs⟩ := (IsLocalization.map_eq_zero_iff P.primeCompl T y).mp e
    have hb : H s.val = 0 := (mul_eq_zero.mp (by simpa only [map_mul,map_zero,show H y=r from rfl] using congrArg H hs : H s.val*r=0)).resolve_right hr
    exact s.prop (Jle (ker s.val ((comm _).trans (hb ▸ map_zero g))))
  refine Or.inr ⟨fun a ha ↦ Jle (ker a ha),q x,q y,x0,y0,(map_mul q x y).symm.trans (by rw [xtest y rfl,map_zero]),?_⟩
  have eqJ : J.map q = Ideal.span {q x,q y} := by rw [Ideal.map_span,Set.image_insert_eq,Set.image_singleton]
  rw [← eqJ,← IsLocalization.AtPrime.map_eq_maximalIdeal P T]
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr ?_) (Ideal.map_mono Jle)
  intro b hb
  obtain ⟨c,hc⟩ := (hf.comp ontoL) ((F b)⁻¹)
  have h0 : F ((1-b*c)*b) = 0 := by
    rw [map_mul,map_sub,map_one,map_mul,show F c = (F b)⁻¹ from hc]
    ext i
    change (1-(F b i)*(F b i)⁻¹)*F b i = 0
    by_cases h : F b i = 0 <;> simp [h]
  have hu : 1-b*c ∈ P.primeCompl := by
    intro h
    exact (Ideal.IsPrime.ne_top (inferInstance : P.IsPrime)) ((Ideal.eq_top_iff_one P).mpr
      (sub_add_cancel (1:S) (b*c) ▸ P.add_mem h (P.mul_mem_right c hb)))
  have hunit := IsLocalization.map_units T (⟨_,hu⟩ : P.primeCompl)
  apply ((J.map q).mul_unit_mem_iff_mem hunit).mp
  change q b * q (1-b*c) ∈ J.map q
  rw [mul_comm,← map_mul]
  exact Ideal.mem_map_of_mem q (ker _ h0)
/-- A finite gluing locus accounts for every stalk that is not a domain. -/
theorem glued_crossing_locus [Finite ι]
    (f : A →+* (ι → k)) (g : B →+* (ι → k))
    (hf : Function.Surjective f) (hg : Function.Surjective g)
    {l : A} {r : B} (hl : l ≠ 0) (hr : r ≠ 0)
    (kf : ∀ a, f a = 0 ↔ l ∣ a) (kg : ∀ b, g b=0 ↔ r ∣ b) :
    Set.Finite {z : PrimeSpectrum (gluedPair f g) | ¬IsDomain (Localization.AtPrime z.asIdeal)} ∧
      ∀ z : PrimeSpectrum (gluedPair f g), ¬IsDomain (Localization.AtPrime z.asIdeal) → IsClosed {z} := by
  let F := gluedEvaluation f g
  have onto : Function.Surjective F := by
    intro v
    obtain ⟨a,ha⟩ := hf v
    obtain ⟨b,hb⟩ := hg v
    exact ⟨⟨(a,b),ha.trans hb.symm⟩,ha⟩
  have sub : {z : PrimeSpectrum (gluedPair f g) | ¬IsDomain (Localization.AtPrime z.asIdeal)} ⊆
      Set.range (PrimeSpectrum.comap F) := by
    intro z hz
    rw [range_comap_of_surjective _ _ onto,PrimeSpectrum.mem_zeroLocus]
    rcases glued_local_structure f g hf hg hl hr kf kg z.asIdeal with h | h
    · exact (hz h.1).elim
    · exact h.1
  refine ⟨(Set.finite_range (PrimeSpectrum.comap F)).subset sub,?_⟩
  intro z hz
  obtain ⟨q,rfl⟩ := sub hz
  exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal _).mpr
    (Ideal.comap_isMaximal_of_surjective F onto)
end
end Submission.Obl.Mazur__prime_level_jacobian_neron_model.ThickNodes
