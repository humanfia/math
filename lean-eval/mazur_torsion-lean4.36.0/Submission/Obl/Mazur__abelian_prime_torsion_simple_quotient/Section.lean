import Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient.Hartogs
import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.OpenMaps
namespace Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
open AlgebraicGeometry CategoryTheory IsLocalRing TopologicalSpace
open Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y S : Scheme.{u}}
/-- A dominant test scheme determines the value of a partial map. -/
theorem rationalMap_eq_on_dominant_test [IsIntegral X] [Y.IsSeparated]
    {p q : X.PartialMap Y} {T : Scheme.{u}} (a : T ⟶ p.domain) (b : T ⟶ q.domain)
    (e : a ≫ p.domain.ι = b ≫ q.domain.ι) [IsDominant (a ≫ p.domain.ι)]
    (h : a ≫ p.hom = b ≫ q.hom) : p.toRationalMap = q.toRationalMap := by
  let W := p.domain ⊓ q.domain
  let i := X.homOfLE (inf_le_left : W ≤ p.domain)
  let j := X.homOfLE (inf_le_right : W ≤ q.domain)
  let c := IsOpenImmersion.lift W.ι (a ≫ p.domain.ι) (by
    rw [W.range_ι]
    rintro _ ⟨x, rfl⟩
    refine ⟨(a x).2, ?_⟩
    rw [e]
    exact (b x).2)
  have ec : c ≫ W.ι = a ≫ p.domain.ι := IsOpenImmersion.lift_fac ..
  have : IsDominant (c ≫ W.ι) := ec ▸ inferInstance
  have := IsDominant.of_comp_of_isOpenImmersion c W.ι
  have hc₁ : c ≫ i = a := (cancel_mono p.domain.ι).mp (by simpa [i] using ec)
  have hc₂ : c ≫ j = b := (cancel_mono q.domain.ι).mp (by simpa [j] using ec.trans e)
  apply Scheme.PartialMap.toRationalMap_eq_iff.mpr
  refine ⟨W, p.dense_domain.inter_of_isOpen_left q.dense_domain p.domain.isOpen, inf_le_left, inf_le_right, ?_⟩
  change i ≫ p.hom = j ≫ q.hom
  apply ext_of_isDominant c
  simpa only [← Category.assoc, hc₁, hc₂] using h
/-- Spreading a local lift from an affine chart extends the rational map at
the center, as soon as its value in the fraction field agrees. -/
private theorem domain_of_local_value {C : Type u} [CommRing C] [IsDomain C]
    [IsIntegral X] [S.IsSeparated] [Y.IsSeparated] (sX : X ⟶ S) (sY : Y ⟶ S)
    [LocallyOfFiniteType sY] (p : X.PartialMap Y) [p.IsOver sX sY]
    (j : Spec (.of C) ⟶ X) [IsOpenImmersion j] (x : PrimeSpectrum C)
    (v : Spec (.of (Localization.AtPrime x.asIdeal)) ⟶ Y)
    (a : Spec (.of (FractionRing C)) ⟶ p.domain)
    (ha : a ≫ p.domain.ι = specAlg ≫ j) (hv : specAlg ≫ v = a ≫ p.hom) :
    j x ∈ p.toRationalMap.domain := by
  let L := Localization.AtPrime x.asIdeal
  let F := FractionRing C
  let e := asIso (j.stalkMap x) ≪≫ Spec.stalkIso (.of C) x
  let u := Spec.map e.hom
  let ui := Spec.map e.inv
  have hu : u ≫ X.fromSpecStalk (j x) = specAlg ≫ j := by
    dsimp only [u,e,Iso.trans_hom,asIso_hom]
    rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkMap_fromSpecStalk,
      Spec.fromSpecStalk_eq, ← Spec.map_comp_assoc, specAlg]
    congr 2
    rw [← Spec.algebraMap_stalkIso_inv (R := .of C) (x := x)]
    simp
  have hcancel : u ≫ ui = 𝟙 _ := by rw [← Spec.map_comp, e.inv_hom_id, Spec.map_id]
  have := Submission.Lib.GroupHomExtension.generic_point_schematically_dense L F
  have hw : v ≫ sY = specAlg ≫ j ≫ sX := by
    apply ext_of_isDominant (specAlg (A := L) (B := F))
    rw [← Category.assoc, hv, Category.assoc, p.over sX sY, ← Category.assoc, ha,
      specAlg_comp_assoc, Category.assoc]
  have he : (ui ≫ v) ≫ sY = X.fromSpecStalk (j x) ≫ sX := by
    rw [← cancel_epi u, ← Category.assoc, ← Category.assoc, hcancel, Category.id_comp,
      ← Category.assoc, hu, Category.assoc, hw]
  let r := Scheme.PartialMap.ofFromSpecStalk sX sY (ui ≫ v) he
  have hx := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY (ui ≫ v) he
  let b := specAlg (A := L) (B := F) ≫ u ≫ r.domain.fromSpecStalkOfMem (j x) hx
  have hb : b ≫ r.domain.ι = a ≫ p.domain.ι := by
    simp only [b, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι, hu, ha]
    exact specAlg_comp_assoc (A := C) (B := L) (C := F) j
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have := Submission.Lib.GroupHomExtension.generic_point_schematically_dense C F
  have : IsDominant (b ≫ r.domain.ι) := (hb.trans ha) ▸ inferInstanceAs (IsDominant (specAlg (A := C) (B := F) ≫ j))
  refine Scheme.RationalMap.mem_domain.mpr ⟨r, hx, rationalMap_eq_on_dominant_test b a hb ?_⟩
  change (specAlg ≫ u ≫ _) ≫ r.hom = _
  simp only [Category.assoc]
  change specAlg ≫ u ≫ r.fromSpecStalkOfMem hx = _
  rw [Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk, ← Category.assoc u, hcancel, Category.id_comp, hv]
private theorem affine_local_value {A C : Type u} [CommRing A] [CommRing C] [Algebra A C]
    (s : C →ₐ[A] A) {D : CommRingCat.{u}} (p : X.PartialMap Y) (j : Spec (.of C) ⟶ X)
    (w : Spec D ⟶ Y) [IsOpenImmersion w] (y : PrimeSpectrum A)
    (good : ∃ h : j (PrimeSpectrum.comap s y) ∈ p.domain, p.hom ⟨_,h⟩ ∈ Set.range w) :
    ∃ (a : Spec (.of (Localization.AtPrime (y.asIdeal.comap s))) ⟶ p.domain)
      (b : Spec (.of (Localization.AtPrime (y.asIdeal.comap s))) ⟶ Spec D),
      a ≫ p.domain.ι = specAlg ≫ j ∧ b ≫ w = a ≫ p.hom := by
  let L := Localization.AtPrime (y.asIdeal.comap s)
  let u := specAlg (A := C) (B := L) ≫ j
  have e : u (closedPoint L) = j (PrimeSpectrum.comap s y) := congrArg j
    (PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal L (y.asIdeal.comap s)))
  obtain ⟨hm, hw⟩ := good
  let a := IsOpenImmersion.lift p.domain.ι u (by
    rw [p.domain.range_ι]
    exact local_range_subset u p.domain (e.symm ▸ hm))
  have ha : a ≫ p.domain.ι = u := IsOpenImmersion.lift_fac ..
  have ea : a (closedPoint L) = ⟨_,hm⟩ := Subtype.ext
    (congrArg (fun g : Spec (.of L) ⟶ X => g (closedPoint L)) ha |>.trans e)
  refine ⟨a, IsOpenImmersion.lift w (a ≫ p.hom) ?_, ha, IsOpenImmersion.lift_fac ..⟩
  apply local_range_subset (a ≫ p.hom) w.opensRange
  rw [Scheme.Hom.comp_apply, ea]
  exact hw
/-- An affine-valued rational map along a smooth section is regular on that
section if it has affine values at every valuative point of the base. -/
theorem domain_along_section (R : Type u) [CommRing R] [IsDomain R] [UniqueFactorizationMonoid R]
    {A C : Type u} [CommRing A] [IsDomain A] [IsNoetherianRing A] [Algebra R A] [Algebra.Etale R A]
    [CommRing C] [IsDomain C] [IsNoetherianRing C] [Algebra A C] [Algebra.FormallySmooth A C]
    (s : C →ₐ[A] A) [IsIntegral X] [Y.IsSeparated] [S.IsSeparated] (sX : X ⟶ S) (sY : Y ⟶ S)
    [LocallyOfFiniteType sY] (p : X.PartialMap Y) [p.IsOver sX sY]
    (j : Spec (.of C) ⟶ X) [IsOpenImmersion j] {D : CommRingCat.{u}} (w : Spec D ⟶ Y)
    [IsOpenImmersion w]
    (good : ∀ y : PrimeSpectrum A, ValuationRing (Localization.AtPrime y.asIdeal) →
      ∃ h : j (PrimeSpectrum.comap s y) ∈ p.domain, p.hom ⟨_,h⟩ ∈ Set.range w)
    (x : PrimeSpectrum A) : j (PrimeSpectrum.comap s x) ∈ p.toRationalMap.domain := by
  let F := FractionRing C
  let L (y : PrimeSpectrum A) := Localization.AtPrime (y.asIdeal.comap s)
  have vg : ValuationRing (Localization.AtPrime (⊥ : Ideal A)) := by
    apply ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain _).out 5 2).mp
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]
    infer_instance
  let o : PrimeSpectrum A := ⟨⊥,inferInstance⟩
  obtain ⟨a,b,ha,hb⟩ := affine_local_value s p j w o (good o vg)
  let u := specAlg (A := L o) (B := F) ≫ a
  let φ := Spec.preimage (specAlg (A := L o) (B := F) ≫ b)
  have hu : u ≫ p.domain.ι = specAlg ≫ j := by simp [u, ha, specAlg_comp_assoc]
  have hφ : Spec.map φ ≫ w = u ≫ p.hom := by simp [φ, u, hb]
  have hcoord (d : D) : IsLocalization.IsInteger (L x) (φ d) := by
    apply regular_along_section R s
    intro P _ hv
    let y : PrimeSpectrum A := ⟨P, inferInstance⟩
    obtain ⟨a', b', ha', hb'⟩ := affine_local_value s p j w y (good y hv)
    have ea : specAlg (A := L y) (B := F) ≫ a' = u := (cancel_mono p.domain.ι).mp (by simp [ha', hu, specAlg_comp_assoc])
    have eb : specAlg (A := L y) (B := F) ≫ b' = Spec.map φ := (cancel_mono w).mp
      (by rw [Category.assoc, hb', ← Category.assoc, ea, hφ])
    let ψ := Spec.preimage b'
    have eq : ψ ≫ CommRingCat.ofHom (algebraMap (L y) F) = φ :=
      Spec.map_injective (by rw [Spec.map_comp, Spec.map_preimage]; exact eb)
    exact ⟨ψ d, congrArg (fun f : D ⟶ CommRingCat.of F => f d) eq⟩
  let ι := algebraMap (L x) F
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun (IsFractionRing.injective (L x) F))
  let ψ := e.symm.toRingHom.comp
    (φ.hom.codRestrict ι.range hcoord)
  have he : (CommRingCat.ofHom ψ) ≫ CommRingCat.ofHom ι = φ := by
    ext d
    exact congrArg Subtype.val (e.apply_symm_apply ⟨_, hcoord d⟩)
  apply domain_of_local_value sX sY p j (PrimeSpectrum.comap s x) (Spec.map (CommRingCat.ofHom ψ) ≫ w) u hu
  rw [← Category.assoc, specAlg, ← Spec.map_comp, ← hφ]
  exact congrArg (fun g => Spec.map g ≫ w) he
end
end Submission.Obl.Mazur__abelian_prime_torsion_simple_quotient
