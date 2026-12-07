import Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five.Hartogs
import Submission.Lib.GroupHomExtension.Descent
namespace Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
open AlgebraicGeometry CategoryTheory IsLocalRing
open Submission.Lib.GroupHomExtension
universe u
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
abbrev specAlg {A B : Type u} [CommRing A] [CommRing B] [Algebra A B] :
    Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
@[reassoc]
lemma specAlg_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    specAlg (A := B) (B := C) ≫ specAlg (A := A) = specAlg := by
  rw [specAlg, specAlg, ← Spec.map_comp]
  congr 1
  ext x
  exact (IsScalarTower.algebraMap_apply A B C x).symm
theorem local_range_subset {L : Type u} [CommRing L] [IsLocalRing L]
    {T : Scheme.{u}} (k : Spec (.of L) ⟶ T) (U : T.Opens) (h : k (closedPoint L) ∈ U) :
    Set.range k ⊆ U := by
  rintro _ ⟨x, rfl⟩
  exact ((specializes_closedPoint x).map k.continuous).mem_open U.2 h
private theorem partial_equiv_of_test {X Y T : Scheme.{u}} [IsIntegral X] [Y.IsSeparated]
    (p q : X.PartialMap Y) (t : T ⟶ p.domain) (u : T ⟶ q.domain) [IsDominant (t ≫ p.domain.ι)]
    (hw : t ≫ p.domain.ι = u ≫ q.domain.ι) (hv : t ≫ p.hom = u ≫ q.hom) : p.equiv q := by
  let V := p.domain ⊓ q.domain
  have hV : Dense (X := X) V := p.dense_domain.inter_of_isOpen_left q.dense_domain p.domain.2
  let z := IsOpenImmersion.lift V.ι (t ≫ p.domain.ι) (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact ⟨(t x).2, by rw [hw]; exact (u x).2⟩)
  have hz : z ≫ V.ι = t ≫ p.domain.ι := IsOpenImmersion.lift_fac ..
  have : IsDominant (z ≫ V.ι) := hz ▸ inferInstance
  have : IsDominant z := IsDominant.of_comp_of_isOpenImmersion z V.ι
  have hp : z ≫ X.homOfLE (inf_le_left : V ≤ p.domain) = t := by
    apply (cancel_mono p.domain.ι).mp
    simpa using hz
  have hq : z ≫ X.homOfLE (inf_le_right : V ≤ q.domain) = u := by
    apply (cancel_mono q.domain.ι).mp
    simpa using hz.trans hw
  refine ⟨V, hV, inf_le_left, inf_le_right, ext_of_isDominant z ?_⟩
  simpa only [Scheme.PartialMap.restrict_hom, ← Category.assoc, hp, hq] using hv
private theorem localized_mem_domain {C : Type u} [CommRing C] [IsDomain C]
    {X Y S : Scheme.{u}} [IsIntegral X] [Y.IsSeparated] [S.IsSeparated]
    (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] (p : X.PartialMap Y) [p.IsOver sX sY]
    (j : Spec (.of C) ⟶ X) [IsOpenImmersion j] (z : PrimeSpectrum C)
    (u : Spec (.of (FractionRing C)) ⟶ p.domain) (hu : u ≫ p.domain.ι = specAlg ≫ j)
    (v : Spec (.of (Localization.AtPrime z.asIdeal)) ⟶ Y) (hv : specAlg ≫ v = u ≫ p.hom) :
    j z ∈ p.toRationalMap.domain := by
  let L := Localization.AtPrime z.asIdeal
  let F := FractionRing C
  let e := asIso (j.stalkMap z) ≪≫ Spec.stalkIso (.of C) z
  let l := Spec.map e.inv
  let k := Spec.map e.hom
  have hkl : k ≫ l = 𝟙 _ := by simp [k, l, ← Spec.map_comp, ← Spec.map_id]
  have hlf : l ≫ specAlg ≫ j = X.fromSpecStalk (j z) := by
    have h₁ : Spec.map (Spec.stalkIso (.of C) z).inv ≫ specAlg =
        (Spec (.of C)).fromSpecStalk z := by
      rw [specAlg, ← Spec.map_comp, Spec.fromSpecStalk_eq]
      exact congrArg Spec.map (Spec.algebraMap_stalkIso_inv (R := .of C) (x := z))
    change Spec.map ((Spec.stalkIso (.of C) z).inv ≫ inv (j.stalkMap z)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, ← Category.assoc (Spec.map (Spec.stalkIso _ _).inv), h₁,
      ← Scheme.SpecMap_stalkMap_fromSpecStalk j, ← Category.assoc, ← Spec.map_comp,
      IsIso.hom_inv_id, Spec.map_id, Category.id_comp]
  have ld := generic_point_schematically_dense L F
  have hd := generic_point_schematically_dense C F
  have hvo : v ≫ sY = specAlg ≫ j ≫ sX := by
    apply ext_of_isDominant (specAlg (A := L) (B := F))
    rw [← Category.assoc, hv, Category.assoc, p.over sX sY, ← Category.assoc, hu,
      Category.assoc, specAlg_comp_assoc]
  have hov : (l ≫ v) ≫ sY = X.fromSpecStalk (j z) ≫ sX := by
    rw [Category.assoc, hvo, ← hlf, Category.assoc, Category.assoc]
  let g := Scheme.PartialMap.ofFromSpecStalk sX sY (l ≫ v) hov
  have hg := Scheme.PartialMap.mem_domain_ofFromSpecStalk sX sY (l ≫ v) hov
  refine Scheme.RationalMap.mem_domain.mpr ⟨g, hg, Scheme.PartialMap.toRationalMap_eq_iff.mpr ?_⟩
  let t := specAlg (A := L) (B := F) ≫ k ≫ g.domain.fromSpecStalkOfMem (j z) hg
  have ht : t ≫ g.domain.ι = specAlg ≫ j := by
    simp only [t, Category.assoc, Scheme.Opens.fromSpecStalkOfMem_ι]
    rw [← hlf, ← Category.assoc k l, hkl, Category.id_comp, specAlg_comp_assoc]
  have : IsDominant j := ⟨j.isOpenEmbedding.isOpen_range.dense (Set.range_nonempty _)⟩
  have : IsDominant (t ≫ g.domain.ι) := ht ▸ inferInstance
  apply partial_equiv_of_test g p t u (ht.trans hu.symm)
  simp only [t, Category.assoc]
  change specAlg ≫ k ≫ g.fromSpecStalkOfMem hg = _
  rw [Scheme.PartialMap.fromSpecStalkOfMem_ofFromSpecStalk, ← Category.assoc k l,
    hkl, Category.id_comp, hv]
theorem mem_domain_along_affine_section {A C : Type u} [CommRing A] [IsDomain A]
    [CommRing C] [IsDomain C] [IsNoetherianRing C] [Algebra A C] [Algebra.FormallySmooth A C]
    (s : C →ₐ[A] A) {π : A} (hπ : Prime π)
    {X Y S : Scheme.{u}} [IsIntegral X] [Y.IsSeparated] [S.IsSeparated]
    (sX : X ⟶ S) (sY : Y ⟶ S) [LocallyOfFiniteType sY] (p : X.PartialMap Y) [p.IsOver sX sY]
    (j : Spec (.of C) ⟶ X) [IsOpenImmersion j] {D : CommRingCat.{u}} (w : Spec D ⟶ Y)
    [IsOpenImmersion w]
    (good : ∀ z : PrimeSpectrum A, π ∉ z.asIdeal ∨ z.asIdeal = Ideal.span {π} →
      ∃ h : j (PrimeSpectrum.comap s z) ∈ p.domain,
        p.hom ⟨_, h⟩ ∈ Set.range w) (x : PrimeSpectrum A) :
    j (PrimeSpectrum.comap s x) ∈ p.toRationalMap.domain := by
  classical
  let F := FractionRing C
  let atPoint (z : PrimeSpectrum A) := Localization.AtPrime (z.asIdeal.comap s)
  have loc (z : PrimeSpectrum A) (hz : π ∉ z.asIdeal ∨ z.asIdeal = Ideal.span {π}) :
      ∃ (i : Spec (.of (atPoint z)) ⟶ p.domain) (v : Spec (.of (atPoint z)) ⟶ Spec D),
        i ≫ p.domain.ι = specAlg ≫ j ∧ v ≫ w = i ≫ p.hom := by
    obtain ⟨h, h'⟩ := good z hz
    have he : specAlg (A := C) (B := atPoint z) (closedPoint (atPoint z)) = PrimeSpectrum.comap s z :=
      PrimeSpectrum.ext (IsLocalization.AtPrime.under_maximalIdeal (atPoint z) (z.asIdeal.comap s))
    let i := IsOpenImmersion.lift p.domain.ι (specAlg ≫ j) (by
      rw [Scheme.Opens.range_ι]
      apply local_range_subset (L := atPoint z)
      simpa only [Scheme.Hom.comp_apply, he] using h)
    have hi : i ≫ p.domain.ι = specAlg ≫ j := IsOpenImmersion.lift_fac ..
    have hi' : i (closedPoint (atPoint z)) = ⟨_, h⟩ := by
      apply Subtype.ext
      change (i ≫ p.domain.ι) (closedPoint (atPoint z)) = _
      rw [hi, Scheme.Hom.comp_apply, he]
    refine ⟨i, IsOpenImmersion.lift w (i ≫ p.hom) ?_, hi, IsOpenImmersion.lift_fac ..⟩
    apply local_range_subset _ w.opensRange
    rw [Scheme.Hom.comp_apply, hi']
    exact h'
  obtain ⟨i₀, v₀, hi₀, hv₀⟩ := loc ⟨⊥, inferInstance⟩ (Or.inl (by simpa using hπ.ne_zero))
  let u := specAlg (B := F) ≫ i₀
  have hu : u ≫ p.domain.ι = specAlg ≫ j := by
    rw [Category.assoc, hi₀, specAlg_comp_assoc]
  obtain ⟨φ, hφ⟩ := Spec.map_surjective (specAlg (B := F) ≫ v₀)
  have φw : Spec.map φ ≫ w = u ≫ p.hom := by
    rw [hφ, Category.assoc, hv₀, ← Category.assoc]
  have hcoord (d : D) : IsLocalization.IsInteger (atPoint x) (φ.hom d) := by
    apply isInteger_along_section s hπ
    intro P hP hz
    obtain ⟨i, v, hi, hv⟩ := loc ⟨P,hP⟩ hz
    have e : specAlg (B := F) ≫ i = u := by
      apply (cancel_mono p.domain.ι).mp
      rw [Category.assoc, hi, specAlg_comp_assoc, hu]
    obtain ⟨ψ, rfl⟩ := Spec.map_surjective v
    have eq : specAlg (B := F) ≫ Spec.map ψ = Spec.map φ := by
      apply (cancel_mono w).mp
      rw [Category.assoc, hv, ← Category.assoc, e, φw]
    rw [specAlg, ← Spec.map_comp] at eq
    exact ⟨ψ.hom d, congrArg (fun f : D ⟶ .of F => f.hom d) (Spec.map_injective eq)⟩
  let a := algebraMap (atPoint x) F
  let e := RingEquiv.ofLeftInverse (Function.leftInverse_invFun (IsFractionRing.injective (atPoint x) F))
  let ψ := e.symm.toRingHom.comp (φ.hom.codRestrict a.range hcoord)
  have heq : a.comp ψ = φ.hom := by
    ext d
    exact congrArg Subtype.val (e.apply_symm_apply ⟨_, hcoord d⟩)
  apply localized_mem_domain sX sY p j (PrimeSpectrum.comap s x) u hu (Spec.map (CommRingCat.ofHom ψ) ≫ w)
  rw [← Category.assoc, specAlg, ← Spec.map_comp, ← φw]
  congr 2
  exact CommRingCat.hom_ext heq
end
end Submission.Obl.Mazur__abelian_scheme_neron_extension_for_curves_at_five
