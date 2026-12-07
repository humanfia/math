import Submission.ClosedImmersionHigherDirectImage
import Submission.ProjectiveSpace

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.ProjectiveMorphisms

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable def coefficientGradedMapHom
    {R A : Type} [CommRing R] [CommRing A] (N : ℕ) (f : R →+* A) :
    Submission.ProjectiveSpace.homogeneousPieces R N →+*ᵍ
      Submission.ProjectiveSpace.homogeneousPieces A N := by
  letI := f.toAlgebra
  exact Submission.ProjectiveSpace.coefficientGradedMap R N A

lemma coefficientGradedMapHom_comp
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (N : ℕ) (f : R →+* A) (g : A →+* B) :
    coefficientGradedMapHom N (g.comp f) =
      (coefficientGradedMapHom N g).comp
        (coefficientGradedMapHom N f) := by
  apply GradedRingHom.ext
  intro p
  change MvPolynomial.map (g.comp f) p =
    MvPolynomial.map g (MvPolynomial.map f p)
  exact (MvPolynomial.map_map f g p).symm

lemma coefficientGradedMapHom_id
    {R : Type} [CommRing R] (N : ℕ) :
    coefficientGradedMapHom N (RingHom.id R) =
      GradedRingHom.id
        (Submission.ProjectiveSpace.homogeneousPieces R N) := by
  apply GradedRingHom.ext
  intro p
  change MvPolynomial.map (RingHom.id R) p = p
  exact MvPolynomial.map_id p

lemma irrelevant_le_coefficientGradedMapHom
    {R A : Type} [CommRing R] [CommRing A] (N : ℕ) (f : R →+* A) :
    HomogeneousIdeal.irrelevant
        (Submission.ProjectiveSpace.homogeneousPieces A N) ≤
      (HomogeneousIdeal.irrelevant
        (Submission.ProjectiveSpace.homogeneousPieces R N)).map
          (coefficientGradedMapHom N f) := by
  letI := f.toAlgebra
  exact Submission.ProjectiveSpace.irrelevant_le_coefficientGradedMap R N A

noncomputable def projectiveSpaceMap
    {R A : Type} [CommRing R] [CommRing A] (N : ℕ) (f : R →+* A) :
    Submission.ProjectiveSpace.scheme A N ⟶
      Submission.ProjectiveSpace.scheme R N :=
  Proj.map (coefficientGradedMapHom N f)
    (irrelevant_le_coefficientGradedMapHom N f)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectiveSpaceMap_appTop_base
    {R A : Type} [CommRing R] [CommRing A]
    (N : ℕ) (f : R →+* A) (a : R) :
    (projectiveSpaceMap N f).appTop
        (Submission.ProjectiveSpace.twistGlobalBaseSection R N a) =
      Submission.ProjectiveSpace.twistGlobalBaseSection A N (f a) := by
  letI := f.toAlgebra
  let graded := coefficientGradedMapHom N f
  let hgraded := irrelevant_le_coefficientGradedMapHom N f
  apply Subtype.ext
  funext p
  change Proj.comapStructureSheafFun graded hgraded ⊤ ⊤ (by rfl)
      (Submission.ProjectiveSpace.twistGlobalBaseSection R N a).1 p =
    (Submission.ProjectiveSpace.twistGlobalBaseSection A N (f a)).1 p
  apply HomogeneousLocalization.val_injective
    p.1.asHomogeneousIdeal.toIdeal.primeCompl
  unfold Proj.comapStructureSheafFun
  rw [HomogeneousLocalization.val_localRingHom]
  rw [Submission.ProjectiveSpace.twistGlobalBaseSection_val,
    Submission.ProjectiveSpace.twistGlobalBaseSection_val]
  have hI : (ProjectiveSpectrum.comap graded hgraded
      p.1).asHomogeneousIdeal.toIdeal =
      Ideal.comap graded p.1.asHomogeneousIdeal.toIdeal := rfl
  cases hI
  have hin : algebraMap R
      (Localization (ProjectiveSpectrum.comap graded hgraded
        p.1).asHomogeneousIdeal.toIdeal.primeCompl) a =
    algebraMap (MvPolynomial (Fin (N + 1)) R)
      (Localization (ProjectiveSpectrum.comap graded hgraded
        p.1).asHomogeneousIdeal.toIdeal.primeCompl)
          (MvPolynomial.C a) := by
    simpa [MvPolynomial.algebraMap_eq] using
      (IsScalarTower.algebraMap_apply R
        (MvPolynomial (Fin (N + 1)) R)
        (Localization (ProjectiveSpectrum.comap graded hgraded
          p.1).asHomogeneousIdeal.toIdeal.primeCompl) a)
  rw [hin]
  erw [Localization.localRingHom_to_map]
  simp only [graded, coefficientGradedMapHom,
    Submission.ProjectiveSpace.coefficientGradedMap,
    RingHom.algebraMap_toAlgebra]
  simpa [MvPolynomial.algebraMap_eq] using
    (IsScalarTower.algebraMap_apply A
      (MvPolynomial (Fin (N + 1)) A)
      (Localization p.1.asHomogeneousIdeal.toIdeal.primeCompl)
      (f a)).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma projectiveSpaceMap_toSpec
    {R A : Type} [CommRing R] [CommRing A]
    (N : ℕ) (f : R →+* A) :
    projectiveSpaceMap N f ≫
        Submission.ProjectiveSpace.toSpec R N =
      Submission.ProjectiveSpace.toSpec A N ≫
        Spec.map (CommRingCat.ofHom f) := by
  apply AlgebraicGeometry.ext_to_Spec
  ext a
  change (projectiveSpaceMap N f ≫
      Submission.ProjectiveSpace.toSpec R N).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) =
    (Submission.ProjectiveSpace.toSpec A N ≫
      Spec.map (CommRingCat.ofHom f)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)
  rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop]
  change (projectiveSpaceMap N f).appTop
      ((Submission.ProjectiveSpace.toSpec R N).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a)) =
    (Submission.ProjectiveSpace.toSpec A N).appTop
      ((Spec.map (CommRingCat.ofHom f)).appTop
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a))
  rw [Submission.ProjectiveSpace.toSpec_appTop]
  rw [projectiveSpaceMap_appTop_base]
  let g := CommRingCat.ofHom f
  have h := ConcreteCategory.congr_hom
    (Scheme.ΓSpecIso_inv_naturality g) a
  have h' : (Spec.map g).appTop
      ((Scheme.ΓSpecIso (CommRingCat.of R)).inv a) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv (g.hom a) := by
    simpa only [CategoryTheory.comp_apply] using h.symm
  rw [h']
  rw [Submission.ProjectiveSpace.toSpec_appTop]
  congr 1

lemma projectiveSpaceMap_comp
    {R A B : Type} [CommRing R] [CommRing A] [CommRing B]
    (N : ℕ) (f : R →+* A) (g : A →+* B) :
    projectiveSpaceMap N (g.comp f) =
      projectiveSpaceMap N g ≫ projectiveSpaceMap N f := by
  simpa only [projectiveSpaceMap, coefficientGradedMapHom_comp] using
    Proj.map_comp (coefficientGradedMapHom N f)
      (coefficientGradedMapHom N g)
      (irrelevant_le_coefficientGradedMapHom N f)
      (irrelevant_le_coefficientGradedMapHom N g)

lemma projectiveSpaceMap_id
    {R : Type} [CommRing R] (N : ℕ) :
    projectiveSpaceMap N (RingHom.id R) =
      𝟙 (Submission.ProjectiveSpace.scheme R N) := by
  simpa only [projectiveSpaceMap, coefficientGradedMapHom_id] using
    (Proj.map_id
      (𝒜 := Submission.ProjectiveSpace.homogeneousPieces R N))

noncomputable def projectiveSpaceIso
    {R A : Type} [CommRing R] [CommRing A] (N : ℕ) (e : R ≃+* A) :
    Submission.ProjectiveSpace.scheme R N ≅
      Submission.ProjectiveSpace.scheme A N where
  hom := projectiveSpaceMap N e.symm
  inv := projectiveSpaceMap N e
  hom_inv_id := by
    rw [← projectiveSpaceMap_comp]
    have h :
        RingHom.comp (e.symm : A →+* R) (e : R →+* A) =
          RingHom.id R := by
      ext x
      exact e.symm_apply_apply x
    rw [h, projectiveSpaceMap_id]
  inv_hom_id := by
    rw [← projectiveSpaceMap_comp]
    have h :
        RingHom.comp (e : R →+* A) (e.symm : A →+* R) =
          RingHom.id A := by
      ext x
      exact e.apply_symm_apply x
    rw [h, projectiveSpaceMap_id]

noncomputable def basicOpenSectionRingEquiv
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    Localization.Away r ≃+*
      Γ((Y.basicOpen r).toScheme, ⊤) := by
  letI := U.2.isLocalization_basicOpen r
  exact
    (IsLocalization.algEquiv (Submonoid.powers r)
      (Localization.Away r) Γ(Y, Y.basicOpen r)).toRingEquiv.trans
        (Scheme.restrictFunctorΓ.app
          (Opposite.op (Y.basicOpen r))).symm.commRingCatIsoToRingEquiv

noncomputable def schemeIsoAppTopIso
    {X Y : Scheme.{0}} (e : X ≅ Y) :
    Γ(Y, ⊤) ≅ Γ(X, ⊤) where
  hom := e.hom.appTop
  inv := e.inv.appTop
  hom_inv_id := by
    rw [← Scheme.Hom.comp_appTop, e.inv_hom_id]
    rfl
  inv_hom_id := by
    rw [← Scheme.Hom.comp_appTop, e.hom_inv_id]
    rfl

noncomputable def sectionRingEquivOfIso
    {R : Type} [CommRing R] {Y : Scheme.{0}} [IsAffine Y]
    (e : Spec (CommRingCat.of R) ≅ Y) :
    R ≃+* Γ(Y, ⊤) :=
  ((Scheme.ΓSpecIso (CommRingCat.of R)).symm ≪≫
    (schemeIsoAppTopIso e).symm).commRingCatIsoToRingEquiv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma specMap_sectionRingEquivOfIso
    {R : Type} [CommRing R] {Y : Scheme.{0}} [IsAffine Y]
    (e : Spec (CommRingCat.of R) ≅ Y) :
    Spec.map (CommRingCat.ofHom
        (sectionRingEquivOfIso e).symm.toRingHom) ≫
      Y.isoSpec.inv = e.hom := by
  have hRing :
      CommRingCat.ofHom
          (sectionRingEquivOfIso e).symm.toRingHom =
        e.hom.appTop ≫
          (Scheme.ΓSpecIso (CommRingCat.of R)).hom := rfl
  rw [hRing]
  rw [Spec.map_comp, Category.assoc,
    Scheme.isoSpec_inv_naturality]
  rw [← Category.assoc, SpecMap_ΓSpecIso_hom,
    Scheme.toSpecΓ_isoSpec_inv, Category.id_comp]

lemma basePrincipalOpen_eq_fromSpec_preimage
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r =
      U.2.fromSpec ⁻¹ᵁ Y.basicOpen r :=
  (basicOpen_eq_of_affine r).trans
    (U.2.fromSpec_preimage_basicOpen r).symm

lemma fromSpec_image_preimage_basicOpen
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    U.2.fromSpec ''ᵁ (U.2.fromSpec ⁻¹ᵁ Y.basicOpen r) =
      Y.basicOpen r := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
    U.2.opensRange_fromSpec]
  exact inf_eq_right.mpr (Y.basicOpen_le r)

abbrev primeBasicOpen (R : Type) [CommRing R] (r : R) :
    (Spec (CommRingCat.of R)).Opens :=
  PrimeSpectrum.basicOpen r

noncomputable def affineBasicOpenIso
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    (primeBasicOpen Γ(Y, U.1) r).toScheme ≅
        (Y.basicOpen r).toScheme :=
  Scheme.isoOfEq (Spec (CommRingCat.of Γ(Y, U.1)))
      (U.2.fromSpec_preimage_basicOpen r).symm ≪≫
    U.2.fromSpec.isoImage (U.2.fromSpec ⁻¹ᵁ Y.basicOpen r) ≪≫
    Scheme.isoOfEq Y (fromSpec_image_preimage_basicOpen U r)

@[reassoc]
lemma affineBasicOpenIso_hom_ι
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    (affineBasicOpenIso U r).hom ≫ (Y.basicOpen r).ι =
      (primeBasicOpen Γ(Y, U.1) r).ι ≫
        U.2.fromSpec := by
  unfold affineBasicOpenIso
  simp only [Iso.trans_hom, Category.assoc]
  rw [Scheme.isoOfEq_hom_ι]
  rw [Scheme.Hom.isoImage_hom_ι]
  exact Scheme.isoOfEq_hom_ι_assoc
    (Spec (CommRingCat.of Γ(Y, U.1)))
    (U.2.fromSpec_preimage_basicOpen r).symm U.2.fromSpec

noncomputable def basePrincipalToBasicOpenIso
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    (Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r).toScheme ≅
      (Y.basicOpen r).toScheme :=
  Scheme.isoOfEq (Spec (CommRingCat.of Γ(Y, U.1)))
      (basicOpen_eq_of_affine r) ≪≫
    affineBasicOpenIso U r

@[reassoc]
lemma basePrincipalToBasicOpenIso_hom_ι
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    (basePrincipalToBasicOpenIso U r).hom ≫ (Y.basicOpen r).ι =
      (Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r).ι ≫
        U.2.fromSpec := by
  unfold basePrincipalToBasicOpenIso
  simp only [Iso.trans_hom, Category.assoc]
  rw [affineBasicOpenIso_hom_ι]
  exact Scheme.isoOfEq_hom_ι_assoc
    (Spec (CommRingCat.of Γ(Y, U.1)))
    (basicOpen_eq_of_affine r) U.2.fromSpec

/-!
The next isomorphism is the geometric source of the coefficient-ring equivalence used below.
-/
noncomputable def basicOpenSchemeIso
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    Spec (CommRingCat.of (Localization.Away r)) ≅
      (Y.basicOpen r).toScheme :=
  (basicOpenIsoSpecAway r).symm ≪≫
    affineBasicOpenIso U r

@[reassoc]
lemma basicOpenSchemeIso_hom_ι
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    (basicOpenSchemeIso U r).hom ≫ (Y.basicOpen r).ι =
      Spec.map (CommRingCat.ofHom
        (algebraMap Γ(Y, U.1) (Localization.Away r))) ≫
          U.2.fromSpec := by
  unfold basicOpenSchemeIso
  simp only [Iso.trans_hom, Category.assoc]
  apply (cancel_epi (basicOpenIsoSpecAway r).hom).1
  rw [Iso.symm_hom]
  rw [Iso.hom_inv_id_assoc]
  rw [affineBasicOpenIso_hom_ι]
  rw [← Category.assoc, basicOpenIsoSpecAway_hom_SpecMap]

/-!
The section-ring equivalence is induced by the preceding geometric isomorphism.
-/
noncomputable def chartBasicOpenSectionRingEquiv
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    Localization.Away r ≃+* Γ(Y, Y.basicOpen r) :=
  by
    letI : IsAffine (Y.basicOpen r).toScheme := U.2.basicOpen r
    exact
      (sectionRingEquivOfIso (basicOpenSchemeIso U r)).trans
        (Y.basicOpen r).topIso.commRingCatIsoToRingEquiv

def basicOpenAffine {Y : Scheme.{0}} (U : Y.affineOpens)
    (r : Γ(Y, U.1)) : Y.affineOpens :=
  ⟨Y.basicOpen r, U.2.basicOpen r⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma specMap_chartBasicOpenSectionRingEquiv
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    Spec.map (CommRingCat.ofHom
        (chartBasicOpenSectionRingEquiv U r).symm.toRingHom) ≫
      (U.2.basicOpen r).isoSpec.inv =
        (basicOpenSchemeIso U r).hom := by
  letI : IsAffine (Y.basicOpen r).toScheme := U.2.basicOpen r
  unfold chartBasicOpenSectionRingEquiv
  rw [show CommRingCat.ofHom
        (((sectionRingEquivOfIso (basicOpenSchemeIso U r)).trans
          (Y.basicOpen r).topIso.commRingCatIsoToRingEquiv).symm.toRingHom) =
      (Y.basicOpen r).topIso.inv ≫
        CommRingCat.ofHom
          (sectionRingEquivOfIso
            (basicOpenSchemeIso U r)).symm.toRingHom by rfl]
  rw [Spec.map_comp, Category.assoc]
  have hTop :
      Spec.map (Y.basicOpen r).topIso.inv ≫
          (U.2.basicOpen r).isoSpec.inv =
        (Y.basicOpen r).toScheme.isoSpec.inv := by
    change
      (Scheme.Spec.mapIso (Y.basicOpen r).topIso.symm.op).hom ≫
          (Scheme.Spec.mapIso (Y.basicOpen r).topIso.symm.op).inv ≫
            (Y.basicOpen r).toScheme.isoSpec.inv =
        (Y.basicOpen r).toScheme.isoSpec.inv
    exact (Scheme.Spec.mapIso
      (Y.basicOpen r).topIso.symm.op).hom_inv_id_assoc _
  rw [hTop]
  change Spec.map (CommRingCat.ofHom
      (sectionRingEquivOfIso
        (basicOpenSchemeIso U r)).symm.toRingHom) ≫
    (Y.basicOpen r).toScheme.isoSpec.inv =
      (basicOpenSchemeIso U r).hom
  exact specMap_sectionRingEquivOfIso (basicOpenSchemeIso U r)

structure ChartFactorization {X Y : Scheme.{0}} (f : X ⟶ Y)
    (U : Y.affineOpens) where
  dimension : ℕ
  immersion : (f ⁻¹ᵁ U.1 : Scheme.{0}) ⟶
    Submission.ProjectiveSpace.scheme Γ(Y, U.1) dimension
  isClosedImmersion : IsClosedImmersion immersion
  fac : immersion ≫
      Submission.ProjectiveSpace.toSpec Γ(Y, U.1) dimension ≫
        U.2.isoSpec.inv = f ∣_ U.1

attribute [instance] ChartFactorization.isClosedImmersion

structure Factorization {X Y : Scheme.{0}} (f : X ⟶ Y) where
  ι : Type
  fintype : Fintype ι
  chart : ι → Y.affineOpens
  covers : ⨆ a, (chart a).1 = ⊤
  factorization : ∀ a, ChartFactorization f (chart a)

attribute [instance] Factorization.fintype

structure PrincipalRefinement {Y : Scheme.{0}}
    (U : Y.affineOpens) (V : Y.Opens) where
  ι : Type
  fintype : Fintype ι
  generator : ι → Γ(Y, U.1)
  basicOpen_le : ∀ a, Y.basicOpen (generator a) ≤ V
  covers : ⨆ a, Y.basicOpen (generator a) = U.1 ⊓ V

attribute [instance] PrincipalRefinement.fintype

noncomputable def principalRefinement {Y : Scheme.{0}} [IsNoetherian Y]
    (U : Y.affineOpens) (V : Y.Opens) :
    PrincipalRefinement U V := by
  classical
  let W : Y.Opens := U.1 ⊓ V
  choose r hrW hxr using fun x : W =>
    U.2.exists_basicOpen_le (V := W) x x.2.1
  let hfinite :=
    (NoetherianSpace.isCompact (W : Set Y)).elim_finite_subcover
      (fun x : W => (Y.basicOpen (r x) : Set Y))
      (fun x => (Y.basicOpen (r x)).2)
      (fun y hy =>
        Set.mem_iUnion_of_mem (⟨y, hy⟩ : W) (hxr ⟨y, hy⟩))
  let t := hfinite.choose
  have ht := hfinite.choose_spec
  exact
    { ι := t
      fintype := inferInstance
      generator := fun a => r a.1
      basicOpen_le := fun a => (hrW a.1).trans inf_le_right
      covers := by
        change (⨆ a : t, Y.basicOpen (r a.1)) = W
        apply le_antisymm
        · exact iSup_le fun a => hrW a.1
        · intro y hy
          rw [Opens.mem_iSup]
          have hyt := ht hy
          simp only [Set.mem_iUnion] at hyt
          obtain ⟨x, hx, hyx⟩ := hyt
          exact ⟨⟨x, hx⟩, hyx⟩ }

abbrev chartBasicOpen {Y : Scheme.{0}} (U : Y.affineOpens)
    (r : Γ(Y, U.1)) : U.1.toScheme.Opens :=
  U.1.toScheme.basicOpen
    (Y.presheaf.map (eqToHom U.1.isOpenEmbedding_obj_top).op r)

lemma isoSpec_inv_preimage_chartBasicOpen
    {Y : Scheme.{0}} (U : Y.affineOpens) (r : Γ(Y, U.1)) :
    U.2.isoSpec.inv ⁻¹ᵁ chartBasicOpen U r =
      Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r := by
  have hChartBasic :
      chartBasicOpen U r =
        U.1.toScheme.basicOpen (U.1.topIso.inv r) := by
    unfold chartBasicOpen
    rw [Scheme.Opens.topIso_inv]
    rfl
  rw [hChartBasic]
  rw [← U.1.ι.preimage_image_eq
    (U.1.toScheme.basicOpen (U.1.topIso.inv r))]
  rw [← Scheme.Hom.comp_preimage]
  rw [U.1.ι_image_basicOpen_topIso_inv]
  change U.2.fromSpec ⁻¹ᵁ Y.basicOpen r = _
  exact (U.2.fromSpec_preimage_basicOpen r).trans
    (basicOpen_eq_of_affine r).symm

lemma chartImmersion_preimage_principalOpen
    {X Y : Scheme.{0}} {f : X ⟶ Y} (U : Y.affineOpens)
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    C.immersion ⁻¹ᵁ
        (Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ⁻¹ᵁ
          Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r) =
      (f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r := by
  rw [← Scheme.Hom.comp_preimage]
  rw [← isoSpec_inv_preimage_chartBasicOpen U r]
  rw [← Scheme.Hom.comp_preimage]
  rw [Category.assoc, C.fac]

@[reassoc]
lemma morphismRestrictEq_inv_right_ι
    {X Y : Scheme.{0}} (f : X ⟶ Y) {U V : Y.Opens} (e : U = V) :
    (morphismRestrictEq f e).inv.right ≫ U.ι = V.ι := by
  subst e
  simp [morphismRestrictEq]

noncomputable def nestedPrincipalChartImmersion
    {X Y : Scheme.{0}} {f : X ⟶ Y} (U : Y.affineOpens)
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    ((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r : Scheme.{0}) ⟶
      Submission.ProjectiveSpace.scheme
        (Localization.Away r) C.dimension :=
  (Scheme.isoOfEq (f ⁻¹ᵁ U.1 : Scheme.{0})
      (chartImmersion_preimage_principalOpen U C r)).inv ≫
    (C.immersion ∣_
      (Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ⁻¹ᵁ
        Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r)) ≫
    (Submission.ProjectiveSpace.localizationProjIsoPrincipalOpen
      Γ(Y, U.1) C.dimension r).inv

instance nestedPrincipalChartImmersion_isClosedImmersion
    {X Y : Scheme.{0}} {f : X ⟶ Y} (U : Y.affineOpens)
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    IsClosedImmersion (nestedPrincipalChartImmersion U C r) := by
  unfold nestedPrincipalChartImmersion
  infer_instance

noncomputable def principalChartImmersion
    {X Y : Scheme.{0}} {f : X ⟶ Y} (U : Y.affineOpens)
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    (f ⁻¹ᵁ (basicOpenAffine U r).1 : Scheme.{0}) ⟶
      Submission.ProjectiveSpace.scheme
        Γ(Y, (basicOpenAffine U r).1) C.dimension :=
  (morphismRestrictRestrictBasicOpen f U.1 r).inv.left ≫
    nestedPrincipalChartImmersion U C r ≫
    (projectiveSpaceIso C.dimension
      (chartBasicOpenSectionRingEquiv U r)).hom

instance principalChartImmersion_isClosedImmersion
    {X Y : Scheme.{0}} {f : X ⟶ Y} (U : Y.affineOpens)
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    IsClosedImmersion (principalChartImmersion U C r) := by
  unfold principalChartImmersion
  let sourceIso := morphismRestrictRestrictBasicOpen f U.1 r
  let targetIso := projectiveSpaceIso C.dimension
    (chartBasicOpenSectionRingEquiv U r)
  change IsClosedImmersion
    (sourceIso.inv.left ≫ nestedPrincipalChartImmersion U C r ≫
      targetIso.hom)
  haveI : IsIso sourceIso.inv.left := inferInstance
  haveI : IsIso targetIso.hom := inferInstance
  rw [MorphismProperty.cancel_left_of_respectsIso
    (P := @IsClosedImmersion) sourceIso.inv.left]
  rw [MorphismProperty.cancel_right_of_respectsIso
    (P := @IsClosedImmersion) _ targetIso.hom]
  exact nestedPrincipalChartImmersion_isClosedImmersion U C r

@[reassoc]
lemma projectiveSpaceIso_chart_toSpec
    {X Y : Scheme.{0}} {f : X ⟶ Y} (U : Y.affineOpens)
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    (projectiveSpaceIso C.dimension
        (chartBasicOpenSectionRingEquiv U r)).hom ≫
      Submission.ProjectiveSpace.toSpec
          Γ(Y, Y.basicOpen r) C.dimension ≫
        (U.2.basicOpen r).isoSpec.inv =
      Submission.ProjectiveSpace.toSpec
          (Localization.Away r) C.dimension ≫
        (basicOpenSchemeIso U r).hom := by
  change projectiveSpaceMap C.dimension
      (chartBasicOpenSectionRingEquiv U r).symm.toRingHom ≫
        Submission.ProjectiveSpace.toSpec
            Γ(Y, Y.basicOpen r) C.dimension ≫
          (U.2.basicOpen r).isoSpec.inv =
    _
  rw [← Category.assoc, projectiveSpaceMap_toSpec]
  rw [Category.assoc, specMap_chartBasicOpenSectionRingEquiv]

@[reassoc]
lemma localizationProjectiveSpace_chart_toSpec
    {X Y : Scheme.{0}} {f : X ⟶ Y} (U : Y.affineOpens)
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    (Submission.ProjectiveSpace.localizationProjIsoPrincipalOpen
        Γ(Y, U.1) C.dimension r).inv ≫
      Submission.ProjectiveSpace.toSpec
          (Localization.Away r) C.dimension ≫
        (basicOpenSchemeIso U r).hom =
      (Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ∣_
          Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r) ≫
        (basePrincipalToBasicOpenIso U r).hom := by
  apply (cancel_mono (Y.basicOpen r).ι).1
  simp only [Category.assoc]
  rw [basicOpenSchemeIso_hom_ι]
  rw [basePrincipalToBasicOpenIso_hom_ι]
  let localizationIso :=
    Submission.ProjectiveSpace.localizationProjIsoPrincipalOpen
      Γ(Y, U.1) C.dimension r
  let projectiveOpen :=
    Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ⁻¹ᵁ
      Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r
  have hLocalization :=
    Submission.ProjectiveSpace.localizationProjMap_toSpec
      Γ(Y, U.1) C.dimension r
  have hLocalizationIso :
      localizationIso.hom ≫ projectiveOpen.ι =
        Submission.ProjectiveSpace.localizationProjMap
          Γ(Y, U.1) C.dimension r :=
    Submission.ProjectiveSpace.localizationProjIsoPrincipalOpen_hom_ι
      Γ(Y, U.1) C.dimension r
  have hLocalizationInv :
      localizationIso.inv ≫
          Submission.ProjectiveSpace.localizationProjMap
            Γ(Y, U.1) C.dimension r =
        projectiveOpen.ι := by
    rw [← hLocalizationIso]
    exact localizationIso.inv_hom_id_assoc _
  have hRestrict :=
    morphismRestrict_ι
      (Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension)
      (Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r)
  calc
    localizationIso.inv ≫
          Submission.ProjectiveSpace.toSpec
              (Localization.Away r) C.dimension ≫
            Spec.map (CommRingCat.ofHom
              (algebraMap Γ(Y, U.1) (Localization.Away r))) ≫
              U.2.fromSpec =
        localizationIso.inv ≫
          Submission.ProjectiveSpace.localizationProjMap
              Γ(Y, U.1) C.dimension r ≫
            Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ≫
              U.2.fromSpec := by
          simpa only [Category.assoc] using congrArg
            (fun k => localizationIso.inv ≫ k ≫ U.2.fromSpec)
            hLocalization.symm
    _ = projectiveOpen.ι ≫
          Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ≫
            U.2.fromSpec := by
          simpa only [Category.assoc] using congrArg
            (fun k => k ≫
              Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ≫
                U.2.fromSpec) hLocalizationInv
    _ = (Submission.ProjectiveSpace.toSpec
            Γ(Y, U.1) C.dimension ∣_
              Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r) ≫
          (Submission.ProjectiveSpace.basePrincipalOpen
            Γ(Y, U.1) r).ι ≫ U.2.fromSpec := by
          simpa only [Category.assoc] using congrArg
            (fun k => k ≫ U.2.fromSpec) hRestrict.symm

lemma principalChartImmersion_fac
    {X Y : Scheme.{0}} {f : X ⟶ Y} (U : Y.affineOpens)
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    principalChartImmersion U C r ≫
        Submission.ProjectiveSpace.toSpec
          Γ(Y, (basicOpenAffine U r).1) C.dimension ≫
          (basicOpenAffine U r).2.isoSpec.inv =
      f ∣_ (basicOpenAffine U r).1 := by
  unfold principalChartImmersion
  change
    (morphismRestrictRestrictBasicOpen f U.1 r).inv.left ≫
        nestedPrincipalChartImmersion U C r ≫
          (projectiveSpaceIso C.dimension
            (chartBasicOpenSectionRingEquiv U r)).hom ≫
            Submission.ProjectiveSpace.toSpec
              Γ(Y, Y.basicOpen r) C.dimension ≫
                (U.2.basicOpen r).isoSpec.inv =
      f ∣_ Y.basicOpen r
  let sourceMap :=
    (morphismRestrictRestrictBasicOpen f U.1 r).inv.left
  let sourceEq :=
    Scheme.isoOfEq (f ⁻¹ᵁ U.1 : Scheme.{0})
      (chartImmersion_preimage_principalOpen U C r)
  let projectiveOpen :=
    Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ⁻¹ᵁ
      Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r
  let restrictedImmersion := C.immersion ∣_ projectiveOpen
  calc
    sourceMap ≫ nestedPrincipalChartImmersion U C r ≫
          (projectiveSpaceIso C.dimension
            (chartBasicOpenSectionRingEquiv U r)).hom ≫
            Submission.ProjectiveSpace.toSpec
              Γ(Y, Y.basicOpen r) C.dimension ≫
                (U.2.basicOpen r).isoSpec.inv =
        sourceMap ≫ nestedPrincipalChartImmersion U C r ≫
          Submission.ProjectiveSpace.toSpec
            (Localization.Away r) C.dimension ≫
              (basicOpenSchemeIso U r).hom := by
        simpa only [Category.assoc] using congrArg
          (fun k => sourceMap ≫ nestedPrincipalChartImmersion U C r ≫ k)
          (projectiveSpaceIso_chart_toSpec U C r)
    _ = sourceMap ≫ sourceEq.inv ≫ restrictedImmersion ≫
          (Submission.ProjectiveSpace.toSpec Γ(Y, U.1) C.dimension ∣_
            Submission.ProjectiveSpace.basePrincipalOpen Γ(Y, U.1) r) ≫
              (basePrincipalToBasicOpenIso U r).hom := by
        unfold nestedPrincipalChartImmersion
        change sourceMap ≫ sourceEq.inv ≫ restrictedImmersion ≫
              (Submission.ProjectiveSpace.localizationProjIsoPrincipalOpen
                Γ(Y, U.1) C.dimension r).inv ≫
                Submission.ProjectiveSpace.toSpec
                  (Localization.Away r) C.dimension ≫
                    (basicOpenSchemeIso U r).hom =
          _
        simpa only [Category.assoc] using congrArg
          (fun k => sourceMap ≫ sourceEq.inv ≫ restrictedImmersion ≫ k)
          (localizationProjectiveSpace_chart_toSpec U C r)
    _ = f ∣_ Y.basicOpen r := by
        apply (cancel_mono (Y.basicOpen r).ι).1
        simp only [Category.assoc]
        rw [basePrincipalToBasicOpenIso_hom_ι]
        rw [morphismRestrict_ι_assoc]
        rw [morphismRestrict_ι_assoc]
        have hSourceEq :
            sourceEq.inv ≫ (C.immersion ⁻¹ᵁ projectiveOpen).ι =
              ((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r).ι := by
          dsimp [sourceEq, projectiveOpen]
          exact Scheme.isoOfEq_inv_ι
            (f ⁻¹ᵁ U.1 : Scheme.{0})
            (chartImmersion_preimage_principalOpen U C r)
        have hSourceEqFull :
            sourceMap ≫ sourceEq.inv ≫
                (C.immersion ⁻¹ᵁ projectiveOpen).ι ≫ C.immersion ≫
                  Submission.ProjectiveSpace.toSpec
                    Γ(Y, U.1) C.dimension ≫ U.2.fromSpec =
              sourceMap ≫
                ((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r).ι ≫ C.immersion ≫
                  Submission.ProjectiveSpace.toSpec
                    Γ(Y, U.1) C.dimension ≫ U.2.fromSpec := by
          calc
            _ = sourceMap ≫
                  (sourceEq.inv ≫
                    (C.immersion ⁻¹ᵁ projectiveOpen).ι) ≫
                    C.immersion ≫
                      Submission.ProjectiveSpace.toSpec
                        Γ(Y, U.1) C.dimension ≫ U.2.fromSpec := by
                  simp only [Category.assoc]
            _ = _ := congrArg
              (fun k => sourceMap ≫ k ≫ C.immersion ≫
                Submission.ProjectiveSpace.toSpec
                  Γ(Y, U.1) C.dimension ≫ U.2.fromSpec) hSourceEq
        rw [hSourceEqFull]
        rw [← U.2.isoSpec_inv_ι]
        have hChartFull :
            sourceMap ≫
                ((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r).ι ≫
                  C.immersion ≫
                    Submission.ProjectiveSpace.toSpec
                      Γ(Y, U.1) C.dimension ≫ U.2.isoSpec.inv ≫ U.1.ι =
              sourceMap ≫
                ((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r).ι ≫
                  (f ∣_ U.1) ≫ U.1.ι := by
          simpa only [Category.assoc] using congrArg
            (fun k => sourceMap ≫
              ((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r).ι ≫ k ≫ U.1.ι)
            C.fac
        rw [hChartFull]
        let nestedRestriction :=
          (f ∣_ U.1) ∣_ chartBasicOpen U r
        have hNestedRestriction :
            nestedRestriction ≫ (chartBasicOpen U r).ι =
              ((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r).ι ≫
                (f ∣_ U.1) :=
          morphismRestrict_ι (f ∣_ U.1) (chartBasicOpen U r)
        have hNestedRestrictionFull :
            sourceMap ≫
                ((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r).ι ≫
                  (f ∣_ U.1) ≫ U.1.ι =
              sourceMap ≫ nestedRestriction ≫
                (chartBasicOpen U r).ι ≫ U.1.ι := by
          calc
            _ = sourceMap ≫
                  (((f ∣_ U.1) ⁻¹ᵁ chartBasicOpen U r).ι ≫
                    (f ∣_ U.1)) ≫ U.1.ι := by
                  simp only [Category.assoc]
            _ = sourceMap ≫
                  (nestedRestriction ≫ (chartBasicOpen U r).ι) ≫
                    U.1.ι := congrArg
                      (fun k => sourceMap ≫ k ≫ U.1.ι)
                      hNestedRestriction.symm
            _ = _ := by simp only [Category.assoc]
        rw [hNestedRestrictionFull]
        let restrictionIso :=
          morphismRestrictRestrictBasicOpen f U.1 r
        have hArrow :
            sourceMap ≫ nestedRestriction =
              (f ∣_ Y.basicOpen r) ≫ restrictionIso.inv.right := by
          dsimp [sourceMap, nestedRestriction, restrictionIso]
          exact restrictionIso.inv.w
        have hArrowFull :
            sourceMap ≫ nestedRestriction ≫
                (chartBasicOpen U r).ι ≫ U.1.ι =
              (f ∣_ Y.basicOpen r) ≫ restrictionIso.inv.right ≫
                (chartBasicOpen U r).ι ≫ U.1.ι := by
          calc
            _ = (sourceMap ≫ nestedRestriction) ≫
                  (chartBasicOpen U r).ι ≫ U.1.ι := by
                    simp only [Category.assoc]
            _ = ((f ∣_ Y.basicOpen r) ≫ restrictionIso.inv.right) ≫
                  (chartBasicOpen U r).ι ≫ U.1.ι := congrArg
                    (fun k => k ≫ (chartBasicOpen U r).ι ≫ U.1.ι) hArrow
            _ = _ := by simp only [Category.assoc]
        rw [hArrowFull]
        have hTarget :
            restrictionIso.inv.right ≫
                (chartBasicOpen U r).ι ≫ U.1.ι =
              (Y.basicOpen r).ι := by
          let V := chartBasicOpen U r
          have hImage : U.1.ι ''ᵁ V = Y.basicOpen r := by
            dsimp [V, chartBasicOpen]
            have hSection :
                Y.presheaf.map
                    (eqToHom U.1.isOpenEmbedding_obj_top).op r =
                  U.1.topIso.inv r :=
              (ConcreteCategory.congr_hom U.1.topIso_inv r).symm
            rw [hSection]
            exact U.1.ι_image_basicOpen_topIso_inv r
          change (morphismRestrictEq f hImage).inv.right ≫
              (U.1.ι.isoImage V).inv ≫ V.ι ≫ U.1.ι =
            (Y.basicOpen r).ι
          have hIsoImage :
              (U.1.ι.isoImage V).inv ≫ V.ι ≫ U.1.ι =
                (U.1.ι ''ᵁ V).ι :=
            Scheme.Hom.isoImage_inv_ι U.1.ι V
          calc
            _ = (morphismRestrictEq f hImage).inv.right ≫
                  ((U.1.ι.isoImage V).inv ≫ V.ι ≫ U.1.ι) := by
                    rfl
            _ = (morphismRestrictEq f hImage).inv.right ≫
                  (U.1.ι ''ᵁ V).ι :=
                    congrArg
                      (fun k => (morphismRestrictEq f hImage).inv.right ≫ k)
                      hIsoImage
            _ = _ := morphismRestrictEq_inv_right_ι f hImage
        calc
          _ = (f ∣_ Y.basicOpen r) ≫
                (restrictionIso.inv.right ≫
                  (chartBasicOpen U r).ι ≫ U.1.ι) := by
                rfl
          _ = _ := congrArg (fun k => (f ∣_ Y.basicOpen r) ≫ k) hTarget

noncomputable def ChartFactorization.principalRestrict
    {X Y : Scheme.{0}} {f : X ⟶ Y} {U : Y.affineOpens}
    (C : ChartFactorization f U) (r : Γ(Y, U.1)) :
    ChartFactorization f (basicOpenAffine U r) where
  dimension := C.dimension
  immersion := principalChartImmersion U C r
  isClosedImmersion := principalChartImmersion_isClosedImmersion U C r
  fac := principalChartImmersion_fac U C r

def restrictedAffineOpen {Y : Scheme.{0}} (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V) :
    (V : Scheme.{0}).affineOpens where
  1 := V.ι ⁻¹ᵁ W.1
  2 := by
    apply V.ι.isAffineOpen_iff_of_isOpenImmersion.mp
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr hW]
    exact W.2

lemma restrictedAffineOpen_image
    {Y : Scheme.{0}} (V : Y.Opens) (W : Y.affineOpens)
    (hW : W.1 ≤ V) :
    V.ι ''ᵁ (restrictedAffineOpen V W hW).1 = W.1 := by
  change V.ι ''ᵁ (V.ι ⁻¹ᵁ W.1) = W.1
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right.mpr hW]

noncomputable def restrictionArrowIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V) :
    Arrow.mk ((f ∣_ V) ∣_ (restrictedAffineOpen V W hW).1) ≅
      Arrow.mk (f ∣_ W.1) :=
  morphismRestrictRestrict f V (restrictedAffineOpen V W hW).1 ≪≫
    morphismRestrictEq f (restrictedAffineOpen_image V W hW)

noncomputable def restrictedChartBaseIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V) :
    Spec (CommRingCat.of Γ(Y, W.1)) ≅
      ((restrictedAffineOpen V W hW).1 : Scheme.{0}) :=
  W.2.isoSpec.symm ≪≫
    (asIso (restrictionArrowIso f V W hW).hom.right).symm

noncomputable def restrictedChartSectionRingEquiv
    {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V) :
    Γ(Y, W.1) ≃+*
      Γ((V : Scheme.{0}), (restrictedAffineOpen V W hW).1) := by
  let T := restrictedAffineOpen V W hW
  letI : IsAffine (T.1 : Scheme.{0}) := T.2
  exact
    (sectionRingEquivOfIso (restrictedChartBaseIso f V W hW)).trans
      T.1.topIso.commRingCatIsoToRingEquiv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma specMap_restrictedChartSectionRingEquiv
    {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V) :
    Spec.map (CommRingCat.ofHom
        (restrictedChartSectionRingEquiv f V W hW).symm.toRingHom) ≫
      (restrictedAffineOpen V W hW).2.isoSpec.inv =
        (restrictedChartBaseIso f V W hW).hom := by
  let T := restrictedAffineOpen V W hW
  letI : IsAffine (T.1 : Scheme.{0}) := T.2
  unfold restrictedChartSectionRingEquiv
  rw [show CommRingCat.ofHom
        (((sectionRingEquivOfIso
          (restrictedChartBaseIso f V W hW)).trans
            T.1.topIso.commRingCatIsoToRingEquiv).symm.toRingHom) =
      T.1.topIso.inv ≫ CommRingCat.ofHom
        (sectionRingEquivOfIso
          (restrictedChartBaseIso f V W hW)).symm.toRingHom by rfl]
  rw [Spec.map_comp, Category.assoc]
  have hTop :
      Spec.map T.1.topIso.inv ≫ T.2.isoSpec.inv =
        (T.1 : Scheme.{0}).isoSpec.inv := by
    change
      (Scheme.Spec.mapIso T.1.topIso.symm.op).hom ≫
          (Scheme.Spec.mapIso T.1.topIso.symm.op).inv ≫
            (T.1 : Scheme.{0}).isoSpec.inv =
        (T.1 : Scheme.{0}).isoSpec.inv
    exact (Scheme.Spec.mapIso T.1.topIso.symm.op).hom_inv_id_assoc _
  rw [hTop]
  change Spec.map (CommRingCat.ofHom
      (sectionRingEquivOfIso
        (restrictedChartBaseIso f V W hW)).symm.toRingHom) ≫
    (T.1 : Scheme.{0}).isoSpec.inv =
      (restrictedChartBaseIso f V W hW).hom
  exact specMap_sectionRingEquivOfIso
    (restrictedChartBaseIso f V W hW)

@[reassoc]
lemma projectiveSpaceIso_restrictedChart_toSpec
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V)
    (C : ChartFactorization f W) :
    (projectiveSpaceIso C.dimension
        (restrictedChartSectionRingEquiv f V W hW)).hom ≫
      Submission.ProjectiveSpace.toSpec
          Γ((V : Scheme.{0}), (restrictedAffineOpen V W hW).1)
          C.dimension ≫
        (restrictedAffineOpen V W hW).2.isoSpec.inv =
      Submission.ProjectiveSpace.toSpec Γ(Y, W.1) C.dimension ≫
        (restrictedChartBaseIso f V W hW).hom := by
  change projectiveSpaceMap C.dimension
      (restrictedChartSectionRingEquiv f V W hW).symm.toRingHom ≫
        Submission.ProjectiveSpace.toSpec
          Γ((V : Scheme.{0}), (restrictedAffineOpen V W hW).1)
          C.dimension ≫
          (restrictedAffineOpen V W hW).2.isoSpec.inv = _
  rw [← Category.assoc, projectiveSpaceMap_toSpec]
  rw [Category.assoc, specMap_restrictedChartSectionRingEquiv]

noncomputable def restrictedChartImmersion
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V)
    (C : ChartFactorization f W) :
    ((f ∣_ V) ⁻¹ᵁ (restrictedAffineOpen V W hW).1 : Scheme.{0}) ⟶
      Submission.ProjectiveSpace.scheme
        Γ((V : Scheme.{0}), (restrictedAffineOpen V W hW).1)
        C.dimension :=
  (restrictionArrowIso f V W hW).hom.left ≫ C.immersion ≫
    (projectiveSpaceIso C.dimension
      (restrictedChartSectionRingEquiv f V W hW)).hom

instance restrictedChartImmersion_isClosedImmersion
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V)
    (C : ChartFactorization f W) :
    IsClosedImmersion (restrictedChartImmersion V W hW C) := by
  unfold restrictedChartImmersion
  let E := restrictionArrowIso f V W hW
  let P := projectiveSpaceIso C.dimension
    (restrictedChartSectionRingEquiv f V W hW)
  change IsClosedImmersion (E.hom.left ≫ C.immersion ≫ P.hom)
  haveI : IsIso E.hom.left := inferInstance
  haveI : IsIso P.hom := inferInstance
  rw [MorphismProperty.cancel_left_of_respectsIso
    (P := @IsClosedImmersion) E.hom.left]
  rw [MorphismProperty.cancel_right_of_respectsIso
    (P := @IsClosedImmersion) _ P.hom]
  exact C.isClosedImmersion

set_option maxHeartbeats 800000 in
lemma restrictedChartImmersion_fac
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    (W : Y.affineOpens) (hW : W.1 ≤ V)
    (C : ChartFactorization f W) :
    restrictedChartImmersion V W hW C ≫
        Submission.ProjectiveSpace.toSpec
          Γ((V : Scheme.{0}), (restrictedAffineOpen V W hW).1)
          C.dimension ≫
          (restrictedAffineOpen V W hW).2.isoSpec.inv =
      (f ∣_ V) ∣_ (restrictedAffineOpen V W hW).1 := by
  let E := restrictionArrowIso f V W hW
  let P := projectiveSpaceIso C.dimension
    (restrictedChartSectionRingEquiv f V W hW)
  change E.hom.left ≫ C.immersion ≫ P.hom ≫
        Submission.ProjectiveSpace.toSpec
          Γ((V : Scheme.{0}), (restrictedAffineOpen V W hW).1)
          C.dimension ≫
          (restrictedAffineOpen V W hW).2.isoSpec.inv =
    (f ∣_ V) ∣_ (restrictedAffineOpen V W hW).1
  calc
    _ = E.hom.left ≫ C.immersion ≫
          Submission.ProjectiveSpace.toSpec Γ(Y, W.1) C.dimension ≫
            (restrictedChartBaseIso f V W hW).hom := by
        simpa only [Category.assoc] using congrArg
          (fun k => E.hom.left ≫ C.immersion ≫ k)
          (projectiveSpaceIso_restrictedChart_toSpec V W hW C)
    _ = (f ∣_ V) ∣_ (restrictedAffineOpen V W hW).1 := by
        unfold restrictedChartBaseIso
        simp only [Iso.trans_hom, Iso.symm_hom]
        change E.hom.left ≫ C.immersion ≫
              Submission.ProjectiveSpace.toSpec Γ(Y, W.1) C.dimension ≫
                W.2.isoSpec.inv ≫ (asIso E.hom.right).inv =
          (f ∣_ V) ∣_ (restrictedAffineOpen V W hW).1
        apply (cancel_mono E.hom.right).1
        change E.hom.left ≫ C.immersion ≫
              Submission.ProjectiveSpace.toSpec Γ(Y, W.1) C.dimension ≫
                W.2.isoSpec.inv ≫ (asIso E.hom.right).inv ≫
                  (asIso E.hom.right).hom =
            ((f ∣_ V) ∣_ (restrictedAffineOpen V W hW).1) ≫
              E.hom.right
        let q := E.hom.left ≫ C.immersion ≫
          Submission.ProjectiveSpace.toSpec Γ(Y, W.1) C.dimension ≫
            W.2.isoSpec.inv
        have hCancel :
            q ≫ (asIso E.hom.right).inv ≫ (asIso E.hom.right).hom = q := by
          exact (congrArg (fun k => q ≫ k)
            (asIso E.hom.right).inv_hom_id).trans (Category.comp_id q)
        change q ≫ (asIso E.hom.right).inv ≫
            (asIso E.hom.right).hom =
          ((f ∣_ V) ∣_ (restrictedAffineOpen V W hW).1) ≫ E.hom.right
        rw [hCancel]
        exact (congrArg (fun k => E.hom.left ≫ k) C.fac).trans E.hom.w

noncomputable def ChartFactorization.restrictToOpen
    {X Y : Scheme.{0}} {f : X ⟶ Y} {W : Y.affineOpens}
    (C : ChartFactorization f W) (V : Y.Opens) (hW : W.1 ≤ V) :
    ChartFactorization (f ∣_ V) (restrictedAffineOpen V W hW) where
  dimension := C.dimension
  immersion := restrictedChartImmersion V W hW C
  isClosedImmersion := restrictedChartImmersion_isClosedImmersion V W hW C
  fac := restrictedChartImmersion_fac V W hW C

def ambientAffineOpen {Y : Scheme.{0}} (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens) : Y.affineOpens :=
  (affineOpensRestrict V T).1

noncomputable def ambientChartArrowIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens) :
    Arrow.mk ((f ∣_ V) ∣_ T.1) ≅
      Arrow.mk (f ∣_ (ambientAffineOpen V T).1) :=
  morphismRestrictRestrict f V T.1

noncomputable def ambientChartBaseIso
    {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens) :
    Spec (CommRingCat.of Γ((V : Scheme.{0}), T.1)) ≅
      ((ambientAffineOpen V T).1 : Scheme.{0}) := by
  let E := ambientChartArrowIso f V T
  exact T.2.isoSpec.symm ≪≫ Arrow.rightFunc.mapIso E

noncomputable def ambientChartSectionRingEquiv
    {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens) :
    Γ((V : Scheme.{0}), T.1) ≃+*
      Γ(Y, (ambientAffineOpen V T).1) := by
  let W := ambientAffineOpen V T
  letI : IsAffine (W.1 : Scheme.{0}) := W.2
  exact
    (sectionRingEquivOfIso (ambientChartBaseIso f V T)).trans
      W.1.topIso.commRingCatIsoToRingEquiv

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma specMap_ambientChartSectionRingEquiv
    {X Y : Scheme.{0}} (f : X ⟶ Y) (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens) :
    Spec.map (CommRingCat.ofHom
        (ambientChartSectionRingEquiv f V T).symm.toRingHom) ≫
      (ambientAffineOpen V T).2.isoSpec.inv =
        (ambientChartBaseIso f V T).hom := by
  let W := ambientAffineOpen V T
  letI : IsAffine (W.1 : Scheme.{0}) := W.2
  unfold ambientChartSectionRingEquiv
  rw [show CommRingCat.ofHom
        (((sectionRingEquivOfIso
          (ambientChartBaseIso f V T)).trans
            W.1.topIso.commRingCatIsoToRingEquiv).symm.toRingHom) =
      W.1.topIso.inv ≫ CommRingCat.ofHom
        (sectionRingEquivOfIso
          (ambientChartBaseIso f V T)).symm.toRingHom by rfl]
  rw [Spec.map_comp, Category.assoc]
  have hTop :
      Spec.map W.1.topIso.inv ≫ W.2.isoSpec.inv =
        (W.1 : Scheme.{0}).isoSpec.inv := by
    change
      (Scheme.Spec.mapIso W.1.topIso.symm.op).hom ≫
          (Scheme.Spec.mapIso W.1.topIso.symm.op).inv ≫
            (W.1 : Scheme.{0}).isoSpec.inv =
        (W.1 : Scheme.{0}).isoSpec.inv
    exact (Scheme.Spec.mapIso
      W.1.topIso.symm.op).hom_inv_id_assoc _
  rw [hTop]
  change Spec.map (CommRingCat.ofHom
      (sectionRingEquivOfIso
        (ambientChartBaseIso f V T)).symm.toRingHom) ≫
    (W.1 : Scheme.{0}).isoSpec.inv =
      (ambientChartBaseIso f V T).hom
  exact specMap_sectionRingEquivOfIso
    (ambientChartBaseIso f V T)

@[reassoc]
lemma projectiveSpaceIso_ambientChart_toSpec
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens)
    (C : ChartFactorization (f ∣_ V) T) :
    (projectiveSpaceIso C.dimension
        (ambientChartSectionRingEquiv f V T)).hom ≫
      Submission.ProjectiveSpace.toSpec
          Γ(Y, (ambientAffineOpen V T).1) C.dimension ≫
        (ambientAffineOpen V T).2.isoSpec.inv =
      Submission.ProjectiveSpace.toSpec
          Γ((V : Scheme.{0}), T.1) C.dimension ≫
        (ambientChartBaseIso f V T).hom := by
  change projectiveSpaceMap C.dimension
      (ambientChartSectionRingEquiv f V T).symm.toRingHom ≫
        Submission.ProjectiveSpace.toSpec
          Γ(Y, (ambientAffineOpen V T).1) C.dimension ≫
          (ambientAffineOpen V T).2.isoSpec.inv = _
  rw [← Category.assoc, projectiveSpaceMap_toSpec]
  rw [Category.assoc, specMap_ambientChartSectionRingEquiv]

noncomputable def ambientChartImmersion
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens)
    (C : ChartFactorization (f ∣_ V) T) :
    (f ⁻¹ᵁ (ambientAffineOpen V T).1 : Scheme.{0}) ⟶
      Submission.ProjectiveSpace.scheme
        Γ(Y, (ambientAffineOpen V T).1) C.dimension :=
  (ambientChartArrowIso f V T).inv.left ≫ C.immersion ≫
    (projectiveSpaceIso C.dimension
      (ambientChartSectionRingEquiv f V T)).hom

instance ambientChartImmersion_isClosedImmersion
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens)
    (C : ChartFactorization (f ∣_ V) T) :
    IsClosedImmersion (ambientChartImmersion V T C) := by
  unfold ambientChartImmersion
  let E := ambientChartArrowIso f V T
  let P := projectiveSpaceIso C.dimension
    (ambientChartSectionRingEquiv f V T)
  change IsClosedImmersion (E.inv.left ≫ C.immersion ≫ P.hom)
  haveI : IsIso E.inv.left := inferInstance
  haveI : IsIso P.hom := inferInstance
  rw [MorphismProperty.cancel_left_of_respectsIso
    (P := @IsClosedImmersion) E.inv.left]
  rw [MorphismProperty.cancel_right_of_respectsIso
    (P := @IsClosedImmersion) _ P.hom]
  exact C.isClosedImmersion

set_option maxHeartbeats 800000 in
lemma ambientChartImmersion_fac
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    (T : (V : Scheme.{0}).affineOpens)
    (C : ChartFactorization (f ∣_ V) T) :
    ambientChartImmersion V T C ≫
        Submission.ProjectiveSpace.toSpec
          Γ(Y, (ambientAffineOpen V T).1) C.dimension ≫
          (ambientAffineOpen V T).2.isoSpec.inv =
      f ∣_ (ambientAffineOpen V T).1 := by
  let E := ambientChartArrowIso f V T
  let P := projectiveSpaceIso C.dimension
    (ambientChartSectionRingEquiv f V T)
  change E.inv.left ≫ C.immersion ≫ P.hom ≫
        Submission.ProjectiveSpace.toSpec
          Γ(Y, (ambientAffineOpen V T).1) C.dimension ≫
          (ambientAffineOpen V T).2.isoSpec.inv =
    f ∣_ (ambientAffineOpen V T).1
  calc
    _ = E.inv.left ≫ C.immersion ≫
          Submission.ProjectiveSpace.toSpec
            Γ((V : Scheme.{0}), T.1) C.dimension ≫
            (ambientChartBaseIso f V T).hom := by
        simpa only [Category.assoc] using congrArg
          (fun k => E.inv.left ≫ C.immersion ≫ k)
          (projectiveSpaceIso_ambientChart_toSpec V T C)
    _ = f ∣_ (ambientAffineOpen V T).1 := by
        unfold ambientChartBaseIso
        simp only [Iso.trans_hom, Iso.symm_hom]
        change E.inv.left ≫ C.immersion ≫
              Submission.ProjectiveSpace.toSpec
                Γ((V : Scheme.{0}), T.1) C.dimension ≫
                T.2.isoSpec.inv ≫ (Arrow.rightFunc.mapIso E).hom =
          f ∣_ (ambientAffineOpen V T).1
        rw [show (Arrow.rightFunc.mapIso E).hom = E.hom.right by rfl]
        calc
          _ = E.inv.left ≫ ((f ∣_ V) ∣_ T.1) ≫ E.hom.right := by
            change E.inv.left ≫
                (C.immersion ≫
                  Submission.ProjectiveSpace.toSpec
                    Γ((V : Scheme.{0}), T.1) C.dimension ≫
                    T.2.isoSpec.inv) ≫ E.hom.right =
              E.inv.left ≫ ((f ∣_ V) ∣_ T.1) ≫ E.hom.right
            exact congrArg
              (fun k => E.inv.left ≫ k ≫ E.hom.right) C.fac
          _ = f ∣_ (ambientAffineOpen V T).1 :=
            (Arrow.iso_w E).symm

noncomputable def ChartFactorization.extendFromOpen
    {X Y : Scheme.{0}} {f : X ⟶ Y} (V : Y.Opens)
    {T : (V : Scheme.{0}).affineOpens}
    (C : ChartFactorization (f ∣_ V) T) :
    ChartFactorization f (ambientAffineOpen V T) where
  dimension := C.dimension
  immersion := ambientChartImmersion V T C
  isClosedImmersion := ambientChartImmersion_isClosedImmersion V T C
  fac := ambientChartImmersion_fac V T C

noncomputable def Factorization.restrict
    {X Y : Scheme.{0}} {f : X ⟶ Y} [IsNoetherian Y]
    (F : Factorization f) (V : Y.Opens) :
    Factorization (f ∣_ V) := by
  classical
  let P := fun a : F.ι => principalRefinement (F.chart a) V
  letI (a : F.ι) : Fintype (P a).ι := (P a).fintype
  let W := fun q : Σ a, (P a).ι =>
    basicOpenAffine (F.chart q.1) ((P q.1).generator q.2)
  have hW (q : Σ a, (P a).ι) : (W q).1 ≤ V := by
    change Y.basicOpen ((P q.1).generator q.2) ≤ V
    exact (P q.1).basicOpen_le q.2
  let T := fun q : Σ a, (P a).ι =>
    restrictedAffineOpen V (W q) (hW q)
  have hTimage (q : Σ a, (P a).ι) :
      V.ι ''ᵁ (T q).1 = (W q).1 :=
    restrictedAffineOpen_image V (W q) (hW q)
  exact
    { ι := Σ a, (P a).ι
      fintype := inferInstance
      chart := T
      covers := by
        have himage :
            V.ι ''ᵁ (⨆ q, (T q).1) = V.ι ''ᵁ ⊤ := by
          rw [Scheme.Hom.image_iSup, Scheme.Opens.ι_image_top]
          simp_rw [hTimage]
          change (⨆ q : Σ a, (P a).ι,
              Y.basicOpen ((P q.1).generator q.2)) = V
          apply le_antisymm
          · exact iSup_le fun q => (P q.1).basicOpen_le q.2
          · calc
              V = (⊤ : Y.Opens) ⊓ V := (top_inf_eq V).symm
              _ = (⨆ a, (F.chart a).1) ⊓ V := by rw [F.covers]
              _ ≤ ⨆ q : Σ a, (P a).ι,
                  Y.basicOpen ((P q.1).generator q.2) := by
                rw [iSup_inf_eq]
                apply iSup_le
                intro a
                rw [← (P a).covers]
                exact iSup_le fun b => le_iSup
                  (fun q : Σ a, (P a).ι =>
                    Y.basicOpen ((P q.1).generator q.2)) ⟨a, b⟩
        exact V.ι.image_injective himage
      factorization := fun q =>
        ((F.factorization q.1).principalRestrict
          ((P q.1).generator q.2)).restrictToOpen V
            ((P q.1).basicOpen_le q.2) }

def Factorization.ofRestrictionData {X Y : Scheme.{0}} {f : X ⟶ Y}
    (F : Factorization f) (V : Y.Opens)
    (κ : Type) (hκ : Fintype κ)
    (W : κ → (V : Scheme.{0}).affineOpens)
    (hW : ⨆ a, (W a).1 = ⊤)
    (parent : κ → F.ι)
    (_ : ∀ a, V.ι ''ᵁ (W a).1 ≤ (F.chart (parent a)).1)
    (D : ∀ a, ChartFactorization (f ∣_ V) (W a)) :
    Factorization (f ∣_ V) :=
  { ι := κ
    fintype := hκ
    chart := W
    covers := hW
    factorization := D }

def Factorization.ofRefinementData {X Y : Scheme.{0}} {f : X ⟶ Y}
    (F : Factorization f)
    (κ : Type) (hκ : Fintype κ)
    (V : κ → Y.affineOpens) (hV : ⨆ a, (V a).1 = ⊤)
    (parent : κ → F.ι)
    (_ : ∀ a, (V a).1 ≤ (F.chart (parent a)).1)
    (D : ∀ a, ChartFactorization f (V a)) :
    Factorization f :=
  { ι := κ
    fintype := hκ
    chart := V
    covers := hV
    factorization := D }

noncomputable def Factorization.principalRefine
    {X Y : Scheme.{0}} {f : X ⟶ Y} [IsNoetherian Y]
    (F : Factorization f) : Factorization f := by
  classical
  let P := fun a : F.ι => principalRefinement (F.chart a) ⊤
  letI (a : F.ι) : Fintype (P a).ι := (P a).fintype
  exact
    { ι := Σ a, (P a).ι
      fintype := inferInstance
      chart := fun a =>
        basicOpenAffine (F.chart a.1) ((P a.1).generator a.2)
      covers := by
        apply le_antisymm le_top
        calc
          ⊤ = ⨆ a, (F.chart a).1 := F.covers.symm
          _ ≤ ⨆ q : Σ a, (P a).ι,
              Y.basicOpen ((P q.1).generator q.2) := by
            apply iSup_le
            intro a
            calc
              (F.chart a).1 =
                  (F.chart a).1 ⊓ (⊤ : Y.Opens) := (inf_top_eq _).symm
              _ = ⨆ b, Y.basicOpen ((P a).generator b) := (P a).covers.symm
              _ ≤ ⨆ q : Σ a, (P a).ι,
                  Y.basicOpen ((P q.1).generator q.2) :=
                iSup_le fun b => le_iSup
                  (fun q : Σ a, (P a).ι =>
                    Y.basicOpen ((P q.1).generator q.2)) ⟨a, b⟩
      factorization := fun a =>
        (F.factorization a.1).principalRestrict ((P a.1).generator a.2) }

noncomputable def Factorization.refine
    {X Y : Scheme.{0}} {f : X ⟶ Y}
    {κ : Type} [Fintype κ] (U : κ → Y.affineOpens)
    (hU : ⨆ a, (U a).1 = ⊤)
    (F : ∀ a, Factorization (f ∣_ (U a).1)) :
    Factorization f := by
  classical
  letI (a : κ) : Fintype (F a).ι := (F a).fintype
  let W := fun q : Σ a, (F a).ι =>
    ambientAffineOpen (U q.1).1 ((F q.1).chart q.2)
  have hW (a : κ) :
      ⨆ b, (W ⟨a, b⟩).1 = (U a).1 := by
    change ⨆ b, (U a).1.ι ''ᵁ ((F a).chart b).1 = (U a).1
    rw [← Scheme.Hom.image_iSup, (F a).covers,
      Scheme.Opens.ι_image_top]
  exact
    { ι := Σ a, (F a).ι
      fintype := inferInstance
      chart := W
      covers := by
        apply le_antisymm le_top
        calc
          ⊤ = ⨆ a, (U a).1 := hU.symm
          _ ≤ ⨆ q : Σ a, (F a).ι, (W q).1 := by
            apply iSup_le
            intro a
            rw [← hW a]
            exact iSup_le fun b => le_iSup
              (fun q : Σ a, (F a).ι => (W q).1) ⟨a, b⟩
      factorization := fun q =>
        ((F q.1).factorization q.2).extendFromOpen (U q.1).1 }

def IsProjective {X Y : Scheme.{0}} (f : X ⟶ Y) : Prop :=
  Nonempty (Factorization f)

theorem isProjective_iff_exists_finite_affine_cover
    {X Y : Scheme.{0}} (f : X ⟶ Y) :
    IsProjective f ↔
      ∃ (ι : Type) (_ : Fintype ι) (U : ι → Y.affineOpens),
        (⨆ a, (U a).1 = ⊤) ∧ ∀ a, Nonempty (ChartFactorization f (U a)) := by
  constructor
  · rintro ⟨F⟩
    exact ⟨F.ι, F.fintype, F.chart, F.covers,
      fun a => ⟨F.factorization a⟩⟩
  · rintro ⟨ι, hι, U, hU, h⟩
    letI : Fintype ι := hι
    exact ⟨
      { ι := ι
        fintype := hι
        chart := U
        covers := hU
        factorization := fun a => (h a).some }⟩

theorem isProjective_iff_of_finite_affine_cover
    {X Y : Scheme.{0}} [IsNoetherian Y] (f : X ⟶ Y)
    {κ : Type} [Fintype κ] (U : κ → Y.affineOpens)
    (hU : ⨆ a, (U a).1 = ⊤) :
    IsProjective f ↔ ∀ a, IsProjective (f ∣_ (U a).1) := by
  constructor
  · rintro ⟨F⟩ a
    exact ⟨F.restrict (U a).1⟩
  · intro h
    exact ⟨Factorization.refine U hU fun a => (h a).some⟩

end

end Submission.ProjectiveMorphisms
