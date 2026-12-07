import Submission.HigherDirectImageRestriction
import Submission.HigherDirectImageLeray
import Submission.CohomologyTransportResolution
import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace

namespace Submission.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{0}}

set_option maxHeartbeats 2000000 in
theorem sheafHCongr_extMk_of_resolution
    {F G : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (e : F ≅ G) (I : InjectiveResolution F)
    (J : InjectiveResolution G) (φ : InjectiveResolution.Hom I J e.hom)
    (k : ℕ)
    (a : (constantSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
      I.cocomplex.X (k + 1))
    (ha : a ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    Submission.AffineAcyclicity.sheafHCongr e (k + 1)
        (I.extMk a (k + 2) rfl ha) =
      J.extMk (a ≫ φ.hom.f (k + 1)) (k + 2) rfl
        (by simp [reassoc_of% ha]) := by
  change (I.extMk a (k + 2) rfl ha).comp
      (Abelian.Ext.mk₀ e.hom) (add_zero (k + 1)) = _
  exact I.extMk_comp_mk₀ a (k + 2) rfl ha φ

noncomputable def hPrimeRestrictOverResolution
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (I : InjectiveResolution F) (U : X.Opens) :=
  Submission.Probe.ExtLift.mapInjectiveResolution'
    ((Opens.grothendieckTopology X).overPullback AddCommGrpCat U) I

noncomputable def hPrimeRestrictStagedResolution
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (I : InjectiveResolution F) (U : X.Opens) :=
  let E : Sheaf ((Opens.grothendieckTopology X).over U)
      AddCommGrpCat ⥤
      Sheaf (Opens.grothendieckTopology (U : Scheme)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  Submission.Probe.ExtLift.mapInjectiveResolution' E
    (hPrimeRestrictOverResolution I U)

noncomputable def hPrimeRestrictTargetSheaf
    (M : X.Modules) (U : X.Opens) :
    Sheaf (Opens.grothendieckTopology (U : Scheme)) AddCommGrpCat :=
  ((Scheme.Modules.restrictFunctor U.ι).obj M).sheaf

noncomputable def hPrimeRestrictTargetSheafIso
    (M : X.Modules) (U : X.Opens) :
    U.sheafEquivOver.functor.obj (M.sheaf.over U) ≅
      hPrimeRestrictTargetSheaf M U :=
  Submission.AffineAcyclicity.overSheafEquivRestrict U M

noncomputable def injectiveResolutionOfIso
    {C : Type*} [Category C] [Abelian C]
    {F G : C} (I : InjectiveResolution F) (e : F ≅ G) :
    InjectiveResolution G where
  cocomplex := I.cocomplex
  ι := (CochainComplex.single₀ C).map e.inv ≫ I.ι

noncomputable def injectiveResolutionOfIsoHom
    {C : Type*} [Category C] [Abelian C]
    {F G : C} (I : InjectiveResolution F) (e : F ≅ G) :
    InjectiveResolution.Hom I (injectiveResolutionOfIso I e) e.hom where
  hom := 𝟙 I.cocomplex
  ι_f_zero_comp_hom_f_zero := by
    simp [injectiveResolutionOfIso]

noncomputable def hPrimeRestrictTargetResolution
    (M : X.Modules) (I : InjectiveResolution M.sheaf) (U : X.Opens) :=
  injectiveResolutionOfIso
    (hPrimeRestrictStagedResolution I U)
    (hPrimeRestrictTargetSheafIso M U)

noncomputable def hPrimeRestrictResolutionHom
    (M : X.Modules) (I : InjectiveResolution M.sheaf) (U : X.Opens) :=
  injectiveResolutionOfIsoHom
    (hPrimeRestrictStagedResolution I U)
    (hPrimeRestrictTargetSheafIso M U)

noncomputable def hPrimeRestrictRepresentative
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (I : InjectiveResolution F)
    (U : X.Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1)) :=
  Submission.AffineAcyclicity.openImmersionHomAddEquiv U
    ((hPrimeRestrictOverResolution I U).cocomplex.X (k + 1))
    (Submission.Probe.hPrimeHomAddEquivOver
      (Opens.grothendieckTopology X) (I.cocomplex.X (k + 1)) U a)

theorem hPrimeRestrictRepresentative_cocycle
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat}
    (I : InjectiveResolution F)
    (U : X.Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1))
    (ha : a ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    hPrimeRestrictRepresentative I U k a ≫
        (hPrimeRestrictStagedResolution I U).cocomplex.d
          (k + 1) (k + 2) = 0 := by
  let P := (Opens.grothendieckTopology X).overPullback
    AddCommGrpCat U
  let E : Sheaf ((Opens.grothendieckTopology X).over U)
      AddCommGrpCat ⥤
      Sheaf (Opens.grothendieckTopology (U : Scheme)) AddCommGrpCat :=
    U.sheafEquivOver.functor
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  exact Submission.Probe.ExtLift.mapped_cocycle
    E _ _
    (Submission.AffineAcyclicity.openImmersionHomAddEquiv U)
    (fun b g =>
      Submission.AffineAcyclicity.openImmersionHomAddEquiv_naturality U b g)
    (hPrimeRestrictOverResolution I U) k
    (Submission.Probe.hPrimeHomAddEquivOver
      (Opens.grothendieckTopology X) (I.cocomplex.X (k + 1)) U a)
    (Submission.Probe.ExtLift.mapped_cocycle
      P _ _
      (fun F => Submission.Probe.hPrimeHomAddEquivOver
        (Opens.grothendieckTopology X) F U)
      (fun b g =>
        Submission.Probe.hPrimeHomAddEquivOver_naturality
          (Opens.grothendieckTopology X) g U b)
      I k a ha)

noncomputable def hPrimeRestrictTargetRepresentative
    (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : X.Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1)) :=
  hPrimeRestrictRepresentative I U k a ≫
    (hPrimeRestrictResolutionHom M I U).hom.f (k + 1)

theorem hPrimeRestrictTargetRepresentative_cocycle
    (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : X.Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1))
    (ha : a ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    hPrimeRestrictTargetRepresentative M I U k a ≫
        (hPrimeRestrictTargetResolution M I U).cocomplex.d
          (k + 1) (k + 2) = 0 := by
  let φ := hPrimeRestrictResolutionHom M I U
  calc
    hPrimeRestrictTargetRepresentative M I U k a ≫
          (hPrimeRestrictTargetResolution M I U).cocomplex.d
            (k + 1) (k + 2) =
        hPrimeRestrictRepresentative I U k a ≫
          (φ.hom.f (k + 1) ≫
            (hPrimeRestrictTargetResolution M I U).cocomplex.d
              (k + 1) (k + 2)) := by
            rw [hPrimeRestrictTargetRepresentative, Category.assoc]
    _ = hPrimeRestrictRepresentative I U k a ≫
          ((hPrimeRestrictStagedResolution I U).cocomplex.d
            (k + 1) (k + 2) ≫ φ.hom.f (k + 2)) := by
              exact congrArg
                (fun q => hPrimeRestrictRepresentative I U k a ≫ q)
                (φ.hom.comm (k + 1) (k + 2))
    _ = (hPrimeRestrictRepresentative I U k a ≫
          (hPrimeRestrictStagedResolution I U).cocomplex.d
            (k + 1) (k + 2)) ≫ φ.hom.f (k + 2) := by
              exact (Category.assoc _ _ _).symm
    _ = 0 := by
      rw [hPrimeRestrictRepresentative_cocycle I U k a ha, zero_comp]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem hPrimeRestrictForwardAddEquiv_extMk_of_resolution
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    (I : InjectiveResolution F)
    (U : X.Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1))
    (ha : a ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        U (F.over U) (k + 1)
        (SheafCohomology.hPrimeAddEquivOver
          (Opens.grothendieckTopology X) F (k + 1) U
          (I.extMk a (k + 2) rfl ha)) =
      (hPrimeRestrictStagedResolution I U).extMk
        (hPrimeRestrictRepresentative I U k a)
        (k + 2) rfl
        (hPrimeRestrictRepresentative_cocycle I U k a ha) := by
  rw [Submission.CohomologyRestriction.hPrimeAddEquivOver_extMk_of_resolution]
  rw [Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv_extMk_of_resolution]
  rfl

set_option maxHeartbeats 2000000 in
theorem hPrimeRestrictAddEquiv_extMk_of_resolution
    (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : X.Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1))
    (ha : a ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    hPrimeRestrictAddEquiv M (k + 1) U
        (I.extMk a (k + 2) rfl ha) =
      (hPrimeRestrictTargetResolution M I U).extMk
        (hPrimeRestrictTargetRepresentative M I U k a)
        (k + 2) rfl
        (hPrimeRestrictTargetRepresentative_cocycle M I U k a ha) := by
  let F := M.sheaf
  let e := hPrimeRestrictTargetSheafIso M U
  let IS := hPrimeRestrictStagedResolution I U
  have hforward := hPrimeRestrictForwardAddEquiv_extMk_of_resolution
    F I U k a ha
  change Submission.AffineAcyclicity.sheafHCongr e (k + 1)
      (Submission.AffineAcyclicity.openImmersionPushforwardAddEquiv
        U (F.over U) (k + 1)
        (SheafCohomology.hPrimeAddEquivOver
          (Opens.grothendieckTopology X) F (k + 1) U
          (I.extMk a (k + 2) rfl ha))) = _
  calc
    _ = Submission.AffineAcyclicity.sheafHCongr e (k + 1)
        (IS.extMk
          (hPrimeRestrictRepresentative I U k a)
          (k + 2) rfl
          (hPrimeRestrictRepresentative_cocycle I U k a ha)) := by
            exact congrArg
              (Submission.AffineAcyclicity.sheafHCongr e (k + 1))
              hforward
    _ = (hPrimeRestrictTargetResolution M I U).extMk
        (hPrimeRestrictTargetRepresentative M I U k a)
        (k + 2) rfl
        (hPrimeRestrictTargetRepresentative_cocycle M I U k a ha) := by
      change Sheaf.H.map e.hom (k + 1)
        (IS.extMk
          (hPrimeRestrictRepresentative I U k a)
          (k + 2) rfl
          (hPrimeRestrictRepresentative_cocycle I U k a ha)) = _
      change (IS.extMk
          (hPrimeRestrictRepresentative I U k a)
          (k + 2) rfl
          (hPrimeRestrictRepresentative_cocycle I U k a ha)).comp
            (Abelian.Ext.mk₀ e.hom) (add_zero (k + 1)) = _
      exact IS.extMk_comp_mk₀
        (hPrimeRestrictRepresentative I U k a)
        (k + 2) rfl
        (hPrimeRestrictRepresentative_cocycle I U k a ha)
        (hPrimeRestrictResolutionHom M I U)

lemma morphismRestrictPreimageIso_hom_naturality
    (f : X ⟶ Y) (U : Y.Opens) {V W : (U : Scheme).Opens}
    (h : W ≤ V) :
    (f ⁻¹ᵁ U : Scheme).homOfLE ((f ∣_ U).preimage_mono h) ≫
        (morphismRestrictPreimageIso f U V).hom =
      (morphismRestrictPreimageIso f U W).hom ≫
        X.homOfLE (f.preimage_mono (U.ι.image_mono h)) := by
  apply (cancel_mono (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).1
  rw [Category.assoc, morphismRestrictPreimageIso_hom_ι]
  calc
    (f ⁻¹ᵁ U : Scheme).homOfLE ((f ∣_ U).preimage_mono h) ≫
          ((f ∣_ U) ⁻¹ᵁ V).ι ≫ (f ⁻¹ᵁ U).ι =
        ((f ∣_ U) ⁻¹ᵁ W).ι ≫ (f ⁻¹ᵁ U).ι := by
          rw [← Category.assoc, Scheme.homOfLE_ι]
    _ = (morphismRestrictPreimageIso f U W).hom ≫
        (f ⁻¹ᵁ (U.ι ''ᵁ W)).ι := by
          rw [morphismRestrictPreimageIso_hom_ι]
    _ = (morphismRestrictPreimageIso f U W).hom ≫
        X.homOfLE (f.preimage_mono (U.ι.image_mono h)) ≫
          (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι := by
            rw [Scheme.homOfLE_ι]

noncomputable def nestedModuleRestrictIso
    {S : Scheme.{0}} (N : S.Modules)
    {A B : S.Opens} (h : B ≤ A) :
    (Scheme.Modules.restrictFunctor (S.homOfLE h)).obj
        ((Scheme.Modules.restrictFunctor A.ι).obj N) ≅
      (Scheme.Modules.restrictFunctor B.ι).obj N := by
  have hk : S.homOfLE h ≫ A.ι = B.ι := by
    rw [Scheme.homOfLE_ι]
  exact
    (Scheme.Modules.restrictFunctorComp
      (S.homOfLE h) A.ι).symm.app N ≪≫
    (Scheme.Modules.restrictFunctorCongr hk).app N

@[simp]
lemma restrictFunctor_map_app
    {S T : Scheme.{0}} (f : S ⟶ T) [IsOpenImmersion f]
    {N P : T.Modules} (g : N ⟶ P) (V : S.Opens) :
    ((Scheme.Modules.restrictFunctor f).map g).app V =
      g.app (f ''ᵁ V) :=
  rfl

noncomputable def restrictMorphismPreimageTargetIso
    (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens)
    {V W : (U : Scheme).Opens} (h : W ≤ V) :
    let P := f ⁻¹ᵁ U
    let MU := (Scheme.Modules.restrictFunctor P.ι).obj M
    let ZV := (f ∣_ U) ⁻¹ᵁ V
    let ZW := (f ∣_ U) ⁻¹ᵁ W
    (Scheme.Modules.restrictFunctor
      ((P : Scheme).homOfLE ((f ∣_ U).preimage_mono h))).obj
        ((Scheme.Modules.restrictFunctor ZV.ι).obj MU) ≅
      (Scheme.Modules.restrictFunctor ZW.ι).obj MU :=
  nestedModuleRestrictIso
    ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)
    ((f ∣_ U).preimage_mono h)

noncomputable def restrictMorphismPreimageSourceIso
    (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens)
    {V W : (U : Scheme).Opens} (h : W ≤ V) :
    let kZ := (f ⁻¹ᵁ U : Scheme).homOfLE ((f ∣_ U).preimage_mono h)
    let eV := morphismRestrictPreimageIso f U V
    let eW := morphismRestrictPreimageIso f U W
    let MV := (Scheme.Modules.restrictFunctor
      (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M
    let MW := (Scheme.Modules.restrictFunctor
      (f ⁻¹ᵁ (U.ι ''ᵁ W)).ι).obj M
    (Scheme.Modules.restrictFunctor kZ).obj
        ((Scheme.Modules.restrictFunctor eV.hom).obj MV) ≅
      (Scheme.Modules.restrictFunctor eW.hom).obj MW := by
  let kD := X.homOfLE (f.preimage_mono (U.ι.image_mono h))
  let kZ := (f ⁻¹ᵁ U : Scheme).homOfLE ((f ∣_ U).preimage_mono h)
  let eV := morphismRestrictPreimageIso f U V
  let eW := morphismRestrictPreimageIso f U W
  let MV := (Scheme.Modules.restrictFunctor
    (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M
  have hk : kZ ≫ eV.hom = eW.hom ≫ kD :=
    morphismRestrictPreimageIso_hom_naturality f U h
  exact
    (Scheme.Modules.restrictFunctorComp kZ eV.hom).symm.app MV ≪≫
    (Scheme.Modules.restrictFunctorCongr hk).app MV ≪≫
    (Scheme.Modules.restrictFunctorComp eW.hom kD).app MV ≪≫
    (Scheme.Modules.restrictFunctor eW.hom).mapIso
      (nestedModuleRestrictIso M
        (f.preimage_mono (U.ι.image_mono h)))

noncomputable def cohomologyPresheafRestrictTopResolution
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : Y.Opens)
    (V : (U : Scheme).Opens) :=
  let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
  let H := Scheme.forgetToTop.mapIso
    (morphismRestrictPreimageIso f U V).symm
  Submission.Probe.ExtLift.mapInjectiveResolution'
    (Submission.AffineAcyclicity.topSheafEquiv H).functor
    (hPrimeRestrictTargetResolution M I W)

noncomputable def cohomologyPresheafRestrictForwardResolutionHom
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : Y.Opens)
    (V : (U : Scheme).Opens) :=
  let P := f ⁻¹ᵁ U
  let Z := (f ∣_ U) ⁻¹ᵁ V
  let MU := (Scheme.Modules.restrictFunctor P.ι).obj M
  let IP := hPrimeRestrictTargetResolution M I P
  Submission.Probe.ExtLift.descHom
    (cohomologyPresheafRestrictTopResolution f M I U V)
    (hPrimeRestrictTargetResolution MU IP Z)
    (restrictMorphismPreimageSheafIso f M U V).hom

noncomputable def cohomologyPresheafRestrictTopRepresentative
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : Y.Opens) (V : (U : Scheme).Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj
          (yoneda.obj (f ⁻¹ᵁ (U.ι ''ᵁ V)) ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1)) :=
  let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
  let H := Scheme.forgetToTop.mapIso
    (morphismRestrictPreimageIso f U V).symm
  let b := hPrimeRestrictTargetRepresentative M I W k a
  Submission.AffineAcyclicity.topSheafHomAddEquiv H
    ((hPrimeRestrictTargetResolution M I W).cocomplex.X (k + 1)) b

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cohomologyPresheafRestrictTopRepresentative_cocycle
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : Y.Opens) (V : (U : Scheme).Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj
          (yoneda.obj (f ⁻¹ᵁ (U.ι ''ᵁ V)) ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1))
    (ha : a ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    cohomologyPresheafRestrictTopRepresentative f M I U V k a ≫
        (cohomologyPresheafRestrictTopResolution
          f M I U V).cocomplex.d (k + 1) (k + 2) = 0 := by
  let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
  let H := Scheme.forgetToTop.mapIso
    (morphismRestrictPreimageIso f U V).symm
  let IW := hPrimeRestrictTargetResolution M I W
  let b := hPrimeRestrictTargetRepresentative M I W k a
  exact Submission.Probe.ExtLift.mapped_cocycle
    (Submission.AffineAcyclicity.topSheafEquiv H).functor _ _
    (Submission.AffineAcyclicity.topSheafHomAddEquiv H)
    (fun c g =>
      Submission.AffineAcyclicity.topSheafHomAddEquiv_naturality H c g)
    IW k b
    (hPrimeRestrictTargetRepresentative_cocycle M I W k a ha)

noncomputable def cohomologyPresheafRestrictForwardRepresentative
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : Y.Opens) (V : (U : Scheme).Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj
          (yoneda.obj (f ⁻¹ᵁ (U.ι ''ᵁ V)) ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1)) :=
  cohomologyPresheafRestrictTopRepresentative f M I U V k a ≫
    (cohomologyPresheafRestrictForwardResolutionHom
      f M I U V).hom.f (k + 1)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4000 in
theorem cohomologyPresheafRestrictForwardRepresentative_cocycle
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : Y.Opens) (V : (U : Scheme).Opens) (k : ℕ)
    (a : (presheafToSheaf (Opens.grothendieckTopology X)
        AddCommGrpCat).obj
          (yoneda.obj (f ⁻¹ᵁ (U.ι ''ᵁ V)) ⋙ AddCommGrpCat.free) ⟶
      I.cocomplex.X (k + 1))
    (ha : a ≫ I.cocomplex.d (k + 1) (k + 2) = 0) :
    cohomologyPresheafRestrictForwardRepresentative f M I U V k a ≫
        (hPrimeRestrictTargetResolution
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)
          (hPrimeRestrictTargetResolution M I (f ⁻¹ᵁ U))
          ((f ∣_ U) ⁻¹ᵁ V)).cocomplex.d (k + 1) (k + 2) = 0 := by
  let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
  let IW := hPrimeRestrictTargetResolution M I W
  let IP := hPrimeRestrictTargetResolution M I (f ⁻¹ᵁ U)
  let IT := cohomologyPresheafRestrictTopResolution f M I U V
  let JT := hPrimeRestrictTargetResolution
    ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M)
    IP
    ((f ∣_ U) ⁻¹ᵁ V)
  let φ := cohomologyPresheafRestrictForwardResolutionHom f M I U V
  let b := hPrimeRestrictTargetRepresentative M I W k a
  let bTop := cohomologyPresheafRestrictTopRepresentative f M I U V k a
  have hb' := cohomologyPresheafRestrictTopRepresentative_cocycle
    f M I U V k a ha
  change (bTop ≫ φ.hom.f (k + 1)) ≫
    JT.cocomplex.d (k + 1) (k + 2) = 0
  calc
    (bTop ≫ φ.hom.f (k + 1)) ≫
          JT.cocomplex.d (k + 1) (k + 2) =
        bTop ≫ (φ.hom.f (k + 1) ≫
          JT.cocomplex.d (k + 1) (k + 2)) :=
      Category.assoc _ _ _
    _ = bTop ≫ (IT.cocomplex.d (k + 1) (k + 2) ≫
        φ.hom.f (k + 2)) := by
          exact congrArg (fun q => bTop ≫ q)
            (φ.hom.comm (k + 1) (k + 2))
    _ = (bTop ≫ IT.cocomplex.d (k + 1) (k + 2)) ≫
        φ.hom.f (k + 2) :=
      (Category.assoc _ _ _).symm
    _ = 0 := by rw [hb', zero_comp]

set_option maxHeartbeats 2000000 in
theorem restrictMorphismPreimageSheafIso_scalar
    (f : X ⟶ Y) (M : X.Modules) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V)) :
    (Submission.AffineAcyclicity.topSheafEquiv
      (Scheme.forgetToTop.mapIso
        (morphismRestrictPreimageIso f U V).symm)).functor.map
          ((Submission.sheafCohomologyGlobalScalarRingHom
            ((Scheme.Modules.restrictFunctor
              (f ⁻¹ᵁ (U.ι ''ᵁ V)).ι).obj M)
            ((f ⁻¹ᵁ (U.ι ''ᵁ V)).topIso.inv
              (f.appLE (U.ι ''ᵁ V) (f ⁻¹ᵁ (U.ι ''ᵁ V)) le_rfl
                ((U.ι.appIso V).inv r)))).asHom) ≫
        (restrictMorphismPreimageSheafIso f M U V).hom =
      (restrictMorphismPreimageSheafIso f M U V).hom ≫
        (Submission.sheafCohomologyGlobalScalarRingHom
          ((Scheme.Modules.restrictFunctor ((f ∣_ U) ⁻¹ᵁ V).ι).obj
            ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M))
          (((f ∣_ U) ⁻¹ᵁ V).topIso.inv
            ((f ∣_ U).appLE V ((f ∣_ U) ⁻¹ᵁ V) le_rfl r))).asHom := by
  let W := f ⁻¹ᵁ (U.ι ''ᵁ V)
  let Z := (f ∣_ U) ⁻¹ᵁ V
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let MZ := (Scheme.Modules.restrictFunctor Z.ι).obj MU
  let e := morphismRestrictPreimageIso f U V
  let H := Scheme.forgetToTop.mapIso e.symm
  let tW := W.topIso.inv
    (f.appLE (U.ι ''ᵁ V) W le_rfl ((U.ι.appIso V).inv r))
  let tZ := Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
  let eRestrict :=
    Submission.AffineAcyclicity.restrictIsoTopSheafEquiv e.symm MW
  let eModule := restrictMorphismPreimageIso f M U V
  let eSheaf := (SheafOfModules.toSheaf Z.toScheme.ringCatSheaf).mapIso eModule
  let g₃ := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map
    ((Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom)
  let g₄ := (Submission.sheafCohomologyGlobalScalarRingHom
    (MW.restrict e.hom) (e.hom.appTop tW)).asHom
  let g₄Z := (Submission.sheafCohomologyGlobalScalarRingHom
    (MW.restrict e.hom) tZ).asHom
  let g₅ := (Submission.sheafCohomologyGlobalScalarRingHom MZ tZ).asHom
  have ht : e.hom.appTop tW = tZ :=
    morphismRestrictPreimageIso_appTop_localSection f U V r
  have hRestrict :
      g₄ ≫ eRestrict.hom = eRestrict.hom ≫ g₃ :=
    Submission.ProjectiveSpace.restrictIsoTopSheafEquiv_scalar
      e.symm MW tW
  have hRestrictInv :
      g₃ ≫ eRestrict.inv = eRestrict.inv ≫ g₄ := by
    apply eRestrict.comp_inv_eq.mpr
    calc
      g₃ = eRestrict.inv ≫ eRestrict.hom ≫ g₃ :=
        (eRestrict.inv_hom_id_assoc g₃).symm
      _ = eRestrict.inv ≫ (g₄ ≫ eRestrict.hom) := by
        exact congrArg (fun k => eRestrict.inv ≫ k) hRestrict.symm
      _ = (eRestrict.inv ≫ g₄) ≫ eRestrict.hom :=
        (Category.assoc _ _ _).symm
  have hg₄ : g₄ = g₄Z := by
    dsimp only [g₄, g₄Z]
    rw [ht]
  have hModule :
      g₄Z ≫ eSheaf.hom = eSheaf.hom ≫ g₅ :=
    Submission.ProjectiveSpace.moduleIsoSheaf_scalar eModule tZ
  rw [restrictMorphismPreimageSheafIso_hom]
  calc
    (g₃ ≫ eRestrict.inv) ≫ eSheaf.hom =
        (eRestrict.inv ≫ g₄) ≫ eSheaf.hom := by
          exact congrArg (fun k => k ≫ eSheaf.hom) hRestrictInv
    _ = eRestrict.inv ≫ (g₄Z ≫ eSheaf.hom) := by
      rw [hg₄]
      exact Category.assoc _ _ _
    _ = eRestrict.inv ≫ (eSheaf.hom ≫ g₅) := by
      exact congrArg (fun k => eRestrict.inv ≫ k) hModule
    _ = (eRestrict.inv ≫ eSheaf.hom) ≫ g₅ :=
      (Category.assoc _ _ _).symm

def smulOfModule {R A : Type*} [Semiring R] [AddCommMonoid A]
    (moduleStructure : Module R A) (r : R) (x : A) : A :=
  letI := moduleStructure
  r • x

set_option maxHeartbeats 6000000 in
theorem cohomologyPresheafRestrictAddEquiv_smul_explicit
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V))
    (x : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) :
    cohomologyPresheafRestrictAddEquiv f M n U V
        (smulOfModule
          (cohomologyPresheafModule f M n (U.ι ''ᵁ V))
          ((U.ι.appIso V).inv r) x) =
      smulOfModule
        (cohomologyPresheafModule (f ∣_ U)
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n V)
        r (cohomologyPresheafRestrictAddEquiv f M n U V x) := by
  let D := U.ι ''ᵁ V
  let W := f ⁻¹ᵁ D
  let Z := (f ∣_ U) ⁻¹ᵁ V
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  let MW := (Scheme.Modules.restrictFunctor W.ι).obj M
  let MZ := (Scheme.Modules.restrictFunctor Z.ι).obj MU
  let H := Scheme.forgetToTop.mapIso
    (morphismRestrictPreimageIso f U V).symm
  let s : Γ(Y, D) := (U.ι.appIso V).inv r
  let tW := W.topIso.inv (f.appLE D W le_rfl s)
  let tZ := Z.topIso.inv ((f ∣_ U).appLE V Z le_rfl r)
  let E₀ := hPrimeRestrictAddEquiv M n W
  let Etop := Submission.AffineAcyclicity.topSheafCohomologyAddEquiv
    H MW.sheaf n
  let eMid := restrictMorphismPreimageSheafIso f M U V
  let Emid := Submission.AffineAcyclicity.sheafHCongr eMid n
  let E₁ := hPrimeRestrictAddEquiv MU n Z
  let g₂ := (Submission.sheafCohomologyGlobalScalarRingHom MW tW).asHom
  let g₃ := (Submission.AffineAcyclicity.topSheafEquiv H).functor.map g₂
  let g₅ := (Submission.sheafCohomologyGlobalScalarRingHom MZ tZ).asHom
  letI := cohomologyPresheafModule f M n D
  letI := cohomologyPresheafModule (f ∣_ U) MU n V
  have hE₀ :
      E₀ (s • x) = Sheaf.H.map g₂ n (E₀ x) :=
    hPrimeRestrictAddEquiv_smul f M n D s x
  have hEtop (y : MW.sheaf.H n) :
      Etop (Sheaf.H.map g₂ n y) =
        Sheaf.H.map g₃ n (Etop y) :=
    Submission.AffineAcyclicity.topSheafCohomologyAddEquiv_naturality
      H g₂ n y
  have hEmid (y : ((Submission.AffineAcyclicity.topSheafEquiv H).functor.obj
      MW.sheaf).H n) :
      Emid (Sheaf.H.map g₃ n y) =
        Sheaf.H.map g₅ n (Emid y) :=
    Submission.AffineAcyclicity.sheafHCongr_naturality
      eMid eMid g₃ g₅
        (restrictMorphismPreimageSheafIso_scalar f M U V r) n y
  have hE₁ (y : MU.sheaf.H' n Z) :
      E₁ (r • y) = Sheaf.H.map g₅ n (E₁ y) :=
    hPrimeRestrictAddEquiv_smul (f ∣_ U) MU n V r y
  have hE₁inv (y : MZ.sheaf.H n) :
      E₁.symm (Sheaf.H.map g₅ n y) = r • E₁.symm y := by
    apply E₁.injective
    rw [E₁.apply_symm_apply, hE₁, E₁.apply_symm_apply]
  have hmain :
      cohomologyPresheafRestrictAddEquiv f M n U V (s • x) =
        r • cohomologyPresheafRestrictAddEquiv f M n U V x := by
    calc
      cohomologyPresheafRestrictAddEquiv f M n U V (s • x) =
          E₁.symm (Emid (Etop (E₀ (s • x)))) :=
        cohomologyPresheafRestrictAddEquiv_apply f M n U V (s • x)
      _ = E₁.symm (Emid (Etop (Sheaf.H.map g₂ n (E₀ x)))) := by
        exact congrArg (fun y => E₁.symm (Emid (Etop y))) hE₀
      _ = E₁.symm (Emid (Sheaf.H.map g₃ n (Etop (E₀ x)))) := by
        exact congrArg (fun y => E₁.symm (Emid y)) (hEtop (E₀ x))
      _ = E₁.symm
          (Sheaf.H.map g₅ n (Emid (Etop (E₀ x)))) := by
        exact congrArg E₁.symm (hEmid (Etop (E₀ x)))
      _ = r • E₁.symm (Emid (Etop (E₀ x))) :=
        hE₁inv _
      _ = r • cohomologyPresheafRestrictAddEquiv f M n U V x := by
        exact congrArg (fun y : MU.sheaf.H' n Z => r • y)
          (cohomologyPresheafRestrictAddEquiv_apply f M n U V x).symm
  simpa only [smulOfModule] using hmain

set_option maxHeartbeats 1000000 in
theorem cohomologyPresheafRestrictAddEquiv_smul
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) (r : Γ((U : Scheme), V))
    (x : ((presheafRestrictFunctor U).obj
      (cohomologyPresheaf f M n)).obj (.op V)) :
    letI := cohomologyPresheafModule (f ∣_ U)
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n V
    cohomologyPresheafRestrictAddEquiv f M n U V (r • x) =
      r • cohomologyPresheafRestrictAddEquiv f M n U V x := by
  let x₀ : M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V)) := x
  letI := cohomologyPresheafModule (f ∣_ U)
    ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n V
  change cohomologyPresheafRestrictAddEquiv f M n U V
      (smulOfModule
        (cohomologyPresheafModule f M n (U.ι ''ᵁ V))
        ((U.ι.appIso V).inv r) x₀) =
    smulOfModule
      (cohomologyPresheafModule (f ∣_ U)
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n V)
      r (cohomologyPresheafRestrictAddEquiv f M n U V x₀)
  exact cohomologyPresheafRestrictAddEquiv_smul_explicit
    f M n U V r x₀

noncomputable def cohomologyPresheafRestrictComponentIso
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (V : (U : Scheme).Opens) :
    ((presheafRestrictFunctor U).obj
      (cohomologyPresheaf f M n)).obj (.op V) ≅
        (cohomologyPresheaf (f ∣_ U)
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n).obj
            (.op V) :=
  by
    let φ :
        (forget₂ (ModuleCat Γ((U : Scheme), V)) Ab).obj
            (((presheafRestrictFunctor U).obj
              (cohomologyPresheaf f M n)).obj (.op V)) ≅
          (forget₂ (ModuleCat Γ((U : Scheme), V)) Ab).obj
            ((cohomologyPresheaf (f ∣_ U)
              ((Scheme.Modules.restrictFunctor
                (f ⁻¹ᵁ U).ι).obj M) n).obj (.op V)) := by
      change AddCommGrpCat.of
            (M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V))) ≅
          AddCommGrpCat.of
            (((Scheme.Modules.restrictFunctor
              (f ⁻¹ᵁ U).ι).obj M).sheaf.H' n ((f ∣_ U) ⁻¹ᵁ V))
      exact (cohomologyPresheafRestrictAddEquiv f M n U V).toAddCommGrpIso
    refine ModuleCat.isoMk φ ?_
    intro r
    ext x
    change Γ((U : Scheme), V) at r
    change M.sheaf.H' n (f ⁻¹ᵁ (U.ι ''ᵁ V)) at x
    change smulOfModule
        (cohomologyPresheafModule (f ∣_ U)
          ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n V)
        r (cohomologyPresheafRestrictAddEquiv f M n U V x) =
      cohomologyPresheafRestrictAddEquiv f M n U V
        (smulOfModule
          (cohomologyPresheafModule f M n (U.ι ''ᵁ V))
          ((U.ι.appIso V).inv r) x)
    exact (cohomologyPresheafRestrictAddEquiv_smul_explicit
      f M n U V r x).symm

/-- Restricting a direct image to an open subscheme agrees with taking the
direct image after restricting the source to the inverse-image open. -/
noncomputable def sheafPushforwardRestrictIso
    (f : X ⟶ Y) (U : Y.Opens) :
    TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base ⋙ U.sheafRestrict ≅
      (f ⁻¹ᵁ U).sheafRestrict ⋙
        TopCat.Sheaf.pushforward AddCommGrpCat.{0} (f ∣_ U).base :=
  NatIso.ofComponents (fun F =>
    ObjectProperty.isoMk _ <|
      NatIso.ofComponents (fun V =>
        F.obj.mapIso (eqToIso (congrArg Opposite.op
          (image_morphismRestrict_preimage f U V.unop).symm))) (by
            intro V W k
            change F.obj.map _ ≫ F.obj.map _ =
              F.obj.map _ ≫ F.obj.map _
            rw [← F.obj.map_comp, ← F.obj.map_comp]
            rfl)) (by
      intro F G g
      apply Sheaf.hom_ext
      apply NatTrans.ext
      funext V
      change g.hom.app _ ≫ G.obj.map _ =
        F.obj.map _ ≫ g.hom.app _
      exact (g.hom.naturality _).symm)

noncomputable instance sheafRestrict_additive (U : Y.Opens) :
    (U.sheafRestrict (C := AddCommGrpCat.{0})).Additive := by
  let P := (Opens.grothendieckTopology Y).overPullback
    AddCommGrpCat.{0} U
  let E : Sheaf ((Opens.grothendieckTopology Y).over U)
      AddCommGrpCat.{0} ⥤ Sheaf (Opens.grothendieckTopology U)
        AddCommGrpCat.{0} :=
    U.sheafEquivOver.functor
  letI : P.Additive := P.additive_of_preserves_binary_products
  letI : E.Additive := Functor.additive_of_preserves_binary_products _
  change (P ⋙ E).Additive
  infer_instance

noncomputable instance sheafRestrict_preservesFiniteLimits
    (U : Y.Opens) :
    PreservesFiniteLimits (U.sheafRestrict (C := AddCommGrpCat.{0})) := by
  let P := (Opens.grothendieckTopology Y).overPullback
    AddCommGrpCat.{0} U
  let E : Sheaf ((Opens.grothendieckTopology Y).over U)
      AddCommGrpCat.{0} ⥤ Sheaf (Opens.grothendieckTopology U)
        AddCommGrpCat.{0} :=
    U.sheafEquivOver.functor
  letI : PreservesFiniteLimits P := by infer_instance
  change PreservesFiniteLimits (P ⋙ E)
  exact comp_preservesFiniteLimits P E

noncomputable instance sheafRestrict_preservesFiniteColimits
    (U : Y.Opens) :
    PreservesFiniteColimits (U.sheafRestrict (C := AddCommGrpCat.{0})) := by
  let P := (Opens.grothendieckTopology Y).overPullback
    AddCommGrpCat.{0} U
  let E : Sheaf ((Opens.grothendieckTopology Y).over U)
      AddCommGrpCat.{0} ⥤ Sheaf (Opens.grothendieckTopology U)
        AddCommGrpCat.{0} :=
    U.sheafEquivOver.functor
  letI : PreservesFiniteColimits P := by infer_instance
  change PreservesFiniteColimits (P ⋙ E)
  exact comp_preservesFiniteColimits P E

noncomputable instance sheafRestrict_preservesInjectiveObjects
    (U : Y.Opens) :
    (U.sheafRestrict
      (C := AddCommGrpCat.{0})).PreservesInjectiveObjects := by
  let P := (Opens.grothendieckTopology Y).overPullback
    AddCommGrpCat.{0} U
  let E : Sheaf ((Opens.grothendieckTopology Y).over U)
      AddCommGrpCat.{0} ⥤ Sheaf (Opens.grothendieckTopology U)
        AddCommGrpCat.{0} :=
    U.sheafEquivOver.functor
  letI : (P ⋙ E).PreservesInjectiveObjects :=
    Functor.preservesInjectiveObjects_comp P E
  change (P ⋙ E).PreservesInjectiveObjects
  infer_instance

noncomputable def sheafRestrictInjectiveResolution
    (U : Y.Opens)
    {F : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) :
    InjectiveResolution ((U.sheafRestrict (C := AddCommGrpCat.{0})).obj F) :=
  Submission.Probe.ExtLift.mapInjectiveResolution'
    (U.sheafRestrict (C := AddCommGrpCat.{0})) I

noncomputable def sheafPushforwardRestrictComplexIso
    (f : X ⟶ Y) (U : Y.Opens)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) :
    ((U.sheafRestrict
        (C := AddCommGrpCat.{0})).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj I.cocomplex) ≅
      ((TopCat.Sheaf.pushforward
          AddCommGrpCat.{0} (f ∣_ U).base).mapHomologicalComplex
            (ComplexShape.up ℕ)).obj
          (sheafRestrictInjectiveResolution (f ⁻¹ᵁ U) I).cocomplex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun q => (sheafPushforwardRestrictIso f U).app (I.cocomplex.X q))
    (fun i j _ =>
      ((sheafPushforwardRestrictIso f U).hom.naturality
        (I.cocomplex.d i j)).symm)

noncomputable def additivePresheafRestrictFunctor (U : Y.Opens) :
    TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of Y) ⥤
      TopCat.Presheaf AddCommGrpCat.{0} (TopCat.of (U : Scheme)) :=
  (Functor.whiskeringLeft (U : Scheme).Opensᵒᵖ
    Y.Opensᵒᵖ AddCommGrpCat.{0}).obj U.ι.opensFunctor.op

noncomputable instance additivePresheafRestrictFunctor_additive
    (U : Y.Opens) :
    (additivePresheafRestrictFunctor U).Additive := by
  constructor
  intro X' Y' a b
  rfl

noncomputable instance additivePresheafRestrictFunctor_preservesZeroMorphisms
    (U : Y.Opens) :
    (additivePresheafRestrictFunctor U).PreservesZeroMorphisms where
  map_zero _ _ := rfl

noncomputable instance additivePresheafRestrictFunctor_preservesFiniteLimits
    (U : Y.Opens) :
    PreservesFiniteLimits (additivePresheafRestrictFunctor U) := by
  dsimp only [additivePresheafRestrictFunctor]
  exact
    { preservesFiniteLimits := fun J _ _ =>
        whiskeringLeft_preservesLimitsOfShape J _ }

noncomputable instance additivePresheafRestrictFunctor_preservesFiniteColimits
    (U : Y.Opens) :
    PreservesFiniteColimits (additivePresheafRestrictFunctor U) := by
  dsimp only [additivePresheafRestrictFunctor]
  exact
    { preservesFiniteColimits := fun J _ _ =>
        whiskeringLeft_preservesColimitsOfShape J _ }

noncomputable def pushforwardResolutionPresheafRestrictComplexIso
    (f : X ⟶ Y) (U : Y.Opens)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) :
    ((additivePresheafRestrictFunctor U).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj
        (pushforwardResolutionPresheafCocomplex f.base I) ≅
      pushforwardResolutionPresheafCocomplex
        (f ∣_ U).base
        (sheafRestrictInjectiveResolution (f ⁻¹ᵁ U) I) := by
  exact
    ((sheafToPresheaf (Opens.grothendieckTopology (U : Scheme))
      AddCommGrpCat.{0}).mapHomologicalComplex
        (ComplexShape.up ℕ)).mapIso
          (sheafPushforwardRestrictComplexIso f U I)

noncomputable def pushforwardResolutionPresheafRestrictHomologyIso
    (f : X ⟶ Y) (U : Y.Opens)
    {F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}}
    (I : InjectiveResolution F) (n : ℕ) :
    (additivePresheafRestrictFunctor U).obj
        ((pushforwardResolutionPresheafCocomplex f.base I).homology n) ≅
      (pushforwardResolutionPresheafCocomplex
        (f ∣_ U).base
        (sheafRestrictInjectiveResolution (f ⁻¹ᵁ U) I)).homology n := by
  let R := additivePresheafRestrictFunctor U
  let K := pushforwardResolutionPresheafCocomplex f.base I
  letI : R.PreservesHomology :=
    { preservesKernels := fun _ => by infer_instance
      preservesCokernels := fun _ => by infer_instance }
  let hR : R.PreservesLeftHomologyOf (K.sc n) :=
    Functor.PreservesHomology.preservesLeftHomologyOf R (K.sc n)
  let eR := @ShortComplex.mapHomologyIso
    _ _ _ _ _ _ (K.sc n) R
      (additivePresheafRestrictFunctor_preservesZeroMorphisms U)
      _ _ hR
  exact eR.symm ≪≫
    HomologicalComplex.homologyMapIso
      (pushforwardResolutionPresheafRestrictComplexIso f U I) n

noncomputable def additiveCohomologyPresheafRestrictIso
    (f : X ⟶ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (I : InjectiveResolution F) (U : Y.Opens) (n : ℕ) :
    (additivePresheafRestrictFunctor U).obj
        ((Opens.map f.base).op ⋙ F.cohomologyPresheaf n) ≅
      (Opens.map (f ∣_ U).base).op ⋙
        (((f ⁻¹ᵁ U).sheafRestrict
          (C := AddCommGrpCat.{0})).obj F).cohomologyPresheaf n :=
  (additivePresheafRestrictFunctor U).mapIso
      (injectiveResolutionCohomologyPresheafIso f.base F I n) ≪≫
    pushforwardResolutionPresheafRestrictHomologyIso f U I n ≪≫
    (injectiveResolutionCohomologyPresheafIso
      (f ∣_ U).base
      (((f ⁻¹ᵁ U).sheafRestrict
        (C := AddCommGrpCat.{0})).obj F)
      (sheafRestrictInjectiveResolution (f ⁻¹ᵁ U) I) n).symm

noncomputable def additiveCohomologyPresheafRestrictIso'
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (U : Y.Opens) (n : ℕ) :
    (additivePresheafRestrictFunctor U).obj
        ((Opens.map f.base).op ⋙ M.sheaf.cohomologyPresheaf n) ≅
      (Opens.map (f ∣_ U).base).op ⋙
        ((Scheme.Modules.restrictFunctor
          (f ⁻¹ᵁ U).ι).obj M).sheaf.cohomologyPresheaf n := by
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  let eM :
      ((f ⁻¹ᵁ U).sheafRestrict
        (C := AddCommGrpCat.{0})).obj M.sheaf ≅ MU.sheaf :=
    Submission.AffineAcyclicity.overSheafEquivRestrict (f ⁻¹ᵁ U) M
  exact additiveCohomologyPresheafRestrictIso f M.sheaf I U n ≪≫
    Functor.isoWhiskerLeft (Opens.map (f ∣_ U).base).op
      ((Sheaf.cohomologyPresheafFunctor
        (Opens.grothendieckTopology (f ⁻¹ᵁ U : Scheme)) n).mapIso eM)

noncomputable def rightDerivedSheafPushforwardRestrictIso
    (f : X ⟶ Y) (U : Y.Opens)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0})
    (I : InjectiveResolution F) (n : ℕ) :
    (U.sheafRestrict (C := AddCommGrpCat.{0})).obj
        (((TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base).rightDerived n).obj F) ≅
      ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
        (f ∣_ U).base).rightDerived n).obj
        (((f ⁻¹ᵁ U).sheafRestrict
          (C := AddCommGrpCat.{0})).obj F) := by
  let R := U.sheafRestrict (C := AddCommGrpCat.{0})
  let K := ((TopCat.Sheaf.pushforward
    AddCommGrpCat.{0} f.base).mapHomologicalComplex
      (ComplexShape.up ℕ)).obj I.cocomplex
  let IU := sheafRestrictInjectiveResolution (f ⁻¹ᵁ U) I
  let addP : (TopCat.Sheaf.pushforward
      AddCommGrpCat.{0} f.base).Additive :=
    Submission.ProjectiveMorphisms.sheafPushforward_additive f.base
  let addQ : (TopCat.Sheaf.pushforward
      AddCommGrpCat.{0} (f ∣_ U).base).Additive :=
    Submission.ProjectiveMorphisms.sheafPushforward_additive (f ∣_ U).base
  let finiteLimitsR : PreservesFiniteLimits R := by
    dsimp only [R]
    exact sheafRestrict_preservesFiniteLimits U
  let finiteColimitsR : PreservesFiniteColimits R := by
    dsimp only [R]
    exact sheafRestrict_preservesFiniteColimits U
  let limitsParallelPairR : PreservesLimitsOfShape WalkingParallelPair R :=
    @PreservesFiniteLimits.preservesFiniteLimits
      _ _ _ _ _ finiteLimitsR WalkingParallelPair _ _
  let colimitsParallelPairR : PreservesColimitsOfShape WalkingParallelPair R :=
    @PreservesFiniteColimits.preservesFiniteColimits
      _ _ _ _ _ finiteColimitsR WalkingParallelPair _ _
  let eP := @InjectiveResolution.isoRightDerivedObj
    _ _ _ _ _ _ _ _ I
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} f.base) addP n
  let eQ := @InjectiveResolution.isoRightDerivedObj
    _ _ _ _ _ _ _ _ IU
      (TopCat.Sheaf.pushforward AddCommGrpCat.{0} (f ∣_ U).base) addQ n
  letI : R.Additive := by
    dsimp only [R]
    infer_instance
  let zeroR : R.PreservesZeroMorphisms :=
    { map_zero := fun _ _ => rfl }
  letI : R.PreservesZeroMorphisms := zeroR
  letI : R.PreservesHomology :=
    { preservesKernels := by
        intro _ _ g
        exact limitsParallelPairR.preservesLimit (K := parallelPair g 0)
      preservesCokernels := by
        intro _ _ g
        exact colimitsParallelPairR.preservesColimit (K := parallelPair g 0) }
  let hR : R.PreservesLeftHomologyOf (K.sc n) :=
    Functor.PreservesHomology.preservesLeftHomologyOf R (K.sc n)
  let eR := @ShortComplex.mapHomologyIso
    _ _ _ _ _ _ (K.sc n) R zeroR _ _ hR
  exact R.mapIso eP ≪≫
    eR.symm ≪≫
    HomologicalComplex.homologyMapIso
      (sheafPushforwardRestrictComplexIso f U I) n ≪≫
    eQ.symm

noncomputable def rightDerivedPushforwardRestrictIso
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (I : InjectiveResolution M.sheaf) :
    (U.sheafRestrict (C := AddCommGrpCat.{0})).obj
        (rightDerivedPushforward f M n) ≅
      rightDerivedPushforward (f ∣_ U)
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n := by
  let MU := (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M
  let eM :
      ((f ⁻¹ᵁ U).sheafRestrict
        (C := AddCommGrpCat.{0})).obj M.sheaf ≅ MU.sheaf :=
    Submission.AffineAcyclicity.overSheafEquivRestrict (f ⁻¹ᵁ U) M
  let J := injectiveResolution MU.sheaf
  exact (U.sheafRestrict (C := AddCommGrpCat.{0})).mapIso
      (rightDerivedPushforwardIsoRightDerived f M I n) ≪≫
    rightDerivedSheafPushforwardRestrictIso f U M.sheaf I n ≪≫
    ((TopCat.Sheaf.pushforward AddCommGrpCat.{0}
      (f ∣_ U).base).rightDerived n).mapIso eM ≪≫
    (rightDerivedPushforwardIsoRightDerived
      (f ∣_ U) MU J n).symm

noncomputable def higherDirectImageRestrictAdditiveIso
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ) (U : Y.Opens)
    (I : InjectiveResolution M.sheaf) :
    ((Scheme.Modules.restrictFunctor U.ι).obj (obj f M n)).sheaf ≅
      (obj (f ∣_ U)
        ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n).sheaf :=
  (Submission.AffineAcyclicity.overSheafEquivRestrict
      U (obj f M n)).symm ≪≫
    (U.sheafRestrict (C := AddCommGrpCat.{0})).mapIso
      (forgetIsoRightDerivedPushforward f M n) ≪≫
    rightDerivedPushforwardRestrictIso f M n U I ≪≫
    (forgetIsoRightDerivedPushforward
      (f ∣_ U)
      ((Scheme.Modules.restrictFunctor (f ⁻¹ᵁ U).ι).obj M) n).symm

end Submission.HigherDirectImage
