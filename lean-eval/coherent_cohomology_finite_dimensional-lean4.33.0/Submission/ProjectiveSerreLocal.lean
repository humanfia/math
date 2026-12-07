import Submission.ProjectiveSerre
import Mathlib.CategoryTheory.Monoidal.Preadditive
import Mathlib.Topology.Sheaves.LocallySurjective

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  TopologicalSpace Opposite

namespace Submission.ProjectiveSerre.TwistMultiplication

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

noncomputable local instance :
    MonoidalCategory
      (Submission.ProjectiveSpace.scheme R N).PresheafOfModules :=
  PresheafOfModules.monoidalCategory
    (R := (Submission.ProjectiveSpace.scheme R N).sheaf.obj)

local instance
    (U : Opens (Submission.ProjectiveSpace.scheme R N)) :
    CommRing
      ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj (op U)) :=
  by
    change CommRing
      (((ProjectiveSpectrum.Proj.structureSheaf
        (Submission.ProjectiveSpace.homogeneousPieces R N)).obj).obj (op U))
    infer_instance

noncomputable local instance
    (U : Opens (Submission.ProjectiveSpace.scheme R N)) :
    MonoidalCategoryStruct
      (ModuleCat
        ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj (op U))) :=
  ModuleCat.MonoidalCategory.instMonoidalCategoryStruct

noncomputable local instance
    (U : Opens (Submission.ProjectiveSpace.scheme R N)) :
    MonoidalCategory
      (ModuleCat
        ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj (op U))) :=
  ModuleCat.monoidalCategory

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistMul_app_surjective_of_le (d e : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q) :
    Function.Surjective
      ((twistMulPresheafHom R N d e).app (op U)) := by
  intro t
  let E := sectionsMulIso R N d e q hq hU
  refine ⟨E.inv t, ?_⟩
  rw [twistMulPresheafHom_app_eq R N d e q hq hU]
  exact E.inv_hom_id_apply t

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
lemma twistMul_app_injective_of_le (d e : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q) :
    Function.Injective
      ((twistMulPresheafHom R N d e).app (op U)) := by
  let E := sectionsMulIso R N d e q hq hU
  intro s t h
  apply (ConcreteCategory.bijective_of_isIso E.hom).injective
  rw [← twistMulPresheafHom_app_eq R N d e q hq hU]
  exact h

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistMul_localPreimage (d e : ℤ)
    (U : Opens (Submission.ProjectiveSpace.scheme R N))
    (t : (Submission.ProjectiveSpace.twist R N (d + e)).val.obj (op U))
    (x : Submission.ProjectiveSpace.scheme R N) (hx : x ∈ U) :
    ∃ (V : Opens (Submission.ProjectiveSpace.scheme R N)) (hVU : V ≤ U),
      (∃ s,
        (twistMulPresheafHom R N d e).app (op V) s =
          ((Submission.ProjectiveSpace.twist R N (d + e)).val.map
            (homOfLE hVU).op) t) ∧ x ∈ V := by
  have hxTop :
      x ∈ ⨆ i, Submission.ProjectiveSpace.standardOpen R N i := by
    rw [Submission.ProjectiveSpace.iSup_standardOpen]
    trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxTop
  let V := U ⊓ Submission.ProjectiveSpace.standardOpen R N i
  have hVU : V ≤ U := inf_le_left
  have hVstd :
      V ≤ Submission.ProjectiveSpace.standardOpen R N i := inf_le_right
  have hxV : x ∈ V := ⟨hx, hxi⟩
  let tV :=
    ((Submission.ProjectiveSpace.twist R N (d + e)).val.map
      (homOfLE hVU).op) t
  obtain ⟨s, hs⟩ := twistMul_app_surjective_of_le R N d e
    (Submission.ProjectiveSpace.coordinate R N i)
    (Submission.ProjectiveSpace.coordinate_mem R N i) hVstd tV
  exact ⟨V, hVU, ⟨s, hs⟩, hxV⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistMulPresheafHom_isLocallySurjective (d e : ℤ) :
    PresheafOfModules.IsLocallySurjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N))
      (twistMulPresheafHom R N d e) := by
  let T :=
    (PresheafOfModules.toPresheaf
      (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj).map
        (twistMulPresheafHom R N d e)
  change TopCat.Presheaf.IsLocallySurjective T
  rw [TopCat.Presheaf.isLocallySurjective_iff T]
  exact twistMul_localPreimage R N d e

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem twistMulPresheafHom_isLocallyInjective (d e : ℤ) :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N))
      (twistMulPresheafHom R N d e) := by
  let F :=
    ((Submission.ProjectiveSpace.twist R N d).val ⊗
      (Submission.ProjectiveSpace.twist R N e).val)
  let G := (Submission.ProjectiveSpace.twist R N (d + e)).val
  let T :=
    (PresheafOfModules.toPresheaf
      (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj).map
        (twistMulPresheafHom R N d e)
  change Presheaf.IsLocallyInjective
    (Opens.grothendieckTopology
      (Submission.ProjectiveSpace.scheme R N)) T
  constructor
  intro U s t h x hx
  have hxTop :
      x ∈ ⨆ i, Submission.ProjectiveSpace.standardOpen R N i := by
    rw [Submission.ProjectiveSpace.iSup_standardOpen]
    trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxTop
  let V := U.unop ⊓ Submission.ProjectiveSpace.standardOpen R N i
  have hVU : V ≤ U.unop := inf_le_left
  have hVstd :
      V ≤ Submission.ProjectiveSpace.standardOpen R N i := inf_le_right
  have hxV : x ∈ V := ⟨hx, hxi⟩
  let k := (homOfLE hVU).op
  refine ⟨V, homOfLE hVU, ?_, hxV⟩
  apply twistMul_app_injective_of_le R N d e
    (Submission.ProjectiveSpace.coordinate R N i)
    (Submission.ProjectiveSpace.coordinate_mem R N i) hVstd
  have hRaw :
      (twistMulPresheafHom R N d e).app U s =
        (twistMulPresheafHom R N d e).app U t := by
    exact h
  have hs :
      (twistMulPresheafHom R N d e).app (op V) (F.map k s) =
        G.map k ((twistMulPresheafHom R N d e).app U s) :=
    CategoryTheory.congr_fun
      ((twistMulPresheafHom R N d e).naturality k) s
  have ht :
      (twistMulPresheafHom R N d e).app (op V) (F.map k t) =
        G.map k ((twistMulPresheafHom R N d e).app U t) :=
    CategoryTheory.congr_fun
      ((twistMulPresheafHom R N d e).naturality k) t
  calc
    (twistMulPresheafHom R N d e).app (op V) (F.map k s) =
        G.map k ((twistMulPresheafHom R N d e).app U s) := hs
    _ = G.map k ((twistMulPresheafHom R N d e).app U t) := by
      exact congrArg (fun z => G.map k z) hRaw
    _ = (twistMulPresheafHom R N d e).app (op V) (F.map k t) :=
      ht.symm

noncomputable def twistMulInv (d e : ℤ) :
    Submission.ProjectiveSpace.twist R N (d + e) ⟶
      tensor (Submission.ProjectiveSpace.twist R N d)
        (Submission.ProjectiveSpace.twist R N e) := by
  let J := Opens.grothendieckTopology
    (Submission.ProjectiveSpace.scheme R N)
  let P :=
    ((Submission.ProjectiveSpace.twist R N d).val ⊗
      (Submission.ProjectiveSpace.twist R N e).val)
  let L :=
    tensor (Submission.ProjectiveSpace.twist R N d)
      (Submission.ProjectiveSpace.twist R N e)
  let Q := Submission.ProjectiveSpace.twist R N (d + e)
  let raw := twistMulPresheafHom R N d e
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
  letI : PresheafOfModules.IsLocallySurjective J raw :=
    twistMulPresheafHom_isLocallySurjective R N d e
  letI : PresheafOfModules.IsLocallyInjective J raw :=
    twistMulPresheafHom_isLocallyInjective R N d e
  let gval : Q.val ⟶ L.val :=
    (PresheafOfModules.homEquivOfIsLocallyBijective
      (J := J) (f := raw) (N := L.val) L.isSheaf).symm
        (adj.unit.app P)
  exact (SheafOfModules.fullyFaithfulForget _).homEquiv.symm gval

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
lemma twistMulPresheafHom_comp_twistMulInv_val (d e : ℤ) :
    twistMulPresheafHom R N d e ≫ (twistMulInv R N d e).val =
      (PresheafOfModules.sheafificationAdjunction
        (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)).unit.app
          ((Submission.ProjectiveSpace.twist R N d).val ⊗
            (Submission.ProjectiveSpace.twist R N e).val) := by
  let J := Opens.grothendieckTopology
    (Submission.ProjectiveSpace.scheme R N)
  let P :=
    ((Submission.ProjectiveSpace.twist R N d).val ⊗
      (Submission.ProjectiveSpace.twist R N e).val)
  let L :=
    tensor (Submission.ProjectiveSpace.twist R N d)
      (Submission.ProjectiveSpace.twist R N e)
  let raw := twistMulPresheafHom R N d e
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
  letI : PresheafOfModules.IsLocallySurjective J raw :=
    twistMulPresheafHom_isLocallySurjective R N d e
  letI : PresheafOfModules.IsLocallyInjective J raw :=
    twistMulPresheafHom_isLocallyInjective R N d e
  change raw ≫
      ((PresheafOfModules.homEquivOfIsLocallyBijective
        (J := J) (f := raw) (N := L.val) L.isSheaf).symm
          (adj.unit.app P)) =
    adj.unit.app P
  exact (PresheafOfModules.homEquivOfIsLocallyBijective
    (J := J) (f := raw) (N := L.val) L.isSheaf).apply_symm_apply _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2000000 in
noncomputable def twistMulIso (d e : ℤ) :
    tensor (Submission.ProjectiveSpace.twist R N d)
        (Submission.ProjectiveSpace.twist R N e) ≅
      Submission.ProjectiveSpace.twist R N (d + e) where
  hom := twistMul R N d e
  inv := twistMulInv R N d e
  hom_inv_id := by
    let P :=
      ((Submission.ProjectiveSpace.twist R N d).val ⊗
        (Submission.ProjectiveSpace.twist R N e).val)
    let L :=
      tensor (Submission.ProjectiveSpace.twist R N d)
        (Submission.ProjectiveSpace.twist R N e)
    let adj := PresheafOfModules.sheafificationAdjunction
      (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
    apply (adj.homEquiv P L).injective
    change adj.unit.app P ≫
        ((twistMul R N d e).val ≫ (twistMulInv R N d e).val) =
      adj.unit.app P ≫ 𝟙 L.val
    calc
      adj.unit.app P ≫
          ((twistMul R N d e).val ≫ (twistMulInv R N d e).val) =
          (adj.unit.app P ≫ (twistMul R N d e).val) ≫
            (twistMulInv R N d e).val :=
        (Category.assoc _ _ _).symm
      _ = twistMulPresheafHom R N d e ≫
            (twistMulInv R N d e).val := by
        rw [sheafificationUnit_comp_twistMul_val R N d e]
      _ = adj.unit.app P :=
        twistMulPresheafHom_comp_twistMulInv_val R N d e
      _ = adj.unit.app P ≫ 𝟙 L.val := (Category.comp_id _).symm
  inv_hom_id := by
    let J := Opens.grothendieckTopology
      (Submission.ProjectiveSpace.scheme R N)
    let P :=
      ((Submission.ProjectiveSpace.twist R N d).val ⊗
        (Submission.ProjectiveSpace.twist R N e).val)
    let L :=
      tensor (Submission.ProjectiveSpace.twist R N d)
        (Submission.ProjectiveSpace.twist R N e)
    let Q := Submission.ProjectiveSpace.twist R N (d + e)
    let raw := twistMulPresheafHom R N d e
    let adj := PresheafOfModules.sheafificationAdjunction
      (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
    letI : PresheafOfModules.IsLocallySurjective J raw :=
      twistMulPresheafHom_isLocallySurjective R N d e
    letI : PresheafOfModules.IsLocallyInjective J raw :=
      twistMulPresheafHom_isLocallyInjective R N d e
    let E := PresheafOfModules.homEquivOfIsLocallyBijective
      (J := J) (f := raw) (N := Q.val) Q.isSheaf
    apply SheafOfModules.hom_ext
    apply E.injective
    change raw ≫
        ((twistMulInv R N d e).val ≫ (twistMul R N d e).val) =
      raw ≫ 𝟙 Q.val
    calc
      raw ≫
          ((twistMulInv R N d e).val ≫ (twistMul R N d e).val) =
          (raw ≫ (twistMulInv R N d e).val) ≫
            (twistMul R N d e).val :=
        (Category.assoc _ _ _).symm
      _ = adj.unit.app P ≫ (twistMul R N d e).val := by
        rw [twistMulPresheafHom_comp_twistMulInv_val R N d e]
      _ = raw := sheafificationUnit_comp_twistMul_val R N d e
      _ = raw ≫ 𝟙 Q.val := (Category.comp_id _).symm

noncomputable instance twistMul_isIso (d e : ℤ) :
    IsIso (twistMul R N d e) :=
  (twistMulIso R N d e).isIso_hom

/-- The twist `O(d)` is invertible, with inverse `O(-d)`. -/
noncomputable def twistTensorInverseIso (d : ℤ) :
    tensor (Submission.ProjectiveSpace.twist R N d)
        (Submission.ProjectiveSpace.twist R N (-d)) ≅
      SheafOfModules.unit
        (Submission.ProjectiveSpace.scheme R N).ringCatSheaf :=
  twistMulIso R N d (-d) ≪≫
    eqToIso (congrArg (Submission.ProjectiveSpace.twist R N)
      (add_neg_cancel d)) ≪≫
    (Submission.ProjectiveTwist.zeroSheafIso
      (Submission.ProjectiveSpace.homogeneousPieces R N))

/-- On a standard chart, tensoring arbitrary module sections by `O(d)` is the identity. -/
private lemma tensorRightTrivialization_naturality
    {C : Type*} [Category C] [MonoidalCategory C]
    {M P T : C} (f : M ⟶ P) (e : T ≅ 𝟙_ C) :
    (f ⊗ₘ 𝟙 T) ≫ ((Iso.refl P ⊗ᵢ e) ≪≫ ρ_ P).hom =
      ((Iso.refl M ⊗ᵢ e) ≪≫ ρ_ M).hom ≫ f := by
  simp only [Iso.trans_hom, tensorIso_hom, Iso.refl_hom,
    MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_id,
    MonoidalCategory.id_whiskerRight, Category.id_comp, Category.comp_id]
  rw [← whisker_exchange_assoc, rightUnitor_naturality, Category.assoc]

private lemma moduleIso_hom_injective
    {S : Type*} [Ring S] {M P : ModuleCat S} (e : M ≅ P) :
    Function.Injective e.hom.hom.toFun := by
  intro x y h
  have hx := congrArg (fun k : M ⟶ M => k.hom.toFun x) e.hom_inv_id
  have hy := congrArg (fun k : M ⟶ M => k.hom.toFun y) e.hom_inv_id
  change e.inv.hom.toFun (e.hom.hom.toFun x) = x at hx
  change e.inv.hom.toFun (e.hom.hom.toFun y) = y at hy
  exact hx.symm.trans ((congrArg e.inv.hom.toFun h).trans hy)

noncomputable def sectionsTrivializeSchemeIso
    (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q) :
    (Submission.ProjectiveSpace.twist R N d).val.obj (op U) ≅
      ModuleCat.of
        ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj (op U))
        ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj (op U)) := by
  change
    ModuleCat.of
        (((ProjectiveSpectrum.Proj.structureSheaf
          (Submission.ProjectiveSpace.homogeneousPieces R N)).obj ⋙
            forget₂ CommRingCat RingCat).obj (op U))
        (Submission.ProjectiveTwist.Sections
          (Submission.ProjectiveSpace.homogeneousPieces R N) d (op U)) ≅
      ModuleCat.of
        (((ProjectiveSpectrum.Proj.structureSheaf
          (Submission.ProjectiveSpace.homogeneousPieces R N)).obj ⋙
            forget₂ CommRingCat RingCat).obj (op U))
        ((ProjectiveSpectrum.Proj.structureSheaf
          (Submission.ProjectiveSpace.homogeneousPieces R N)).obj.obj (op U))
  exact sectionsTrivializeIso R N d q hq hU

noncomputable def moduleTwistIso
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (A : ModuleCat
      ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj (op U)))
    (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q) :
    A ⊗ (Submission.ProjectiveSpace.twist R N d).val.obj (op U) ≅ A :=
  (Iso.refl _ ⊗ᵢ sectionsTrivializeSchemeIso R N d q hq hU) ≪≫ ρ_ _

lemma moduleTwistIso_naturality
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    {A B : ModuleCat
      ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj (op U))}
    (f : A ⟶ B) (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q) :
    (f ⊗ₘ
        𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))) ≫
        (moduleTwistIso R N B d q hq hU).hom =
      (moduleTwistIso R N A d q hq hU).hom ≫ f := by
  exact tensorRightTrivialization_naturality f
    (sectionsTrivializeSchemeIso R N d q hq hU)

lemma moduleTwistIso_hom_tmul
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (A : ModuleCat
      ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj (op U)))
    (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (a : A)
    (t : (Submission.ProjectiveSpace.twist R N d).val.obj (op U)) :
    (moduleTwistIso R N A d q hq hU).hom (a ⊗ₜ t) =
      (ρ_ A).hom
        (a ⊗ₜ (sectionsTrivializeSchemeIso R N d q hq hU).hom t) := by
  change (ρ_ A).hom
      ((𝟙 A ⊗ₘ (sectionsTrivializeSchemeIso R N d q hq hU).hom) (a ⊗ₜ t)) =
    _
  apply congrArg (ρ_ A).hom.hom.toFun
  exact ModuleCat.MonoidalCategory.tensorHom_tmul _ _ _ _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma sectionsTrivializeSchemeIso_restriction
    (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U V : Opens (Submission.ProjectiveSpace.scheme R N)}
    (k : V ⟶ U)
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (hV : V ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (t : (Submission.ProjectiveSpace.twist R N d).val.obj (op U)) :
    (sectionsTrivializeSchemeIso R N d q hq hV).hom
        ((Submission.ProjectiveSpace.twist R N d).val.map k.op t) =
      (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.map k.op
        ((sectionsTrivializeSchemeIso R N d q hq hU).hom t) := by
  change
    Submission.ProjectiveTwist.zeroSectionsLinearEquiv
          (Submission.ProjectiveSpace.homogeneousPieces R N) (op V)
        (Submission.ProjectiveTwist.trivializeLinearEquiv
          (Submission.ProjectiveSpace.homogeneousPieces R N)
          d q hq hV
          (Submission.ProjectiveTwist.restriction
            (Submission.ProjectiveSpace.homogeneousPieces R N)
            d k.op t)) =
      (ProjectiveSpectrum.Proj.structureSheaf
        (Submission.ProjectiveSpace.homogeneousPieces R N)).obj.map k.op
        (Submission.ProjectiveTwist.zeroSectionsLinearEquiv
          (Submission.ProjectiveSpace.homogeneousPieces R N) (op U)
          (Submission.ProjectiveTwist.trivializeLinearEquiv
            (Submission.ProjectiveSpace.homogeneousPieces R N)
            d q hq hU t))
  rw [Submission.ProjectiveTwist.trivializeLinearEquiv_restriction]
  exact Submission.ProjectiveTwist.zeroSectionsLinearEquiv_restriction
    (Submission.ProjectiveSpace.homogeneousPieces R N) k _

noncomputable def tensorPresheafObj
    (M : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules)
    (d : ℤ) :
    (Submission.ProjectiveSpace.scheme R N).PresheafOfModules :=
  M ⊗ (Submission.ProjectiveSpace.twist R N d).val

noncomputable def tensorPresheafHom
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P) (d : ℤ) :
    tensorPresheafObj R N M d ⟶ tensorPresheafObj R N P d :=
  f ⊗ₘ 𝟙 _

lemma tensorPresheafHom_app_injective_of_le
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P) (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (hf : Function.Injective (f.app (op U)).hom.toFun) :
    Function.Injective ((tensorPresheafHom R N f d).app (op U)).hom.toFun := by
  let EM := moduleTwistIso R N (M.obj (op U)) d q hq hU
  let EP := moduleTwistIso R N (P.obj (op U)) d q hq hU
  intro x y hxy
  apply moduleIso_hom_injective EM
  apply hf
  have hnat := moduleTwistIso_naturality R N (f.app (op U)) d q hq hU
  have hx := congrArg (fun k => k.hom.toFun x) hnat
  have hy := congrArg (fun k => k.hom.toFun y) hnat
  have hEP :
      EP.hom.hom.toFun
          ((tensorPresheafHom R N f d).app (op U) x) =
        EP.hom.hom.toFun
          ((tensorPresheafHom R N f d).app (op U) y) :=
    congrArg EP.hom.hom.toFun hxy
  exact hx.symm.trans (hEP.trans hy)

lemma tensorPresheafHom_app_surjective_of_le
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P) (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (hf : Function.Surjective (f.app (op U)).hom.toFun) :
    Function.Surjective ((tensorPresheafHom R N f d).app (op U)).hom.toFun := by
  let EM := moduleTwistIso R N (M.obj (op U)) d q hq hU
  let EP := moduleTwistIso R N (P.obj (op U)) d q hq hU
  intro y
  obtain ⟨x, hx⟩ := hf (EP.hom y)
  refine ⟨EM.inv x, ?_⟩
  apply moduleIso_hom_injective EP
  have hnat := moduleTwistIso_naturality R N (f.app (op U)) d q hq hU
  have hz := congrArg (fun k => k.hom.toFun (EM.inv x)) hnat
  change
    EP.hom.hom.toFun
        (((tensorPresheafHom R N f d).app (op U)).hom.toFun
          (EM.inv.hom.toFun x)) =
      (f.app (op U)).hom.toFun
        (EM.hom.hom.toFun (EM.inv.hom.toFun x)) at hz
  have hEM : EM.hom.hom.toFun (EM.inv.hom.toFun x) = x :=
    EM.inv_hom_id_apply x
  rw [hEM] at hz
  exact hz.trans hx

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma moduleTwistIso_restriction
    (M : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules)
    (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U V : Opens (Submission.ProjectiveSpace.scheme R N)}
    (k : V ⟶ U)
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (hV : V ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q)
    (s : (M ⊗ (Submission.ProjectiveSpace.twist R N d).val).obj (op U)) :
    (moduleTwistIso R N (M.obj (op V)) d q hq hV).hom
        ((M ⊗ (Submission.ProjectiveSpace.twist R N d).val).map k.op s) =
      M.map k.op ((moduleTwistIso R N (M.obj (op U)) d q hq hU).hom s) := by
  induction s using TensorProduct.induction_on with
  | zero =>
      simp only [map_zero]
  | tmul m t =>
      have hmap :
          (M ⊗ (Submission.ProjectiveSpace.twist R N d).val).map k.op
              (m ⊗ₜ t) =
            M.map k.op m ⊗ₜ
              (Submission.ProjectiveSpace.twist R N d).val.map k.op t := by
        exact PresheafOfModules.Monoidal.tensorObj_map_tmul k.op m t
      rw [hmap]
      change
        (sectionsTrivializeSchemeIso R N d q hq hV).hom
              ((Submission.ProjectiveSpace.twist R N d).val.map k.op t) •
            M.map k.op m =
          M.map k.op
            ((sectionsTrivializeSchemeIso R N d q hq hU).hom t • m)
      rw [M.map_smul,
        sectionsTrivializeSchemeIso_restriction R N d q hq k hU hV t]
  | add x y hx hy =>
      simp only [map_add, hx, hy]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorPresheafHom_isLocallyInjective
    {M P : (Submission.ProjectiveSpace.scheme R N).PresheafOfModules}
    (f : M ⟶ P)
    [PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N)) f]
    (d : ℤ) :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N))
      (tensorPresheafHom R N f d) := by
  let X := Submission.ProjectiveSpace.scheme R N
  let J := Opens.grothendieckTopology X
  let A := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let source := M ⊗ (Submission.ProjectiveSpace.twist R N d).val
  let target := P ⊗ (Submission.ProjectiveSpace.twist R N d).val
  constructor
  intro U s t h x hx
  have hxTop : x ∈ ⨆ i, Submission.ProjectiveSpace.standardOpen R N i := by
    rw [Submission.ProjectiveSpace.iSup_standardOpen]
    trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxTop
  let V := U.unop ⊓ Submission.ProjectiveSpace.standardOpen R N i
  let j : V ⟶ U.unop := homOfLE inf_le_left
  have hVstd : V ≤ Submission.ProjectiveSpace.standardOpen R N i :=
    inf_le_right
  have hxV : x ∈ V := ⟨hx, hxi⟩
  let EM := moduleTwistIso R N (M.obj (op V)) d
    (Submission.ProjectiveSpace.coordinate R N i)
    (Submission.ProjectiveSpace.coordinate_mem R N i) hVstd
  let EP := moduleTwistIso R N (P.obj (op V)) d
    (Submission.ProjectiveSpace.coordinate R N i)
    (Submission.ProjectiveSpace.coordinate_mem R N i) hVstd
  let sV := source.map j.op s
  let tV := source.map j.op t
  have hV :
      (tensorPresheafHom R N f d).app (op V) sV =
        (tensorPresheafHom R N f d).app (op V) tV := by
    calc
      _ = target.map j.op ((tensorPresheafHom R N f d).app U s) :=
        CategoryTheory.congr_fun
          ((tensorPresheafHom R N f d).naturality j.op) s
      _ = target.map j.op ((tensorPresheafHom R N f d).app U t) := by
        exact congrArg (fun z => target.map j.op z) h
      _ = _ := (CategoryTheory.congr_fun
        ((tensorPresheafHom R N f d).naturality j.op) t).symm
  have hsections : f.app (op V) (EM.hom sV) = f.app (op V) (EM.hom tV) := by
    have hnat := moduleTwistIso_naturality R N (f.app (op V)) d
      (Submission.ProjectiveSpace.coordinate R N i)
      (Submission.ProjectiveSpace.coordinate_mem R N i) hVstd
    have hs := congrArg (fun k => k.hom.toFun sV) hnat
    have ht := congrArg (fun k => k.hom.toFun tV) hnat
    exact hs.symm.trans ((congrArg EP.hom.hom.toFun hV).trans ht)
  obtain ⟨W, l, hW, hxW⟩ :=
    (Presheaf.equalizerSieve_mem J (A.map f)
      (EM.hom sV) (EM.hom tV) hsections)
      x hxV
  let EW := moduleTwistIso R N (M.obj (op W)) d
    (Submission.ProjectiveSpace.coordinate R N i)
    (Submission.ProjectiveSpace.coordinate_mem R N i)
    (le_trans (leOfHom l) hVstd)
  have htensorW : source.map l.op sV = source.map l.op tV := by
    apply moduleIso_hom_injective EW
    have hsW := moduleTwistIso_restriction R N M d
      (Submission.ProjectiveSpace.coordinate R N i)
      (Submission.ProjectiveSpace.coordinate_mem R N i) l hVstd
      (le_trans (leOfHom l) hVstd) sV
    have htW := moduleTwistIso_restriction R N M d
      (Submission.ProjectiveSpace.coordinate R N i)
      (Submission.ProjectiveSpace.coordinate_mem R N i) l hVstd
      (le_trans (leOfHom l) hVstd) tV
    change M.map l.op (EM.hom sV) = M.map l.op (EM.hom tV) at hW
    exact hsW.trans (hW.trans htW.symm)
  refine ⟨W, l ≫ j, ?_, hxW⟩
  change (A.obj source).map (l ≫ j).op s =
    (A.obj source).map (l ≫ j).op t
  change
    (A.obj source).map l.op ((A.obj source).map j.op s) =
      (A.obj source).map l.op ((A.obj source).map j.op t) at htensorW
  simpa only [op_comp, Functor.map_comp_apply] using htensorW

noncomputable def moduleSectionsTwistIso
    (M : (Submission.ProjectiveSpace.scheme R N).Modules) (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q) :
    M.val.obj (op U) ⊗
        (Submission.ProjectiveSpace.twist R N d).val.obj (op U) ≅
      M.val.obj (op U) :=
  moduleTwistIso R N (M.val.obj (op U)) d q hq hU

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma moduleSectionsTwistIso_naturality
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q) :
    (f.val.app (op U) ⊗ₘ
        𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))) ≫
        (moduleSectionsTwistIso R N P d q hq hU).hom =
      (moduleSectionsTwistIso R N M d q hq hU).hom ≫
        f.val.app (op U) := by
  exact tensorRightTrivialization_naturality
    (f.val.app (op U)) (sectionsTrivializeIso R N d q hq hU)

lemma tensorHom_app_injective_of_le
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) [Mono f] (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    (hq : q ∈ Submission.ProjectiveSpace.homogeneousPieces R N 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen
      (Submission.ProjectiveSpace.homogeneousPieces R N) q) :
    Function.Injective
      (f.val.app (op U) ⊗ₘ
        𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))) := by
  let F := AlgebraicGeometry.Scheme.Modules.toPresheafOfModules
    (Submission.ProjectiveSpace.scheme R N)
  letI : Mono (F.map f) := Functor.map_mono F f
  have hf : Function.Injective (f.val.app (op U)).hom.toFun := by
    apply (ModuleCat.mono_iff_injective _).mp
    change Mono ((F.map f).app (op U))
    infer_instance
  let EM := moduleSectionsTwistIso R N M d q hq hU
  let EP := moduleSectionsTwistIso R N P d q hq hU
  intro x y hxy
  change
    (f.val.app (op U) ⊗ₘ
      𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))).hom.toFun x =
      (f.val.app (op U) ⊗ₘ
        𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))).hom.toFun y at hxy
  apply moduleIso_hom_injective EM
  apply hf
  have hnat :=
    moduleSectionsTwistIso_naturality R N f d q hq hU
  have hx := congrArg
    (fun k => k.hom.toFun x) hnat
  have hy := congrArg
    (fun k => k.hom.toFun y) hnat
  have hEP :
      EP.hom.hom.toFun
          ((f.val.app (op U) ⊗ₘ
            𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))).hom.toFun x) =
        EP.hom.hom.toFun
          ((f.val.app (op U) ⊗ₘ
            𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))).hom.toFun y) :=
    congrArg EP.hom.hom.toFun hxy
  change
    EP.hom.hom.toFun
        ((f.val.app (op U) ⊗ₘ
          𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))).hom.toFun x) =
      (f.val.app (op U)).hom.toFun (EM.hom.hom.toFun x) at hx
  change
    EP.hom.hom.toFun
        ((f.val.app (op U) ⊗ₘ
          𝟙 ((Submission.ProjectiveSpace.twist R N d).val.obj (op U))).hom.toFun y) =
      (f.val.app (op U)).hom.toFun (EM.hom.hom.toFun y) at hy
  exact hx.symm.trans (hEP.trans hy)

noncomputable def tensorRightPresheafHom
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) (d : ℤ) :
    (M.val ⊗ (Submission.ProjectiveSpace.twist R N d).val) ⟶
      (P.val ⊗ (Submission.ProjectiveSpace.twist R N d).val) :=
  f.val ⊗ₘ 𝟙 _

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorRightPresheafHom_isLocallyInjective
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) [Mono f] (d : ℤ) :
    PresheafOfModules.IsLocallyInjective
      (Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N))
      (tensorRightPresheafHom R N f d) := by
  let F :=
    M.val ⊗ (Submission.ProjectiveSpace.twist R N d).val
  let G :=
    P.val ⊗ (Submission.ProjectiveSpace.twist R N d).val
  let T :=
    (PresheafOfModules.toPresheaf
      (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj).map
        (tensorRightPresheafHom R N f d)
  change Presheaf.IsLocallyInjective
    (Opens.grothendieckTopology
      (Submission.ProjectiveSpace.scheme R N)) T
  constructor
  intro U s t h x hx
  have hxTop :
      x ∈ ⨆ i, Submission.ProjectiveSpace.standardOpen R N i := by
    rw [Submission.ProjectiveSpace.iSup_standardOpen]
    trivial
  obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp hxTop
  let V := U.unop ⊓ Submission.ProjectiveSpace.standardOpen R N i
  have hVU : V ≤ U.unop := inf_le_left
  have hVstd :
      V ≤ Submission.ProjectiveSpace.standardOpen R N i := inf_le_right
  have hxV : x ∈ V := ⟨hx, hxi⟩
  let k := (homOfLE hVU).op
  refine ⟨V, homOfLE hVU, ?_, hxV⟩
  apply tensorHom_app_injective_of_le R N f d
    (Submission.ProjectiveSpace.coordinate R N i)
    (Submission.ProjectiveSpace.coordinate_mem R N i) hVstd
  have hRaw :
      (tensorRightPresheafHom R N f d).app U s =
        (tensorRightPresheafHom R N f d).app U t := h
  have hs :
      (tensorRightPresheafHom R N f d).app (op V) (F.map k s) =
        G.map k ((tensorRightPresheafHom R N f d).app U s) :=
    CategoryTheory.congr_fun
      ((tensorRightPresheafHom R N f d).naturality k) s
  have ht :
      (tensorRightPresheafHom R N f d).app (op V) (F.map k t) =
        G.map k ((tensorRightPresheafHom R N f d).app U t) :=
    CategoryTheory.congr_fun
      ((tensorRightPresheafHom R N f d).naturality k) t
  calc
    (tensorRightPresheafHom R N f d).app (op V) (F.map k s) =
        G.map k ((tensorRightPresheafHom R N f d).app U s) := hs
    _ = G.map k ((tensorRightPresheafHom R N f d).app U t) := by
      exact congrArg (fun z => G.map k z) hRaw
    _ = (tensorRightPresheafHom R N f d).app (op V) (F.map k t) :=
      ht.symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
theorem tensorHom_mono
    {M P : (Submission.ProjectiveSpace.scheme R N).Modules}
    (f : M ⟶ P) [Mono f] (d : ℤ) :
    Mono (tensorHom f (𝟙 (Submission.ProjectiveSpace.twist R N d))) := by
  let X := Submission.ProjectiveSpace.scheme R N
  let J := Opens.grothendieckTopology X
  let raw := tensorRightPresheafHom R N f d
  let source :=
    M.val ⊗ (Submission.ProjectiveSpace.twist R N d).val
  let target :=
    P.val ⊗ (Submission.ProjectiveSpace.twist R N d).val
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)
  let h := tensorHom f (𝟙 (Submission.ProjectiveSpace.twist R N d))
  let ηs := adj.unit.app source
  let ηt := adj.unit.app target
  let A := PresheafOfModules.toPresheaf X.ringCatSheaf.obj
  let rawA := A.map raw
  let ηsA := A.map ηs
  let ηtA := A.map ηt
  let hA := A.map h.val
  letI : PresheafOfModules.IsLocallyInjective J raw :=
    tensorRightPresheafHom_isLocallyInjective R N f d
  letI : Presheaf.IsLocallyInjective J rawA := by
    change Presheaf.IsLocallyInjective J (A.map raw)
    infer_instance
  letI : Presheaf.IsLocallyInjective J ηtA := by
    change Presheaf.IsLocallyInjective J
      (CategoryTheory.toSheafify J target.presheaf)
    infer_instance
  letI : Presheaf.IsLocallyInjective J (rawA ≫ ηtA) := inferInstance
  have hfacModules : ηs ≫ h.val = raw ≫ ηt := by
    exact (adj.unit.naturality raw).symm
  have hfac : ηsA ≫ hA = rawA ≫ ηtA := by
    change A.map ηs ≫ A.map h.val = A.map raw ≫ A.map ηt
    rw [← A.map_comp, ← A.map_comp, hfacModules]
  letI : Presheaf.IsLocallyInjective J (ηsA ≫ hA) := by
    rw [hfac]
    infer_instance
  letI : Presheaf.IsLocallySurjective J ηsA := by
    change Presheaf.IsLocallySurjective J
      (CategoryTheory.toSheafify J source.presheaf)
    infer_instance
  letI : Presheaf.IsLocallyInjective J hA :=
    Presheaf.isLocallyInjective_of_isLocallyInjective_of_isLocallySurjective
      J ηsA hA
  let S := SheafOfModules.toSheaf X.ringCatSheaf
  let hS := S.map h
  letI : Sheaf.IsLocallyInjective hS := by
    change Presheaf.IsLocallyInjective J
      ((sheafToPresheaf J AddCommGrpCat).map hS)
    change Presheaf.IsLocallyInjective J
      ((PresheafOfModules.toPresheaf X.ringCatSheaf.obj).map h.val)
    infer_instance
  letI : Mono hS := Sheaf.mono_of_isLocallyInjective hS
  exact S.mono_of_mono_map inferInstance

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem moduleToSheaf_map_epi {X : Scheme.{0}} {M P : X.Modules}
    (f : M ⟶ P) [Epi f] :
    Epi ((SheafOfModules.toSheaf.{0} X.ringCatSheaf).map f) := by
  let J := Opens.grothendieckTopology X
  let R' := X.ringCatSheaf
  let p := Abelian.factorThruImage f.val
  let i := Abelian.image.ι f.val
  have hfac : p ≫ i = f.val := Abelian.image.fac f.val
  let L := PresheafOfModules.sheafification (𝟙 R'.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 R'.obj)
  have hLf : L.map f.val =
      adj.counit.app M ≫ f ≫ inv (adj.counit.app P) := by
    rw [← cancel_mono (adj.counit.app P)]
    calc
      L.map f.val ≫ adj.counit.app P = adj.counit.app M ≫ f :=
        adj.counit_naturality f
      _ = (adj.counit.app M ≫ f ≫ inv (adj.counit.app P)) ≫
          adj.counit.app P := by simp
  haveI : Epi (L.map f.val) := by
    rw [hLf]
    apply epi_comp
  haveI : Epi (L.map i) := epi_of_epi_fac (by
    rw [← L.map_comp, hfac])
  have hmono : Mono
      ((SheafOfModules.toSheaf.{0} R').map (L.map i)) := by
    change Mono ((presheafToSheaf J AddCommGrpCat).map
      ((PresheafOfModules.toPresheaf R'.obj).map i))
    infer_instance
  letI : Mono (L.map i) :=
    (SheafOfModules.toSheaf.{0} R').mono_of_mono_map hmono
  letI : IsIso (L.map i) := Balanced.isIso_of_mono_of_epi _
  apply (Sheaf.isLocallySurjective_iff_epi'
    AddCommGrpCat
    ((SheafOfModules.toSheaf.{0} R').map f)).1
  change Presheaf.IsLocallySurjective J
    ((PresheafOfModules.toPresheaf R'.obj).map f.val)
  rw [← hfac, Functor.map_comp]
  letI : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R'.obj).map p) := by
    apply Presheaf.isLocallySurjective_of_surjective
    intro U
    exact PresheafOfModules.surjective_of_epi p U
  letI : Presheaf.IsLocallySurjective J
      ((PresheafOfModules.toPresheaf R'.obj).map i) := by
    apply (Presheaf.isLocallySurjective_presheafToSheaf_map_iff J _).1
    change Sheaf.IsLocallySurjective
      ((SheafOfModules.toSheaf.{0} R').map (L.map i))
    infer_instance
  infer_instance

noncomputable instance moduleToSheaf_preservesEpimorphisms (X : Scheme.{0}) :
    (SheafOfModules.toSheaf.{0} X.ringCatSheaf).PreservesEpimorphisms where
  preserves f hf := @moduleToSheaf_map_epi X _ _ f hf

noncomputable instance moduleToSheaf_preservesHomology (X : Scheme.{0}) :
    (SheafOfModules.toSheaf.{0} X.ringCatSheaf).PreservesHomology := by
  let F := SheafOfModules.toSheaf.{0} X.ringCatSheaf
  letI : F.Additive := {}
  letI : F.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive F
  letI : F.PreservesEpimorphisms :=
    moduleToSheaf_preservesEpimorphisms X
  letI : PreservesFiniteLimits F := by
    dsimp [F]
    infer_instance
  exact Functor.preservesHomology_of_preservesEpis_and_kernels F

set_option maxHeartbeats 1000000 in
noncomputable instance tensorRight_additive (d : ℤ) :
    (tensorRight (Submission.ProjectiveSpace.twist R N d)).Additive where
  map_add {M P} f g := by
    letI : MonoidalCategory
        (Submission.ProjectiveSpace.scheme R N).PresheafOfModules :=
      PresheafOfModules.monoidalCategory
        (R := (Submission.ProjectiveSpace.scheme R N).sheaf.obj)
    let L := PresheafOfModules.sheafification
      (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
    let t := Submission.ProjectiveSpace.twist R N d
    let idt : t ⟶ t := 𝟙 t
    change L.map ((f + g).val ⊗ₘ idt.val) =
      L.map (f.val ⊗ₘ idt.val) +
        L.map (g.val ⊗ₘ idt.val)
    have htensor :
        (f + g).val ⊗ₘ idt.val =
          f.val ⊗ₘ idt.val + g.val ⊗ₘ idt.val := by
      ext U : 1
      let V := U.unop
      letI : CommRing
          ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj
            (op V)) :=
        inferInstance
      letI : MonoidalCategoryStruct
          (ModuleCat
            ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj
              (op V))) :=
        ModuleCat.MonoidalCategory.instMonoidalCategoryStruct
      letI : MonoidalCategory
          (ModuleCat
            ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj
              (op V))) :=
        ModuleCat.monoidalCategory
      letI : MonoidalPreadditive
          (ModuleCat
            ((Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj.obj
              (op V))) :=
        ModuleCat.instMonoidalPreadditive
      change (f.val.app (op V) + g.val.app (op V)) ⊗ₘ
          𝟙 (t.val.obj (op V)) =
        f.val.app (op V) ⊗ₘ 𝟙 (t.val.obj (op V)) +
          g.val.app (op V) ⊗ₘ 𝟙 (t.val.obj (op V))
      exact CategoryTheory.MonoidalPreadditive.add_tensor _ _ _
    have hL (a b : M.val ⊗ t.val ⟶ P.val ⊗ t.val) :
        L.map (a + b) = L.map a + L.map b := by
      let S := SheafOfModules.toSheaf
        (Submission.ProjectiveSpace.scheme R N).ringCatSheaf
      let A := PresheafOfModules.toPresheaf
        (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj
      let J := Opens.grothendieckTopology
        (Submission.ProjectiveSpace.scheme R N)
      let Q := presheafToSheaf J AddCommGrpCat
      letI : S.Additive := {}
      letI : A.Additive := {}
      letI : Q.Additive := inferInstance
      apply S.map_injective
      change Q.map (A.map (a + b)) =
        Q.map (A.map a) + Q.map (A.map b)
      rw [A.map_add, Q.map_add]
    calc
      L.map ((f + g).val ⊗ₘ idt.val) =
          L.map (f.val ⊗ₘ idt.val + g.val ⊗ₘ idt.val) :=
        congrArg L.map htensor
      _ = L.map (f.val ⊗ₘ idt.val) +
          L.map (g.val ⊗ₘ idt.val) := hL _ _

noncomputable instance tensorRight_preservesMonomorphisms (d : ℤ) :
    (tensorRight
      (Submission.ProjectiveSpace.twist R N d)).PreservesMonomorphisms where
  preserves f _ := tensorHom_mono R N f d

end

end Submission.ProjectiveSerre.TwistMultiplication
