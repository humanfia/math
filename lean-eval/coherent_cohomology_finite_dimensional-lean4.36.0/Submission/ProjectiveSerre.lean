import Submission.ProjectiveSpace
import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
import Mathlib.Topology.Sheaves.LocallySurjective

open CategoryTheory AlgebraicGeometry MonoidalCategory TopologicalSpace Opposite

namespace Submission.ProjectiveSerre

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

/-- The ring underlying `(F ⋙ forget₂ CommRingCat RingCat).obj X` is commutative. -/
noncomputable local instance commRingForgetObj {C : Type*} [Category C]
    (F : C ⥤ CommRingCat) (X : C) :
    CommRing ((F ⋙ forget₂ CommRingCat RingCat).obj X) :=
  inferInstanceAs (CommRing (F.obj X))

universe u

variable {X : Scheme.{u}}

/-- The tensor product of two module sheaves, constructed by sheafifying the pointwise tensor
product of their underlying module presheaves. -/
noncomputable def tensor (M N : X.Modules) : X.Modules :=
  letI : MonoidalCategory X.PresheafOfModules :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.sheaf.obj)
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (M.val ⊗ N.val)

/-- Tensor product of morphisms of module sheaves. -/
noncomputable def tensorHom {M₁ M₂ N₁ N₂ : X.Modules}
    (f : M₁ ⟶ M₂) (g : N₁ ⟶ N₂) :
    tensor M₁ N₁ ⟶ tensor M₂ N₂ :=
  letI : MonoidalCategory X.PresheafOfModules :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.sheaf.obj)
  (PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).map
    (f.val ⊗ₘ g.val)

/-- Tensoring on the right by a fixed module sheaf. -/
noncomputable def tensorRight (N : X.Modules) : X.Modules ⥤ X.Modules where
  obj M := tensor M N
  map f := tensorHom f (𝟙 N)
  map_id M := by
    letI : MonoidalCategory X.PresheafOfModules :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := X.sheaf.obj)
    let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    let idM : M ⟶ M := 𝟙 M
    let idN : N ⟶ N := 𝟙 N
    change L.map (idM.val ⊗ₘ idN.val) =
      𝟙 (L.obj (M.val ⊗ N.val))
    have hM : idM.val = 𝟙 M.val := rfl
    have hN : idN.val = 𝟙 N.val := rfl
    rw [hM, hN, id_tensorHom_id]
    exact L.map_id (M.val ⊗ N.val)
  map_comp f g := by
    letI : MonoidalCategory X.PresheafOfModules :=
      PresheafOfModulesOfCommRing.monoidalCategory (R := X.sheaf.obj)
    let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    let fg := f ≫ g
    let idN : N ⟶ N := 𝟙 N
    change L.map (fg.val ⊗ₘ idN.val) =
      L.map (f.val ⊗ₘ idN.val) ≫
        L.map (g.val ⊗ₘ idN.val)
    have hfg : fg.val = f.val ≫ g.val := rfl
    have hN : idN.val = 𝟙 N.val := rfl
    rw [hfg, hN, ← Functor.map_comp, tensorHom_comp_tensorHom]
    simp

/-- Tensoring a module sheaf by the structure sheaf recovers the original sheaf. -/
noncomputable def tensorUnitRightIso (M : X.Modules) :
    tensor M (SheafOfModules.unit X.ringCatSheaf) ≅ M := by
  letI : MonoidalCategory X.PresheafOfModules :=
    PresheafOfModulesOfCommRing.monoidalCategory (R := X.sheaf.obj)
  let L := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 X.ringCatSheaf.obj)
  letI : IsIso adj.counit := inferInstance
  exact L.mapIso (ρ_ M.val) ≪≫
    (asIso adj.counit).app M

namespace TwistMultiplication

variable (R : Type) [CommRing R] (N : ℕ)

open AlgebraicGeometry.ProjectiveSpectrum

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

local notation "𝒜" => Submission.ProjectiveSpace.homogeneousPieces R N

noncomputable local instance :
    MonoidalCategory
      (Submission.ProjectiveSpace.scheme R N).PresheafOfModules :=
  PresheafOfModulesOfCommRing.monoidalCategory
    (R := (Submission.ProjectiveSpace.scheme R N).sheaf.obj)

/-- Multiplication of homogeneous local fractions as a morphism of module presheaves. -/
noncomputable def twistMulPresheafHom (d e : ℤ) :
    ((Submission.ProjectiveSpace.twist R N d).val ⊗
      (Submission.ProjectiveSpace.twist R N e).val) ⟶
        (Submission.ProjectiveSpace.twist R N (d + e)).val := by
  refine
    { app := fun U =>
        ModuleCat.MonoidalCategory.tensorLift
          (Submission.ProjectiveTwist.sectionsMul 𝒜 d e U)
          ?_ ?_ ?_ ?_
      naturality := ?_ }
  · intro f f' g
    apply Subtype.ext
    funext x
    exact add_mul (f.1 x) (f'.1 x) (g.1 x)
  · intro a f g
    apply Subtype.ext
    funext x
    change (a.1 x).val * f.1 x * g.1 x =
      (a.1 x).val * (f.1 x * g.1 x)
    exact mul_assoc (a.1 x).val (f.1 x) (g.1 x)
  · intro f g g'
    apply Subtype.ext
    funext x
    exact mul_add (f.1 x) (g.1 x) (g'.1 x)
  · intro a f g
    apply Subtype.ext
    funext x
    change f.1 x * ((a.1 x).val * g.1 x) =
      (a.1 x).val * (f.1 x * g.1 x)
    ac_rfl
  · intro U V i
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro f g
    change
      Submission.ProjectiveTwist.sectionsMul 𝒜 d e V
          ((Submission.ProjectiveSpace.twist R N d).val.map i f)
          ((Submission.ProjectiveSpace.twist R N e).val.map i g) =
        (Submission.ProjectiveSpace.twist R N (d + e)).val.map i
          (Submission.ProjectiveTwist.sectionsMul 𝒜 d e U f g)
    apply Subtype.ext
    rfl

/-- On a standard projective chart, twist sections are a free rank-one module. -/
noncomputable def sectionsTrivializeIso (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R) (hq : q ∈ 𝒜 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen 𝒜 q) :
    ModuleCat.of
        (((Proj.structureSheaf 𝒜).obj ⋙
          forget₂ CommRingCat RingCat).obj (op U))
        (Submission.ProjectiveTwist.Sections 𝒜 d (op U)) ≅
      ModuleCat.of
        (((Proj.structureSheaf 𝒜).obj ⋙
          forget₂ CommRingCat RingCat).obj (op U))
        ((Proj.structureSheaf 𝒜).obj.obj (op U)) :=
  LinearEquiv.toModuleIso <|
    (Submission.ProjectiveTwist.trivializeLinearEquiv 𝒜 d q hq hU).trans
      (Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜 (op U))

/-- Multiplication identifies the tensor product of two twists on a standard chart with
the twist of the sum. -/
noncomputable def sectionsMulIso (d e : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R) (hq : q ∈ 𝒜 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen 𝒜 q) :
    ModuleCat.of
        (((Proj.structureSheaf 𝒜).obj ⋙
          forget₂ CommRingCat RingCat).obj (op U))
        (Submission.ProjectiveTwist.Sections 𝒜 d (op U)) ⊗
      ModuleCat.of
        (((Proj.structureSheaf 𝒜).obj ⋙
          forget₂ CommRingCat RingCat).obj (op U))
        (Submission.ProjectiveTwist.Sections 𝒜 e (op U)) ≅
      ModuleCat.of
        (((Proj.structureSheaf 𝒜).obj ⋙
          forget₂ CommRingCat RingCat).obj (op U))
        (Submission.ProjectiveTwist.Sections 𝒜 (d + e) (op U)) :=
  (sectionsTrivializeIso R N d q hq hU ⊗ᵢ
      sectionsTrivializeIso R N e q hq hU) ≪≫
    ρ_ (ModuleCat.of
      (((Proj.structureSheaf 𝒜).obj ⋙
        forget₂ CommRingCat RingCat).obj (op U))
      ((Proj.structureSheaf 𝒜).obj.obj (op U))) ≪≫
    (sectionsTrivializeIso R N (d + e) q hq hU).symm

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma generatorValue_eq_unit_zpow (d : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen 𝒜 q) (x : U) :
    Submission.ProjectiveTwist.generatorValue 𝒜 d q hU x =
      let qx :
          x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
        ⟨q, hU x.2⟩
      (((IsLocalization.map_units
        (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) qx).unit ^ d :
          (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)ˣ) :
        Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) := by
  let qx : x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨q, hU x.2⟩
  let u :=
    (IsLocalization.map_units
      (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) qx).unit
  change Localization.mk (qx ^ d.toNat).1 (qx ^ (-d).toNat) =
    ((u ^ d :
        (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)ˣ) :
        Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
  cases d with
  | ofNat n =>
      have hpos : (Int.ofNat n).toNat = n := rfl
      have hneg : (-Int.ofNat n).toNat = 0 :=
        Int.toNat_of_nonpos (neg_nonpos.mpr (Int.natCast_nonneg n))
      rw [hpos, hneg]
      change Localization.mk (qx ^ n).1 (qx ^ 0) =
        (↑(u ^ (n : ℤ)) :
          Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
      simp only [pow_zero, Localization.mk_eq_mk',
        IsLocalization.mk'_one]
      simp [u, qx, IsUnit.unit_spec]
  | negSucc n =>
      simp only [Int.toNat_negSucc, pow_zero, Int.neg_negSucc,
        Int.toNat_natCast, Localization.mk_eq_mk', zpow_negSucc]
      apply (u ^ (n + 1)).isUnit.mul_right_cancel
      have hu :
          (↑(u ^ (n + 1)) :
              Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) =
            IsLocalization.mk'
              (M := x.1.asHomogeneousIdeal.toIdeal.primeCompl)
              (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
              (qx ^ (n + 1)).1 1 := by
        simp [u, qx, IsUnit.unit_spec, IsLocalization.mk'_one]
      rw [hu]
      calc
        _ = 1 :=
          IsLocalization.mk'_mul_mk'_eq_one
            (S := Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl)
            (1 : x.1.asHomogeneousIdeal.toIdeal.primeCompl)
            (qx ^ (n + 1))
        _ = _ := by
          rw [← hu]
          exact (Units.inv_mul (u ^ (n + 1))).symm

lemma generatorValue_mul (d e : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen 𝒜 q) (x : U) :
    Submission.ProjectiveTwist.generatorValue 𝒜 d q hU x *
        Submission.ProjectiveTwist.generatorValue 𝒜 e q hU x =
      Submission.ProjectiveTwist.generatorValue 𝒜 (d + e) q hU x := by
  rw [generatorValue_eq_unit_zpow R N d q hU x,
    generatorValue_eq_unit_zpow R N e q hU x,
    generatorValue_eq_unit_zpow R N (d + e) q hU x]
  let qx : x.1.asHomogeneousIdeal.toIdeal.primeCompl :=
    ⟨q, hU x.2⟩
  let u :=
    (IsLocalization.map_units
      (Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) qx).unit
  change (↑(u ^ d) : Localization x.1.asHomogeneousIdeal.toIdeal.primeCompl) *
      ↑(u ^ e) = ↑(u ^ (d + e))
  rw [← Units.val_mul, ← zpow_add]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
lemma sectionsMulIso_hom_tmul (d e : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R) (hq : q ∈ 𝒜 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen 𝒜 q)
    (f : Submission.ProjectiveTwist.Sections 𝒜 d (op U))
    (g : Submission.ProjectiveTwist.Sections 𝒜 e (op U)) :
    (sectionsMulIso R N d e q hq hU).hom (f ⊗ₜ g) =
      Submission.ProjectiveTwist.sectionsMul 𝒜 d e (op U) f g := by
  let ED := sectionsTrivializeIso R N d q hq hU
  let EE := sectionsTrivializeIso R N e q hq hU
  let EDE := sectionsTrivializeIso R N (d + e) q hq hU
  apply (ConcreteCategory.bijective_of_isIso
    EDE.hom).injective
  simp only [sectionsMulIso, Iso.trans_hom,
    ConcreteCategory.comp_apply, tensorIso_hom]
  change EDE.hom
      (EDE.inv
        ((ρ_ (ModuleCat.of
          (((Proj.structureSheaf 𝒜).obj ⋙
            forget₂ CommRingCat RingCat).obj (op U))
          ((Proj.structureSheaf 𝒜).obj.obj (op U)))).hom
          ((ED.hom ⊗ₘ EE.hom) (f ⊗ₜ g)))) =
    EDE.hom (Submission.ProjectiveTwist.sectionsMul 𝒜 d e (op U) f g)
  rw [EDE.inv_hom_id_apply,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  have hρ :
      (ρ_ (ModuleCat.of
        (((Proj.structureSheaf 𝒜).obj ⋙
          forget₂ CommRingCat RingCat).obj (op U))
        ((Proj.structureSheaf 𝒜).obj.obj (op U)))).hom
          (ED.hom f ⊗ₜ EE.hom g) =
        EE.hom g • ED.hom f :=
    ModuleCat.MonoidalCategory.rightUnitor_hom_apply _ _
  calc
    _ = EE.hom g • ED.hom f := hρ
    _ = EDE.hom
        (Submission.ProjectiveTwist.sectionsMul 𝒜 d e (op U) f g) := by
      change
        Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜 (op U)
              (Submission.ProjectiveTwist.trivializeLinearEquiv
                𝒜 e q hq hU g) *
            Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜 (op U)
              (Submission.ProjectiveTwist.trivializeLinearEquiv
                𝒜 d q hq hU f) =
          Submission.ProjectiveTwist.zeroSectionsLinearEquiv 𝒜 (op U)
            (Submission.ProjectiveTwist.trivializeLinearEquiv
              𝒜 (d + e) q hq hU
              (Submission.ProjectiveTwist.sectionsMul 𝒜 d e (op U) f g))
      apply Proj.ext
      funext x
      change
        Submission.ProjectiveTwist.zeroLift 𝒜
              ((Submission.ProjectiveTwist.trivializeLinearEquiv
                𝒜 e q hq hU) g) x *
            Submission.ProjectiveTwist.zeroLift 𝒜
              ((Submission.ProjectiveTwist.trivializeLinearEquiv
                𝒜 d q hq hU) f) x =
          Submission.ProjectiveTwist.zeroLift 𝒜
            ((Submission.ProjectiveTwist.trivializeLinearEquiv
              𝒜 (d + e) q hq hU)
              (Submission.ProjectiveTwist.sectionsMul
                𝒜 d e (op U) f g)) x
      apply HomogeneousLocalization.val_injective
        x.1.asHomogeneousIdeal.toIdeal.primeCompl
      rw [HomogeneousLocalization.val_mul,
        Submission.ProjectiveTwist.zeroLift_val,
        Submission.ProjectiveTwist.zeroLift_val,
        Submission.ProjectiveTwist.zeroLift_val]
      have he :
          ((Submission.ProjectiveTwist.trivializeLinearEquiv
            𝒜 e q hq hU) g).1 x =
            g.1 x *
              Submission.ProjectiveTwist.generatorValue 𝒜 (-e) q hU x := by
        change ((Submission.ProjectiveTwist.trivializeToZero
          𝒜 e q hq hU).toFun g).1 x = _
        exact Submission.ProjectiveTwist.trivializeToZero_apply
          𝒜 e q hq hU g x
      have hd :
          ((Submission.ProjectiveTwist.trivializeLinearEquiv
            𝒜 d q hq hU) f).1 x =
            f.1 x *
              Submission.ProjectiveTwist.generatorValue 𝒜 (-d) q hU x := by
        change ((Submission.ProjectiveTwist.trivializeToZero
          𝒜 d q hq hU).toFun f).1 x = _
        exact Submission.ProjectiveTwist.trivializeToZero_apply
          𝒜 d q hq hU f x
      have hde :
          ((Submission.ProjectiveTwist.trivializeLinearEquiv
            𝒜 (d + e) q hq hU)
              (Submission.ProjectiveTwist.sectionsMul
                𝒜 d e (op U) f g)).1 x =
            (f.1 x * g.1 x) *
              Submission.ProjectiveTwist.generatorValue
                𝒜 (-(d + e)) q hU x := by
        change ((Submission.ProjectiveTwist.trivializeToZero
          𝒜 (d + e) q hq hU).toFun
            (Submission.ProjectiveTwist.sectionsMul
              𝒜 d e (op U) f g)).1 x = _
        rw [Submission.ProjectiveTwist.trivializeToZero_apply,
          Submission.ProjectiveTwist.sectionsMul_apply]
      rw [he, hd, hde]
      have hneg : -d + -e = -(d + e) := by omega
      rw [← hneg, ← generatorValue_mul R N (-d) (-e) q hU x]
      ring

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma twistMulPresheafHom_app_eq (d e : ℤ)
    (q : MvPolynomial (Fin (N + 1)) R) (hq : q ∈ 𝒜 1)
    {U : Opens (Submission.ProjectiveSpace.scheme R N)}
    (hU : U ≤ Proj.basicOpen 𝒜 q) :
    (twistMulPresheafHom R N d e).app (op U) =
      (sectionsMulIso R N d e q hq hU).hom := by
  apply ModuleCat.MonoidalCategory.tensor_ext
  intro f g
  change
    Submission.ProjectiveTwist.sectionsMul 𝒜 d e (op U) f g =
      (sectionsMulIso R N d e q hq hU).hom (f ⊗ₜ g)
  exact (sectionsMulIso_hom_tmul R N d e q hq hU f g).symm

/-- Multiplication of twists after sheafification. -/
noncomputable def twistMul (d e : ℤ) :
    tensor (Submission.ProjectiveSpace.twist R N d)
        (Submission.ProjectiveSpace.twist R N e) ⟶
      Submission.ProjectiveSpace.twist R N (d + e) := by
  let L := PresheafOfModules.sheafification
    (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
  exact L.map (twistMulPresheafHom R N d e) ≫
    adj.counit.app (Submission.ProjectiveSpace.twist R N (d + e))

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma sheafificationUnit_comp_twistMul_val (d e : ℤ) :
    (PresheafOfModules.sheafificationAdjunction
      (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)).unit.app
        ((Submission.ProjectiveSpace.twist R N d).val ⊗
          (Submission.ProjectiveSpace.twist R N e).val) ≫
      (twistMul R N d e).val =
        twistMulPresheafHom R N d e := by
  let L := PresheafOfModules.sheafification
    (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction
    (𝟙 (Submission.ProjectiveSpace.scheme R N).ringCatSheaf.obj)
  change adj.unit.app _ ≫
      (L.map (twistMulPresheafHom R N d e)).val ≫
        (adj.counit.app
          (Submission.ProjectiveSpace.twist R N (d + e))).val =
    twistMulPresheafHom R N d e
  let P :=
    ((Submission.ProjectiveSpace.twist R N d).val ⊗
      (Submission.ProjectiveSpace.twist R N e).val)
  let Q := Submission.ProjectiveSpace.twist R N (d + e)
  let raw := twistMulPresheafHom R N d e
  have hnat :
      adj.unit.app P ≫ (L.map raw).val =
        raw ≫ adj.unit.app Q.val :=
    (adj.unit.naturality raw).symm
  have htri :
      adj.unit.app Q.val ≫ (adj.counit.app Q).val = 𝟙 Q.val :=
    adj.right_triangle_components Q
  calc
    (adj.unit.app P ≫ (L.map raw).val) ≫ (adj.counit.app Q).val =
        (raw ≫ adj.unit.app Q.val) ≫ (adj.counit.app Q).val :=
      congrArg (fun z => z ≫ (adj.counit.app Q).val) hnat
    _ = raw ≫ (adj.unit.app Q.val ≫ (adj.counit.app Q).val) :=
      Category.assoc _ _ _
    _ = raw ≫ 𝟙 Q.val := by rw [htri]
    _ = raw := Category.comp_id _

end TwistMultiplication

end

end Submission.ProjectiveSerre
