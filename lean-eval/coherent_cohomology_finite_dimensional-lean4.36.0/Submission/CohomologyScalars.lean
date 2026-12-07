import ChallengeDeps

open CategoryTheory AlgebraicGeometry Opposite
open TensorProduct

namespace Submission

set_option backward.isDefEq.respectTransparency.types false

universe w v u

namespace SheafCohomology

open CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] [HasExt.{w} C]

noncomputable def mapEndRingHom
    {D : Type*} [Category D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] (X : C) :
    CategoryTheory.End X →+* CategoryTheory.End (F.obj X) where
  toFun e := End.of (F.map e.asHom)
  map_zero' := by
    ext
    exact F.map_zero X X
  map_one' := by
    ext
    exact F.map_id X
  map_add' f g := by
    ext
    exact F.map_add
  map_mul' f g := by
    ext
    exact F.map_comp g.asHom f.asHom

noncomputable def extPostcompRingHom (X Y : C) (n : ℕ) :
    CategoryTheory.End Y →+* Module.End ℤ (Ext X Y n) where
  toFun f := (Ext.postcomp (Ext.mk₀ f.asHom) X (add_zero n)).toIntLinearMap
  map_zero' := by
    ext x
    change x.comp (Ext.mk₀ (0 : CategoryTheory.End Y).asHom) (add_zero n) = 0
    rw [show (0 : CategoryTheory.End Y).asHom = 0 from rfl, Ext.mk₀_zero, Ext.comp_zero]
  map_one' := by
    ext x
    change x.comp (Ext.mk₀ (1 : CategoryTheory.End Y).asHom) (add_zero n) = x
    rw [End.one_asHom]
    simp
  map_add' f g := by
    ext x
    change x.comp (Ext.mk₀ (f + g).asHom) (add_zero n) =
      x.comp (Ext.mk₀ (End.asHom f)) (add_zero n) +
        x.comp (Ext.mk₀ (End.asHom g)) (add_zero n)
    rw [show (f + g).asHom = f.asHom + g.asHom from rfl, Ext.mk₀_add, Ext.comp_add]
  map_mul' f g := by
    ext x
    simp [CategoryTheory.End.mul_asHom]

noncomputable abbrev moduleOfEndomorphisms
    {R : Type*} [CommRing R] (X Y : C) (n : ℕ)
    (ρ : R →+* CategoryTheory.End Y) :
    Module R (Ext X Y n) :=
  Module.compHom _ ((extPostcompRingHom X Y n).comp ρ)

end SheafCohomology

noncomputable def modulesToSheafRat {X : Scheme.{0}}
    (f : X ⟶ Spec (CommRingCat.of ℚ)) :
    X.Modules ⥤ TopCat.Sheaf (ModuleCat ℚ) X :=
  SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (.op ⊤)
      (Limits.initialOpOfTerminal Limits.isTerminalTop) ⋙
    sheafCompose _ (ModuleCat.restrictScalars
      (((Scheme.ΓSpecIso (CommRingCat.of ℚ)).inv ≫ f.appTop).hom))

noncomputable def modulesToSheafSections (X : Scheme.{0}) :
    X.Modules ⥤ TopCat.Sheaf (ModuleCat Γ(X, ⊤)) X :=
  SheafOfModules.forgetToSheafModuleCat X.ringCatSheaf (.op ⊤)
    (Limits.initialOpOfTerminal Limits.isTerminalTop)

noncomputable def sheafCohomologyGlobalScalarRingHom
    {X : Scheme.{0}} (M : X.Modules) :
    Γ(X, ⊤) →+* CategoryTheory.End M.sheaf :=
  let G := sheafCompose (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat Γ(X, ⊤)) AddCommGrpCat)
  letI : G.Additive :=
    { map_add := by
        intro _ _ f g
        apply (sheafToPresheaf _ _).map_injective
        ext U
        rfl }
  letI : Linear Γ(X, ⊤) (X.Opensᵒᵖ ⥤ ModuleCat Γ(X, ⊤)) :=
    CategoryTheory.functorCategoryLinear
  letI : Linear Γ(X, ⊤) (TopCat.Sheaf (ModuleCat Γ(X, ⊤)) X) :=
    CategoryTheory.Linear.fullSubcategory _
  let N := (modulesToSheafSections X).obj M
  (SheafCohomology.mapEndRingHom G N).comp
    (algebraMap Γ(X, ⊤) (CategoryTheory.End N))

noncomputable abbrev sheafCohomologyGlobalModule
    {X : Scheme.{0}} (M : X.Modules) (n : ℕ) :
    Module Γ(X, ⊤) (M.sheaf.H n) :=
  SheafCohomology.moduleOfEndomorphisms _ _ n
    (sheafCohomologyGlobalScalarRingHom M)

noncomputable abbrev sheafCohomologyGlobalScalarHom
    {X : Scheme.{0}} (M : X.Modules) (r : Γ(X, ⊤)) :
    M.sheaf ⟶ M.sheaf :=
  (sheafCohomologyGlobalScalarRingHom M r).asHom

theorem sheafCohomology_global_smul_eq_map
    {X : Scheme.{0}} (M : X.Modules) (n : ℕ) (r : Γ(X, ⊤))
    (x : M.sheaf.H n) :
    letI := sheafCohomologyGlobalModule M n
    r • x = CategoryTheory.Sheaf.H.map
      (sheafCohomologyGlobalScalarHom M r) n x :=
  rfl

noncomputable def sheafCohomologyScalarRingHom
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) :
    ℚ →+* CategoryTheory.End M.sheaf :=
  let G := sheafCompose (Opens.grothendieckTopology X)
    (forget₂ (ModuleCat ℚ) AddCommGrpCat)
  letI : G.Additive :=
    { map_add := by
        intro _ _ f g
        apply (sheafToPresheaf _ _).map_injective
        ext U
        rfl }
  letI : Linear ℚ (X.Opensᵒᵖ ⥤ ModuleCat ℚ) :=
    CategoryTheory.functorCategoryLinear
  letI : Linear ℚ (TopCat.Sheaf (ModuleCat ℚ) X) :=
    CategoryTheory.Linear.fullSubcategory _
  let N := (modulesToSheafRat f).obj M
  (SheafCohomology.mapEndRingHom G N).comp
    (algebraMap ℚ (CategoryTheory.End N))

noncomputable abbrev sheafCohomologyModule
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) (n : ℕ) :
    Module ℚ (M.sheaf.H n) :=
  SheafCohomology.moduleOfEndomorphisms _ _ n (sheafCohomologyScalarRingHom f M)

noncomputable abbrev sheafCohomologyScalarHom
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) (q : ℚ) :
    M.sheaf ⟶ M.sheaf :=
  (sheafCohomologyScalarRingHom f M q).asHom

theorem sheafCohomology_smul_eq_map
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules)
    (n : ℕ) (q : ℚ) (x : M.sheaf.H n) :
    letI := sheafCohomologyModule f M n
    q • x = CategoryTheory.Sheaf.H.map (sheafCohomologyScalarHom f M q) n x :=
  rfl

noncomputable def rationalizationLinearEquiv
    (V : Type*) [AddCommGroup V] [Module ℚ V] :
    ℚ ⊗[ℤ] V ≃ₗ[ℚ] V :=
  TensorProduct.lidOfCompatibleSMul ℤ ℚ V

theorem finite_rationalization
    (V : Type*) [AddCommGroup V] [Module ℚ V] [Module.Finite ℚ V] :
    Module.Finite ℚ (ℚ ⊗[ℤ] V) :=
  Module.Finite.equiv (rationalizationLinearEquiv V).symm

noncomputable def sheafCohomologyRationalizationLinearEquiv
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) (n : ℕ) :
    letI := sheafCohomologyModule f M n
    ℚ ⊗[ℤ] M.sheaf.H n ≃ₗ[ℚ] M.sheaf.H n := by
  letI := sheafCohomologyModule f M n
  exact rationalizationLinearEquiv _

end Submission
