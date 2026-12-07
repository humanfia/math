import Submission.Probe
import Submission.OpenRestriction
import Mathlib.GroupTheory.FreeGroup.GeneratorEquiv
import Mathlib.LinearAlgebra.Finsupp.Pi

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace Submission

namespace SheafCohomology

open CategoryTheory.Abelian

noncomputable section

universe u

noncomputable def freeUniqueAddEquiv (α : Type*) [Unique α] :
    FreeAbelianGroup α ≃+ ULift ℤ :=
  (FreeAbelianGroup.equivFinsupp α).trans <|
    (Finsupp.uniqueLinearEquiv ℤ ℤ (default : α)).toAddEquiv.trans
      AddEquiv.ulift.symm

noncomputable def terminalFreePresheafIso
    {C : Type*} [Category C] {T : C} (hT : IsTerminal T) :
    yoneda.obj T ⋙ AddCommGrpCat.free ≅
      (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift ℤ)) :=
  NatIso.ofComponents (fun U => by
    letI : Unique (U.unop ⟶ T) :=
      { default := hT.from U.unop
        uniq := fun _ => hT.hom_ext _ _ }
    exact (freeUniqueAddEquiv (U.unop ⟶ T)).toAddCommGrpIso) (by
      intro U V f
      apply AddCommGrpCat.hom_ext
      apply FreeAbelianGroup.lift_ext
      intro x
      letI : Unique (U.unop ⟶ T) :=
        { default := hT.from U.unop
          uniq := fun _ => hT.hom_ext _ _ }
      letI : Unique (V.unop ⟶ T) :=
        { default := hT.from V.unop
          uniq := fun _ => hT.hom_ext _ _ }
      change freeUniqueAddEquiv (V.unop ⟶ T)
          (FreeAbelianGroup.map (fun g => f.unop ≫ g) (FreeAbelianGroup.of x)) =
        freeUniqueAddEquiv (U.unop ⟶ T) (FreeAbelianGroup.of x)
      rw [FreeAbelianGroup.map_of_apply]
      apply ULift.ext
      simp [freeUniqueAddEquiv,
        Subsingleton.elim (default : V.unop ⟶ T) (f.unop ≫ x),
        Subsingleton.elim (default : U.unop ⟶ T) x])

noncomputable def terminalFreeSheafIso
    {C : Type*} [Category C] (J : GrothendieckTopology C)
    [HasWeakSheafify J AddCommGrpCat] {T : C} (hT : IsTerminal T) :
    (presheafToSheaf J AddCommGrpCat).obj
        (yoneda.obj T ⋙ AddCommGrpCat.free) ≅
      (constantSheaf J AddCommGrpCat).obj (AddCommGrpCat.of (ULift ℤ)) :=
  (presheafToSheaf J AddCommGrpCat).mapIso (terminalFreePresheafIso hT)

noncomputable def extPrecompIso
    {C : Type*} [Category C] [Abelian C] [HasExt C]
    {X Y : C} (e : X ≅ Y) (Z : C) (n : ℕ) :
    Ext Y Z n ≃+ Ext X Z n where
  toFun := Ext.precomp (Ext.mk₀ e.hom) Z (zero_add n)
  invFun := Ext.precomp (Ext.mk₀ e.inv) Z (zero_add n)
  left_inv x := by
    change (Ext.mk₀ e.inv).comp ((Ext.mk₀ e.hom).comp x (zero_add n))
      (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc]
    simp
  right_inv x := by
    change (Ext.mk₀ e.hom).comp ((Ext.mk₀ e.inv).comp x (zero_add n))
      (zero_add n) = x
    rw [Ext.mk₀_comp_mk₀_assoc]
    simp
  map_add' := by simp

noncomputable def hPrimeAddEquivOver
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] [HasExt (Sheaf J AddCommGrpCat.{u})]
    (F : Sheaf J AddCommGrpCat.{u}) (n : ℕ) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [HasExt (Sheaf (J.over U) AddCommGrpCat.{u})]
    [PreservesFiniteColimits (J.overPullback AddCommGrpCat.{u} U)]
    [(J.overPullback AddCommGrpCat.{u} U).PreservesInjectiveObjects]
    [HasInjectiveResolution F] :
    F.H' n U ≃+ (F.over U).H n := by
  let R := J.overPullback AddCommGrpCat.{u} U
  letI : R.Additive := R.additive_of_preserves_binary_products
  exact Probe.ExtLift.extAddEquiv
    R
    ((presheafToSheaf J AddCommGrpCat.{u}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free.{u}))
    ((constantSheaf (J.over U) AddCommGrpCat.{u}).obj
      (AddCommGrpCat.of (ULift.{u} ℤ)))
    (fun Y => Probe.hPrimeHomAddEquivOver J Y U)
    (fun a g => Probe.hPrimeHomAddEquivOver_naturality J g U a)
    (injectiveResolution F) n

theorem hPrimeAddEquivOver_naturality
    {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)
    [HasSheafify J AddCommGrpCat.{u}] [HasExt (Sheaf J AddCommGrpCat.{u})]
    {F G : Sheaf J AddCommGrpCat.{u}} [HasInjectiveResolution F]
    [HasInjectiveResolution G] (g : F ⟶ G) (n : ℕ) (U : C)
    [HasSheafify (J.over U) AddCommGrpCat.{u}]
    [HasExt (Sheaf (J.over U) AddCommGrpCat.{u})]
    [PreservesFiniteColimits (J.overPullback AddCommGrpCat.{u} U)]
    [(J.overPullback AddCommGrpCat.{u} U).PreservesInjectiveObjects]
    (x : F.H' n U) :
    hPrimeAddEquivOver J G n U
        (((Sheaf.cohomologyPresheafFunctor J n).map g).app (.op U) x) =
      Sheaf.H.map ((J.overPullback AddCommGrpCat.{u} U).map g) n
        (hPrimeAddEquivOver J F n U x) := by
  let R := J.overPullback AddCommGrpCat.{u} U
  let A := (presheafToSheaf J AddCommGrpCat.{u}).obj
    (yoneda.obj U ⋙ AddCommGrpCat.free.{u})
  let B := (constantSheaf (J.over U) AddCommGrpCat.{u}).obj
    (AddCommGrpCat.of (ULift.{u} ℤ))
  let e := fun Y => Probe.hPrimeHomAddEquivOver J Y U
  let e_naturality := fun {Y Z} (a : A ⟶ Y) (h : Y ⟶ Z) =>
    Probe.hPrimeHomAddEquivOver_naturality J h U a
  letI : R.Additive := R.additive_of_preserves_binary_products
  exact Probe.ExtLift.extAddEquiv_naturality R A B e e_naturality
    (injectiveResolution F) (injectiveResolution G) g
    (Probe.ExtLift.descHom (injectiveResolution F) (injectiveResolution G) g) n x

noncomputable def hPrimeTopAddEquivH
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat] [HasExt (Sheaf J AddCommGrpCat)]
    (F : Sheaf J AddCommGrpCat) (n : ℕ) {T : C} (hT : IsTerminal T) :
    F.H' n T ≃+ F.H n :=
  (extPrecompIso (terminalFreeSheafIso J hT) F n).symm

theorem hPrimeTopAddEquivH_naturality
    {C : Type*} [Category C] {J : GrothendieckTopology C}
    [HasSheafify J AddCommGrpCat] [HasExt (Sheaf J AddCommGrpCat)]
    {F G : Sheaf J AddCommGrpCat} (f : F ⟶ G) (n : ℕ)
    {T : C} (hT : IsTerminal T) (x : F.H' n T) :
    hPrimeTopAddEquivH G n hT
        (((Sheaf.cohomologyPresheafFunctor J n).map f).app (.op T) x) =
      Sheaf.H.map f n (hPrimeTopAddEquivH F n hT x) := by
  change (Ext.mk₀ (terminalFreeSheafIso J hT).inv).comp
      (x.comp (Ext.mk₀ f) (add_zero n)) (zero_add n) =
    ((Ext.mk₀ (terminalFreeSheafIso J hT).inv).comp x (zero_add n)).comp
      (Ext.mk₀ f) (add_zero n)
  exact (Ext.comp_assoc (Ext.mk₀ (terminalFreeSheafIso J hT).inv) x
    (Ext.mk₀ f) (zero_add n) (add_zero n) (by omega)).symm

theorem hPrimeTopAddEquivH_smul
    {X : Scheme.{0}} (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules)
    (n : ℕ) (q : ℚ) (x : M.sheaf.H' n ⊤) :
    letI := sheafCohomologyModule f M n
    hPrimeTopAddEquivH M.sheaf n isTerminalTop
        (((Sheaf.cohomologyPresheafFunctor
          (Opens.grothendieckTopology X) n).map
            (sheafCohomologyScalarHom f M q)).app (.op ⊤) x) =
      q • hPrimeTopAddEquivH M.sheaf n isTerminalTop x := by
  letI := sheafCohomologyModule f M n
  rw [sheafCohomology_smul_eq_map]
  exact hPrimeTopAddEquivH_naturality
    (sheafCohomologyScalarHom f M q) n isTerminalTop x

end

end SheafCohomology

end Submission
