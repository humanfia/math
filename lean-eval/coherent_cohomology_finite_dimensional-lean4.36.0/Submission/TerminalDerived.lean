import Submission.HigherDirectImageLeray
import Submission.GlobalSectionsNaturality
import Submission.FiniteSections
import Submission.CohomologyScalars
import Mathlib.Topology.Sheaves.Abelian

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open TensorProduct

namespace Submission.HigherDirectImage

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X Y : Scheme.{0}}

namespace SingletonTop

variable {T : TopCat.{0}} [Unique T]
universe u

lemma open_eq_top (U : Opens T) (hU : default ∈ U) : U = ⊤ := by
  ext x
  constructor
  · intro
    trivial
  · intro
    simpa [Subsingleton.elim x default] using hU

noncomputable def topOpenNhds : (OpenNhds (default : T))ᵒᵖ :=
  Opposite.op ⟨⊤, trivial⟩

noncomputable def topOpenNhdsIsTerminal :
    IsTerminal (topOpenNhds (T := T)) :=
  IsTerminal.ofUniqueHom
    (fun U => eqToHom (by
      apply Opposite.unop_injective
      apply Subtype.ext
      exact open_eq_top U.unop.1 U.unop.2))
    (fun _ _ => Subsingleton.elim _ _)

theorem isIso_Γgerm {C : Type u} [Category.{0} C] [HasColimits C]
    (F : T.Presheaf C) :
    IsIso (F.Γgerm default) := by
  change IsIso
    (colimit.ι ((OpenNhds.inclusion default).op ⋙ F)
      (topOpenNhds (T := T)))
  exact IsColimit.isIso_ι_app_of_isTerminal
    (colimit.isColimit ((OpenNhds.inclusion default).op ⋙ F))
    (topOpenNhds (T := T)) topOpenNhdsIsTerminal

noncomputable def sectionsIsoStalk :
    sectionsFunctor T (⊤ : Opens T) ≅
      TopCat.Sheaf.forget AddCommGrpCat T ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat default :=
  NatIso.ofComponents
    (fun F =>
      let h : IsIso
          (((TopCat.Sheaf.forget AddCommGrpCat T).obj F).Γgerm default) :=
        isIso_Γgerm (T := T)
          ((TopCat.Sheaf.forget AddCommGrpCat T).obj F)
      @asIso _ _ _ _
        (((TopCat.Sheaf.forget AddCommGrpCat T).obj F).Γgerm default) h)
    (fun {_ _} f => (TopCat.Presheaf.stalkFunctor_map_germ
      (⊤ : Opens T) default trivial
      ((TopCat.Sheaf.forget AddCommGrpCat T).map f)).symm)

instance sectionsPreservesFiniteColimits :
    PreservesFiniteColimits (sectionsFunctor T (⊤ : Opens T)) :=
  let h : PreservesFiniteColimits
      (TopCat.Sheaf.forget AddCommGrpCat T ⋙
        TopCat.Presheaf.stalkFunctor AddCommGrpCat (default : T)) :=
    PreservesColimits.preservesFiniteColimits _
  @preservesFiniteColimits_of_natIso _ _ _ _ _ _
    (sectionsIsoStalk (T := T)).symm h

end SingletonTop

noncomputable def standardRightDerivedGlobalSectionsIso
    (f : X ⟶ Y) (M : X.Modules) (I : InjectiveResolution M.sheaf)
    (n : ℕ)
    [PreservesFiniteColimits (sectionsFunctor Y.toTopCat (⊤ : Y.Opens))] :
    (((TopCat.Sheaf.pushforward AddCommGrpCat f.base).rightDerived n).obj
      M.sheaf).obj.obj (.op (⊤ : Y.Opens)) ≅
        (sectionsCocomplex X
          ((Opens.map f.base).obj (⊤ : Y.Opens)) I.cocomplex).homology n := by
  let A := TopCat.Sheaf.pushforward AddCommGrpCat f.base
  let K := (A.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex
  let P := sheafToPresheaf (Opens.grothendieckTopology Y) AddCommGrpCat
  let Q := (evaluation (Opens Y)ᵒᵖ AddCommGrpCat).obj
    (Opposite.op (⊤ : Y.Opens))
  let E := sectionsFunctor Y.toTopCat (⊤ : Y.Opens)
  letI : E.Additive := sectionsFunctor_additive Y.toTopCat (⊤ : Y.Opens)
  letI : PreservesFiniteLimits P := by infer_instance
  letI : PreservesFiniteLimits Q := by infer_instance
  letI : PreservesFiniteLimits E := by
    change PreservesFiniteLimits (P ⋙ Q)
    exact comp_preservesFiniteLimits P Q
  let hZero : E.PreservesZeroMorphisms :=
    Functor.preservesZeroMorphisms_of_additive E
  letI : E.PreservesZeroMorphisms := hZero
  letI : E.PreservesHomology :=
    { preservesKernels := fun _ => by infer_instance
      preservesCokernels := fun _ => by infer_instance }
  let hE : E.PreservesLeftHomologyOf (K.sc n) :=
    Functor.PreservesHomology.preservesLeftHomologyOf E (K.sc n)
  exact
    ((sheafToPresheaf (Opens.grothendieckTopology Y)
      AddCommGrpCat).mapIso (I.isoRightDerivedObj A n)).app
        (.op (⊤ : Y.Opens)) ≪≫
      (@ShortComplex.mapHomologyIso _ _ _ _ _ _ (K.sc n) E hZero
        (by infer_instance) (by infer_instance) hE).symm

noncomputable def globalSectionsAddEquivSheafH
    (f : X ⟶ Y) (M : X.Modules) (n : ℕ)
    [PreservesFiniteColimits (sectionsFunctor Y.toTopCat (⊤ : Y.Opens))] :
    (rightDerivedPushforward f M n).obj.obj (.op (⊤ : Y.Opens)) ≃+
      M.sheaf.H n := by
  let I := injectiveResolution M.sheaf
  let e₀ :=
    ((sheafToPresheaf (Opens.grothendieckTopology Y)
      AddCommGrpCat).mapIso
        (rightDerivedPushforwardIsoRightDerived f M I n)).app
          (.op (⊤ : Y.Opens))
  let e₁ := standardRightDerivedGlobalSectionsIso f M I n
  let e₂ := extSectionsCocomplexHomologyIso X.toTopCat M.sheaf I
    ((Opens.map f.base).obj (⊤ : Y.Opens)) n
  have htop :
      (Opens.map f.base).obj (⊤ : Y.Opens) = (⊤ : X.Opens) :=
    Opens.map_top f.base
  let e₃ : M.sheaf.H' n ((Opens.map f.base).obj (⊤ : Y.Opens)) ≃+
      M.sheaf.H n := by
    rw [htop]
    exact Submission.SheafCohomology.hPrimeTopAddEquivH
      M.sheaf n isTerminalTop
  exact e₀.addCommGroupIsoToAddEquiv |>.trans
    e₁.addCommGroupIsoToAddEquiv |>.trans
    e₂.symm.addCommGroupIsoToAddEquiv |>.trans e₃

noncomputable def globalSectionsAddEquivSheafH_Q
    (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) (n : ℕ) :
    (rightDerivedPushforward f M n).obj.obj
        (.op (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) ≃+
      M.sheaf.H n := by
  letI : Unique (Spec (CommRingCat.of ℚ)).toTopCat :=
    inferInstanceAs (Unique (Spec (CommRingCat.of ℚ)))
  letI : PreservesFiniteColimits
      (sectionsFunctor (Spec (CommRingCat.of ℚ)).toTopCat
        (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) :=
    SingletonTop.sectionsPreservesFiniteColimits
  exact globalSectionsAddEquivSheafH f M n

noncomputable def objGlobalSectionsAddEquivSheafH_Q
    (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) (n : ℕ) :
    (obj f M n).val.obj
        (.op (⊤ : (Spec (CommRingCat.of ℚ)).Opens)) ≃+
      M.sheaf.H n :=
  (forgetIsoRightDerivedPushforwardAddEquiv f M n ⊤).trans
    (globalSectionsAddEquivSheafH_Q f M n)

noncomputable def globalSectionsLinearEquivSheafH_Q
    (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) (n : ℕ) :
    letI := Submission.sheafCohomologyModule f M n
    ((moduleSpecΓFunctor (R := CommRingCat.of ℚ)).obj (obj f M n)) ≃ₗ[ℚ]
      M.sheaf.H n := by
  letI := Submission.sheafCohomologyModule f M n
  let P := obj f M n
  letI : Module ℚ
      (P.val.obj (.op (⊤ : (Spec (CommRingCat.of ℚ)).Opens))) :=
    ((moduleSpecΓFunctor (R := CommRingCat.of ℚ)).obj P).isModule
  let e := objGlobalSectionsAddEquivSheafH_Q f M n
  exact e.toLinearEquiv (map_rat_smul e)

theorem finite_sheafH_of_higherDirectImage_isFinitePresentation
    (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) (n : ℕ)
    [(obj f M n).IsFinitePresentation] :
    letI := Submission.sheafCohomologyModule f M n
    Module.Finite ℚ (M.sheaf.H n) := by
  letI := Submission.sheafCohomologyModule f M n
  let P := obj f M n
  letI : Module.Finite ℚ
      ((moduleSpecΓFunctor (R := CommRingCat.of ℚ)).obj P) :=
    Submission.finite_sections_of_coherent_on_spec ℚ P
  exact Module.Finite.equiv
    (globalSectionsLinearEquivSheafH_Q f M n)

theorem finite_rationalized_sheafH_of_higherDirectImage_isFinitePresentation
    (f : X ⟶ Spec (CommRingCat.of ℚ)) (M : X.Modules) (n : ℕ)
    [(obj f M n).IsFinitePresentation] :
    letI := Submission.sheafCohomologyModule f M n
    Module.Finite ℚ (ℚ ⊗[ℤ] M.sheaf.H n) := by
  letI := Submission.sheafCohomologyModule f M n
  letI : Module.Finite ℚ (M.sheaf.H n) :=
    finite_sheafH_of_higherDirectImage_isFinitePresentation f M n
  exact Submission.finite_rationalization _

end

end Submission.HigherDirectImage
