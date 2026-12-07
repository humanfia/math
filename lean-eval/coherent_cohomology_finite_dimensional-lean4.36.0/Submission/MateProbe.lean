import Submission.ProjectiveProjectionFormulaLocal
import Submission.ModuleBeckChevalley
import Submission.RightMateLinkProbe
import Mathlib.CategoryTheory.Adjunction.Mates

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Submission.MateProbe

noncomputable section

variable (R : Type) [CommRing R] (N : ℕ)
variable {X : Scheme.{0}}
variable (i : X ⟶ Submission.ProjectiveSpace.scheme R N)
variable (d : ℤ) (j : Fin (N + 1))

private abbrev U := Submission.ProjectiveSpace.standardOpen R N j
private abbrev P := i ⁻¹ᵁ U R N j
private abbrev f :
    (P R N i j : Scheme) ⟶ (U R N j : Scheme) :=
  Submission.ProjectiveProjectionFormulaLocal.chartMap R N i j
private abbrev O :=
  Submission.ProjectiveSpace.twist R N d

noncomputable def rightSquare :
    TwoSquare
      (Scheme.Modules.pushforward i)
      (Scheme.Modules.restrictFunctor (P R N i j).ι)
      (Scheme.Modules.restrictFunctor (U R N j).ι)
      (Scheme.Modules.pushforward (f R N i j)) :=
  TwoSquare.mk _ _ _ _ <|
    (Submission.ModuleBeckChevalley.pushforwardRestrictIso
      i (U R N j)).hom

noncomputable def leftSquare :
    TwoSquare
      (Scheme.Modules.restrictFunctor (U R N j).ι)
      (Scheme.Modules.pullback i)
      (Scheme.Modules.pullback (f R N i j))
      (Scheme.Modules.restrictFunctor (P R N i j).ι) :=
  (mateEquiv
    (Scheme.Modules.pullbackPushforwardAdjunction i)
    (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j))).symm
      (rightSquare R N i j)

noncomputable def explicitIso :
    Scheme.Modules.restrictFunctor (U R N j).ι ⋙
          Scheme.Modules.pullback (f R N i j) ≅
      Scheme.Modules.pullback i ⋙
          Scheme.Modules.restrictFunctor (P R N i j).ι :=
  Functor.isoWhiskerRight
      (Scheme.Modules.restrictFunctorIsoPullback (U R N j).ι)
      (Scheme.Modules.pullback (f R N i j)) ≪≫
    Scheme.Modules.pullbackComp (f R N i j) (U R N j).ι ≪≫
    Scheme.Modules.pullbackCongr
      (Submission.ProjectiveProjectionFormulaLocal.chartMap_ι R N i j) ≪≫
    (Scheme.Modules.pullbackComp (P R N i j).ι i).symm ≪≫
    Functor.isoWhiskerLeft (Scheme.Modules.pullback i)
      (Scheme.Modules.restrictFunctorIsoPullback (P R N i j).ι).symm

noncomputable def explicitLeftSquare :
    TwoSquare
      (Scheme.Modules.restrictFunctor (U R N j).ι)
      (Scheme.Modules.pullback i)
      (Scheme.Modules.pullback (f R N i j))
      (Scheme.Modules.restrictFunctor (P R N i j).ι) :=
  TwoSquare.mk _ _ _ _ (explicitIso R N i j).hom

lemma explicitIso_app :
    (explicitIso R N i j).hom.app (O R N d) =
      (Submission.ProjectiveProjectionFormulaLocal.pullbackRestrictIso
        R N i d j).hom := by
  rfl

lemma leftSquare_unit :
    (Scheme.Modules.restrictFunctor (U R N j).ι).map
          ((Scheme.Modules.pullbackPushforwardAdjunction i).unit.app
            (O R N d)) ≫
        (Submission.ModuleBeckChevalley.pushforwardRestrictIso
          i (U R N j)).hom.app
            ((Scheme.Modules.pullback i).obj (O R N d)) =
      (Scheme.Modules.pullbackPushforwardAdjunction
        (f R N i j)).unit.app
          ((Scheme.Modules.restrictFunctor (U R N j).ι).obj (O R N d)) ≫
        (Scheme.Modules.pushforward (f R N i j)).map
          ((leftSquare R N i j).app (O R N d)) := by
  exact unit_mateEquiv_symm
    (Scheme.Modules.pullbackPushforwardAdjunction i)
    (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j))
    (rightSquare R N i j) (O R N d)

set_option maxHeartbeats 10000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma explicitIso_conjugate :
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
          (Scheme.Modules.restrictAdjunction (P R N i j).ι))
        ((Scheme.Modules.restrictAdjunction (U R N j).ι).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
        (explicitIso R N i j).hom =
      (Submission.RightMateLinkProbe.rightIso R N i j).hom := by
  change
    conjugateEquiv
        (Submission.MateFactorProbe.a5 R N i j)
        (Submission.MateFactorProbe.a0 R N i j)
        (Submission.MateFactorProbe.s5 R N i j) =
      (Submission.RightMateLinkProbe.rightIso R N i j).hom
  exact Submission.MateFactorProbe.mate_s5_eq R N i j

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma leftSquare_eq_explicit :
    leftSquare R N i j = explicitLeftSquare R N i j := by
  apply (conjugateEquiv
    ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
      (Scheme.Modules.restrictAdjunction (P R N i j).ι))
    ((Scheme.Modules.restrictAdjunction (U R N j).ι).comp
      (Scheme.Modules.pullbackPushforwardAdjunction
        (f R N i j)))).injective
  change
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
          (Scheme.Modules.restrictAdjunction (P R N i j).ι))
        ((Scheme.Modules.restrictAdjunction (U R N j).ι).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
        (leftSquare R N i j) =
      conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
          (Scheme.Modules.restrictAdjunction (P R N i j).ι))
        ((Scheme.Modules.restrictAdjunction (U R N j).ι).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
        (explicitIso R N i j).hom
  calc
    conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
          (Scheme.Modules.restrictAdjunction (P R N i j).ι))
        ((Scheme.Modules.restrictAdjunction (U R N j).ι).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
        (leftSquare R N i j) =
      (mateEquiv
        (Scheme.Modules.restrictAdjunction (P R N i j).ι)
        (Scheme.Modules.restrictAdjunction (U R N j).ι)
        (rightSquare R N i j)).natTrans := by
          rw [← iterated_mateEquiv_conjugateEquiv
            (Scheme.Modules.pullbackPushforwardAdjunction i)
            (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j))
            (Scheme.Modules.restrictAdjunction (U R N j).ι)
            (Scheme.Modules.restrictAdjunction (P R N i j).ι)
            (leftSquare R N i j)]
          apply congrArg (fun q =>
            (mateEquiv
              (Scheme.Modules.restrictAdjunction (P R N i j).ι)
              (Scheme.Modules.restrictAdjunction (U R N j).ι) q).natTrans)
          change
            (mateEquiv
              (Scheme.Modules.pullbackPushforwardAdjunction i)
              (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
                ((mateEquiv
                  (Scheme.Modules.pullbackPushforwardAdjunction i)
                  (Scheme.Modules.pullbackPushforwardAdjunction
                    (f R N i j))).symm (rightSquare R N i j)) =
              rightSquare R N i j
          exact (mateEquiv
            (Scheme.Modules.pullbackPushforwardAdjunction i)
            (Scheme.Modules.pullbackPushforwardAdjunction
              (f R N i j))).apply_symm_apply (rightSquare R N i j)
    _ = (Submission.RightMateLinkProbe.rightIso R N i j).hom :=
      Submission.RightMateLinkProbe.openMate_eq R N i j
    _ = conjugateEquiv
        ((Scheme.Modules.pullbackPushforwardAdjunction i).comp
          (Scheme.Modules.restrictAdjunction (P R N i j).ι))
        ((Scheme.Modules.restrictAdjunction (U R N j).ι).comp
          (Scheme.Modules.pullbackPushforwardAdjunction (f R N i j)))
        (explicitIso R N i j).hom :=
      (explicitIso_conjugate R N i j).symm

end

end Submission.MateProbe
