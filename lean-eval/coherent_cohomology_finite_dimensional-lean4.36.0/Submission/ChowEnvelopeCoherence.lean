import Submission.ProjectivePushforwardCoherence

open CategoryTheory AlgebraicGeometry TopologicalSpace
open CategoryTheory.Limits

namespace Submission.Chow.Envelope

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open Submission.ProjectiveMorphisms

variable {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℚ))
variable [IsNoetherian X] [IsSeparated g]

private noncomputable abbrev chart
    (E : Submission.Chow.Envelope g)
    (a : (E.compatibleModificationFactorization).ι) :=
  (E.compatibleModificationFactorization).factorization a

private noncomputable abbrev chartOpen
    (E : Submission.Chow.Envelope g)
    (a : (E.compatibleModificationFactorization).ι) :=
  (E.compatibleModificationFactorization).chart a

set_option maxHeartbeats 4000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem restrictedModificationPushforward_isFinitePresentation
    (E : Submission.Chow.Envelope g) (d : ℤ)
    (a : (E.compatibleModificationFactorization).ι) :
    SheafOfModules.IsFinitePresentation
      ((Scheme.Modules.pushforward
      (E.modification ∣_ chartOpen (g := g) E a)).obj
        ((Scheme.Modules.restrictFunctor
          (E.modification ⁻¹ᵁ chartOpen (g := g) E a).ι).obj
            (Submission.Chow.Envelope.twist (g := g) E d))) := by
  let F := E.compatibleModificationFactorization
  let D := E.compatibleModificationTwistData
  let U := F.chart a
  let C := F.factorization a
  let Z := E.modification ⁻¹ᵁ U
  let MU :=
    (Scheme.Modules.restrictFunctor Z.ι).obj
      (Submission.Chow.Envelope.twist (g := g) E d)
  let T := C.twist d
  let π := Submission.ProjectiveSpace.toSpec Γ(X, U) C.dimension
  let e := U.2.isoSpec.inv
  let P₀ := (Scheme.Modules.pushforward C.immersion).obj MU
  let P₁ := (Scheme.Modules.pushforward π).obj P₀
  let P₂ := (Scheme.Modules.pushforward e).obj P₁
  let eT : MU ≅ T :=
    (Scheme.Modules.restrictFunctorIsoPullback Z.ι).app
        (Submission.Chow.Envelope.twist (g := g) E d) ≪≫
      D.chartIso a d
  haveI : IsNoetherianRing Γ(X, U) :=
    IsLocallyNoetherian.component_noetherian U
  haveI : IsLocallyNoetherian
      (Submission.ProjectiveSpace.scheme Γ(X, U) C.dimension) := by
    infer_instance
  haveI : IsLocallyNoetherian (U : Scheme) := by
    infer_instance
  haveI : T.IsFinitePresentation :=
    D.chartFinitePresentation a d
  haveI : MU.IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (Z : Scheme).ringCatSheaf).prop_of_iso
      eT.symm inferInstance
  haveI : P₀.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation
      C.immersion MU
  haveI : P₁.IsFinitePresentation :=
    Submission.ProjectiveSpace.pushforward_isFinitePresentation
      Γ(X, U) C.dimension P₀
  haveI : P₂.IsFinitePresentation :=
    Submission.ProjectiveMorphisms.closedImmersion_isFinitePresentation e P₁
  let eComp : P₂ ≅
      (Scheme.Modules.pushforward
        (E.modification ∣_ U)).obj MU :=
    (Scheme.Modules.pushforward e).mapIso
        ((Scheme.Modules.pushforwardComp C.immersion π).app MU) ≪≫
      (Scheme.Modules.pushforwardComp (C.immersion ≫ π) e).app MU ≪≫
      (Scheme.Modules.pushforwardCongr C.fac).app MU
  exact
    (SheafOfModules.isFinitePresentation (U : Scheme).ringCatSheaf).prop_of_iso
      eComp inferInstance

set_option maxHeartbeats 3000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem restrictChowSheaf_isFinitePresentation
    (E : Submission.Chow.Envelope g) (d : ℤ)
    (a : (E.compatibleModificationFactorization).ι) :
    SheafOfModules.IsFinitePresentation
      ((Scheme.Modules.restrictFunctor
      (chartOpen (g := g) E a).1.ι).obj
        ((Scheme.Modules.pushforward E.modification).obj
          (Submission.Chow.Envelope.twist (g := g) E d))) := by
  let U := chartOpen (g := g) E a
  let T := Submission.Chow.Envelope.twist (g := g) E d
  let e :=
    (Submission.ModuleBeckChevalley.pushforwardRestrictIso
      E.modification U).app T
  exact
    (SheafOfModules.isFinitePresentation (U : Scheme).ringCatSheaf).prop_of_iso
      e.symm
      (restrictedModificationPushforward_isFinitePresentation
        (g := g) E d a)

private noncomputable def finitePresentationDataOverOfRestrict
    {Y : Scheme.{0}} [IsLocallyNoetherian Y]
    (M : Y.Modules) (U : Y.affineOpens)
    [((Scheme.Modules.restrictFunctor U.1.ι).obj M).IsFinitePresentation] :
    { P : (M.over U.1).Presentation // P.IsFinite } := by
  let MU := (Scheme.Modules.restrictFunctor U.1.ι).obj M
  letI : IsAffine (U.1 : Scheme) := U.2
  letI : IsLocallyNoetherian (U.1 : Scheme) := by infer_instance
  let D :=
    Submission.ProjectiveMorphisms.affine_closedImmersion_finitePresentationData
      (𝟙 (U.1 : Scheme)) MU
  let P₀ := D.1
  letI : P₀.IsFinite := D.2
  let P₁ := P₀.ofIsIso
    ((Scheme.Modules.pushforwardId (U.1 : Scheme)).app MU).hom
  let E := Scheme.Modules.overEquiv U.1
  let eMU : E.functor.obj (M.over U.1) ≅ MU :=
    (Scheme.Modules.overFunctorEquiv U.1).app M
  let P₂ := P₁.ofIsIso eMU.inv
  let P₃ := P₂.map E.inverse
    (U.1.sheafOfModulesEquivOverInverseUnit Y.ringCatSheaf).symm
  let P := P₃.ofIsIso (E.unitIso.app (M.over U.1)).inv
  refine ⟨P, ?_⟩
  refine
    { isFiniteType_generators := ?_
      isFiniteType_relations := ?_ }
  · constructor
    change Finite P₀.generators.I
    infer_instance
  · constructor
    change Finite P₀.relations.I
    infer_instance

set_option maxHeartbeats 5000000 in
set_option synthInstance.maxHeartbeats 750000 in
theorem chowSheaf_isFinitePresentation
    (E : Submission.Chow.Envelope g) (d : ℤ) :
    SheafOfModules.IsFinitePresentation
      ((Scheme.Modules.pushforward E.modification).obj
        (Submission.Chow.Envelope.twist (g := g) E d)) := by
  let F := E.compatibleModificationFactorization
  let M :=
    (Scheme.Modules.pushforward E.modification).obj
      (Submission.Chow.Envelope.twist (g := g) E d)
  let localData (a : F.ι) :
      { P : (M.over (F.chart a)).Presentation // P.IsFinite } := by
    letI : SheafOfModules.IsFinitePresentation
        ((Scheme.Modules.restrictFunctor (F.chart a).1.ι).obj M) :=
      restrictChowSheaf_isFinitePresentation (g := g) E d a
    exact finitePresentationDataOverOfRestrict M (F.chart a)
  let q : M.QuasicoherentData :=
    { I := F.ι
      X := fun a => (F.chart a).1
      coversTop := by
        rw [Opens.coversTop_iff]
        exact TopologicalSpace.IsOpenCover.mk F.covers
      presentation := fun a => (localData a).1 }
  refine ⟨q, ?_⟩
  constructor
  intro a
  exact (localData a).2

end

end Submission.Chow.Envelope
