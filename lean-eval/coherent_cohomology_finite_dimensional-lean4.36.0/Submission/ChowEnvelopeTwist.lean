import Submission.ChowEnvelopeRelative
import Submission.ProjectiveTwistBaseChangeIso
import Submission.ProjectiveTwistPullbackCoherence

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits

namespace Submission.Chow

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

open Submission.ProjectiveMorphisms

variable {X : Scheme.{0}} (g : X ⟶ Spec (CommRingCat.of ℚ))

namespace Envelope

variable [IsNoetherian X] [IsSeparated g]

/-- The source open defined using the envelope modification agrees with the
source open defined using its relative graph. -/
noncomputable def modificationPreimageIso (E : Envelope g)
    (U : X.affineOpens) :
    (E.modification ⁻¹ᵁ U.1 : Scheme) ≅
      (closedPullbackModification g E.dimension E.relativeGraph ⁻¹ᵁ U.1 :
        Scheme) :=
  E.source.isoOfEq
    (congrArg (fun f : E.source ⟶ X => f ⁻¹ᵁ U.1)
      E.relativeGraph_fst.symm)

omit [AlgebraicGeometry.IsNoetherian X] [IsSeparated g] in
@[reassoc]
lemma modificationPreimageIso_hom_ι (E : Envelope g)
    (U : X.affineOpens) :
    (modificationPreimageIso (g := g) E U).hom ≫
        (closedPullbackModification g E.dimension E.relativeGraph ⁻¹ᵁ U.1).ι =
      (E.modification ⁻¹ᵁ U.1).ι :=
  Scheme.isoOfEq_hom_ι E.source _

/-- The relative projective chart of a Chow envelope over an affine open of
the original scheme. -/
noncomputable def modificationChart (E : Envelope g) (U : X.affineOpens) :
    ChartFactorization E.modification U := by
  let C :=
    closedPullbackChartFactorization g E.dimension E.relativeGraph U
  let e := modificationPreimageIso (g := g) E U
  haveI : IsIso e.hom := e.isIso_hom
  haveI : IsClosedImmersion e.hom := inferInstance
  haveI : IsClosedImmersion C.immersion := C.isClosedImmersion
  exact
    { dimension := E.dimension
      immersion := e.hom ≫ C.immersion
      isClosedImmersion :=
        MorphismProperty.comp_mem (@IsClosedImmersion)
          e.hom C.immersion inferInstance C.isClosedImmersion
      fac := by
        apply (cancel_mono U.1.ι).1
        calc
          (e.hom ≫ C.immersion) ≫
                Submission.ProjectiveSpace.toSpec Γ(X, U.1) C.dimension ≫
                U.2.isoSpec.inv ≫ U.1.ι =
              e.hom ≫
                (C.immersion ≫
                  Submission.ProjectiveSpace.toSpec Γ(X, U.1) C.dimension ≫
                  U.2.isoSpec.inv) ≫ U.1.ι := by
                    simp only [Category.assoc]
          _ = e.hom ≫
                (closedPullbackModification
                  g E.dimension E.relativeGraph ∣_ U.1) ≫ U.1.ι := by
                  rw [C.fac]
          _ = e.hom ≫
                (closedPullbackModification
                  g E.dimension E.relativeGraph ⁻¹ᵁ U.1).ι ≫
                closedPullbackModification
                  g E.dimension E.relativeGraph := by
                    rw [morphismRestrict_ι]
          _ = (E.modification ⁻¹ᵁ U.1).ι ≫
                closedPullbackModification
                  g E.dimension E.relativeGraph := by
                    rw [← Category.assoc]
                    exact congrArg
                      (fun k => k ≫
                        closedPullbackModification
                          g E.dimension E.relativeGraph)
                      (modificationPreimageIso_hom_ι (g := g) E U)
          _ = (E.modification ⁻¹ᵁ U.1).ι ≫ E.modification := by
                simpa only [Category.assoc] using
                  congrArg
                    (fun k => (E.modification ⁻¹ᵁ U.1).ι ≫ k)
                    E.relativeGraph_fst
          _ = (E.modification ∣_ U.1) ≫ U.1.ι :=
                (morphismRestrict_ι _ _).symm }

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
omit [AlgebraicGeometry.IsNoetherian X] in
lemma modificationChart_immersion_projectiveMap
    (E : Envelope g) (U : X.affineOpens) :
    (modificationChart (g := g) E U).immersion ≫
        projectiveSpaceMap E.dimension (affineStructureRingHom g U) =
      (E.modification ⁻¹ᵁ U.1).ι ≫ E.absoluteImmersion := by
  let C :=
    closedPullbackChartFactorization g E.dimension E.relativeGraph U
  let e := modificationPreimageIso (g := g) E U
  change
    (e.hom ≫ C.immersion) ≫
        projectiveSpaceMap E.dimension (affineStructureRingHom g U) =
      (E.modification ⁻¹ᵁ U.1).ι ≫
        E.absoluteImmersion
  calc
    (e.hom ≫ C.immersion) ≫
          projectiveSpaceMap E.dimension (affineStructureRingHom g U) =
        e.hom ≫ closedPullbackRestriction
            g E.dimension E.relativeGraph U ≫
          (projectivePullbackChartIso g E.dimension U).hom ≫
          projectiveSpaceMap E.dimension
            (affineStructureRingHom g U) := by rfl
    _ = e.hom ≫ closedPullbackRestriction
            g E.dimension E.relativeGraph U ≫
          (pullback.fst g
            (Submission.ProjectiveSpace.toSpec ℚ E.dimension) ⁻¹ᵁ U.1).ι ≫
          pullback.snd g
            (Submission.ProjectiveSpace.toSpec ℚ E.dimension) := by
              rw [projectivePullbackChartIso_hom_projectiveMap]
    _ = e.hom ≫
          (closedPullbackModification
            g E.dimension E.relativeGraph ⁻¹ᵁ U.1).ι ≫
          E.relativeGraph ≫
          pullback.snd g
            (Submission.ProjectiveSpace.toSpec ℚ E.dimension) := by
              have h :=
                closedPullbackRestriction_ι
                  g E.dimension E.relativeGraph U
              simpa only [Category.assoc] using
                congrArg
                  (fun k => e.hom ≫ k ≫
                    pullback.snd g
                      (Submission.ProjectiveSpace.toSpec ℚ E.dimension))
                  h
    _ = (E.modification ⁻¹ᵁ U.1).ι ≫
          E.relativeGraph ≫
          pullback.snd g
            (Submission.ProjectiveSpace.toSpec ℚ E.dimension) := by
              rw [← Category.assoc, modificationPreimageIso_hom_ι]
    _ = (E.modification ⁻¹ᵁ U.1).ι ≫ E.absoluteImmersion := by
          simpa only [Category.assoc] using
            congrArg
              (fun k => (E.modification ⁻¹ᵁ U.1).ι ≫ k)
              E.relativeGraph_snd

/-- Restricting the absolute envelope twist to an affine modification chart
gives the standard pullback of `O(d)` on that chart's projective space. -/
noncomputable def modificationChartTwistIso
    (E : Envelope g) (U : X.affineOpens) (d : ℤ) :
    (Scheme.Modules.pullback (E.modification ⁻¹ᵁ U.1).ι).obj
        (twist (g := g) E d) ≅
      (modificationChart (g := g) E U).twist d := by
  let A := Γ(X, U.1)
  letI : Algebra ℚ A := (affineStructureRingHom g U).toAlgebra
  let C := modificationChart (g := g) E U
  let k := (E.modification ⁻¹ᵁ U.1).ι
  let j :=
    projectiveSpaceMap E.dimension (affineStructureRingHom g U)
  let O := Submission.ProjectiveSpace.twist ℚ E.dimension d
  exact
    (Scheme.Modules.pullbackComp k E.absoluteImmersion).app O ≪≫
      (Scheme.Modules.pullbackCongr
        (modificationChart_immersion_projectiveMap
          (g := g) E U).symm).app O ≪≫
      (Scheme.Modules.pullbackComp C.immersion j).symm.app O ≪≫
      (Scheme.Modules.pullback C.immersion).mapIso
        (Submission.ProjectiveTwistBaseChangeIso.Projective.baseChangeIso
          (R := ℚ) (A := A) (N := E.dimension) d)

set_option maxHeartbeats 1000000 in
theorem modificationChart_twist_isFinitePresentation
    (E : Envelope g) (U : X.affineOpens) (d : ℤ) :
    ((modificationChart (g := g) E U).twist d).IsFinitePresentation := by
  letI : IsNoetherianRing Γ(X, U.1) :=
    IsLocallyNoetherian.component_noetherian U
  exact Submission.ProjectiveTwistPullbackCoherence.isFinitePresentation
    Γ(X, U.1) (modificationChart (g := g) E U).dimension
      (modificationChart (g := g) E U).immersion d

/-- A finite projective factorization of the Chow modification whose chart
twists are all restrictions of the same absolute envelope twist. -/
noncomputable def compatibleModificationFactorization (E : Envelope g) :
    Factorization E.modification := by
  let 𝒰 := X.affineCover.finiteSubcover
  let U : 𝒰.I₀ → X.affineOpens := fun a =>
    ⟨(𝒰.f a).opensRange, isAffineOpen_opensRange (𝒰.f a)⟩
  exact
    { ι := 𝒰.I₀
      fintype := inferInstance
      chart := U
      covers := by
        change ⨆ a, (𝒰.f a).opensRange = ⊤
        exact 𝒰.iSup_opensRange
      factorization := fun a =>
        modificationChart (g := g) E (U a) }

/-- The absolute envelope twist, viewed as compatible chartwise twists for
the finite projective factorization of the modification. -/
noncomputable def compatibleModificationTwistData (E : Envelope g) :
    TwistData (compatibleModificationFactorization (g := g) E) where
  twist := twist (g := g) E
  chartIso a d :=
    modificationChartTwistIso (g := g) E
      ((compatibleModificationFactorization (g := g) E).chart a) d
  chartFinitePresentation a d :=
    modificationChart_twist_isFinitePresentation (g := g) E
      ((compatibleModificationFactorization (g := g) E).chart a) d

end Envelope

end

end Submission.Chow
