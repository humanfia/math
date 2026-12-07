import Submission.ProjectiveSegreFactorization
import Submission.ProjectiveClosedImmersion

open CategoryTheory Limits AlgebraicGeometry

namespace Submission.ProjectiveMorphisms

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

variable {X Y : Scheme.{0}}
  {f : X ⟶ Spec (CommRingCat.of ℚ)}
  {g : Y ⟶ Spec (CommRingCat.of ℚ)}

noncomputable def productTopChartMap
    (F : Factorization f) (G : Factorization g) :
    pullback f g ⟶
      pullback
        (Submission.ProjectiveSpace.toSpec ℚ
          (topChartFactorization F).dimension)
        (Submission.ProjectiveSpace.toSpec ℚ
          (topChartFactorization G).dimension) :=
  pullback.map f g
    (Submission.ProjectiveSpace.toSpec ℚ
      (topChartFactorization F).dimension)
    (Submission.ProjectiveSpace.toSpec ℚ
      (topChartFactorization G).dimension)
    (topChartImmersion F) (topChartImmersion G) (𝟙 _)
    (by simpa using (topChartImmersion_fac F).symm)
    (by simpa using (topChartImmersion_fac G).symm)

instance productTopChartMap_isClosedImmersion
    (F : Factorization f) (G : Factorization g) :
    IsClosedImmersion (productTopChartMap F G) := by
  unfold productTopChartMap
  exact MorphismProperty.pullbackMap (P := @IsClosedImmersion)
    (topChartImmersion_isClosedImmersion F)
    (topChartImmersion_isClosedImmersion G)
    (topChartImmersion_fac F).symm
    (topChartImmersion_fac G).symm

lemma productTopChartMap_fst
    (F : Factorization f) (G : Factorization g) :
    productTopChartMap F G ≫
        pullback.fst
          (Submission.ProjectiveSpace.toSpec ℚ
            (topChartFactorization F).dimension)
          (Submission.ProjectiveSpace.toSpec ℚ
            (topChartFactorization G).dimension) =
      pullback.fst f g ≫ topChartImmersion F := by
  unfold productTopChartMap
  exact pullback.lift_fst _ _ _

lemma productTopChartMap_snd
    (F : Factorization f) (G : Factorization g) :
    productTopChartMap F G ≫
        pullback.snd
          (Submission.ProjectiveSpace.toSpec ℚ
            (topChartFactorization F).dimension)
          (Submission.ProjectiveSpace.toSpec ℚ
            (topChartFactorization G).dimension) =
      pullback.snd f g ≫ topChartImmersion G := by
  unfold productTopChartMap
  exact pullback.lift_snd _ _ _

noncomputable def productSegreImmersion
    (F : Factorization f) (G : Factorization g) :
    pullback f g ⟶
      Submission.ProjectiveSpace.scheme ℚ
        (Submission.ProjectiveSegre.segreDim
          (topChartFactorization F).dimension
          (topChartFactorization G).dimension) :=
  productTopChartMap F G ≫
    Submission.ProjectiveSegre.segreMap ℚ
      (topChartFactorization F).dimension
      (topChartFactorization G).dimension

instance productSegreImmersion_isClosedImmersion
    (F : Factorization f) (G : Factorization g) :
    IsClosedImmersion (productSegreImmersion F G) := by
  unfold productSegreImmersion
  infer_instance

lemma productSegreImmersion_fac
    (F : Factorization f) (G : Factorization g) :
    productSegreImmersion F G ≫
        Submission.ProjectiveSpace.toSpec ℚ
          (Submission.ProjectiveSegre.segreDim
            (topChartFactorization F).dimension
            (topChartFactorization G).dimension) =
      pullback.fst f g ≫ f := by
  unfold productSegreImmersion
  rw [Category.assoc,
    Submission.ProjectiveSegre.segreMap_toSpec,
    ← Category.assoc, productTopChartMap_fst,
    Category.assoc, topChartImmersion_fac]

noncomputable def productFactorization
    (F : Factorization f) (G : Factorization g) :
    Factorization (pullback.fst f g ≫ f) :=
  Submission.Chow.terminalFactorization
    (pullback.fst f g ≫ f)
    (Submission.ProjectiveSegre.segreDim
      (topChartFactorization F).dimension
      (topChartFactorization G).dimension)
    (productSegreImmersion F G)
    (productSegreImmersion_fac F G)

noncomputable def chosenProductSegreImmersion
    (A B : Over (Spec (CommRingCat.of ℚ)))
    (F : Factorization A.hom) (G : Factorization B.hom) :
    (A ⨯ B).left ⟶
      Submission.ProjectiveSpace.scheme ℚ
        (Submission.ProjectiveSegre.segreDim
          (topChartFactorization F).dimension
          (topChartFactorization G).dimension) :=
  (Over.prodLeftIsoPullback A B).hom ≫
    productSegreImmersion F G

instance chosenProductSegreImmersion_isClosedImmersion
    (A B : Over (Spec (CommRingCat.of ℚ)))
    (F : Factorization A.hom) (G : Factorization B.hom) :
    IsClosedImmersion (chosenProductSegreImmersion A B F G) := by
  unfold chosenProductSegreImmersion
  haveI : IsIso (Over.prodLeftIsoPullback A B).hom := inferInstance
  infer_instance

lemma chosenProductSegreImmersion_fac
    (A B : Over (Spec (CommRingCat.of ℚ)))
    (F : Factorization A.hom) (G : Factorization B.hom) :
    chosenProductSegreImmersion A B F G ≫
        Submission.ProjectiveSpace.toSpec ℚ
          (Submission.ProjectiveSegre.segreDim
            (topChartFactorization F).dimension
            (topChartFactorization G).dimension) =
      (A ⨯ B).hom := by
  unfold chosenProductSegreImmersion
  rw [Category.assoc, productSegreImmersion_fac]
  rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst]
  exact (Limits.prod.fst : A ⨯ B ⟶ A).w

noncomputable def chosenProductFactorization
    (A B : Over (Spec (CommRingCat.of ℚ)))
    (F : Factorization A.hom) (G : Factorization B.hom) :
    Factorization (A ⨯ B).hom :=
  Submission.Chow.terminalFactorization
    (A ⨯ B).hom
    (Submission.ProjectiveSegre.segreDim
      (topChartFactorization F).dimension
      (topChartFactorization G).dimension)
    (chosenProductSegreImmersion A B F G)
    (chosenProductSegreImmersion_fac A B F G)

end

end Submission.ProjectiveMorphisms
