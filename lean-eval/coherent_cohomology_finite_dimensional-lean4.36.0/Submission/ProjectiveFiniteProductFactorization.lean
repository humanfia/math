import Submission.ProjectiveProductFactorization
import Mathlib.CategoryTheory.ObjectProperty.FiniteProducts

open CategoryTheory Limits AlgebraicGeometry

namespace Submission.ProjectiveMorphisms

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

private abbrev projectiveQOver :
    CategoryTheory.ObjectProperty (Over (Spec (CommRingCat.of ℚ))) :=
  fun A => Nonempty (Factorization A.hom)

noncomputable def factorizationOfIso
    {A B : Over (Spec (CommRingCat.of ℚ))}
    (e : A ≅ B) (F : Factorization A.hom) :
    Factorization B.hom := by
  let i := e.inv.left ≫ topChartImmersion F
  haveI : IsIso e.inv.left := inferInstance
  haveI : IsClosedImmersion i := by
    dsimp only [i]
    infer_instance
  refine Submission.Chow.terminalFactorization B.hom
    (topChartFactorization F).dimension i ?_
  dsimp only [i]
  rw [Category.assoc, topChartImmersion_fac]
  exact e.inv.w

private lemma projectiveQOver_of_iso
    {A B : Over (Spec (CommRingCat.of ℚ))}
    (e : A ≅ B) (hA : projectiveQOver A) :
    projectiveQOver B :=
  ⟨factorizationOfIso e hA.some⟩

noncomputable def identityFactorizationQ :
    Factorization (𝟙 (Spec (CommRingCat.of ℚ))) := by
  let S := Spec (CommRingCat.of ℚ)
  let i := Submission.Chow.affineProjectiveMap (𝟙 S)
  haveI : IsClosedImmersion i := by
    exact AlgebraicGeometry.isClosedImmersion_of_comp_eq_id
      (Submission.ProjectiveSpace.toSpec ℚ
        (Submission.Chow.denseAffineDimension (𝟙 S)))
      i (by
        dsimp only [i]
        rw [Submission.Chow.affineProjectiveMap_toSpec])
  exact Submission.Chow.terminalFactorization
    (𝟙 S)
    (Submission.Chow.denseAffineDimension (𝟙 S))
    i (by
      dsimp only [i]
      rw [Submission.Chow.affineProjectiveMap_toSpec])

private instance :
    projectiveQOver.IsClosedUnderBinaryProducts where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    let A := h.diag.obj ⟨WalkingPair.left⟩
    let B := h.diag.obj ⟨WalkingPair.right⟩
    let cone : Cone h.diag := { pt := X, π := h.π }
    let c :=
      (Cone.postcompose (diagramIsoPair h.diag).hom).obj cone
    let hc : IsLimit c :=
      (IsLimit.postcomposeHomEquiv
        (diagramIsoPair h.diag) cone).symm h.isLimit
    let FA := (h.prop_diag_obj ⟨WalkingPair.left⟩).some
    let FB := (h.prop_diag_obj ⟨WalkingPair.right⟩).some
    let FP := chosenProductFactorization A B FA FB
    exact projectiveQOver_of_iso
      (hc.conePointUniqueUpToIso
        (limit.isLimit (pair A B))).symm ⟨FP⟩

private instance :
    projectiveQOver.IsClosedUnderLimitsOfShape
      (Discrete PEmpty.{1}) where
  limitsOfShape_le := by
    rintro X ⟨h⟩
    let cone : Cone h.diag := { pt := X, π := h.π }
    let hX : IsTerminal X :=
      (isLimitEquivIsTerminalOfIsEmpty
        (Over (Spec (CommRingCat.of ℚ))) cone) h.isLimit
    let e : (⊤_ (Over (Spec (CommRingCat.of ℚ)))) ≅ X :=
      terminalIsTerminal.uniqueUpToIso hX
    let e₀ := terminalIsTerminal.uniqueUpToIso
      (Over.mkIdTerminal (X := Spec (CommRingCat.of ℚ)))
    have hterminal : projectiveQOver
        (⊤_ (Over (Spec (CommRingCat.of ℚ)))) :=
      projectiveQOver_of_iso e₀.symm ⟨identityFactorizationQ⟩
    exact projectiveQOver_of_iso e hterminal

instance :
    projectiveQOver.IsClosedUnderFiniteProducts :=
  CategoryTheory.ObjectProperty.IsClosedUnderFiniteProducts.mk'

noncomputable def factorizationPi
    {ι : Type} [Fintype ι]
    (A : ι → Over (Spec (CommRingCat.of ℚ)))
    (F : ∀ i, Factorization (A i).hom) :
    Factorization (∏ᶜ A).hom :=
  (CategoryTheory.ObjectProperty.prop_product
    projectiveQOver (fun i => ⟨F i⟩)).some

end

end Submission.ProjectiveMorphisms
