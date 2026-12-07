import Submission.OpenRestrictionGlobalSections

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open AlgebraicGeometry

namespace Submission.Probe

noncomputable section

universe u v

variable {C : Type u} [Category.{v} C]

lemma constantAddEquivEval_terminal_change
    (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]
    (F : Sheaf J AddCommGrpCat.{v}) {T T' : C}
    (hT : IsTerminal T) (hT' : IsTerminal T')
    (a : (constantSheaf J AddCommGrpCat.{v}).obj
      (AddCommGrpCat.of (ULift.{v} ℤ)) ⟶ F) :
    constantAddEquivEval J F hT' a =
      F.obj.map (hT.from T').op (constantAddEquivEval J F hT a) := by
  let q := ((sheafificationAdjunction J AddCommGrpCat).homAddEquiv
    ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ))) F) a
  change AddCommGrpCat.uliftZMultiplesAddEquiv _
      (((constantPresheafAdj AddCommGrpCat hT').homAddEquiv _ _) q) =
    F.obj.map (hT.from T').op
      (AddCommGrpCat.uliftZMultiplesAddEquiv _
        (((constantPresheafAdj AddCommGrpCat hT).homAddEquiv _ _) q))
  dsimp [constantPresheafAdj, AddCommGrpCat.uliftZMultiplesAddEquiv]
  change q.app (.op T') ⟨1⟩ =
    F.obj.map (hT.from T').op (q.app (.op T) ⟨1⟩)
  have hq := ConcreteCategory.congr_hom
    (q.naturality (hT.from T').op) ⟨1⟩
  simp only [ConcreteCategory.comp_apply] at hq
  have hconst :
      ((Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ))).map
          (hT.from T').op (ULift.up 1) = ULift.up 1 := by
    rfl
  rw [hconst] at hq
  exact hq

end

end Submission.Probe

namespace Submission.AffineAcyclicity

noncomputable section

lemma topSheafHomAddEquiv_symm_eval_terminal
    {X Y : TopCat.{0}} (H : X ≅ Y)
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat)
    {T : Opens X} (hT : IsTerminal T)
    (b : (constantSheaf (Opens.grothendieckTopology Y) AddCommGrpCat).obj
      (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
        (topSheafEquiv H).functor.obj F) :
    Probe.constantAddEquivEval (Opens.grothendieckTopology X) F hT
        ((topSheafHomAddEquiv H F).symm b) =
      F.obj.map (isTerminalTop.from T).op
        ((topSheafValueAddEquiv H F).symm
          (Probe.constantAddEquivEval (Opens.grothendieckTopology Y)
            ((topSheafEquiv H).functor.obj F) isTerminalTop b)) := by
  rw [Probe.constantAddEquivEval_terminal_change
    (Opens.grothendieckTopology X) F isTerminalTop hT]
  congr 1
  dsimp [topSheafHomAddEquiv]
  exact (Probe.constantAddEquivEval (Opens.grothendieckTopology X)
    F isTerminalTop).apply_symm_apply _

end

end Submission.AffineAcyclicity

namespace Submission.ProjectiveSpace

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

noncomputable section

attribute [local instance] Classical.propDecidable
attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] MvPolynomial.algebraMvPolynomial

variable (R : Type) [CommRing R] (N : ℕ)

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
lemma localizationTopSheafHomAddEquiv_symm_eval_terminal
    (r : R)
    (Y : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (b : (constantSheaf
      (Opens.grothendieckTopology (scheme (Localization.Away r) N))
        AddCommGrpCat).obj (AddCommGrpCat.of (ULift.{0} ℤ)) ⟶
          (localizationSheafRestrictionFunctor R N r).obj Y) :
    Probe.constantAddEquivEval
        (Opens.grothendieckTopology
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
        ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y)
        (Submission.AffineAcyclicity.openImmersionImageTerminalIsTerminal
          (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))
        ((Submission.AffineAcyclicity.topSheafHomAddEquiv
          (Scheme.forgetToTop.mapIso
            (localizationProjIsoPrincipalOpen R N r).symm)
          ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y)).symm b) =
      ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y).obj.map
          (isTerminalTop.from
            (Submission.AffineAcyclicity.openImmersionImageTerminal
              (toSpec R N ⁻¹ᵁ basePrincipalOpen R r))).op
        ((Submission.AffineAcyclicity.topSheafValueAddEquiv
          (Scheme.forgetToTop.mapIso
            (localizationProjIsoPrincipalOpen R N r).symm)
          ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y)).symm
            (Probe.constantAddEquivEval
              (Opens.grothendieckTopology
                (scheme (Localization.Away r) N))
              ((localizationSheafRestrictionFunctor R N r).obj Y)
              isTerminalTop b)) := by
  exact Submission.AffineAcyclicity.topSheafHomAddEquiv_symm_eval_terminal
    (Scheme.forgetToTop.mapIso
      (localizationProjIsoPrincipalOpen R N r).symm)
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y)
    (Submission.AffineAcyclicity.openImmersionImageTerminalIsTerminal
      (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)) b

lemma localizationTopSheafHomAddEquiv_symm_eval
    (r : R)
    (Y : Sheaf (Opens.grothendieckTopology (scheme R N)) AddCommGrpCat)
    (b : Submission.Cech.sheafCohomologyUnit
      (T := scheme (Localization.Away r) N) ⟶
        (localizationSheafRestrictionFunctor R N r).obj Y) :
    Probe.constantAddEquivEval
        (Opens.grothendieckTopology
          (↥(toSpec R N ⁻¹ᵁ basePrincipalOpen R r)))
        ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafEquivOver.functor.obj
          (Y.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)))
        isTerminalTop
        ((Submission.AffineAcyclicity.topSheafHomAddEquiv
          (Scheme.forgetToTop.mapIso
            (localizationProjIsoPrincipalOpen R N r).symm)
          ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y)).symm b) =
      (Submission.AffineAcyclicity.topSheafValueAddEquiv
        (Scheme.forgetToTop.mapIso
          (localizationProjIsoPrincipalOpen R N r).symm)
        ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafRestrict.obj Y)).symm
        (Probe.constantAddEquivEval
          (Opens.grothendieckTopology
            (scheme (Localization.Away r) N))
          ((localizationSheafRestrictionFunctor R N r).obj Y)
          isTerminalTop b) := by
  dsimp [Submission.AffineAcyclicity.topSheafHomAddEquiv]
  exact (Probe.constantAddEquivEval
    (Opens.grothendieckTopology
      (↥(toSpec R N ⁻¹ᵁ basePrincipalOpen R r)))
    ((toSpec R N ⁻¹ᵁ basePrincipalOpen R r).sheafEquivOver.functor.obj
      (Y.over (toSpec R N ⁻¹ᵁ basePrincipalOpen R r)))
    isTerminalTop).apply_symm_apply _

end

end Submission.ProjectiveSpace
