import Submission.Obl.hs304_rational_bisimplicial_diagonal_total.EilenbergZilber

open CategoryTheory CategoryTheory.MonoidalCategory

noncomputable section
namespace Submission.Obl.hs304_rational_additive_bar_natural_formality.ProductChains

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The diagonal of the accepted external-product construction is the
pointwise product of simplicial sets. -/
private def pointwiseProductIso (X Y : SSet.{0}) :
    Submission.Obl.hs304_rational_bisimplicial_diagonal_total.BisimplicialChains.diagonal.obj
      (Submission.Obl.hs304_rational_bisimplicial_diagonal_total.ProductTensor.externalProduct X Y) ≅
        X ⊗ Y :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by
    intro i j f
    apply ConcreteCategory.hom_ext
    rintro ⟨x, y⟩
    rfl)

/-- Rational product homology is tensor homology, using the gate-accepted
natural Eilenberg--Zilber comparison from o159. -/
def productHomologyEquiv (X Y : SSet.{0}) (q : ℕ) :
    SSet.homology (C := ModuleCat.{0} ℚ) (X ⊗ Y) (ModuleCat.of ℚ ℚ) q ≃ₗ[ℚ]
      (SSet.chainComplex (C := ModuleCat.{0} ℚ) X (ModuleCat.of ℚ ℚ) ⊗
        SSet.chainComplex (C := ModuleCat.{0} ℚ) Y (ModuleCat.of ℚ ℚ)).homology q := by
  let d := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) q).mapIso
    (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).mapIso
      (pointwiseProductIso X Y).symm)
  let e := Submission.Obl.hs304_rational_bisimplicial_diagonal_total.EilenbergZilber.productEquivalence
    ℚ X Y
  exact d.toLinearEquiv.trans (e.toHomologyIso q).toLinearEquiv

end Submission.Obl.hs304_rational_additive_bar_natural_formality.ProductChains
