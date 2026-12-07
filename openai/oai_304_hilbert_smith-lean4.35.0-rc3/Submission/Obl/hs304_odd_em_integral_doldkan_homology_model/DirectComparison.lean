module

public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.Model
public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.CocycleMap
public import Submission.Obl.hs304_odd_em_integral_doldkan_homology_model.BoundaryLifting
public import Mathlib.AlgebraicTopology.SingularHomology.Basic

@[expose] public section

open CategoryTheory

namespace Submission.Obl.hs304_odd_em_integral_doldkan_homology_model

noncomputable section

/-- A boundary-lifting integral cocycle gives the required comparison in every degree. -/
def comparisonOfCocycleLifting (Y : TopCat.{0}) (n : ℕ)
    (c : (TopCat.toSSet.obj Y).chainComplex (ModuleCat.of ℤ ℤ) ⟶
      (HomologicalComplex.single (ModuleCat ℤ) (.down ℕ) n).obj (ModuleCat.of ℤ ℤ))
    (hc : LiftsBoundaries (cocycleMap n c)) (q : ℕ) :
    (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) q).obj
      (ModuleCat.of ℚ ℚ)).obj Y) ≃ₗ[ℚ]
      ((model (AddCommGrpCat.of ℤ) n).chainComplex (ModuleCat.of ℚ ℚ)).homology q :=
  (homologyIsoOfLiftsBoundaries (cocycleMap n c) hc (ModuleCat.of ℚ ℚ) q).toLinearEquiv

end

end Submission.Obl.hs304_odd_em_integral_doldkan_homology_model
