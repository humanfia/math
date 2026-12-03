-- Adapted from: here:o165
-- Actual point coefficient development by x0723 in this LOT tree.
import Submission.Lib.HS304PointWitt.PointCoefficients
import Submission.Lib.HS304PointWitt.ScalarLineDuality

/-!
# Coherent coefficient duality on the actual middle point category
-/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Lib.HS304PointWitt

open CategoryTheory CategoryTheory.Limits Opposite
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304MiddleDuality

noncomputable section

local instance pmcDerived (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance pmcTriangulated (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance pmcSheafLinear (X : TopCat.{0}) : CategoryTheory.Linear ℝ (RealSheaf X) :=
  realSheafLinear X
local instance pmcTestLinear (X : TopCat.{0}) : CategoryTheory.Linear ℝ (TestCategory X) :=
  testLinear X
local instance pmcCoefficientsLinear (X : TopCat.{0}) (k : ℤ) :
    (pointCoefficientFunctor X k).Linear ℝ := pointCoefficientFunctor_linear X k
local instance pmcCoefficientsAdditive (X : TopCat.{0}) (k : ℤ) :
    (pointCoefficientFunctor X k).Additive := pointCoefficientFunctor_additive X k

variable {X : TopCat.{0}} [Subsingleton X]

/-- The scalar-line coefficient model uses exactly actual cohomology and
actual point morphisms, not a chosen abstract equivalence of Witt groups. -/
def pointScalarLineModel (P : TestCategory X)
    (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (L : TestCategory X) (k : ℤ) (eL : L ≅ P⟦-k⟧) (x : X) :
    ScalarLineModel (pointCoefficientFunctor X k) (pointPureObjects X k) L where
  line_mem := by
    have hge : ((testToDerived X).obj (P⟦-k⟧)).IsGE k := by
      simpa only [neg_neg] using shift_isGE P eP (-k)
    have hle : ((testToDerived X).obj (P⟦-k⟧)).IsLE k := by
      simpa only [neg_neg] using shift_isLE P eP (-k)
    letI := hge
    letI := hle
    exact ⟨DerivedCategory.TStructure.t.isGE_of_iso ((testToDerived X).mapIso eL.symm) k,
      DerivedCategory.TStructure.t.isLE_of_iso ((testToDerived X).mapIso eL.symm) k⟩
  coefficient := pointCoefficient_lineIso P eP L k eL x
  hom_bijective A B hA hB := pointCoefficient_map_bijective A B k hA hB

/-- In any even translated point degree, an actual middle line form fixes a
natural coefficient duality with the canonical evaluation biduality equation. -/
def pointMiddleDualityData (D : Duality (TestCategory X))
    (hlinear : ∀ {A B : TestCategory X} (r : ℝ) (f : A ⟶ B),
      D.map (r • f) = r • D.map f)
    (P : TestCategory X) (eP : (testInclusion X).obj P ≅ realConstantComplex X)
    (k : ℤ) (eD : D.obj P ≅ P⟦-(2 * k)⟧)
    (q : D.Form) (eq : q.obj ≅ P⟦-k⟧) (x : X) :
    MiddleDualityData D (pointCoefficientFunctor X k) (pointPureObjects X k) := by
  let M := pointScalarLineModel P eP q.obj k eq x
  have hdual (A : TestCategory X) (hA : pointPureObjects X k A) :
      pointPureObjects X k (D.obj A) := by
    letI := hA.1
    letI := hA.2
    constructor
    · convert point_dual_isGE_of_isLE D P eP (2 * k) eD A k using 1 <;> omega
    · convert point_dual_isLE_of_isGE D P eP (2 * k) eD A k using 1 <;> omega
  apply scalarLineMiddleDualityData D hlinear q M hdual
  intro A hA
  letI := hA.1
  letI := hA.2
  exact point_pure_cohomology_finite D hlinear P eP (2 * k) eD A k x

end
end Submission.Lib.HS304PointWitt
