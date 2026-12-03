import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.RawDualModels.NativeDerived

/-! The specified coefficient comparison induces its actual native homotopy
comparison, prior to localization or any reflexivity restriction. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists
open CategoryTheory Opposite
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors
open CompactSectionModels
noncomputable section

local instance flabbyHomotopyT2 (X : TestSpace) : T2Space X.top := testSpace_t2 X
local instance flabbyHomotopyLC (X : TestSpace) : LocallyCompactSpace X.top := testSpace_locallyCompact X
local instance flabbyHomotopyChoice (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance flabbyHomotopyAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X
local instance flabbyHomotopyRawAdditive (X : TestSpace) :
    (rawCompactDualFunctor (K := ℝ) (X := X.top)).Additive := rawCompactDualFunctor_additive

-- Adapted from this LOT tree, o168, session x0894, commit
-- 14eb89a821698e3d0803165c1edbafe7bc60687d,
-- Submission/Obl/hs304_normalized_reflexive_verdier/CoefficientDualComparison.lean.
-- Its cochain comparison is our already verified coefficientModelDualComplexIso.
/-- The ordinary specified raw-functor comparison descends to the actual
native homotopy quotient. -/
def actualFlabbyHomotopyUnderlyingIso (X : TestSpace) :
    (homotopyBiduality (actualFlabbyBiduality X)).functor ⋙
        coefficientModelInclusion (Geometric.flasqueSheaves ℝ X.top) ≅
      (coefficientModelInclusion (Geometric.flasqueSheaves ℝ X.top)).op ⋙
        contravariantHomotopyFunctor (rawCompactDualFunctor (K := ℝ) (X := X.top)) :=
  NatIso.ofComponents (fun K =>
    (HomotopyCategory.quotient (RealSheaf X.top) (.up ℤ)).mapIso
      ((coefficientModelDualComplexIso (Geometric.flasqueSheaves ℝ X.top)
        (actualFlabbyBiduality X).functor (actualFlabbyUnderlyingIso X)).app (op K.unop.as))) (by
    intro K L f
    change (coefficientModelInclusion (Geometric.flasqueSheaves ℝ X.top)).map
      ((bidualHomotopyFunctor (actualFlabbyBiduality X)).map f) ≫ _ = _
    obtain ⟨g, hg⟩ :=
      (HomotopyCategory.quotient (Geometric.FlasqueSheaf ℝ X.top) (.up ℤ)).map_surjective f.unop
    have hg' := congrArg Quiver.Hom.op hg
    dsimp only [Quiver.Hom.op_unop] at hg'
    rw [← hg']
    have h := (HomotopyCategory.quotient (RealSheaf X.top) (.up ℤ)).congr_map
      ((coefficientModelDualComplexIso (Geometric.flasqueSheaves ℝ X.top)
        (actualFlabbyBiduality X).functor (actualFlabbyUnderlyingIso X)).hom.naturality g.op)
    simpa [bidualHomotopyFunctor, bidualHomotopyFunctorCovariant,
      coefficientModelInclusion, Functor.mapHomotopyCategory, cochainDual,
      contravariantComplexFunctor,
      contravariantHomotopyFunctor, contravariantHomotopyFunctorCovariant,
      CategoryTheory.Quotient.lift, CategoryTheory.Quotient.functor,
      HomotopyCategory.quotient, Functor.map_comp] using h)

end
end Submission.Obl.hs304_local_verdier_theory_exists
