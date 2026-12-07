import Submission.Obl.hs304_local_verdier_theory_exists.GeometricDerivedBiduality
import Submission.Obl.hs304_local_verdier_theory_exists.ScalarDescent
import Submission.Lib.HS304CompactSourceFunctors.DerivedLinear

/-! The same concrete compact-cutoff weak duality preserves actual real
coefficient scalars, before and after normalized bounded derived descent. -/

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_verdier_theory_exists

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CompactSourceFunctors

noncomputable section

-- Adapted from this LOT tree, o164, session x0609, commit
-- 33954bf9a009ec7e607466f4a4f89aff5526a621,
-- Submission/Obl/hs304_compact_source_duality/CompactDual/Linear.lean.
theorem leftAdjoint_linear_of_right (R : Type*) [Semiring R]
    {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Linear R C] [Linear R D] {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) [G.Linear R] :
    F.Linear R := by
  apply (Functor.linear_iff R F).mpr
  intro X r
  apply (adj.homEquiv X (F.obj X)).injective
  rw [adj.homEquiv_unit, adj.homEquiv_unit]
  calc
    adj.unit.app X ≫ G.map (F.map (r • 𝟙 X)) = (r • 𝟙 X) ≫ adj.unit.app X :=
      (adj.unit.naturality (r • 𝟙 X)).symm
    _ = r • adj.unit.app X := by simp
    _ = adj.unit.app X ≫ G.map (r • 𝟙 (F.obj X)) := by simp

local instance geometricScalarSheaf (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X

/-- The actual sheafification left adjoint preserves coefficient scalars. -/
theorem realSheafification_linear (X : TopCat.{0}) :
    (presheafToSheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).Linear ℝ := by
  letI : (sheafToPresheaf (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ)).Linear ℝ :=
    { map_smul := fun f r => rfl }
  exact leftAdjoint_linear_of_right ℝ
    (sheafificationAdjunction (Opens.grothendieckTopology X) (ModuleCat.{0} ℝ))

-- The following coefficientwise proof is adapted from the same x0609 source,
-- stated on ordinary real morphisms to avoid choosing a new opposite scalar action.
theorem actualCompactDualPresheaf_map_smul {X : TopCat.{0}} [T2Space X]
    {F G : RealSheaf X} (r : ℝ) (a : F ⟶ G) :
    (Geometric.compactDualPresheafFunctor (K := ℝ) (X := X)).map (r • a).op =
      r • (Geometric.compactDualPresheafFunctor (K := ℝ) (X := X)).map a.op := by
  apply NatTrans.ext
  funext U
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro φ
  change Module.Dual ℝ (Geometric.compactSections G U.unop) at φ
  apply LinearMap.ext
  intro s
  change φ (Geometric.compactSectionsMap (r • a) U.unop s) =
    r • φ (Geometric.compactSectionsMap a U.unop s)
  have he : Geometric.compactSectionsMap (r • a) U.unop s =
      r • Geometric.compactSectionsMap a U.unop s := Subtype.ext rfl
  rw [he, map_smul]

/-- Sheafification preserves the concrete raw dual's real scalar formula. -/
theorem actualRawCompactDual_map_smul {X : TopCat.{0}} [T2Space X]
    {F G : RealSheaf X} (r : ℝ) (a : F ⟶ G) :
    (Geometric.rawCompactDualFunctor (K := ℝ) (X := X)).map (r • a).op =
      r • (Geometric.rawCompactDualFunctor (K := ℝ) (X := X)).map a.op := by
  letI := realSheafification_linear X
  change (presheafToSheaf _ _).map
      ((Geometric.compactDualPresheafFunctor (K := ℝ) (X := X)).map (r • a).op) = _
  rw [actualCompactDualPresheaf_map_smul, Functor.map_smul]
  rfl

local instance geometricScalarT2 (X : TestSpace) : T2Space X.top := testSpace_t2 X
local instance geometricScalarLC (X : TestSpace) : LocallyCompactSpace X.top := testSpace_locallyCompact X
local instance geometricScalarDerived (X : TestSpace) : HasDerivedCategory (RealSheaf X.top) := derivedChoice X.top
local instance geometricScalarAdditive (X : TestSpace) :
    (actualFlabbyBiduality X).functor.Additive := actualFlabbyBiduality_additive X

/-- The actual coefficient weak biduality preserves the specified real scalars. -/
theorem actualFlabbyBiduality_map_smul (X : TestSpace)
    {F G : Geometric.FlasqueSheaf ℝ X.top} (r : ℝ) (a : F ⟶ G) :
    (actualFlabbyBiduality X).map (r • a) = r • (actualFlabbyBiduality X).map a := by
  apply ObjectProperty.hom_ext
  exact actualRawCompactDual_map_smul r a.hom

/-- Every prescribed odd normalization retains real scalarity on the actual
native bounded derived category and the actual descended evaluation. -/
theorem actualNormalizedBoundedDerivedBiduality_map_smul (j : ℕ) (X : TestSpace)
    {A B : (DerivedCategory.TStructure.t (C := RealSheaf X.top)).bounded.FullSubcategory}
    (r : ℝ) (f : A ⟶ B) :
    (actualNormalizedBoundedDerivedBiduality j X).map (r • f) =
      r • (actualNormalizedBoundedDerivedBiduality j X).map f :=
  normalizedBoundedCoefficientBidualityOfUnshifted_map_smul ℝ
    (Geometric.flasqueSheaves ℝ X.top) (actualFlabbyBiduality X)
    (fun {_ _} r f => actualFlabbyBiduality_map_smul X r f) j
    (fun F hF => @actualFlabby_contains_injectives X F hF)
    (actualFlabbyHomotopy_bounded X) (actualFlabbyHomotopy_denominators X) r f

end
end Submission.Obl.hs304_local_verdier_theory_exists
