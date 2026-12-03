import Submission.Obl.hs304_compact_cylinder_neutral.AbstractCylinder
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderComparison
import Submission.Obl.hs304_compact_cylinder_neutral.CylinderTopology

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_compact_cylinder_neutral

open CategoryTheory CategoryTheory.Limits
open Submission.Lib.HS304SheafWitt

noncomputable section

local instance endpointFamilyTriangulated (Y : TopCat.{0}) :
    (testObjects Y).IsTriangulated := testObjects_triangulated Y
local instance endpointFamilyLinear (Y : TopCat.{0}) : Linear ℝ (TestCategory Y) := testLinear Y

/-- The frozen family comparisons convert geometric cylinder data into the
required endpoint relation, including arbitrary representatives of the slices.
The extraction follows this obligation's x0720/Assembly.lean family argument,
using the shared AbstractCylinder API directly. -/
theorem endpoint_relations_family_ofCylinderData
    (D : ∀ X : TestSpace, Duality (TestCategory X.top))
    (hD : ∀ X : TestSpace, (D X).IsExact)
    (F : ∀ (X Y : TestSpace) (_f : C(X.top, Y.top)), ExactDualityFunctor (D X) (D Y))
    (hId : ∀ X : TestSpace, Nonempty (DualityFunctor.IdentityComparison
      (F X X (ContinuousMap.id X.top)).toDualityFunctor))
    (hComp : ∀ (X Y Z : TestSpace) (f : C(X.top, Y.top)) (g : C(Y.top, Z.top)),
      Nonempty (DualityFunctor.CompositionComparison (F X Y f).toDualityFunctor
        (F Y Z g).toDualityFunctor (F X Z (g.comp f)).toDualityFunctor))
    (hData : ∀ (X Z : TestSpace) (_hX : CompactSpace X.top)
        (e : unitInterval × X.top ≃ₜ Z.top),
      Nonempty (AbstractCylinder.CylinderData
        (F X Z (cylinderSlice e 0)).functor (F X Z (cylinderSlice e 1)).functor
        (F Z X (cylinderProjection e)).functor)) :
    ∀ (X Z : TestSpace) (_hX : CompactSpace X.top) (e : unitInterval × X.top ≃ₜ Z.top)
      (s t : C(X.top, Z.top)), (∀ x, s x = e (0, x)) → (∀ x, t x = e (1, x)) →
      ∀ A : (D X).Form, ∃ B W : (D Z).Form,
        ((F X Z t).toDualityFunctor.mapForm A).IsOpposite B ∧
        ((F X Z s).toDualityFunctor.mapForm A).IsOrthogonalSum B W ∧ W.IsNeutral := by
  intro X Z hX e s t hs ht A
  have hs' : s = cylinderSlice e 0 := by ext x; exact hs x
  have ht' : t = cylinderSlice e 1 := by ext x; exact ht x
  subst s
  subst t
  obtain ⟨c₀⟩ := hComp X Z X (cylinderSlice e 0) (cylinderProjection e)
  obtain ⟨c₁⟩ := hComp X Z X (cylinderSlice e 1) (cylinderProjection e)
  rw [cylinderProjection_comp_slice] at c₀ c₁
  obtain ⟨ident⟩ := hId X
  obtain ⟨cd⟩ := hData X Z hX e
  exact AbstractCylinder.endpoint_neutral_data (hD Z)
    (F X Z (cylinderSlice e 0)) (F X Z (cylinderSlice e 1))
    (F Z X (cylinderProjection e)) cd
    (identityComparisonComp c₀ ident) (identityComparisonComp c₁ ident) A

end
end Submission.Obl.hs304_compact_cylinder_neutral
