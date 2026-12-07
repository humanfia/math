import Submission.Obl.hs304_local_sheet_witt_comparison.BaseChange
import Submission.Obl.hs304_local_sheet_witt_comparison.CoverTopology
import Submission.Obl.hs304_compact_source_germ_calculus.TestSpaces
import Submission.Obl.hs304_local_sphere_pairing_symmetry.ConstantRestriction

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Submission.Obl.hs304_local_sheet_witt_comparison

open CategoryTheory CategoryTheory.Limits Set Topology
open Submission.Lib.HS304SheafWitt
open Submission.Seed.HSPort.hs_newman.Cyclic
open Submission.Obl.hs304_compact_source_germ_calculus

noncomputable section

local instance coverGeometryInst1 (X : TopCat.{0}) : HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance coverGeometryInst2 (X : TopCat.{0}) : (testObjects X).IsTriangulated :=
  testObjects_triangulated X
local instance coverGeometryInst3 {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

/-- The complete inverse image is an actual locally closed Euclidean test space. -/
def chartPreimage (X Y U : TestSpace) (f : C(X.top, Y.top))
    (i : C(U.top, Y.top)) (hi : IsOpenEmbedding i) : TestSpace :=
  openTestSpace X ⟨f ⁻¹' range i, hi.isOpen_range.preimage f.continuous⟩

/-- The open inclusion of the full inverse image. -/
def chartPreimageInclusion (X Y U : TestSpace) (f : C(X.top, Y.top))
    (i : C(U.top, Y.top)) (hi : IsOpenEmbedding i) :
    C((chartPreimage X Y U f i hi).top, X.top) :=
  ⟨Subtype.val, continuous_subtype_val⟩

theorem chartPreimageInclusion_open (X Y U : TestSpace) (f : C(X.top, Y.top))
    (i : C(U.top, Y.top)) (hi : IsOpenEmbedding i) :
    IsOpenEmbedding (chartPreimageInclusion X Y U f i hi) :=
  (hi.isOpen_range.preimage f.continuous).isOpenEmbedding_subtypeVal

/-- The cover chart supplies the proper map from the full inverse image to
the target chart. The forms and their pairings remain the specified ones. -/
def coverBaseChangeIsometry {j : ℕ} (T : Geometry j)
    (X Y U : TestSpace) (f : C(X.top, Y.top)) (hf : IsProperMap f)
    (i : C(U.top, Y.top)) (hi : IsOpenEmbedding i)
    {y : Y.top} {ι : Type} [Finite ι] (c : CoverChart f y ι)
    (hbase : ∀ u, i u ∈ c.base) (A : (T.duality X).Form) :
    (((T.push X Y f).comp (chartRestriction T Y U i hi)).mapForm A).Isometry
      (((chartRestriction T X (chartPreimage X Y U f i hi)
          (chartPreimageInclusion X Y U f i hi)
          (chartPreimageInclusion_open X Y U f i hi)).comp
        (T.localTheory.proper (chartPreimage X Y U f i hi) U
          (coverProjection c i hi hbase) (coverProjection_proper c i hi hbase)).toDualityFunctor).mapForm A) :=
  chart_push_baseChange_isometry T X Y (chartPreimage X Y U f i hi) U
    f (coverProjection c i hi hbase) (chartPreimageInclusion X Y U f i hi) i
    hf (coverProjection_proper c i hi hbase)
    (chartPreimageInclusion_open X Y U f i hi) hi
    (coverProjection_pullback c i hi hbase) A

/-- Actual inclusion and open restriction carry a constant underlying object
to the constant object on the chart. -/
def chartRestrictionConstantIso {j : ℕ} (T : Geometry j) (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i)
    (A : TestCategory X.top) (hA : A.obj ≅ realConstantComplex X.top) :
    ((chartRestriction T X U i hi).functor.obj A).obj ≅ realConstantComplex U.top :=
  (T.localTheory.restrictionUnderlying X U i hi).app
      ((T.inclusionDuality X).functor.obj A) ≪≫
    (T.localTheory.ambientRestriction X U i hi).functor.mapIso
      ((localInclusion (T.localData X)).mapIso ((T.inclusionUnderlying X).app A) ≪≫ hA) ≪≫
    Submission.Obl.hs304_local_sphere_pairing_symmetry.restrictionConstantIso i hi
      (T.localTheory.ambientRestriction X U i hi)

end

end Submission.Obl.hs304_local_sheet_witt_comparison
