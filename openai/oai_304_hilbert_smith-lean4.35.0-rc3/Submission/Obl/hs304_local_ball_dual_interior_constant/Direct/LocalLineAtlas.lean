-- Adapted from this LOT tree, obligation o181, session x0840, commit 71d1ec6dda1fe4ad4add4fc5f94e1ed4c35d99a3,
-- Submission/Obl/hs304_local_point_ball_models/LocalLineAtlas.lean. Original source credits are retained below.
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.BallInteriorGeometry
import Submission.Obl.hs304_local_ball_dual_interior_constant.ScalarDualConstant
import Submission.Obl.hs304_local_ball_dual_interior_constant.Direct.RestrictionStalk

/-! Scalar chart rigidity for the actual cohomology sheaves of a local dual. -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology Opposite
open Submission.Lib.HS304SheafWitt
open scoped Submission.Lib.HS304SheafCharacters

namespace Submission.Obl.hs304_local_ball_dual_interior_constant.Direct

noncomputable section

local instance localLineAtlasLinear (X : TopCat.{0}) : Linear ℝ (RealSheaf X) := realSheafLinear X
local instance localLineAtlasChoice (X : TopCat.{0}) :
    HasDerivedCategory (RealSheaf X) := derivedChoice X
local instance localLineAtlasTriangulated {X : TestSpace} (L : LocalCategoryData X) :
    L.objects.IsTriangulated := L.triangulated

theorem scalar_endomorphisms_of_iso {C : Type*} [Category* C] [Preadditive C] [Linear ℝ C]
    {A B : C} (e : A ≅ B) (hB : ∀ f : B ⟶ B, ∃ r : ℝ, f = r • 𝟙 B) :
    ∀ f : A ⟶ A, ∃ r : ℝ, f = r • 𝟙 A := by
  intro f
  obtain ⟨r, hr⟩ := hB (e.inv ≫ f ≫ e.hom)
  refine ⟨r, ?_⟩
  have he := congrArg (fun g => e.hom ≫ g ≫ e.inv) hr
  simpa only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id,
    Category.id_comp, Category.comp_id, Linear.comp_smul, Linear.smul_comp] using he

variable {j : ℕ} {L : ∀ X : TestSpace, LocalCategoryData X} (M : LocalTheory j L)

/-- Every preconnected restriction has scalar endomorphisms on the sole
cohomology sheaf of a dual constant. -/
theorem localDualRestriction_scalar_endomorphisms (X U : TestSpace)
    (i : C(U.top, X.top)) (hi : IsOpenEmbedding i) [PreconnectedSpace U.top]
    (A : LocalCategory (L X)) (ai : A.obj ≅ realConstantComplex X.top) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X.top ((M.duality X).obj A).obj r)) :
    ∀ f : (openSheafRestriction i hi).obj
        (cohomologySheaf X.top ((M.duality X).obj A).obj q) ⟶
      (openSheafRestriction i hi).obj
        (cohomologySheaf X.top ((M.duality X).obj A).obj q),
      ∃ r : ℝ, f = r • 𝟙 _ := by
  let B := (M.restrict X U i hi).functor.obj A
  let bi := localRestrictionRealConstantIso M X U i hi A ai
  let e := localConstantDualRestrictionSheafIso M X U i hi A B ai bi q
  apply scalar_endomorphisms_of_iso e
  apply constantDualCohomology_end_scalar M U B bi q
  intro r hr
  exact localConstantDualRestriction_isZero M X U i hi A B ai bi r (hc r hr)

/-- On a simply connected Euclidean open model, a concentrated local dual
of a constant is the constant line as soon as its actual stalks are lines. -/
theorem localDualConstantIsoOfLineStalks (X : TestSpace)
    [SimplyConnectedSpace X.top] [LocallyPathConnectedSpace X.top]
    (A : LocalCategory (L X)) (ai : A.obj ≅ realConstantComplex X.top) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf X.top ((M.duality X).obj A).obj r))
    (hl : ∀ x, Nonempty ((scalarStalk X.top x).obj
      (cohomologySheaf X.top ((M.duality X).obj A).obj q) ≃ₗ[ℝ] ℝ))
    {n : ℕ} (a : C(X.top, EuclideanSpace ℝ (Fin n))) (ha : IsOpenEmbedding a)
    (x : X.top) :
    Nonempty (cohomologySheaf X.top ((M.duality X).obj A).obj q ≅ realConstant X.top) := by
  apply constantIso_of_scalar_chart_basis _ hl
    (constantDualCohomology_end_scalar M X A ai q hc) _ x
  intro y N hy
  obtain ⟨V, i, hi, hV, hyV, hVN⟩ := euclidean_chart_basis a ha y N hy
  letI : PreconnectedSpace (TestSpace.euclideanOpen n V).top := hV
  refine ⟨(TestSpace.euclideanOpen n V).top, i, hi, hV, hyV, hVN, ?_⟩
  exact localDualRestriction_scalar_endomorphisms M X (TestSpace.euclideanOpen n V)
    i.hom hi A ai q hc

/-- This produces the exact interior over-site isomorphism in the parent
statement from the numerical actual interior stalk lines. -/
theorem ballInterior_constant_of_line_stalks (n : ℕ)
    (A : LocalCategory (L (TestSpace.closedBall n)))
    (ai : A.obj ≅ realConstantComplex (TestSpace.closedBall n).top) (q : ℤ)
    (hc : ∀ r : ℤ, r ≠ q → IsZero
      (cohomologySheaf (TestSpace.closedBall n).top ((M.duality (TestSpace.closedBall n)).obj A).obj r))
    (hl : ∀ z : (TestSpace.closedBall n).top, z ∈ ballInteriorOpen n → Nonempty
      ((scalarStalk (TestSpace.closedBall n).top z).obj
        (cohomologySheaf (TestSpace.closedBall n).top
          ((M.duality (TestSpace.closedBall n)).obj A).obj q) ≃ₗ[ℝ] ℝ)) :
    Nonempty (onBallInterior n (cohomologySheaf (TestSpace.closedBall n).top
      ((M.duality (TestSpace.closedBall n)).obj A).obj q) ≅
      onBallInterior n (realConstant (TestSpace.closedBall n).top)) := by
  let X := TestSpace.closedBall n
  let U := ballInteriorTest n
  let i := ballInteriorSiteInclusion n
  let hi := ballInteriorSiteInclusion_open n
  let B := (M.restrict X U i hi).functor.obj A
  let bi := localRestrictionRealConstantIso M X U i hi A ai
  letI : ContractibleSpace U.top := ballInterior_contractible n
  letI : LocallyPathConnectedSpace U.top := ballInterior_locallyPathConnected n
  have hcB : ∀ r : ℤ, r ≠ q → IsZero (cohomologySheaf U.top ((M.duality U).obj B).obj r) :=
    fun r hr => localConstantDualRestriction_isZero M X U i hi A B ai bi r (hc r hr)
  have hlB : ∀ x, Nonempty ((scalarStalk U.top x).obj
      (cohomologySheaf U.top ((M.duality U).obj B).obj q) ≃ₗ[ℝ] ℝ) := by
    intro x
    let e := localConstantDualRestrictionStalkIso M X U i hi A B ai bi q x
    exact ⟨e.symm.toLinearEquiv.trans (Classical.choice (hl x.val x.property))⟩
  let x : U.top := ⟨⟨0, Metric.mem_closedBall_self zero_le_one⟩,
    Metric.mem_ball_self zero_lt_one⟩
  obtain ⟨e⟩ := localDualConstantIsoOfLineStalks M U B bi q hcB hlB
    (ballInteriorCoordinate n) (ballInteriorCoordinate_open n) x
  exact ⟨onBallInteriorIsoOfRestriction n _
    (localConstantDualRestrictionSheafIso M X U i hi A B ai bi q ≪≫ e)⟩

end

end Submission.Obl.hs304_local_ball_dual_interior_constant.Direct
