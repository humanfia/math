import Submission.Lib.HS304SheafWitt
import Submission.Lib.HS304SheafCharacters.ConstantSheafComparison

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.hs304_ball_dual_basis_sections

open CategoryTheory Opposite TopologicalSpace
open Submission.Lib.HS304SheafWitt

noncomputable section

/-- The literal indexing property used in the frozen statement. -/
def smallBallProperty (n : ℕ) : ObjectProperty (Opens (TestSpace.closedBall n).top) :=
  fun U => ∃ (c : EuclideanSpace ℝ (Fin n)) (r : ℝ),
    0 < r ∧ Metric.closedBall c r ⊆ Metric.ball 0 1 ∧
      (U : Set (TestSpace.closedBall n).top) =
        (Subtype.val : (TestSpace.closedBall n).top → EuclideanSpace ℝ (Fin n)) ⁻¹'
          Metric.ball c r

/-- A basis open has exactly the topology of its Euclidean ball. -/
def smallBallHomeomorph (n : ℕ) (U : Opens (TestSpace.closedBall n).top)
    (c : EuclideanSpace ℝ (Fin n)) (r : ℝ)
    (hcr : Metric.closedBall c r ⊆ Metric.ball 0 1)
    (hU : (U : Set (TestSpace.closedBall n).top) =
      (Subtype.val : (TestSpace.closedBall n).top → EuclideanSpace ℝ (Fin n)) ⁻¹'
        Metric.ball c r) : U ≃ₜ Metric.ball c r where
  toFun x := ⟨x.1.1, (Set.ext_iff.mp hU x.1).mp x.2⟩
  invFun x := ⟨⟨x.1, Metric.ball_subset_closedBall (hcr (Metric.ball_subset_closedBall x.2))⟩,
    (Set.ext_iff.mp hU _).mpr x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- The positive-radius basis balls are nonempty and connected, also for n=0. -/
theorem smallBall_connected (n : ℕ)
    (U : (smallBallProperty n).FullSubcategory) : ConnectedSpace U.obj := by
  obtain ⟨c, r, hr, hcr, hU⟩ := U.property
  let e := smallBallHomeomorph n U.obj c r hcr hU
  haveI : ConnectedSpace (Metric.ball c r) :=
    Subtype.connectedSpace (convex_ball c r |>.isConnected (Metric.nonempty_ball.mpr hr))
  exact e.connectedSpace_iff.mpr inferInstance

/-- On a nonempty connected open, every locally constant section is a constant. -/
def locallyConstantScalarEquiv {X : Type} [TopologicalSpace X] [ConnectedSpace X] :
    ℝ ≃ₗ[ℝ] LocallyConstant X ℝ :=
  LinearEquiv.ofBijective
    { toFun := LocallyConstant.const X
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
    ⟨by
      intro a b h
      exact congrArg (fun f : LocallyConstant X ℝ => f (Classical.arbitrary X)) h,
      by
        intro f
        refine ⟨f (Classical.arbitrary X), ?_⟩
        ext x
        exact f.isLocallyConstant.apply_eq_of_preconnectedSpace _ _⟩

/-- Constants in every basis ball, compatibly with every inclusion. -/
def basisConstantSectionsIso (n : ℕ) :
    (ObjectProperty.ι (smallBallProperty n)).op ⋙
        (realConstant (TestSpace.closedBall n).top).obj ≅
      (Functor.const ((smallBallProperty n).FullSubcategory)ᵒᵖ).obj (ModuleCat.of ℝ ℝ) := by
  letI (U : (smallBallProperty n).FullSubcategory) : ConnectedSpace U.obj :=
    smallBall_connected n U
  let e := Submission.Lib.HS304SheafCharacters.constantSheafLocallyConstantIso
    ℝ (TestSpace.closedBall n).top
  refine Functor.isoWhiskerLeft _
      ((sheafToPresheaf _ _).mapIso e) ≪≫ ?_
  exact (NatIso.ofComponents
    (fun U => (locallyConstantScalarEquiv (X := U.unop.obj)).toModuleIso)
    (by intro U V f; ext a x; rfl)).symm

end

end Submission.Obl.hs304_ball_dual_basis_sections
