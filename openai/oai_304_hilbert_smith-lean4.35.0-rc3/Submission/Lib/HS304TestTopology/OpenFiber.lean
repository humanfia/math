-- Adapted from: here:o028
import Submission.Lib.HS304TestTopology.OpenRestriction

/-!
# The fibers over an open base region

Restricting a projection to an open region does not change its fibers.
Consequently the accepted compact zero-dimensional exactness and derived
comparison theorems apply to that restricted projection as well.
-/

namespace Submission.Lib.HS304TestTopology

open CategoryTheory TopologicalSpace Topology Set
open Submission.Lib.HS304CoefficientSheaf

noncomputable def restrictedProjection_fiberHomeomorph {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) (y : U) :
    ((restrictedProjection q U) ⁻¹' {y}) ≃ₜ (q ⁻¹' {y.1}) where
  toFun x := ⟨x.1.1, congrArg Subtype.val x.2⟩
  invFun x := ⟨⟨x.1, by
    change q x.1 ∈ U
    rw [show q x.1 = y.1 from x.2]
    exact y.2⟩, Subtype.ext x.2⟩
  left_inv x := by apply Subtype.ext; apply Subtype.ext; rfl
  right_inv x := Subtype.ext rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact continuous_subtype_val

theorem restrictedProjection_isClosedMap {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (hq : IsClosedMap q) : IsClosedMap (restrictedProjection q U) :=
  hq.restrictPreimage (U : Set Y)

theorem restrictedProjection_isCompact_fiber {X Y : TopCat.{0}} (q : X ⟶ Y)
    (U : Opens Y) (y : U) (hK : IsCompact (q ⁻¹' {y.1})) :
    IsCompact ((restrictedProjection q U) ⁻¹' {y}) := by
  letI : CompactSpace (q ⁻¹' {y.1}) := isCompact_iff_compactSpace.mp hK
  exact isCompact_iff_compactSpace.mpr
    (restrictedProjection_fiberHomeomorph q U y).symm.compactSpace

theorem restrictedProjection_totallyDisconnected_fiber {X Y : TopCat.{0}}
    (q : X ⟶ Y) (U : Opens Y) (y : U)
    (hzero : TotallyDisconnectedSpace (q ⁻¹' {y.1})) :
    TotallyDisconnectedSpace ((restrictedProjection q U) ⁻¹' {y}) := by
  letI := hzero
  exact (restrictedProjection_fiberHomeomorph q U y).isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)

/-- The actual direct-image functor on an open region is exact under the
same compact zero-dimensional fiber hypotheses as the original map. -/
theorem restrictedProjection_pushforward_exact (R : Type) [Ring R]
    {X Y : TopCat.{0}} [T2Space X] (q : X ⟶ Y) (U : Opens Y)
    (hq : IsClosedMap q) (hK : ∀ y : Y, IsCompact (q ⁻¹' {y}))
    (hzero : ∀ y : Y, TotallyDisconnectedSpace (q ⁻¹' {y})) :
    (TopCat.Sheaf.pushforward (ModuleCat.{0} R) (restrictedProjection q U)).PreservesHomology :=
  closed_zeroDimensional_pushforward_exact R (restrictedProjection q U)
    (restrictedProjection_isClosedMap q U hq)
    (fun y => restrictedProjection_isCompact_fiber q U y (hK y.1))
    (fun y => restrictedProjection_totallyDisconnected_fiber q U y (hzero y.1))

end Submission.Lib.HS304TestTopology
