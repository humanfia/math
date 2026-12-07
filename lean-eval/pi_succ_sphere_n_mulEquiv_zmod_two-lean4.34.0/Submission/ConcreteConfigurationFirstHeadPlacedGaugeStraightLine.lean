import Mathlib
import Submission.ConcreteConfigurationFirstHeadPlacedGaugeEntry
import Submission.SameFiberStraightLineComparison

/-!
# Straight-line closure of the placed first-head gauge entry

The finite discrepancy gauge and the canonical placement of the literal first
compact head already have the same zero fiber.  Equality of zero fibers alone
does not make the affine interpolation of their defining maps regular: it can
create new zeros away from the fiber, or its derivative can lose rank on the
fiber.

This file isolates exactly that remaining analytic check for these two
concrete endpoints.  `StraightLineAdmissibility` has one field: throughout the
closed interpolation interval, the affine family has the prescribed zero
fiber and is regular there.  Everything else (joint smoothness and both exact
endpoint equations) is automatic, so the field constructs the previously
abstract `PlacedGaugeHomotopy` directly.

For a more elementary sufficient criterion, `AlignedData` specializes the
existing `SameFiberStraightLineComparison`: nonnegative pointwise pairing
prevents new zeros, while equality of first jets on the common fiber preserves
surjectivity.  The common-fiber equality itself is discharged from the two
already-proved canonical-target-union theorems.
-/

set_option autoImplicit false

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace ConcreteConfigurationFirstHeadPlacedGaugeStraightLine

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

local notation "E" => EuclideanSpace ℝ (Fin (m + 3))
local notation "Fₙ" => EuclideanSpace ℝ (Fin (m + 2))

variable {hm : 0 < m}
variable {M : SignedFramedOrbitEquiv
  (ConcreteConfigurationConfigure.field m : TamedField B.fls)
  (firstSourceField Z kind tail)
  B.fiberSign (firstSourceFlat Z kind tail).sign}
variable {F : M.ActualFrameLoopMatch}

/-- Literal affine interpolation between the finite-gauge endpoint and the
placed literal first-head endpoint. -/
def straightMap (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch) (s : ℝ) (x : E) : Fₙ :=
  (1 - s) • (discrepancyHomotopy hm M F).toCobordism.X₁.g x +
    s • (firstSourcePlacement hm Z kind tail).endpointX.g x

/-- The exact remaining analytic assertion for the literal affine family.
It is deliberately one field: every non-analytic `DefiningMapHomotopy`
obligation is proved below from the endpoint definitions. -/
structure StraightLineAdmissibility
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch) : Prop where
  zeroFiber_regular : ∀ s : ℝ, 0 ≤ s → s ≤ 1 →
    {x : E | straightMap hm M F s x = 0} =
        (discrepancyHomotopy hm M F).toCobordism.X₁.fiber ∧
      ∀ x ∈ (discrepancyHomotopy hm M F).toCobordism.X₁.fiber,
        Function.Surjective (fderiv ℝ (straightMap hm M F s) x)

namespace StraightLineAdmissibility

variable (D : StraightLineAdmissibility hm M F)

theorem straightMap_smooth :
    ContDiff ℝ ∞ (fun p : ℝ × E => straightMap hm M F p.1 p.2) := by
  exact ((contDiff_const.sub contDiff_fst).smul
      ((discrepancyHomotopy hm M F).toCobordism.X₁.smooth.comp
        contDiff_snd)).add
    (contDiff_fst.smul
      ((firstSourcePlacement hm Z kind tail).endpointX.smooth.comp
        contDiff_snd))

@[simp] theorem straightMap_zero : straightMap hm M F 0 =
    (discrepancyHomotopy hm M F).toCobordism.X₁.g := by
  funext x
  simp [straightMap]

@[simp] theorem straightMap_one : straightMap hm M F 1 =
    (firstSourcePlacement hm Z kind tail).endpointX.g := by
  funext x
  simp [straightMap]

/-- The one specialized analytic assertion produces the actual missing
common-fiber homotopy with both endpoints definitionally exact. -/
def homotopy : DefiningMapHomotopy
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (firstSourcePlacement hm Z kind tail).endpointX where
  H := straightMap hm M F
  smooth := straightMap_smooth (hm := hm) (M := M) (F := F)
  H_zero := straightMap_zero (hm := hm) (M := M) (F := F)
  H_one := straightMap_one (hm := hm) (M := M) (F := F)
  fiber_eq := fun s hs0 hs1 => (D.zeroFiber_regular s hs0 hs1).1
  regular := fun s hs0 hs1 => (D.zeroFiber_regular s hs0 hs1).2

/-- Directly fill the sole field of the first-head placed-gauge entry. -/
def toPlacedGaugeHomotopy :
    ConcreteConfigurationFirstHeadPlacedGaugeEntry.PlacedGaugeHomotopy
      hm M F :=
  ⟨D.homotopy⟩

end StraightLineAdmissibility

/-! ## Checkable sufficient conditions -/

/-- A concrete sufficient certificate for the affine family.  The two fields
are precisely the nonautomatic hypotheses of
`SameFiberStraightLineComparison`; equality of the endpoint fibers is already
a theorem in this specialization. -/
structure AlignedData
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch) : Prop where
  pairing_nonneg : ∀ x : E,
    0 ≤ inner ℝ
      ((discrepancyHomotopy hm M F).toCobordism.X₁.g x)
      ((firstSourcePlacement hm Z kind tail).endpointX.g x)
  firstJet_eq : ∀ x ∈
      (discrepancyHomotopy hm M F).toCobordism.X₁.fiber,
    fderiv ℝ (firstSourcePlacement hm Z kind tail).endpointX.g x =
      fderiv ℝ (discrepancyHomotopy hm M F).toCobordism.X₁.g x

namespace AlignedData

variable (D : AlignedData hm M F)

/-- Both endpoint fibers are the same canonical target union; no new
geometric hypothesis is needed for this field. -/
theorem placed_fiber_eq_gauge_fiber :
    (firstSourcePlacement hm Z kind tail).endpointX.fiber =
      (discrepancyHomotopy hm M F).toCobordism.X₁.fiber := by
  rw [(firstSourcePlacement hm Z kind tail).endpoint_fiber,
    ConcreteConfigurationFirstHeadPlacedGaugeEntry.gaugeEndpoint_fiber
      hm M F]

/-- Package the specialized endpoint facts for the generic straight-line
comparison theorem. -/
theorem toComparisonData (D : AlignedData hm M F) :
    SameFiberStraightLineComparison.Data
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (firstSourcePlacement hm Z kind tail).endpointX where
  fiber_eq := placed_fiber_eq_gauge_fiber (hm := hm) (M := M) (F := F)
  pairing_nonneg := D.pairing_nonneg
  firstJet_eq := D.firstJet_eq

/-- The elementary alignment certificate therefore constructs the missing
homotopy without restating interval-wise regularity. -/
def homotopy : DefiningMapHomotopy
    (discrepancyHomotopy hm M F).toCobordism.X₁
    (firstSourcePlacement hm Z kind tail).endpointX :=
  D.toComparisonData.homotopy

/-- Fill the bridge-entry contract directly from value-direction and
first-jet alignment. -/
def toPlacedGaugeHomotopy :
    ConcreteConfigurationFirstHeadPlacedGaugeEntry.PlacedGaugeHomotopy
      hm M F :=
  ⟨D.homotopy⟩

end AlignedData

end ConcreteConfigurationFirstHeadPlacedGaugeStraightLine
end Submission
