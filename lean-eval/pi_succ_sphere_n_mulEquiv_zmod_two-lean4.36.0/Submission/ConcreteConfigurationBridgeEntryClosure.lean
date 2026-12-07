import Mathlib
import Submission.ConcreteConfigurationHarmonizedSegmentExistence
import Submission.SameFiberSardInterpolation

/-!
# Sard-regularized closure of the bridge-entry connector

The committed bridge-entry reductions
(`ConcreteConfigurationStraightLineAdmissibilityExistence`,
`ConcreteConfigurationBridgeEntryChain`,
`ConcreteConfigurationHarmonizedSegmentExistence`,
`ConcreteConfigurationGaugeAlignmentExistence`) all bottom out in a
*defining-map homotopy* between the background-harmonized discrepancy-gauge
endpoint and the canonical placement of the literal first compact head — a
family with literally fixed zero set, forcing either global
no-antiparallelism plus convex-combination regularity, or a global pointwise
gauge division of two `Classical.choice`-opaque value fields.

This module abandons the fixed-zero-set formulation.  The connector demanded
by the bridge interface is a *signed framed level cobordism*, whose interior
fiber may be any regular level set.  `SameFiberSardInterpolation` shows that
the affine interpolation of the two defining maps, shifted in the interior by
a small Sard-regular value of its quotient, is always such a cobordism —
interior regularity is supplied by Sard, not by hypotheses — provided one
*shell condition* holds: some closed shell `closure W₂ \ W₁` around the
common canonical fiber carries no zero of any convex combination of the two
maps, where `W₁ ⊇ fiber` is open with labels strictly sign-agreeing on
`closure W₁`, and `W₂ ⊇ closure W₁` is open and bounded.

Consequently the entire bridge entry reduces to `ShellData`:

* both analytic fields of the straight-line certificates are **gone** — no
  convex-combination regularity anywhere, and antiparallelism control only on
  one compact shell of the caller's choosing (not globally off the fiber);
* the sign-pattern comparison on the canonical fiber is proved here
  (`harmonized_mul_pos_on_fiber`), so the label side of `ShellData.agree`
  extends a true statement;
* the outer-bound field records that both maps stay uniformly away from zero
  along convex combinations at spatial infinity, which holds by design since
  both plateau at `compactBackground m` (the harmonization stage exists for
  exactly this purpose) — it is kept as a field only because the committed
  placement interfaces do not export their compact supports.

`nonempty_toFirstSource_of_shellData` produces the bridge-entry connector
from the residual, `ofShellDataAndTrace` produces the complete bridge
cobordism-trace data, and `nonempty_toFirstSource_of_noAntiparallel` shows
the residual is implied by the single no-antiparallelism field of the
committed `HarmonizedSegmentData` (with the outer bound), eliminating its
convex-regularity field.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace ConcreteConfigurationBridgeEntryClosure

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction
open ConcreteConfigurationBridgeCobordismTrace
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open ConcreteConfigurationFirstHeadPlacedGaugeEntry
open ConcreteConfigurationBridgeEntryChain
open SameFiberSegmentComparison

variable {m : ℕ} {z : StableSpherePi (m + 2)}
variable {B : BridgeData (m + 2) z}
variable {Z : ZeroPairSaddleModel m}
variable {kind : CompactMoveKind}
variable {tail : FlatSignedConfiguration (m + 2) (compactBackground m)}

/-! ## The two signed endpoints of the residual -/

/-- The transported gauge-endpoint label on the background-harmonized
presentation. -/
def harmonizedSign
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    FiberSign (harmonizedEndpoint hm M F G) :=
  (gaugeEndpointSign hm M F).restrict (legOne hm M F G).fiber_subset

@[simp] theorem harmonizedSign_apply
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (x : EuclideanSpace ℝ (Fin (m + 3))) :
    harmonizedSign hm M F G x = gaugeEndpointSign hm M F x :=
  rfl

/-- The transported first-source label on its canonical placement. -/
def placedSign
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m)) :
    FiberSign (firstSourcePlacement hm Z kind tail).endpointX :=
  (firstSourcePlacement hm Z kind tail).endpointSign
    (firstSourceFlat Z kind tail).sign

variable {hm : 0 < m}
variable {M : SignedFramedOrbitEquiv
  (ConcreteConfigurationConfigure.field m : TamedField B.fls)
  (firstSourceField Z kind tail)
  B.fiberSign (firstSourceFlat Z kind tail).sign}
variable {F : M.ActualFrameLoopMatch}
variable {G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)}

/-- On the common canonical fiber, the two labels strictly agree in sign:
their product is positive.  This is the automatic part of the shell
agreement field. -/
theorem harmonized_mul_pos_on_fiber
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) :
    ∀ x ∈ (harmonizedEndpoint hm M F G).fiber,
      0 < harmonizedSign hm M F G x * placedSign hm Z kind tail x := by
  intro x hx
  have hxP : x ∈ (firstSourcePlacement hm Z kind tail).endpointX.fiber := by
    rw [placed_fiber_eq_harmonized_fiber hm M F G]
    exact hx
  have hxU := hxP
  rw [(firstSourcePlacement hm Z kind tail).endpoint_fiber] at hxU
  obtain ⟨P, hxPmem⟩ := Set.mem_iUnion.mp hxU
  have hiff : 0 < gaugeEndpointSign hm M F x ↔
      0 < placedSign hm Z kind tail x := by
    first
      | exact ConcreteConfigurationFirstHeadPlacedGaugeEntry.PlacedGaugeHomotopy.gaugeEndpointSign_pos_iff_firstPlacement
          (B := B) (hm := hm) (M := M) (F := F) P hxPmem
      | simpa [placedSign] using
          ConcreteConfigurationFirstHeadPlacedGaugeEntry.PlacedGaugeHomotopy.gaugeEndpointSign_pos_iff_firstPlacement
            (B := B) (hm := hm) (M := M) (F := F) P hxPmem
  have hSne : harmonizedSign hm M F G x ≠ 0 :=
    (harmonizedSign hm M F G).nonzero x hx
  have hTne : placedSign hm Z kind tail x ≠ 0 :=
    (placedSign hm Z kind tail).nonzero x hxP
  rcases lt_or_gt_of_ne hSne with hSneg | hSpos
  · have hTnpos : ¬0 < placedSign hm Z kind tail x := by
      intro hTpos
      have : 0 < gaugeEndpointSign hm M F x := hiff.mpr hTpos
      rw [← harmonizedSign_apply hm M F G] at this
      linarith
    have hTneg : placedSign hm Z kind tail x < 0 :=
      lt_of_le_of_ne (le_of_not_gt hTnpos) hTne
    exact mul_pos_of_neg_of_neg hSneg hTneg
  · have hTpos : 0 < placedSign hm Z kind tail x := by
      apply hiff.mp
      rw [← harmonizedSign_apply hm M F G]
      exact hSpos
    exact mul_pos hSpos hTpos

/-! ## The residual -/

/-- **The Sard-shell residual of the bridge entry.**  One uniform outer bound
along all convex combinations of the harmonized gauge-endpoint value field
and the placed first-head value field (true by the shared
`compactBackground` plateau), and one antiparallelism-free shell around
their common canonical fiber, inside the region where the transported labels
strictly agree in sign.

Compared with the committed residuals: no convex-combination regularity
field remains at all, and the off-fiber no-antiparallelism field of
`HarmonizedSegmentData` has been localized from the whole complement of the
fiber to one compact shell of the caller's choosing. -/
structure ShellData
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m)) where
  /-- Spatial radius of the outer bound. -/
  R : ℝ
  /-- The uniform outer bound. -/
  eps : ℝ
  eps_pos : 0 < eps
  /-- Outside the ball of radius `R`, every convex combination of the two
  value fields stays uniformly away from zero. -/
  outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
    ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      eps ≤ ‖segMap (harmonizedEndpoint hm M F G)
        (firstSourcePlacement hm Z kind tail).endpointX r x‖
  /-- Inner shell region: a neighborhood of the canonical fiber. -/
  W₁ : Set (EuclideanSpace ℝ (Fin (m + 3)))
  /-- Outer shell region. -/
  W₂ : Set (EuclideanSpace ℝ (Fin (m + 3)))
  isOpen_W₁ : IsOpen W₁
  isOpen_W₂ : IsOpen W₂
  fiber_subset : (harmonizedEndpoint hm M F G).fiber ⊆ W₁
  /-- The transported labels strictly agree in sign on the closed inner
  region.  On the canonical fiber itself this is a theorem
  (`harmonized_mul_pos_on_fiber`); the field extends it to the chosen
  neighborhood. -/
  agree : ∀ x ∈ closure W₁,
    0 < harmonizedSign hm M F G x * placedSign hm Z kind tail x
  closure_subset : closure W₁ ⊆ W₂
  isBounded_W₂ : Bornology.IsBounded W₂
  /-- **The shell condition**: no convex combination of the two value fields
  vanishes on the closed shell. -/
  shell : ∀ x ∈ closure W₂ \ W₁, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
    segMap (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX r x ≠ 0

namespace ShellData

/-- The residual is literally an instance of the generic Sard-interpolation
data; the common-fiber equation is a committed theorem. -/
def toData (D : ShellData hm M F G) :
    SameFiberSardInterpolation.Data
      (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX
      (harmonizedSign hm M F G)
      (placedSign hm Z kind tail) where
  fiber_eq := placed_fiber_eq_harmonized_fiber hm M F G
  R := D.R
  eps := D.eps
  eps_pos := D.eps_pos
  outer := D.outer
  W₁ := D.W₁
  W₂ := D.W₂
  isOpen_W₁ := D.isOpen_W₁
  isOpen_W₂ := D.isOpen_W₂
  fiber_subset := D.fiber_subset
  agree := D.agree
  closure_subset := D.closure_subset
  isBounded_W₂ := D.isBounded_W₂
  shell := D.shell

/-- The Sard-regularized cobordism between the harmonized gauge endpoint and
the placed literal first head. -/
theorem nonempty_harmonizedToPlaced (D : ShellData hm M F G) :
    Nonempty (SignedFramedLevelCobordism
      (harmonizedSign hm M F G) (placedSign hm Z kind tail)) :=
  D.toData.nonempty_signedCobordism

end ShellData

/-! ## The bridge-entry connector -/

/-- **Closure of the bridge-entry connector from the shell residual.**  Leg
one is the constructed background-gauge harmonization, the middle is the
Sard-regularized interpolation cobordism, and the exit is the reversed
first-source placement. -/
theorem nonempty_toFirstSource_of_shellData
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (D : ShellData hm M F G) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) := by
  exact SignedFramedLevelCobordism.nonempty_trans
    ⟨(legOne hm M F G).signedCobordism (gaugeEndpointSign hm M F)⟩
    (SignedFramedLevelCobordism.nonempty_trans
      D.nonempty_harmonizedToPlaced
      (SignedFramedLevelCobordism.nonempty_symm
        ⟨(firstSourcePlacement hm Z kind tail).signedCobordism
          (firstSourceFlat Z kind tail).sign⟩))

/-- **Complete bridge entry from the shell residual and a compact trace.** -/
def ofShellDataAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (D : ShellData hm M F G)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B := by
  let P : ConcreteConfigurationBridgeCobordismTrace.Plan m Z
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign) :=
    ConcreteConfigurationBridgeCobordismTrace.Plan.ofLocalHeadTrace
      kind tail trace
  refine
    { zeroPairSaddle := Z
      plan := P
      initial := ?_ }
  exact SignedFramedLevelCobordism.nonempty_trans
    (nonempty_toGaugeEndpoint hm M F)
    (nonempty_toFirstSource_of_shellData hm M F G D)

/-! ## Comparison with the committed residuals -/

/-- The shell residual follows from the single no-antiparallelism field of
the committed `HarmonizedSegmentData` together with the outer bound: the
shell exists because no convex combination vanishes off the fiber at all.
The convex-combination regularity field of `HarmonizedSegmentData` has been
eliminated — Sard regularization replaces it. -/
def ShellData.ofNoAntiparallel
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖segMap (harmonizedEndpoint hm M F G)
          (firstSourcePlacement hm Z kind tail).endpointX r x‖)
    (hno : ∀ x ∉ (harmonizedEndpoint hm M F G).fiber, ∀ c : ℝ, c < 0 →
      (firstSourcePlacement hm Z kind tail).endpointX.g x ≠
        c • (harmonizedEndpoint hm M F G).g x) :
    ShellData hm M F G := by
  have hgeneric :=
    SameFiberSardInterpolation.Data.ofNoAntiparallel
      (harmonizedEndpoint hm M F G)
      (firstSourcePlacement hm Z kind tail).endpointX
      (harmonizedSign hm M F G)
      (placedSign hm Z kind tail)
      (placed_fiber_eq_harmonized_fiber hm M F G)
      R eps eps_pos outer
      (harmonized_mul_pos_on_fiber hm M F G)
      hno
  exact
    { R := hgeneric.R
      eps := hgeneric.eps
      eps_pos := hgeneric.eps_pos
      outer := hgeneric.outer
      W₁ := hgeneric.W₁
      W₂ := hgeneric.W₂
      isOpen_W₁ := hgeneric.isOpen_W₁
      isOpen_W₂ := hgeneric.isOpen_W₂
      fiber_subset := hgeneric.fiber_subset
      agree := hgeneric.agree
      closure_subset := hgeneric.closure_subset
      isBounded_W₂ := hgeneric.isBounded_W₂
      shell := hgeneric.shell }

/-- Bridge-entry connector from the no-antiparallelism field and the outer
bound alone: the convex-regularity field of the committed straight-line
residuals is not needed. -/
theorem nonempty_toFirstSource_of_noAntiparallel
    (hm : 0 < m)
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖segMap (harmonizedEndpoint hm M F G)
          (firstSourcePlacement hm Z kind tail).endpointX r x‖)
    (hno : ∀ x ∉ (harmonizedEndpoint hm M F G).fiber, ∀ c : ℝ, c < 0 →
      (firstSourcePlacement hm Z kind tail).endpointX.g x ≠
        c • (harmonizedEndpoint hm M F G).g x) :
    Nonempty (SignedFramedLevelCobordism
      (gaugeEndpointSign hm M F)
      (firstSourceFlat Z kind tail).sign) :=
  nonempty_toFirstSource_of_shellData hm M F G
    (ShellData.ofNoAntiparallel hm M F G R eps eps_pos outer hno)

/-- **Complete bridge entry from no-antiparallelism, the outer bound, and a
compact trace.** -/
def ofNoAntiparallelAndTrace
    (hm : 0 < m)
    (Z : ZeroPairSaddleModel m)
    (kind : CompactMoveKind)
    (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
    (M : SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (firstSourceField Z kind tail)
      B.fiberSign (firstSourceFlat Z kind tail).sign)
    (F : M.ActualFrameLoopMatch)
    (G : BridgeCompactBackgroundGauge.Data (-B.y) (compactBackground m))
    (R eps : ℝ) (eps_pos : 0 < eps)
    (outer : ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖segMap (harmonizedEndpoint hm M F G)
          (firstSourcePlacement hm Z kind tail).endpointX r x‖)
    (hno : ∀ x ∉ (harmonizedEndpoint hm M F G).fiber, ∀ c : ℝ, c < 0 →
      (firstSourcePlacement hm Z kind tail).endpointX.g x ≠
        c • (harmonizedEndpoint hm M F G).g x)
    (trace : CobordismTrace m Z
      ((kind.model m Z).sourceWithTailSign tail)
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign) :
    ConcreteConfigurationBridgeCobordismTrace.Data m B :=
  ofShellDataAndTrace hm Z kind tail M F G
    (ShellData.ofNoAntiparallel hm M F G R eps eps_pos outer hno) trace

end ConcreteConfigurationBridgeEntryClosure
end Submission
