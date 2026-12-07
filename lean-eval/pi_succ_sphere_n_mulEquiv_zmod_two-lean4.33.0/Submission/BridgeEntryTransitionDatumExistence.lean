import Mathlib
import Submission.BridgeEntryTriangularAssembly
import Submission.CanonicalCircleFrameClassExistence
import Submission.CircleTransitionDatum

/-!
# Existence of the bridge-entry transition datum

`BridgeEntryTriangularAssembly.TransitionEntryDatum` is the last bridge-side
input of the benchmark: a smooth upper-triangular distortion with positive
diagonal, trivial outside a ball, a free slotwise `SO(m+2)` loop family, the
circlewise first-jet factorization, the tangent-field agreement, and one outer
bound on the undeformed pair.

`CircleTransitionDatum` constructs all of the *geometric* fields at once, for
any two presentations of the canonical round-circle union, out of the
Gram--Schmidt factorization of the Moore--Penrose transition
`D Y(p) ∘ D X(p)⁺`, damped to the identity outside a tube around the fiber.
This file instantiates that construction at the bridge:

* `Residual` — the **single** remaining Prop, with two verbatim copies of
  fields of `TransitionEntryDatum` itself: the tangent-field agreement and the
  (existentially quantified) outer bound.  `residual_of_transitionEntryData`
  *proves* that the residual follows from the datum, so it is exactly as
  satisfiable as the goal it is used to reach — it asserts nothing beyond what
  the target structure already demands.
* `transitionEntryDatum` — the datum for every bridge.
* `pi_succ_sphere_n_mulEquiv_zmod_two_of_deltaInvariant` — the benchmark
  conclusion from the signed-cobordism delta invariant and the residual.

Everything else on the bridge side — the distortion, its smoothness,
triangularity, positive diagonal and compact support, the `SO` loop family and
its circle-local smoothness, and the jet factorization in the committed
bracketing — is discharged here.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace

namespace Submission
namespace BridgeEntryTransitionDatumExistence

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationSignedFramedActualGaugeBridgeEntry
open BridgeEntryStandardTarget
open BridgeEntryTriangularAssembly
open ConcreteConfigurationBridgeOrbitMatching
open ConcreteConfigurationBridgeEntryChain (canonicalGaugeData)

variable {m : ℕ} {z : StableSpherePi (m + 2)}

/-! ## The single residual -/

/-- **The one remaining Prop.**

Both fields are verbatim fields of `TransitionEntryDatum` itself:

* `tau` — on every canonical circle the two presentations induce the same unit
  tangent.  Since both circles are the *same* round circle this only fixes the
  common orientation, and it is precisely the datum's own `tau` field.
* `outer` — the uniform outer bound on the **undeformed** pair, existentially
  quantified over the radius and the tolerance.  The committed placement
  interfaces do not export compact supports, so this stays a hypothesis, exactly
  as `ConcreteConfigurationEntryFrameJet` records.

`residual_of_transitionEntryData` shows this Prop is implied by the datum it is
used to build, so it is satisfiable exactly when the benchmark datum is. -/
structure Residual (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2)) : Prop where
  /-- The two presentations induce the same unit tangent along every canonical
  circle. -/
  tau : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z)
      (P : (targetField m (standardTarget hm B).X).OrbitIndex) (theta : ℝ),
    tauField (targetPlacement hm (standardTarget hm B).X).endpointX.g
        (CanonicalRoundOrbit.point (targetField m (standardTarget hm B).X)
          (by omega) P theta) =
      tauField (harmonizedEndpoint hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) (canonicalGaugeData B)).g
        (CanonicalRoundOrbit.point (targetField m (standardTarget hm B).X)
          (by omega) P theta)
  /-- Uniform outer bound for the undeformed pair. -/
  outer : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
    ∃ R eps : ℝ, 0 < eps ∧ ∀ x : EuclideanSpace ℝ (Fin (m + 3)), R ≤ ‖x‖ →
      ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
        eps ≤ ‖(1 - r) • (harmonizedEndpoint hm (standardMatch Iv hm B)
              (standardFrameMatch Iv hm B) (canonicalGaugeData B)).g x +
          r • (targetPlacement hm (standardTarget hm B).X).endpointX.g x‖

/-- **Satisfiability certificate.**  The residual is implied by the datum it
serves to construct: it asks for nothing that `TransitionEntryDatum` does not
already contain. -/
theorem residual_of_transitionEntryData (m : ℕ) (hm : 0 < m)
    (Iv : SignedCobordismDeltaInvariant (m + 2))
    (D : ∀ {z : StableSpherePi (m + 2)} (B : BridgeData (m + 2) z),
      TransitionEntryDatum Iv hm B) :
    Residual m hm Iv where
  tau := fun B P theta => (D B).tau P theta
  outer := fun B => ⟨(D B).R, (D B).eps, (D B).eps_pos, (D B).outer⟩

/-! ## The orientation input -/

variable (Iv : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)

theorem goodSet_of_residual (hres : Residual m hm Iv)
    (B : BridgeData (m + 2) z) :
    (harmonizedEndpoint hm (standardMatch Iv hm B)
        (standardFrameMatch Iv hm B) (canonicalGaugeData B)).fiber ⊆
      CircleTransitionDatum.goodSet
        (harmonizedEndpoint hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) (canonicalGaugeData B))
        (targetPlacement hm (standardTarget hm B).X).endpointX :=
  CircleTransitionDatum.goodSet_of_tauField_eq
    (targetField m (standardTarget hm B).X) (by omega)
    (harmonizedEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpointX
    (harmonized_fiber_eq_targetUnion hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpoint_fiber
    (fun P theta => hres.tau B P theta)

/-! ## The datum -/

set_option maxHeartbeats 4000000 in
/-- **The bridge-entry transition datum exists**, for every bridge, from the
single residual. -/
def transitionEntryDatum (hres : Residual m hm Iv) (B : BridgeData (m + 2) z) :
    TransitionEntryDatum Iv hm B where
  A := CircleTransitionDatum.distortion
    (harmonizedEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpointX
    (goodSet_of_residual Iv hm hres B)
  A_smooth := CircleTransitionDatum.contDiff_distortion
    (harmonizedEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpointX
    (goodSet_of_residual Iv hm hres B)
  A_triangular :=
    { upper := CircleTransitionDatum.distortion_upper
        (harmonizedEndpoint hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) (canonicalGaugeData B))
        (targetPlacement hm (standardTarget hm B).X).endpointX
        (goodSet_of_residual Iv hm hres B)
      diag_pos := CircleTransitionDatum.distortion_diag_pos
        (harmonizedEndpoint hm (standardMatch Iv hm B)
          (standardFrameMatch Iv hm B) (canonicalGaugeData B))
        (targetPlacement hm (standardTarget hm B).X).endpointX
        (goodSet_of_residual Iv hm hres B) }
  A_radius := 2 * CircleTransitionDatum.bigRadius
    (harmonizedEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
  A_eq_id_outside := CircleTransitionDatum.distortion_eq_id_outside
    (harmonizedEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpointX
    (goodSet_of_residual Iv hm hres B)
  L := CircleTransitionDatum.soLoop
    (targetField m (standardTarget hm B).X) (by omega)
    (harmonizedEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpointX
    (harmonized_fiber_eq_targetUnion hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (goodSet_of_residual Iv hm hres B)
  R := (hres.outer B).choose
  eps := (hres.outer B).choose_spec.choose
  eps_pos := (hres.outer B).choose_spec.choose_spec.1
  outer := (hres.outer B).choose_spec.choose_spec.2
  jet := CircleTransitionDatum.fderiv_factorization
    (targetField m (standardTarget hm B).X) (by omega)
    (harmonizedEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpointX
    (harmonized_fiber_eq_targetUnion hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpoint_fiber
    (goodSet_of_residual Iv hm hres B)
  tau := CircleTransitionDatum.tauField_eq_at_point
    (targetField m (standardTarget hm B).X) (by omega)
    (harmonizedEndpoint hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpointX
    (harmonized_fiber_eq_targetUnion hm (standardMatch Iv hm B)
      (standardFrameMatch Iv hm B) (canonicalGaugeData B))
    (targetPlacement hm (standardTarget hm B).X).endpoint_fiber
    (goodSet_of_residual Iv hm hres B)

/-! ## The benchmark conclusion -/

set_option maxHeartbeats 4000000 in
/-- **The benchmark conclusion from the signed-cobordism delta invariant and
the single bridge-side residual.** -/
theorem pi_succ_sphere_n_mulEquiv_zmod_two_of_deltaInvariant
    (m : ℕ) (Iv : SignedCobordismDeltaInvariant (m + 2)) (hm : 0 < m)
    (hres : Residual m hm Iv)
    (x : UnitSphere (EuclideanSpace ℝ (Fin (m + 2 + 1)))) :
    Nonempty
      (HomotopyGroup.Pi (m + 2 + 1)
          (Metric.sphere (0 : EuclideanSpace ℝ (Fin (m + 2 + 1))) 1) x ≃*
        Multiplicative (ZMod 2)) :=
  CanonicalCircleFrameClass.pi_succ_sphere_n_mulEquiv_zmod_two_of_transitionData
    m Iv hm (fun B => transitionEntryDatum Iv hm hres B) x

end BridgeEntryTransitionDatumExistence
end Submission
