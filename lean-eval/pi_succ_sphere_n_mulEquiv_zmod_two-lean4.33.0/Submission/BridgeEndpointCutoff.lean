import Mathlib
import Submission.BridgeSignedCollapse
import Submission.SignedPTEndpoint

/-!
# The canonical bridge collapse as an endpoint `PTCutoff`

This is the small interface between the canonical bridge construction and the
cutoff-independent signed endpoint collapse API.
-/

noncomputable section

open Set Function Metric Topology.Homotopy
open scoped Topology RealInnerProductSpace ContDiff unitInterval

namespace Submission

variable {n : ℕ}
variable {z : HomotopyGroup (Fin (n + 1))
    (UnitSphere (EuclideanSpace ℝ (Fin (n + 1)))) (southPole n)}

namespace BridgeData

variable (B : BridgeData n z)

local notation "E" => EuclideanSpace ℝ (Fin (n + 1))

/-- The canonical northern bridge cutoff, packaged as the endpoint selector for the
canonical bridge fiber sign. -/
def northEndpointPTCutoff : FiberSign.PTCutoff B.fiberSign where
  toFun := B.northCutoff
  smooth := B.contDiff_northCutoff
  range := fun x => ⟨B.northCutoff_nonneg x, B.northCutoff_le_one x⟩
  positive_one := by
    rintro x ⟨hxFiber, hxPos⟩
    apply B.northCutoff_of_northFiber
    apply (B.mem_north_iff hxFiber).mpr
    simpa [fiberSign_apply, northSource] using hxPos
  negative_zero := by
    rintro x ⟨hxFiber, hxNeg⟩
    have hdich := hxFiber
    rw [B.fiber_eq] at hdich
    rcases hdich with hnorth | hsouth
    · have hpos := (B.mem_north_iff hxFiber).mp hnorth
      have : 0 < B.fiberSign x := by
        simpa [fiberSign_apply, northSource] using hpos
      linarith
    · exact B.northCutoff_of_southFiber hsouth
  compact_support := B.hasCompactSupport_northCutoff

@[simp]
lemma northEndpointPTCutoff_apply (x : E) :
    B.northEndpointPTCutoff x = B.northCutoff x := rfl

/-- At the raw-vector level the generic signed endpoint construction specializes
definitionally to the canonical bridge signed collapse. -/
lemma northEndpointPTCutoff_raw (x : E) :
    FiberSign.PTCutoff.raw B.fiberSign B.northEndpointPTCutoff x =
      B.signedCollapseRaw x := rfl

/-- The normalized generic endpoint sphere map is the canonical bridge signed
collapse pointwise. -/
lemma northEndpointPTCutoff_sphereMap (x : E) :
    FiberSign.PTCutoff.sphereMap B.fiberSign B.northEndpointPTCutoff x =
      B.signedCollapseCM x := by
  apply Subtype.ext
  change ‖FiberSign.PTCutoff.raw B.fiberSign B.northEndpointPTCutoff x‖⁻¹ •
      FiberSign.PTCutoff.raw B.fiberSign B.northEndpointPTCutoff x =
    ‖B.signedCollapseRaw x‖⁻¹ • B.signedCollapseRaw x
  rw [B.northEndpointPTCutoff_raw]

/-- Cubical loop obtained from the generic endpoint `sphereMap`. -/
def northEndpointPTCutoffLoop :
    Ω^ (Fin (n + 1)) (UnitSphere E) (southPole n) :=
  ⟨(FiberSign.PTCutoff.sphereMap B.fiberSign B.northEndpointPTCutoff).comp
      ⟨cubeToBridgeDomain, continuous_cubeToBridgeDomain⟩,
    by
      intro t ht
      change FiberSign.PTCutoff.sphereMap B.fiberSign B.northEndpointPTCutoff
        (cubeToBridgeDomain t) = southPole n
      rw [B.northEndpointPTCutoff_sphereMap]
      exact B.signedCollapse_cube_boundary ht⟩

@[simp]
lemma northEndpointPTCutoffLoop_apply (t : I^(Fin (n + 1))) :
    B.northEndpointPTCutoffLoop t =
      FiberSign.PTCutoff.sphereMap B.fiberSign B.northEndpointPTCutoff
        (cubeToBridgeDomain t) := rfl

theorem northEndpointPTCutoffLoop_eq_signedCollapseLoop :
    B.northEndpointPTCutoffLoop = B.signedCollapseLoop := by
  apply GenLoop.ext
  intro t
  rw [B.northEndpointPTCutoffLoop_apply, B.signedCollapseLoop_apply,
    B.northEndpointPTCutoff_sphereMap]
  rfl

/-- The generic endpoint loop produced by the canonical bridge cutoff represents
the bridge's original homotopy class. -/
theorem northEndpointPTCutoffLoop_class_eq :
    (⟦B.northEndpointPTCutoffLoop⟧ : HomotopyGroup (Fin (n + 1))
      (UnitSphere E) (southPole n)) = z := by
  rw [B.northEndpointPTCutoffLoop_eq_signedCollapseLoop]
  exact B.signedCollapseLoop_class_eq

end BridgeData

end Submission
