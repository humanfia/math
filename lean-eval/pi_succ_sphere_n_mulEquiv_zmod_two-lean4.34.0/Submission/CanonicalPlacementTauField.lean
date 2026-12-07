import Mathlib
import Submission.AmbientIsotopyTauTransport
import Submission.ConcreteConfigurationConfigure
import Submission.OrbitUnknottingTrackFrameTransport

/-!
# The unit kernel field of a canonically placed presentation

The canonical placement `ConcreteConfigurationConfigure.componentPlacementData`
puts every orbit of a framed presentation on its canonical round circle.  The
local input it consumes, `TamedField.RelativeCanonicalOrbitMove`, records not
just the image of the orbit but the **parametrized** endpoint identity

`move.forward 1 (V.intrinsicOrbitLift O u) = FourierEmbeddingTrack.targetLift h2 O u`,

i.e. it carries the period-one intrinsic flow lift onto the period-one lift of
the canonical circle.  That is exactly the orientation datum the set-level
`endpoint_image` interface forgets.

This file recovers it through the finite component schedule — the accumulated
endpoint action agrees with the single relevant move on the orbit it moves,
because all other moves fix that orbit and its target — and then feeds it to
`SmoothAmbientIsotopy.tauField_pullback_of_curve`.

The consequence is that the unit kernel field of *any* canonically placed
presentation at a canonical point is one fixed explicit unit vector,
`canonTau`, depending only on the angle.  In particular two different
presentations, placed independently, induce the *same* unit tangent on the
canonical circles — which is the orientation statement the bridge-entry
residual needs.

Main results:

* `ComponentMove.endpointAction_apply_of_pairwise` — the pointwise refinement
  of `endpointAction_image_source`;
* `ConcreteConfigurationConfigure.ComponentPlacementData.ambient_forward_intrinsicOrbitLift`;
* `tauField_placedEndpoint_canonicalPoint` — the explicit value.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

open Set Function
open scoped Topology ContDiff RealInnerProductSpace unitInterval

namespace Submission

/-! ## The finite schedule, pointwise -/

namespace SmoothAmbientIsotopy
namespace ComponentMove

variable {n : ℕ}

/-- **Pointwise form of the finite component theorem.**  On the source of one
recorded component move, the accumulated endpoint action is that move's own
endpoint. -/
theorem endpointAction_apply_of_pairwise :
    ∀ {schedule : List (ComponentMove n)},
      schedule.Pairwise MutuallyRelative →
      ∀ P ∈ schedule, ∀ x ∈ P.source,
        endpointAction (schedule.map ComponentMove.move) x =
          P.move.forward 1 x
  | [], _, P, hP, _, _ => by simp at hP
  | head :: tail, hpair, P, hP, x, hx => by
      rw [List.pairwise_cons] at hpair
      rcases hpair with ⟨hhead, htail⟩
      rw [List.mem_cons] at hP
      rcases hP with rfl | hP
      · have hfixtail : ∀ Bm ∈ tail.map ComponentMove.move,
            Bm.FixedOn P.source := by
          intro Bm hB
          rw [List.mem_map] at hB
          obtain ⟨Q, hQt, rfl⟩ := hB
          exact (hhead Q hQt).2.mono subset_union_left
        rw [List.map_cons, endpointAction_cons,
          endpointAction_eq_of_fixedOn (tail.map ComponentMove.move)
            hfixtail x hx]
      · have ih := endpointAction_apply_of_pairwise htail P hP x hx
        have hfix : head.move.FixedOn P.target :=
          (hhead P hP).1.mono subset_union_right
        have hmemT : P.move.forward 1 x ∈ P.target := by
          rw [← P.endpoint_image]
          exact ⟨x, hx, rfl⟩
        rw [List.map_cons, endpointAction_cons, ih]
        exact hfix 1 ⟨zero_le_one, le_rfl⟩ _ hmemT

end ComponentMove

namespace OrbitMoveFamily

variable {n : ℕ} {X : FramedLevelSet n} {V : TamedField X}

/-- **Pointwise endpoint of the accumulated orbit schedule.** -/
theorem ambientSchedule_forward_apply (F : OrbitMoveFamily X V)
    (O : V.OrbitIndex) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (O : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    F.ambientSchedule.forward 1 x = (F.move O).forward 1 x := by
  rw [ambientSchedule, endpointFold_forward_one]
  exact ComponentMove.endpointAction_apply_of_pairwise
    F.componentSchedule_pairwise (F.componentMove O)
    (F.componentMove_mem_componentSchedule O) x hx

end OrbitMoveFamily

namespace SupportedCanonicalRoundUnknotting

variable {n : ℕ} {X : FramedLevelSet n} {V : TamedField X} {h2 : 2 ≤ n}

/-- The accumulated unknotting is, on each orbit, that orbit's own move. -/
theorem ambient_forward_apply
    (U : SupportedCanonicalRoundUnknotting (X := X) (V := V) h2)
    (O : V.OrbitIndex) {x : EuclideanSpace ℝ (Fin (n + 1))}
    (hx : x ∈ (O : Set (EuclideanSpace ℝ (Fin (n + 1))))) :
    U.ambient.forward 1 x = (U.move O).forward 1 x :=
  U.toOrbitMoveFamily.ambientSchedule_forward_apply O hx

end SupportedCanonicalRoundUnknotting
end SmoothAmbientIsotopy

/-! ## The canonical placement carries the intrinsic lift to the target lift -/

namespace ConcreteConfigurationConfigure
namespace ComponentPlacementData

variable {m : ℕ} {X : FramedLevelSet (m + 2)}

/-- The intrinsic period-one lift stays on its own orbit. -/
theorem intrinsicOrbitLift_mem
    (O : (field m : TamedField X).OrbitIndex) (u : ℝ) :
    (field m : TamedField X).intrinsicOrbitLift O u ∈
      (O : Set (EuclideanSpace ℝ (Fin (m + 3)))) := by
  rw [(field m : TamedField X).orbitPoint_orbit O]
  exact ⟨u * (field m : TamedField X).orbitPeriod O, rfl⟩

/-- **The recovered orientation datum.**  The canonical placement carries the
period-one intrinsic flow lift of every orbit onto the period-one lift of that
orbit's canonical round circle, parameter for parameter. -/
theorem ambient_forward_intrinsicOrbitLift (P : ComponentPlacementData m X)
    (O : (field m : TamedField X).OrbitIndex) (u : ℝ) :
    P.ambient.forward 1
        ((field m : TamedField X).intrinsicOrbitLift O u) =
      TamedField.FourierEmbeddingTrack.targetLift
        (V := (field m : TamedField X)) (dimension_ge_two m) O u := by
  have hmem := intrinsicOrbitLift_mem (m := m) (X := X) O u
  have hstep : P.ambient.forward 1
      ((field m : TamedField X).intrinsicOrbitLift O u) =
      (P.unknotting.move O).forward 1
        ((field m : TamedField X).intrinsicOrbitLift O u) :=
    P.unknotting.ambient_forward_apply O hmem
  rw [hstep]
  exact (P.realize O).some.endpoint_lift u

end ComponentPlacementData
end ConcreteConfigurationConfigure

/-! ## The explicit unit tangent of a canonical circle -/

namespace CanonicalPlacementTauField

variable {n : ℕ}

/-- The velocity of the period-one lift of a canonical round circle.  It does
not depend on the presentation, the tamed field or the orbit. -/
def canonVel (h2 : 2 ≤ n) (u : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  (2 * Real.pi) • OrbitUnknottingFourier.pairCombination
    (OrbitUnknottingFourier.circleTangent u)
    (CanonicalRoundOrbit.e₀ (n := n) h2, CanonicalRoundOrbit.e₁ (n := n) h2)

/-- The unit tangent of a canonical round circle. -/
def canonTau (h2 : 2 ≤ n) (u : ℝ) : EuclideanSpace ℝ (Fin (n + 1)) :=
  ‖canonVel h2 u‖⁻¹ • canonVel h2 u

theorem hasDerivAt_targetLift' {X : FramedLevelSet n} {V : TamedField X}
    (h2 : 2 ≤ n) (O : V.OrbitIndex) (u : ℝ) :
    HasDerivAt (TamedField.FourierEmbeddingTrack.targetLift (V := V) h2 O)
      (canonVel h2 u) u :=
  TamedField.FourierEmbeddingTrack.EmbeddedCircleTrack.hasDerivAt_targetLift
    (V := V) (h2 := h2) (O := O) u

theorem placement_endpointX_eq {m : ℕ} {X : FramedLevelSet (m + 2)}
    (P : ConcreteConfigurationConfigure.ComponentPlacementData m X) :
    P.endpointX = P.ambient.pullback X := rfl

/-- **The unit kernel field of a canonically placed presentation on the
period-one lift of a canonical circle is the explicit canonical unit
tangent.** -/
theorem tauField_placedEndpoint_targetLift {m : ℕ}
    {X : FramedLevelSet (m + 2)}
    (P : ConcreteConfigurationConfigure.ComponentPlacementData m X)
    (O : (ConcreteConfigurationConfigure.field m : TamedField X).OrbitIndex)
    (u : ℝ) :
    tauField P.endpointX.g
        (TamedField.FourierEmbeddingTrack.targetLift
          (V := (ConcreteConfigurationConfigure.field m : TamedField X))
          (ConcreteConfigurationConfigure.dimension_ge_two m) O u) =
      canonTau (ConcreteConfigurationConfigure.dimension_ge_two m) u := by
  have hmem : (ConcreteConfigurationConfigure.field m :
      TamedField X).intrinsicOrbitLift O u ∈ X.fiber :=
    (ConcreteConfigurationConfigure.field m : TamedField X).flow_mem_fiber
      ((ConcreteConfigurationConfigure.field m :
        TamedField X).orbitPoint_mem_fiber O) _
  have hderiv : HasDerivAt
      ((ConcreteConfigurationConfigure.field m :
        TamedField X).intrinsicOrbitLift O)
      ((ConcreteConfigurationConfigure.field m : TamedField X).orbitPeriod O •
        tauField X.g ((ConcreteConfigurationConfigure.field m :
          TamedField X).intrinsicOrbitLift O u)) u := by
    have h := (ConcreteConfigurationConfigure.field m :
      TamedField X).hasDerivAt_intrinsicOrbitLift O u
    rwa [(ConcreteConfigurationConfigure.field m :
      TamedField X).v_eq_tau_of_mem_fiber hmem] at h
  have hcomp : ∀ t : ℝ,
      TamedField.FourierEmbeddingTrack.targetLift
          (V := (ConcreteConfigurationConfigure.field m : TamedField X))
          (ConcreteConfigurationConfigure.dimension_ge_two m) O t =
        P.ambient.forward 1 ((ConcreteConfigurationConfigure.field m :
          TamedField X).intrinsicOrbitLift O t) := fun t =>
    (P.ambient_forward_intrinsicOrbitLift O t).symm
  have hres := P.ambient.tauField_pullback_of_curve X
    (γ := (ConcreteConfigurationConfigure.field m :
      TamedField X).intrinsicOrbitLift O)
    (δ := TamedField.FourierEmbeddingTrack.targetLift
      (V := (ConcreteConfigurationConfigure.field m : TamedField X))
      (ConcreteConfigurationConfigure.dimension_ge_two m) O)
    (u := u)
    (a := (ConcreteConfigurationConfigure.field m : TamedField X).orbitPeriod O)
    ((ConcreteConfigurationConfigure.field m :
      TamedField X).orbitPeriod_pos O) hmem hderiv hcomp
    (hasDerivAt_targetLift'
      (V := (ConcreteConfigurationConfigure.field m : TamedField X))
      (ConcreteConfigurationConfigure.dimension_ge_two m) O u)
  rw [placement_endpointX_eq, canonTau]
  exact hres

/-! ### Angle form, and transport along a further parameter-preserving
ambient -/

theorem canonVel_ne_zero {X : FramedLevelSet n} {V : TamedField X}
    (h2 : 2 ≤ n) (O : V.OrbitIndex) (u : ℝ) : canonVel h2 u ≠ 0 := by
  have h := TamedField.FourierEmbeddingTrack.EmbeddedCircleTrack.deriv_targetLift_ne_zero
    (V := V) (h2 := h2) (O := O) u
  rwa [(hasDerivAt_targetLift' (V := V) h2 O u).deriv] at h

theorem norm_canonVel_pos {X : FramedLevelSet n} {V : TamedField X}
    (h2 : 2 ≤ n) (O : V.OrbitIndex) (u : ℝ) : 0 < ‖canonVel h2 u‖ :=
  norm_pos_iff.mpr (canonVel_ne_zero h2 O u)

/-- The canonical angle parametrization is the period-one lift, rescaled. -/
theorem point_eq_targetLift {X : FramedLevelSet n} (V : TamedField X)
    (h2 : 2 ≤ n) (O : V.OrbitIndex) (theta : ℝ) :
    CanonicalRoundOrbit.point V h2 O theta =
      TamedField.FourierEmbeddingTrack.targetLift (V := V) h2 O
        (theta / (2 * Real.pi)) := by
  rw [TamedField.FourierEmbeddingTrack.targetLift]
  congr 1
  field_simp

/-- **Angle form of the placement value.** -/
theorem tauField_placedEndpoint_canonicalPoint {m : ℕ}
    {X : FramedLevelSet (m + 2)}
    (P : ConcreteConfigurationConfigure.ComponentPlacementData m X)
    (O : (ConcreteConfigurationConfigure.field m : TamedField X).OrbitIndex)
    (theta : ℝ) :
    tauField P.endpointX.g
        (CanonicalRoundOrbit.point
          (ConcreteConfigurationConfigure.field m : TamedField X)
          (ConcreteConfigurationConfigure.dimension_ge_two m) O theta) =
      canonTau (ConcreteConfigurationConfigure.dimension_ge_two m)
        (theta / (2 * Real.pi)) := by
  rw [point_eq_targetLift]
  exact tauField_placedEndpoint_targetLift P O _

/-- **Transport of the canonical unit tangent along a further ambient isotopy
that matches the two period-one lifts parameter for parameter.** -/
theorem tauField_pullback_targetLift {X Y Z : FramedLevelSet n}
    {V : TamedField X} {W : TamedField Y}
    (h2 : 2 ≤ n) (O : V.OrbitIndex) (Q : W.OrbitIndex)
    (A : SmoothAmbientIsotopy n)
    (hfib : ∀ t : ℝ,
      TamedField.FourierEmbeddingTrack.targetLift (V := V) h2 O t ∈ Z.fiber)
    (htau : ∀ t : ℝ,
      tauField Z.g (TamedField.FourierEmbeddingTrack.targetLift (V := V) h2 O t)
        = canonTau h2 t)
    (hcomp : ∀ t : ℝ,
      TamedField.FourierEmbeddingTrack.targetLift (V := W) h2 Q t =
        A.forward 1
          (TamedField.FourierEmbeddingTrack.targetLift (V := V) h2 O t))
    (u : ℝ) :
    tauField (A.pullback Z).g
        (TamedField.FourierEmbeddingTrack.targetLift (V := W) h2 Q u) =
      canonTau h2 u := by
  have hnpos : 0 < ‖canonVel h2 u‖ := norm_canonVel_pos h2 O u
  have hne : ‖canonVel h2 u‖ ≠ 0 := ne_of_gt hnpos
  have hderiv : HasDerivAt
      (TamedField.FourierEmbeddingTrack.targetLift (V := V) h2 O)
      (‖canonVel h2 u‖ • tauField Z.g
        (TamedField.FourierEmbeddingTrack.targetLift (V := V) h2 O u)) u := by
    have hbase := hasDerivAt_targetLift' (V := V) h2 O u
    rw [htau u, canonTau, smul_smul, mul_inv_cancel₀ hne, one_smul]
    exact hbase
  have hres := A.tauField_pullback_of_curve Z
    (γ := TamedField.FourierEmbeddingTrack.targetLift (V := V) h2 O)
    (δ := TamedField.FourierEmbeddingTrack.targetLift (V := W) h2 Q)
    (u := u) (a := ‖canonVel h2 u‖) hnpos (hfib u) hderiv hcomp
    (hasDerivAt_targetLift' (V := W) h2 Q u)
  rw [canonTau]
  exact hres

end CanonicalPlacementTauField

end Submission
