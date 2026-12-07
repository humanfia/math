import Mathlib
import Submission.BridgeEntryStandardTarget
import Submission.StandardBirthDelta
import Submission.IntrinsicClassCartesianFrameLoop

/-!
# Audit of the hand-off statement `OrbitFrameClassTransport`

`BridgeEntryStandardTarget.OrbitFrameClassTransport m` has two fields.  The
`gauge` field quantifies over an arbitrary pointwise-bijective codomain gauge
`Q` **and**, independently, over an arbitrary `LocallySmoothCartesianSOLoop
(m+2)` loop `L`; nothing ties `L` to `Q`.  This file records the consequence:

* `gauge_of_idGauge` — instantiating the gauge at the identity shows the `gauge`
  field is a statement about `X` alone, with `Q` playing no role;
* `not_orbitFrameClassTransport` — consequently the structure is **false** for
  every `m > 0`: the standard birth circle `StandardBirth.targetFLS (m+1)` has a
  single flow orbit, so the shifted orbit cannot exist once `L` is taken to be
  the rotation generator.

The intended statement must tie `L` to the restriction of `Q` along the orbit
(see `Submission.OrbitFrameClassTransportExistence` for the corrected form).
-/

set_option autoImplicit false

noncomputable section

open scoped unitInterval ContDiff

namespace Submission
namespace OrbitFrameClassTransportAudit

open BridgeEntryStandardTarget

/-- No element of `ZMod 2` is its own successor. -/
theorem zmod_two_ne_self_add_one {c : ZMod 2} (h : c = c + 1) : False := by
  revert h
  revert c
  decide

/-! ## The identity codomain gauge -/

/-- The constant identity codomain gauge, a legal argument of the `gauge`
field. -/
def idGauge (m : ℕ) : EuclideanSpace ℝ (Fin (m + 3)) →
    EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] EuclideanSpace ℝ (Fin (m + 2)) :=
  fun _ => ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin (m + 2)))

theorem contDiff_idGauge (m : ℕ) : ContDiff ℝ ∞ (idGauge m) := contDiff_const

theorem bijective_idGauge (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 3))) :
    Function.Bijective (idGauge m x) := Function.bijective_id

/-- The identity gauge does not change the presentation at all. -/
theorem gaugeTransform_idGauge (m : ℕ) (X : FramedLevelSet (m + 2)) :
    X.gaugeTransform (idGauge m) (contDiff_idGauge m) (bijective_idGauge m)
      = X := rfl

/-! ## The `gauge` field says nothing about the gauge -/

/-- Instantiating the `gauge` field at the identity gauge: the asserted shift
happens inside the *original* presentation, for an entirely arbitrary loop
`L`. -/
theorem gauge_of_idGauge (m : ℕ) (H : OrbitFrameClassTransport m)
    (X : FramedLevelSet (m + 2)) (L : LocallySmoothCartesianSOLoop (m + 2))
    (O : (ConcreteConfigurationConfigure.field m : TamedField X).OrbitIndex) :
    ∃ O' : (ConcreteConfigurationConfigure.field m : TamedField X).OrbitIndex,
      (ConcreteConfigurationConfigure.field m :
          TamedField X).orbitFrameClass O' =
        (ConcreteConfigurationConfigure.field m :
            TamedField X).orbitFrameClass O +
          loopClassZ2 L.loop L.closed :=
  H.gauge X (idGauge m) (contDiff_idGauge m) (bijective_idGauge m) L O

/-! ## The refutation -/

/-- **The hand-off statement is false for every positive `m`.**

Take `X` to be the standard birth circle, which is a single flow orbit, and `L`
the rotation generator of `π₁(SO(m+2))`.  With the identity gauge the `gauge`
field then demands an orbit of `X` whose frame class differs from the unique
one by `1`. -/
theorem not_orbitFrameClassTransport (m : ℕ) (hm : 0 < m) :
    ¬ OrbitFrameClassTransport m := by
  intro H
  obtain ⟨O', hO'⟩ :=
    gauge_of_idGauge m H (StandardBirth.targetFLS (m + 1))
      (LocallySmoothCartesianSOLoop.rotationRepresentative (m + 2))
      (StandardBirth.targetOrbitIndex (m + 1)
        (ConcreteConfigurationConfigure.field m))
  rw [StandardBirth.orbitIndex_eq_targetOrbitIndex (m + 1)
      (ConcreteConfigurationConfigure.field m) O',
    LocallySmoothCartesianSOLoop.rotationRepresentative_class
      (by omega : 3 ≤ m + 2)] at hO'
  exact zmod_two_ne_self_add_one hO'

end OrbitFrameClassTransportAudit
end Submission
