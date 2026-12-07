import Mathlib
import Submission.SignedMorseEventTransport
import Submission.StandardBirthFrameClass
import Submission.StandardSaddleFrameWinding

/-!
# Actual frame classes at positive Morse events

The explicit birth and Cassini computations determine frame classes for the
literal standard models.  This file records the last non-formal step needed to
use those calculations for an actual Morse slice: a closed free homotopy from
an actual orbit frame loop to the corresponding literal loop transports its
`ZMod 2` class.

In particular, three such geometric homotopies turn the literal Cassini
identity into the actual splice equation

`βhat = β₁ + β₂ + 1`.

No delta equality or splice equality is an input to the theorems below.  The
remaining event-chart task is to construct the displayed closed homotopies and
the associated component pairing from the ambient Morse chart and exterior
flow.
-/

noncomputable section

namespace Submission

open Set
open scoped unitInterval

/-! ## Free-homotopy transport for one actual orbit -/

namespace TamedField

variable {n : ℕ}
variable {X : FramedLevelSet n} (V : TamedField X)

/-- A closed free homotopy from an actual orbit frame loop to any closed model
loop identifies their stable mod-two frame classes. -/
theorem orbitFrameClass_eq_of_closedHomotopy
    (O : V.OrbitIndex) {modelLoop : C(I, SOGroup (n + 1))}
    (model_closed : modelLoop 0 = modelLoop 1)
    (H : ContinuousMap.Homotopy (V.orbitFrameLoop O) modelLoop)
    (H_closed : ∀ s : I, H (s, 0) = H (s, 1)) :
    V.orbitFrameClass O = loopClassZ2 modelLoop model_closed := by
  exact loopClassZ2_congr (V.orbitFrameLoop_closed O) model_closed H H_closed

end TamedField

/-! ## Positive definite event -/

namespace StandardBirth

variable {m : ℕ}
variable {X : FramedLevelSet (m + 1)}

/-- The actual circle created by a positive minimum has frame class one as soon
as its frame loop is geometrically joined, through closed loops, to the literal
standard-birth loop.  The class-one conclusion is computed rather than supplied
as a field of a comparison record. -/
theorem actual_orbitFrameClass_eq_one
    (hm : 0 < m)
    (V : TamedField X) (O : V.OrbitIndex)
    (Vmodel : TamedField (targetFLS m))
    (H : ContinuousMap.Homotopy (V.orbitFrameLoop O)
      (simpleClosedOrbitParam m Vmodel).paramFrameLoop)
    (H_closed : ∀ s : I, H (s, 0) = H (s, 1)) :
    V.orbitFrameClass O = 1 := by
  calc
    V.orbitFrameClass O =
        loopClassZ2 (simpleClosedOrbitParam m Vmodel).paramFrameLoop
          (simpleClosedOrbitParam m Vmodel).paramFrameLoop_closed :=
      V.orbitFrameClass_eq_of_closedHomotopy O
        (simpleClosedOrbitParam m Vmodel).paramFrameLoop_closed H H_closed
    _ = 1 := unitCircle_paramFrameClass_of_pos hm Vmodel

end StandardBirth

/-! ## Positive saddle event -/

namespace StandardSaddle

variable {m : ℕ}
variable {Xbefore Xafter : FramedLevelSet (m + 2)}

/-- **Actual positive-saddle frame splice.**

The three hypotheses are geometric closed free homotopies from the complete
actual orbit frame loops to the right, left, and target loops of the literal
Cassini saddle.  Free-homotopy invariance transports the already-computed
Cassini identity and gives the required equation on the actual orbit classes.
Neither the conclusion nor a delta equality is assumed. -/
theorem actual_orbitFrameClass_splice
    (Vbefore : TamedField Xbefore) (Vafter : TamedField Xafter)
    (O₁ O₂ : Vbefore.OrbitIndex) (Ohat : Vafter.OrbitIndex)
    (Vsource : TamedField (sourceFLS m))
    (Vtarget : TamedField (targetFLS m))
    (H₁ : ContinuousMap.Homotopy (Vbefore.orbitFrameLoop O₁)
      (sourceRightSimpleClosedOrbitParam m Vsource).paramFrameLoop)
    (H₂ : ContinuousMap.Homotopy (Vbefore.orbitFrameLoop O₂)
      (sourceLeftSimpleClosedOrbitParam m Vsource).paramFrameLoop)
    (Hhat : ContinuousMap.Homotopy (Vafter.orbitFrameLoop Ohat)
      (targetSimpleClosedOrbitParam m Vtarget).paramFrameLoop)
    (H₁_closed : ∀ s : I, H₁ (s, 0) = H₁ (s, 1))
    (H₂_closed : ∀ s : I, H₂ (s, 0) = H₂ (s, 1))
    (Hhat_closed : ∀ s : I, Hhat (s, 0) = Hhat (s, 1)) :
    Vafter.orbitFrameClass Ohat =
      Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
  have h₁ : Vbefore.orbitFrameClass O₁ =
      loopClassZ2
        (sourceRightSimpleClosedOrbitParam m Vsource).paramFrameLoop
        (sourceRightSimpleClosedOrbitParam m Vsource).paramFrameLoop_closed :=
    Vbefore.orbitFrameClass_eq_of_closedHomotopy O₁
      (sourceRightSimpleClosedOrbitParam m Vsource).paramFrameLoop_closed
      H₁ H₁_closed
  have h₂ : Vbefore.orbitFrameClass O₂ =
      loopClassZ2
        (sourceLeftSimpleClosedOrbitParam m Vsource).paramFrameLoop
        (sourceLeftSimpleClosedOrbitParam m Vsource).paramFrameLoop_closed :=
    Vbefore.orbitFrameClass_eq_of_closedHomotopy O₂
      (sourceLeftSimpleClosedOrbitParam m Vsource).paramFrameLoop_closed
      H₂ H₂_closed
  have hhat : Vafter.orbitFrameClass Ohat =
      loopClassZ2 (targetSimpleClosedOrbitParam m Vtarget).paramFrameLoop
        (targetSimpleClosedOrbitParam m Vtarget).paramFrameLoop_closed :=
    Vafter.orbitFrameClass_eq_of_closedHomotopy Ohat
      (targetSimpleClosedOrbitParam m Vtarget).paramFrameLoop_closed
      Hhat Hhat_closed
  calc
    Vafter.orbitFrameClass Ohat =
        loopClassZ2 (targetSimpleClosedOrbitParam m Vtarget).paramFrameLoop
          (targetSimpleClosedOrbitParam m Vtarget).paramFrameLoop_closed := hhat
    _ = loopClassZ2
          (sourceRightSimpleClosedOrbitParam m Vsource).paramFrameLoop
          (sourceRightSimpleClosedOrbitParam m Vsource).paramFrameLoop_closed +
        loopClassZ2
          (sourceLeftSimpleClosedOrbitParam m Vsource).paramFrameLoop
          (sourceLeftSimpleClosedOrbitParam m Vsource).paramFrameLoop_closed + 1 :=
      cassini_saddle_frame_class_splice m Vsource Vtarget
    _ = Vbefore.orbitFrameClass O₁ + Vbefore.orbitFrameClass O₂ + 1 := by
      rw [h₁, h₂]

end StandardSaddle

end Submission
