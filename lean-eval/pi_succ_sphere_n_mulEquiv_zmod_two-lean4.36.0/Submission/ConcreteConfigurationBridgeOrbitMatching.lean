import Mathlib
import Submission.StandardCircleLedgerConfiguration
import Submission.IntrinsicClassCartesianFrameLoop
import Submission.BridgeSouthDelta

/-!
# Bridge-entry orbit matching against the standard circle configuration

`ConcreteConfigurationSignedFramedOrbitMatching` builds a
`SignedFramedOrbitEquiv` from *literal equality* of the enumerated signed
frame ledgers.  The standard circle configuration
`StandardCircleLedgerConfiguration.flatConfigOfLedgers` realizes a prescribed
ledger pair only up to `List.Perm` of the classical component enumeration, so
literal equality is unavailable (audit item "Defect B" of
`MorseLedgerNormalization`).

This file supplies the missing converse adapter: a `List.Perm` between two
enumerated ledgers induces an equivalence of the enumerated component types
matched *within each frame class*, because permuted lists have equal value
counts and equal counts give equivalences of every value fiber.  Applying the
adapter to the two signed ledgers yields `SignedFramedOrbitEquiv` directly
from a permutation of each signed ledger.

The concrete payoff is the bridge-entry matching: for every bridge fiber, the
standard circle configuration built from the bridge's own positive and
negative ledgers admits a signed and frame-class-preserving orbit equivalence
from the bridge fiber, together with the canonical `ActualFrameLoopMatch`
realizing every orbit frame class by the constant or generator `SO` loop.
The single parity input `positiveDelta = negativeDelta` is discharged by the
global signed-cobordism invariant through
`SignedCobordismDeltaInvariant.bridge_southDelta_eq_northDelta`.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

noncomputable section

namespace Submission

/-! ## Fiberwise matching from a permutation of enumerated values -/

/-- The number of appearances of a value in an enumerated finite list is the
cardinality of the corresponding index fiber. -/
private theorem count_ofFn_eq_card {gamma : Type*} [DecidableEq gamma] :
    ∀ {p : ℕ} (F : Fin p → gamma) (c : gamma),
      (List.ofFn F).count c = Fintype.card {i : Fin p // F i = c}
  | 0, F, c => by simp
  | p + 1, F, c => by
      have ih := count_ofFn_eq_card (fun i : Fin p => F i.succ) c
      have hsucc : Fintype.card {i : Fin (p + 1) // F i = c} =
          (if F 0 = c then 1 else 0) +
            Fintype.card {i : Fin p // F i.succ = c} := by
        rw [Fintype.card_subtype, Fintype.card_subtype,
          Finset.card_filter, Finset.card_filter, Fin.sum_univ_succ]
      rw [List.ofFn_succ, List.count_cons, ih, hsucc]
      simp only [beq_iff_eq]
      exact Nat.add_comm _ _

/-- Fiber cardinalities of an enumerating function are value counts of its
canonical enumeration list. -/
private theorem card_fiber_eq_count
    {alpha : Type*} {gamma : Type*} [Fintype alpha] [DecidableEq gamma]
    (f : alpha → gamma) (c : gamma) :
    Fintype.card {a : alpha // f a = c} =
      (List.ofFn fun i : Fin (Fintype.card alpha) =>
        f ((Fintype.equivFin alpha).symm i)).count c := by
  rw [count_ofFn_eq_card]
  exact Fintype.card_congr
    ((Fintype.equivFin alpha).subtypeEquiv fun a => by
      rw [Equiv.symm_apply_apply])

/-- Permuted enumerations have equal value fibers. -/
private theorem fiberCardEq
    {alpha beta gamma : Type*} [Fintype alpha] [Fintype beta]
    [DecidableEq gamma]
    (f : alpha → gamma) (g : beta → gamma)
    (h : (List.ofFn fun i : Fin (Fintype.card alpha) =>
      f ((Fintype.equivFin alpha).symm i)).Perm
      (List.ofFn fun i : Fin (Fintype.card beta) =>
      g ((Fintype.equivFin beta).symm i)))
    (c : gamma) :
    Fintype.card {a : alpha // f a = c} =
      Fintype.card {b : beta // g b = c} := by
  rw [card_fiber_eq_count, card_fiber_eq_count, h.count_eq]

/-- A permutation of the two enumeration lists produces an equivalence of the
enumerated types that matches values fiber by fiber. -/
private def enumeratedEquivOfListPerm
    {alpha beta gamma : Type*} [Fintype alpha] [Fintype beta]
    [DecidableEq gamma]
    (f : alpha → gamma) (g : beta → gamma)
    (h : (List.ofFn fun i : Fin (Fintype.card alpha) =>
      f ((Fintype.equivFin alpha).symm i)).Perm
      (List.ofFn fun i : Fin (Fintype.card beta) =>
      g ((Fintype.equivFin beta).symm i))) : alpha ≃ beta :=
  (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight fun c =>
      Fintype.equivOfCardEq (fiberCardEq f g h c)).trans
      (Equiv.sigmaFiberEquiv g))

private theorem enumeratedEquivOfListPerm_value
    {alpha beta gamma : Type*} [Fintype alpha] [Fintype beta]
    [DecidableEq gamma]
    (f : alpha → gamma) (g : beta → gamma)
    (h : (List.ofFn fun i : Fin (Fintype.card alpha) =>
      f ((Fintype.equivFin alpha).symm i)).Perm
      (List.ofFn fun i : Fin (Fintype.card beta) =>
      g ((Fintype.equivFin beta).symm i)))
    (a : alpha) :
    f a = g (enumeratedEquivOfListPerm f g h a) :=
  ((Fintype.equivOfCardEq (fiberCardEq f g h (f a))) ⟨a, rfl⟩).2.symm

/-! ## Selected-orbit matching from a ledger permutation -/

namespace TamedField

variable {n : ℕ}
variable {X Y : FramedLevelSet n}
variable (V : TamedField X) (W : TamedField Y)

/-- A permutation between two selected frame ledgers matches the selected
orbit components within each frame class.  This is the `List.Perm` analogue
of `selectedOrbitEquivOfFrameLedgerEq`, available even though the two
classical component enumerations are unrelated. -/
def selectedOrbitEquivOfFrameLedgerPerm
    (A B : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h : (V.selectedFrameLedger A).Perm (W.selectedFrameLedger B)) :
    V.SelectedOrbitIndex A ≃ W.SelectedOrbitIndex B := by
  classical
  exact enumeratedEquivOfListPerm
    (fun O : V.SelectedOrbitIndex A => V.orbitFrameClass O.1)
    (fun O : W.SelectedOrbitIndex B => W.orbitFrameClass O.1)
    (by simpa only [selectedFrameLedger] using h)

/-- The permutation-induced selected-orbit equivalence preserves the frame
class of every component. -/
theorem selectedOrbitEquivOfFrameLedgerPerm_frameClass
    (A B : Set (Set (EuclideanSpace ℝ (Fin (n + 1)))))
    (h : (V.selectedFrameLedger A).Perm (W.selectedFrameLedger B))
    (O : V.SelectedOrbitIndex A) :
    V.orbitFrameClass O.1 =
      W.orbitFrameClass
        (V.selectedOrbitEquivOfFrameLedgerPerm W A B h O).1 := by
  classical
  exact enumeratedEquivOfListPerm_value
    (fun O : V.SelectedOrbitIndex A => V.orbitFrameClass O.1)
    (fun O : W.SelectedOrbitIndex B => W.orbitFrameClass O.1)
    (by simpa only [selectedFrameLedger] using h) O

end TamedField

/-! ## Signed and framed orbit matching from signed ledger permutations -/

namespace SignedFramedOrbitEquiv

variable {n : ℕ} {X Y : FramedLevelSet n}
variable {V : TamedField X} {W : TamedField Y}
variable {S : FiberSign X} {T : FiberSign Y}

/-- Permutations of the independently enumerated positive and negative frame
ledgers canonically match components within each sign and frame class.  This
removes the literal-list-equality restriction of `ofSignedLedgerEq`. -/
def ofSignedLedgerPerm
    (hpos : (S.positiveFrameLedger V).Perm (T.positiveFrameLedger W))
    (hneg : (S.neg.positiveFrameLedger V).Perm
      (T.neg.positiveFrameLedger W)) :
    SignedFramedOrbitEquiv V W S T where
  positiveEquiv :=
    V.selectedOrbitEquivOfFrameLedgerPerm W
      (S.positiveOrbitCollection V) (T.positiveOrbitCollection W)
      (by simpa only [FiberSign.positiveFrameLedger] using hpos)
  negativeEquiv :=
    V.selectedOrbitEquivOfFrameLedgerPerm W
      (S.neg.positiveOrbitCollection V) (T.neg.positiveOrbitCollection W)
      (by simpa only [FiberSign.positiveFrameLedger] using hneg)
  positive_frameClass O :=
    V.selectedOrbitEquivOfFrameLedgerPerm_frameClass W
      (S.positiveOrbitCollection V) (T.positiveOrbitCollection W)
      (by simpa only [FiberSign.positiveFrameLedger] using hpos) O
  negative_frameClass O :=
    V.selectedOrbitEquivOfFrameLedgerPerm_frameClass W
      (S.neg.positiveOrbitCollection V) (T.neg.positiveOrbitCollection W)
      (by simpa only [FiberSign.positiveFrameLedger] using hneg) O

end SignedFramedOrbitEquiv

/-! ## The bridge-entry matching against the standard circle configuration -/

namespace ConcreteConfigurationBridgeOrbitMatching

open ConcreteConfigurationMorseReduction

variable {m : ℕ} {z : StableSpherePi (m + 2)}

/-- The standard round-circle configuration realizing the two signed ledgers
of a bridge fiber. -/
def standardTarget (hm : 0 < m) (B : BridgeData (m + 2) z) :
    FlatSignedConfiguration (m + 2) (compactBackground m) :=
  StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
    (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
    (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)

/-- Translate the sign-sheet parity of a bridge fiber into the ledger parity
consumed by the standard configuration. -/
theorem ledger_delta_eq (B : BridgeData (m + 2) z)
    (hdelta : B.fiberSign.positiveDelta = B.fiberSign.negativeDelta) :
    (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta =
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign).delta := by
  rw [← ConcreteConfigurationConfigure.positiveDelta_eq_positiveLedger_delta,
    ← ConcreteConfigurationConfigure.negativeDelta_eq_negativeLedger_delta]
  exact hdelta

/-- **Bridge-entry orbit matching.**  The bridge fiber and the standard
circle configuration of its own two ledgers admit a signed and
frame-class-preserving orbit equivalence.  Both fields are the canonical
tamed fields of the configure stage, so the equivalence plugs directly into
`ofActualMatchingGaugeAndLocalHeadTrace`. -/
def bridgeStandardOrbitEquiv (hm : 0 < m) (B : BridgeData (m + 2) z)
    (hdelta : B.fiberSign.positiveDelta = B.fiberSign.negativeDelta) :
    SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (ConcreteConfigurationConfigure.field m :
        TamedField (standardTarget hm B).X)
      B.fiberSign (standardTarget hm B).sign :=
  SignedFramedOrbitEquiv.ofSignedLedgerPerm
    ((StandardCircleLedgerConfiguration.flatConfigOfLedgers_configure_positiveLedger
      m hm
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)).symm)
    ((StandardCircleLedgerConfiguration.flatConfigOfLedgers_configure_negativeLedger
      m hm
      (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
      (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)
      (ledger_delta_eq B hdelta)).symm)

/-- The bridge-entry orbit matching preserves the stable orbit frame class of
every component. -/
theorem bridgeStandardOrbitEquiv_frameClass (hm : 0 < m)
    (B : BridgeData (m + 2) z)
    (hdelta : B.fiberSign.positiveDelta = B.fiberSign.negativeDelta)
    (O : (ConcreteConfigurationConfigure.field m :
      TamedField B.fls).OrbitIndex) :
    (ConcreteConfigurationConfigure.field m :
        TamedField B.fls).orbitFrameClass O =
      (ConcreteConfigurationConfigure.field m :
        TamedField (standardTarget hm B).X).orbitFrameClass
        ((bridgeStandardOrbitEquiv hm B hdelta).orbitEquiv O) :=
  (bridgeStandardOrbitEquiv hm B hdelta).orbitEquiv_frameClass O

/-- The bridge-entry orbit matching preserves the sign sheet of every
component. -/
theorem bridgeStandardOrbitEquiv_positive_iff (hm : 0 < m)
    (B : BridgeData (m + 2) z)
    (hdelta : B.fiberSign.positiveDelta = B.fiberSign.negativeDelta)
    (O : (ConcreteConfigurationConfigure.field m :
      TamedField B.fls).OrbitIndex) :
    (O : Set (EuclideanSpace ℝ (Fin (m + 2 + 1)))) ∈
        B.fiberSign.positiveOrbitCollection
          (ConcreteConfigurationConfigure.field m) ↔
      (((bridgeStandardOrbitEquiv hm B hdelta).orbitEquiv O :
          (ConcreteConfigurationConfigure.field m :
            TamedField (standardTarget hm B).X).OrbitIndex) :
        Set (EuclideanSpace ℝ (Fin (m + 2 + 1)))) ∈
          (standardTarget hm B).sign.positiveOrbitCollection
            (ConcreteConfigurationConfigure.field m) :=
  (bridgeStandardOrbitEquiv hm B hdelta).orbitEquiv_positive_iff O

/-- **Actual frame-loop realization** of the bridge-entry orbit matching: the
canonical constant/generator `SO` loop families realize every source and
target orbit frame class. -/
def bridgeStandardFrameLoopMatch (hm : 0 < m) (B : BridgeData (m + 2) z)
    (hdelta : B.fiberSign.positiveDelta = B.fiberSign.negativeDelta) :
    (bridgeStandardOrbitEquiv hm B hdelta).ActualFrameLoopMatch :=
  (bridgeStandardOrbitEquiv hm B hdelta).intrinsicClassFrameLoopMatch hm

/-! ## Discharging the parity input by the global invariant -/

/-- The global signed-cobordism invariant forces the two sheets of a bridge
fiber to carry the same mod-two framed invariant. -/
theorem fiberSign_positiveDelta_eq_negativeDelta
    (I : SignedCobordismDeltaInvariant (m + 2)) (B : BridgeData (m + 2) z) :
    B.fiberSign.positiveDelta = B.fiberSign.negativeDelta :=
  (I.bridge_southDelta_eq_northDelta B (by omega)).symm

/-- Bridge-entry orbit matching with parity discharged by the global
signed-cobordism invariant. -/
def bridgeStandardOrbitEquivOfInvariant
    (I : SignedCobordismDeltaInvariant (m + 2))
    (hm : 0 < m) (B : BridgeData (m + 2) z) :
    SignedFramedOrbitEquiv
      (ConcreteConfigurationConfigure.field m : TamedField B.fls)
      (ConcreteConfigurationConfigure.field m :
        TamedField (standardTarget hm B).X)
      B.fiberSign (standardTarget hm B).sign :=
  bridgeStandardOrbitEquiv hm B
    (fiberSign_positiveDelta_eq_negativeDelta I B)

/-- Actual frame-loop realization with parity discharged by the global
signed-cobordism invariant. -/
def bridgeStandardFrameLoopMatchOfInvariant
    (I : SignedCobordismDeltaInvariant (m + 2))
    (hm : 0 < m) (B : BridgeData (m + 2) z) :
    (bridgeStandardOrbitEquivOfInvariant I hm B).ActualFrameLoopMatch :=
  bridgeStandardFrameLoopMatch hm B
    (fiberSign_positiveDelta_eq_negativeDelta I B)

end ConcreteConfigurationBridgeOrbitMatching

end Submission
