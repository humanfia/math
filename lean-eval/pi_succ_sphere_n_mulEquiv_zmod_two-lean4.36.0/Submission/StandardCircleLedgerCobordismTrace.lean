import Mathlib
import Submission.StandardCircleLedgerConfiguration
import Submission.ConcreteConfigurationBridgeCobordismTraceConnectors

/-!
# The recursive cobordism trace of a standard circle ledger configuration

`ConcreteConfigurationMorseReduction.CompactMoveKit.reducePos/reduceNeg`
reduce an arbitrary ledger pair to canonical form, but they only conclude
existence of one composed signed cobordism.  The compositional bridge
interface `ConcreteConfigurationBridgeCobordismTrace` instead consumes a
`CobordismTrace`, whose source index is forced to be the exact source
presentation of its first compact head event.

This file records the matching recursive constructor.  A `HeadEnteredTrace`
is a `CobordismTrace` together with the one entry connector needed to start
it from an arbitrary ambient signed state; in the degenerate case of a trace
with no compact event at all, it is a single connector.  The recursion
mirrors the deterministic reducer verbatim: class-`0,0` pairs are merged by
the residual zero-pair saddle, class-`1,1` pairs by the concrete Cassini
saddle, and class-one circles are removed by compact deaths — first along
the positive ledger, then along the negative ledger.

Instantiated at the standard circle configuration state family
`standardState m hm P N`, whose underlying presentation is
`StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm P N`, the
recursion produces the trace from an arbitrary standard circle configuration
down to the diagonal standard configuration.  The two residual inputs are
exactly the ones isolated by the abstract reduction template:

* one `CompactMoveKit m (standardState m hm)` of local endpoint
  normalizations along the standard-configuration state family, and
* one terminal connector from the standard configuration of the canonical
  ledger pair to the diagonal standard.

Everything else — the finite induction, the parity bookkeeping, the
inter-event splices, and the packaging as a `Plan`/`Data` for the final
bridge argument — is proved here with no further geometric hypothesis.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

noncomputable section

namespace Submission
namespace ConcreteConfigurationBridgeCobordismTrace

open ConcreteConfigurationMorseReduction
open ConcreteConfigurationBridgeExactReduction

/-! ## Traces entered through one initial connector -/

/-- A spliced compact trace which may be entered from an arbitrary ambient
signed state: either no compact event happens and one connector suffices, or
the trace starts at the exact source presentation of its first head event
and `entry` is the connector into that presentation. -/
inductive HeadEnteredTrace (m : ℕ) (Z : ZeroPairSaddleModel m) :
    {X Y : FramedLevelSet (m + 2)} → FiberSign X → FiberSign Y → Type
  | direct {X Y : FramedLevelSet (m + 2)} {S : FiberSign X}
      {U : FiberSign Y} (C : SignedConnector S U) :
      HeadEnteredTrace m Z S U
  | enter (kind : CompactMoveKind)
      (tail : FlatSignedConfiguration (m + 2) (compactBackground m))
      {X W : FramedLevelSet (m + 2)} {S : FiberSign X} {U : FiberSign W}
      (entry : SignedConnector S
        ((kind.model m Z).sourceWithTailSign tail))
      (trace : CobordismTrace m Z
        ((kind.model m Z).sourceWithTailSign tail) U) :
      HeadEnteredTrace m Z S U

namespace HeadEnteredTrace

variable {m : ℕ} {Z : ZeroPairSaddleModel m}

/-- Realize an entered trace as one signed cobordism. -/
theorem nonempty_cobordism
    {X Y : FramedLevelSet (m + 2)} {S : FiberSign X} {U : FiberSign Y}
    (E : HeadEnteredTrace m Z S U) :
    Nonempty (SignedFramedLevelCobordism S U) := by
  cases E with
  | direct C => exact C
  | enter kind tail entry trace =>
      exact SignedConnector.trans entry trace.nonempty_cobordism

/-- Prepend one local-head event to an entered trace.  The event's own exit
normalization splices onto the entry connector of the remaining trace, so no
equality of adjacent presentations is required. -/
def prependHead (kind : CompactMoveKind)
    {X Y W : FramedLevelSet (m + 2)}
    {S : FiberSign X} {T : FiberSign Y} {U : FiberSign W}
    (D : LocalHeadEventData S T (kind.model m Z))
    (E : HeadEnteredTrace m Z T U) :
    HeadEnteredTrace m Z S U :=
  match E with
  | .direct C =>
      .enter kind D.tail D.entryConnector
        (CobordismTrace.singletonLocalHead kind D C)
  | .enter _ _ entry' trace' =>
      .enter kind D.tail D.entryConnector
        (CobordismTrace.prependLocalHead kind D entry' trace')

end HeadEnteredTrace

/-! ## The deterministic reduction recursion, in trace form -/

variable {m : ℕ}
variable {state : MorseLedger → MorseLedger →
  SignedConfigurationState (m + 2)}

/-- Reduce the positive ledger in trace form, by the same deterministic
recursion as `CompactMoveKit.reducePos`: a leading class-zero pair is merged
by the zero-pair saddle and killed, a leading class-one pair is merged by
the Cassini saddle and killed, and mixed leading pairs are handled by one
compact death.  Each event is prepended to the entered trace of the shorter
ledger. -/
def tracePos (K : CompactMoveKit m state)
    {W : FramedLevelSet (m + 2)} {U : FiberSign W} :
    ∀ (P N : MorseLedger),
      HeadEnteredTrace m K.zeroPairSaddle
        (state (MorseLedger.canonical P.delta) N).sign U →
      HeadEnteredTrace m K.zeroPairSaddle (state P N).sign U
  | [], N, rest => by
      rw [MorseLedger.delta_nil, MorseLedger.canonical_zero] at rest
      exact rest
  | [beta], N, rest => by
      by_cases hb : beta = 0
      · subst hb
        have h : MorseLedger.canonical
            (MorseLedger.delta [(0 : ZMod 2)]) = [0] := by decide
        rw [h] at rest
        exact rest
      · have hb1 : beta = 1 := Or.resolve_left
          ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta) hb
        subst hb1
        have h : MorseLedger.canonical
            (MorseLedger.delta [(1 : ZMod 2)]) = [] := by decide
        rw [h] at rest
        exact HeadEnteredTrace.prependHead .deathPos
          (K.deathPos [] [] N) rest
  | beta₁ :: beta₂ :: tail, N, rest => by
      by_cases hb₁ : beta₁ = 0
      · subst hb₁
        by_cases hb₂ : beta₂ = 0
        · subst hb₂
          have hdelta :
              MorseLedger.delta ((0 : ZMod 2) :: 0 :: tail) =
                MorseLedger.delta tail := by
            simp only [MorseLedger.delta_cons, zero_add]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            calc
              1 + (1 + MorseLedger.delta tail) =
                  (1 + 1) + MorseLedger.delta tail := by abel
              _ = MorseLedger.delta tail := by rw [h11, zero_add]
          rw [hdelta] at rest
          exact HeadEnteredTrace.prependHead .zeroSaddlePos
            (K.zeroSaddlePos [] tail N)
            (HeadEnteredTrace.prependHead .deathPos
              (K.deathPos [] tail N)
              (tracePos K tail N rest))
        · have hb₂' : beta₂ = 1 := Or.resolve_left
            ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta₂) hb₂
          subst hb₂'
          have hdelta :
              MorseLedger.delta ((0 : ZMod 2) :: 1 :: tail) =
                MorseLedger.delta ((0 : ZMod 2) :: tail) := by
            simp only [MorseLedger.delta_cons, zero_add]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h11, zero_add]
          rw [hdelta] at rest
          exact HeadEnteredTrace.prependHead .deathPos
            (K.deathPos [0] tail N)
            (tracePos K ((0 : ZMod 2) :: tail) N rest)
      · have hb₁' : beta₁ = 1 := Or.resolve_left
          ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta₁) hb₁
        subst hb₁'
        by_cases hb₂ : beta₂ = 0
        · subst hb₂
          have hdelta :
              MorseLedger.delta ((1 : ZMod 2) :: 0 :: tail) =
                MorseLedger.delta ((0 : ZMod 2) :: tail) := by
            simp only [MorseLedger.delta_cons]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            simp only [h11, zero_add]
          rw [hdelta] at rest
          exact HeadEnteredTrace.prependHead .deathPos
            (K.deathPos [] ((0 : ZMod 2) :: tail) N)
            (tracePos K ((0 : ZMod 2) :: tail) N rest)
        · have hb₂' : beta₂ = 1 := Or.resolve_left
            ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta₂) hb₂
          subst hb₂'
          have hdelta :
              MorseLedger.delta ((1 : ZMod 2) :: 1 :: tail) =
                MorseLedger.delta tail := by
            simp only [MorseLedger.delta_cons]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            simp only [h11, zero_add]
          rw [hdelta] at rest
          exact HeadEnteredTrace.prependHead .oneSaddlePos
            (K.oneSaddlePos [] tail N)
            (HeadEnteredTrace.prependHead .deathPos
              (K.deathPos [] tail N)
              (tracePos K tail N rest))
  termination_by P _ _ => P.length
  decreasing_by all_goals simp_all

/-- The same deterministic recursion along the negative ledger. -/
def traceNeg (K : CompactMoveKit m state)
    {W : FramedLevelSet (m + 2)} {U : FiberSign W} :
    ∀ (P N : MorseLedger),
      HeadEnteredTrace m K.zeroPairSaddle
        (state P (MorseLedger.canonical N.delta)).sign U →
      HeadEnteredTrace m K.zeroPairSaddle (state P N).sign U
  | P, [], rest => by
      rw [MorseLedger.delta_nil, MorseLedger.canonical_zero] at rest
      exact rest
  | P, [beta], rest => by
      by_cases hb : beta = 0
      · subst hb
        have h : MorseLedger.canonical
            (MorseLedger.delta [(0 : ZMod 2)]) = [0] := by decide
        rw [h] at rest
        exact rest
      · have hb1 : beta = 1 := Or.resolve_left
          ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta) hb
        subst hb1
        have h : MorseLedger.canonical
            (MorseLedger.delta [(1 : ZMod 2)]) = [] := by decide
        rw [h] at rest
        exact HeadEnteredTrace.prependHead .deathNeg
          (K.deathNeg P [] []) rest
  | P, beta₁ :: beta₂ :: tail, rest => by
      by_cases hb₁ : beta₁ = 0
      · subst hb₁
        by_cases hb₂ : beta₂ = 0
        · subst hb₂
          have hdelta :
              MorseLedger.delta ((0 : ZMod 2) :: 0 :: tail) =
                MorseLedger.delta tail := by
            simp only [MorseLedger.delta_cons, zero_add]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            calc
              1 + (1 + MorseLedger.delta tail) =
                  (1 + 1) + MorseLedger.delta tail := by abel
              _ = MorseLedger.delta tail := by rw [h11, zero_add]
          rw [hdelta] at rest
          exact HeadEnteredTrace.prependHead .zeroSaddleNeg
            (K.zeroSaddleNeg P [] tail)
            (HeadEnteredTrace.prependHead .deathNeg
              (K.deathNeg P [] tail)
              (traceNeg K P tail rest))
        · have hb₂' : beta₂ = 1 := Or.resolve_left
            ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta₂) hb₂
          subst hb₂'
          have hdelta :
              MorseLedger.delta ((0 : ZMod 2) :: 1 :: tail) =
                MorseLedger.delta ((0 : ZMod 2) :: tail) := by
            simp only [MorseLedger.delta_cons, zero_add]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            rw [h11, zero_add]
          rw [hdelta] at rest
          exact HeadEnteredTrace.prependHead .deathNeg
            (K.deathNeg P [0] tail)
            (traceNeg K P ((0 : ZMod 2) :: tail) rest)
      · have hb₁' : beta₁ = 1 := Or.resolve_left
          ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta₁) hb₁
        subst hb₁'
        by_cases hb₂ : beta₂ = 0
        · subst hb₂
          have hdelta :
              MorseLedger.delta ((1 : ZMod 2) :: 0 :: tail) =
                MorseLedger.delta ((0 : ZMod 2) :: tail) := by
            simp only [MorseLedger.delta_cons]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            simp only [h11, zero_add]
          rw [hdelta] at rest
          exact HeadEnteredTrace.prependHead .deathNeg
            (K.deathNeg P [] ((0 : ZMod 2) :: tail))
            (traceNeg K P ((0 : ZMod 2) :: tail) rest)
        · have hb₂' : beta₂ = 1 := Or.resolve_left
            ((by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) beta₂) hb₂
          subst hb₂'
          have hdelta :
              MorseLedger.delta ((1 : ZMod 2) :: 1 :: tail) =
                MorseLedger.delta tail := by
            simp only [MorseLedger.delta_cons]
            have h11 : (1 : ZMod 2) + 1 = 0 := by decide
            simp only [h11, zero_add]
          rw [hdelta] at rest
          exact HeadEnteredTrace.prependHead .oneSaddleNeg
            (K.oneSaddleNeg P [] tail)
            (HeadEnteredTrace.prependHead .deathNeg
              (K.deathNeg P [] tail)
              (traceNeg K P tail rest))
  termination_by _ N _ => N.length
  decreasing_by all_goals simp_all

/-- Reduce both ledgers: first the positive sheet, then the negative sheet,
ending in the supplied terminal connector for the canonical ledger pair. -/
def headEnteredTraceOfKit (K : CompactMoveKit m state) (P N : MorseLedger)
    {W : FramedLevelSet (m + 2)} {U : FiberSign W}
    (finish : SignedConnector
      (state (MorseLedger.canonical P.delta)
        (MorseLedger.canonical N.delta)).sign U) :
    HeadEnteredTrace m K.zeroPairSaddle (state P N).sign U :=
  tracePos K P N
    (traceNeg K (MorseLedger.canonical P.delta) N (.direct finish))

/-! ## Instantiation at the standard circle ledger configurations -/

/-- The standard circle configuration of a ledger pair, as the state family
of the compact reduction. -/
def standardState (m : ℕ) (hm : 0 < m) (P N : MorseLedger) :
    SignedConfigurationState (m + 2) where
  X := (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm P N).X
  sign := (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm P N).sign

/-- **The recursive cobordism trace of a ledger pair.**  From the standard
circle configuration realizing `(P, N)` down to the diagonal standard
configuration of its invariant, by recursion on the two ledgers through the
six compact move heads.  The kit supplies the local endpoint normalizations
along the standard-configuration state family; `finish` is the terminal
connector for the canonical ledger pair. -/
def cobordismTraceOfLedgers (m : ℕ) (hm : 0 < m)
    (K : CompactMoveKit m (standardState m hm)) (P N : MorseLedger)
    (finish : SignedConnector
      (standardState m hm (MorseLedger.canonical P.delta)
        (MorseLedger.canonical N.delta)).sign
      (DiagonalStandardConfiguration.standard m P.delta).sign) :
    HeadEnteredTrace m K.zeroPairSaddle
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm P N).sign
      (DiagonalStandardConfiguration.standard m P.delta).sign :=
  headEnteredTraceOfKit K P N finish

/-- The recursive trace realizes an actual signed cobordism from the
standard circle configuration to the diagonal standard. -/
theorem nonempty_cobordismOfLedgers (m : ℕ) (hm : 0 < m)
    (K : CompactMoveKit m (standardState m hm)) (P N : MorseLedger)
    (finish : SignedConnector
      (standardState m hm (MorseLedger.canonical P.delta)
        (MorseLedger.canonical N.delta)).sign
      (DiagonalStandardConfiguration.standard m P.delta).sign) :
    Nonempty (SignedFramedLevelCobordism
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm P N).sign
      (DiagonalStandardConfiguration.standard m P.delta).sign) :=
  (cobordismTraceOfLedgers m hm K P N finish).nonempty_cobordism

/-! ## Plan and bridge-data packaging -/

/-- A compact plan together with the connector entering it from a prescribed
ambient signed state. -/
structure EnteredPlan (m : ℕ) (Z : ZeroPairSaddleModel m)
    (P N : MorseLedger) {X : FramedLevelSet (m + 2)}
    (S : FiberSign X) : Type where
  plan : Plan m Z P N
  entry : SignedConnector S plan.source.sign

namespace EnteredPlan

variable {m : ℕ} {Z : ZeroPairSaddleModel m} {P N : MorseLedger}
variable {X : FramedLevelSet (m + 2)} {S : FiberSign X}

/-- An entered plan realizes normalization from its ambient entry state to
the diagonal standard. -/
theorem nonempty_toDiagonal (E : EnteredPlan m Z P N S) :
    Nonempty (SignedFramedLevelCobordism S
      (DiagonalStandardConfiguration.standard m P.delta).sign) :=
  SignedConnector.trans E.entry E.plan.nonempty_toDiagonal

end EnteredPlan

/-- Package an entered trace ending at the diagonal standard as a plan plus
its entry connector.  A trace with at least one event starts at the exact
source presentation of its first compact head, whose flatness certificate is
`sourceWithTailFlat`; an event-free trace uses the diagonal standard itself
as the plan source. -/
def HeadEnteredTrace.toEnteredPlan {m : ℕ} {Z : ZeroPairSaddleModel m}
    {P N : MorseLedger} {X : FramedLevelSet (m + 2)} {S : FiberSign X}
    (E : HeadEnteredTrace m Z S
      (DiagonalStandardConfiguration.standard m P.delta).sign) :
    EnteredPlan m Z P N S := by
  cases E with
  | direct C =>
      exact
        { plan :=
            { source := DiagonalStandardConfiguration.standard m P.delta
              trace := .refl _ }
          entry := C }
  | enter kind tail entry trace =>
      refine
        { plan := Plan.ofLocalHeadTrace kind tail trace
          entry := ?_ }
      change SignedConnector S
        ((kind.model m Z).sourceWithTailFlat tail).sign
      rw [SpatiallyFlatHeadMove.sourceWithTailFlat_sign]
      exact entry

/-- The entered plan of a ledger pair, through the standard circle
configuration recursion. -/
def enteredPlanOfLedgers (m : ℕ) (hm : 0 < m)
    (K : CompactMoveKit m (standardState m hm)) (P N : MorseLedger)
    (finish : SignedConnector
      (standardState m hm (MorseLedger.canonical P.delta)
        (MorseLedger.canonical N.delta)).sign
      (DiagonalStandardConfiguration.standard m P.delta).sign) :
    EnteredPlan m K.zeroPairSaddle P N
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm P N).sign :=
  (cobordismTraceOfLedgers m hm K P N finish).toEnteredPlan

/-- Bridge-side packaging: enter the standard circle configuration of the
bridge's own ledgers, run the recursive trace, and end at the diagonal
standard.  The `entry` field is the sole bridge-dependent normalization
contract left by this interface. -/
def Data.ofStandardLedgerKit {m : ℕ} {z : StableSpherePi (m + 2)}
    {B : BridgeData (m + 2) z} (hm : 0 < m)
    (K : CompactMoveKit m (standardState m hm))
    (finish : SignedConnector
      (standardState m hm
        (MorseLedger.canonical
          (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign).delta)
        (MorseLedger.canonical
          (ConcreteConfigurationConfigure.negativeLedger
            m B.fiberSign).delta)).sign
      (DiagonalStandardConfiguration.standard m
        (ConcreteConfigurationConfigure.positiveLedger
          m B.fiberSign).delta).sign)
    (entry : SignedConnector B.fiberSign
      (StandardCircleLedgerConfiguration.flatConfigOfLedgers m hm
        (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
        (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign)).sign) :
    Data m B :=
  let E := enteredPlanOfLedgers m hm K
    (ConcreteConfigurationConfigure.positiveLedger m B.fiberSign)
    (ConcreteConfigurationConfigure.negativeLedger m B.fiberSign) finish
  { zeroPairSaddle := K.zeroPairSaddle
    plan := E.plan
    initial := SignedConnector.trans entry E.entry }

end ConcreteConfigurationBridgeCobordismTrace
end Submission
