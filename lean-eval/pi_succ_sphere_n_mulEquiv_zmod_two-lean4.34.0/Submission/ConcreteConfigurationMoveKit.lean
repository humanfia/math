import Mathlib
import Submission.DiagonalStandardConfiguration
import Submission.MorseLedgerNormalization

/-!
# A concrete delta-indexed configuration reduction kit

`ConfigurationReductionKit` asks separately for four standard head moves.
Those fields do not require the standard presentation to remember the literal
ledger: only the two ledger deltas survive every merge and death.  We exploit
that observation here and index the concrete presentation by the invariant
pair rather than by the unreduced lists.

Only diagonal signed states can be needed by the final bridge application, so
we select `DiagonalStandardConfiguration.standard` using the positive ledger
delta.  The negative ledger is still recorded by `configure`, but it need not
be duplicated in the choice of presentation.  Consequently every saddle
merge and class-one death has literally the same source and target
presentation after rewriting by `MorseLedgerStep.delta_eq`, so all four move
fields are signed cylinders.

The sole remaining input is therefore `configure`: the geometric theorem
which moves an arbitrary signed framed fiber onto its delta-indexed standard
configuration.  No endpoint-identification assumption for the compact birth
or compact saddle models is needed.
-/

set_option autoImplicit false

noncomputable section

namespace Submission

/-- Select the diagonal standard associated to the positive ledger delta.
`configure` still records and controls the negative ledger independently. -/
def concreteConfigurationIndex (P _N : MorseLedger) : ZMod 2 := P.delta

@[simp] theorem concreteConfigurationIndex_of_delta_eq
    {P N : MorseLedger} (_h : P.delta = N.delta) :
    concreteConfigurationIndex P N = P.delta := by
  rfl

/-- Any pair of ledger moves preserving the two deltas preserves the selected
index. -/
theorem concreteConfigurationIndex_eq_of_delta_eq
    {P P' N N' : MorseLedger}
    (hP : P.delta = P'.delta) (_hN : N.delta = N'.delta) :
    concreteConfigurationIndex P N = concreteConfigurationIndex P' N' := by
  exact hP

namespace ConcreteConfigurationMoveKit

variable (m : ℕ)

/-- Concrete standard presentation selected by the invariant pair of the two
ledgers. -/
def configX (P N : MorseLedger) : FramedLevelSet (m + 2) :=
  (DiagonalStandardConfiguration.standard m
    (concreteConfigurationIndex P N)).X

/-- Concrete sign label on the selected standard presentation. -/
def configSign (P N : MorseLedger) : FiberSign (configX m P N) :=
  (DiagonalStandardConfiguration.standard m
    (concreteConfigurationIndex P N)).sign

/-- Equal invariant indices give a cylinder between the corresponding
diagonal standards.  Keeping the indices as variables here avoids dependent
rewriting through the `FiberSign` endpoint type at each ledger move. -/
private theorem nonempty_standardSign_cobordism_of_eq
    (a b : ZMod 2) (h : a = b) :
    Nonempty (SignedFramedLevelCobordism
      (DiagonalStandardConfiguration.standard m a).sign
      (DiagonalStandardConfiguration.standard m b).sign) := by
  subst b
  exact SignedFramedLevelCobordism.nonempty_refl _

/-- The genuinely geometric remainder of configuration reduction.  All
standard objects and all four combinatorial moves are supplied by this file;
only normalization of an arbitrary signed fiber to the selected standard is
left to the ambient-isotopy/frame-gauge construction. -/
structure Data where
  configure : ∀ {X : FramedLevelSet (m + 2)} (S : FiberSign X),
    ∃ P N : MorseLedger,
      S.positiveDelta = P.delta ∧ S.negativeDelta = N.delta ∧
      Nonempty (SignedFramedLevelCobordism S (configSign m P N))

namespace Data

/-- Positive saddle merges are identity cobordisms on the delta-indexed
standard configuration. -/
theorem mergePos (_D : Data m) (beta1 beta2 : ZMod 2)
    (P N : MorseLedger) :
    Nonempty (SignedFramedLevelCobordism
      (configSign m (beta1 :: beta2 :: P) N)
      (configSign m ((beta1 + beta2 + 1) :: P) N)) := by
  have hP : MorseLedger.delta (beta1 :: beta2 :: P) =
      MorseLedger.delta ((beta1 + beta2 + 1) :: P) :=
    (MorseLedgerStep.saddleMerge beta1 beta2
      (beta1 + beta2 + 1) P rfl).delta_eq
  have hi := concreteConfigurationIndex_eq_of_delta_eq hP
    (show N.delta = N.delta from rfl)
  exact nonempty_standardSign_cobordism_of_eq m _ _ hi

/-- Positive class-one deaths are identity cobordisms on the delta-indexed
standard configuration. -/
theorem deathPos (_D : Data m) (P N : MorseLedger) :
    Nonempty (SignedFramedLevelCobordism
      (configSign m (1 :: P) N) (configSign m P N)) := by
  have hP : MorseLedger.delta ((1 : ZMod 2) :: P) = P.delta :=
    (MorseLedgerStep.death P).delta_eq
  have hi := concreteConfigurationIndex_eq_of_delta_eq hP
    (show N.delta = N.delta from rfl)
  exact nonempty_standardSign_cobordism_of_eq m _ _ hi

/-- Negative saddle merges are identity cobordisms on the delta-indexed
standard configuration. -/
theorem mergeNeg (_D : Data m) (beta1 beta2 : ZMod 2)
    (P N : MorseLedger) :
    Nonempty (SignedFramedLevelCobordism
      (configSign m P (beta1 :: beta2 :: N))
      (configSign m P ((beta1 + beta2 + 1) :: N))) := by
  have hN : MorseLedger.delta (beta1 :: beta2 :: N) =
      MorseLedger.delta ((beta1 + beta2 + 1) :: N) :=
    (MorseLedgerStep.saddleMerge beta1 beta2
      (beta1 + beta2 + 1) N rfl).delta_eq
  have hi := concreteConfigurationIndex_eq_of_delta_eq
    (show P.delta = P.delta from rfl) hN
  exact nonempty_standardSign_cobordism_of_eq m _ _ hi

/-- Negative class-one deaths are identity cobordisms on the delta-indexed
standard configuration. -/
theorem deathNeg (_D : Data m) (P N : MorseLedger) :
    Nonempty (SignedFramedLevelCobordism
      (configSign m P (1 :: N)) (configSign m P N)) := by
  have hN : MorseLedger.delta ((1 : ZMod 2) :: N) = N.delta :=
    (MorseLedgerStep.death N).delta_eq
  have hi := concreteConfigurationIndex_eq_of_delta_eq
    (show P.delta = P.delta from rfl) hN
  exact nonempty_standardSign_cobordism_of_eq m _ _ hi

/-- Adapter from the one-field concrete geometry contract to the general
configuration-reduction interface. -/
def toConfigurationReductionKit (D : Data m) :
    ConfigurationReductionKit (m + 2) where
  configX := configX m
  configSign := configSign m
  configure := D.configure
  mergePos := D.mergePos
  deathPos := D.deathPos
  mergeNeg := D.mergeNeg
  deathNeg := D.deathNeg

@[simp] theorem toConfigurationReductionKit_configX (D : Data m)
    (P N : MorseLedger) :
    D.toConfigurationReductionKit.configX P N = configX m P N :=
  rfl

@[simp] theorem toConfigurationReductionKit_configSign (D : Data m)
    (P N : MorseLedger) :
    D.toConfigurationReductionKit.configSign P N = configSign m P N :=
  rfl

end Data

end ConcreteConfigurationMoveKit

end Submission
