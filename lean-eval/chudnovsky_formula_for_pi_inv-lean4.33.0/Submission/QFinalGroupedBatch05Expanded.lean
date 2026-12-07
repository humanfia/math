import Submission.QFinalGroupedBatch05Power14

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedExpandedPowerStates05_00 :
    List (Nat × Nat) :=
  phi41GroupedModuli05.map fun _ => (0, 1)

theorem phi41GroupedExpandedPowerStates05_00_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli05 0 =
      phi41GroupedExpandedPowerStates05_00 := by
  rfl

def phi41GroupedExpandedPowerStates05_01 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli05 0
      phi41GroupedExpandedPowerStates05_00

theorem phi41GroupedExpandedPowerStates05_01_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli05 1 =
      phi41GroupedExpandedPowerStates05_01 := by
  rw [show 1 = 0 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates05_00_eq]
  decide

def phi41GroupedExpandedPowerStates05_02 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli05 1
      phi41GroupedExpandedPowerStates05_01

theorem phi41GroupedExpandedPowerStates05_02_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli05 2 =
      phi41GroupedExpandedPowerStates05_02 := by
  rw [show 2 = 1 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates05_01_eq]
  decide

def phi41GroupedExpandedPowerStates05_03 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli05 2
      phi41GroupedExpandedPowerStates05_02

theorem phi41GroupedExpandedPowerStates05_03_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli05 3 =
      phi41GroupedExpandedPowerStates05_03 := by
  rw [show 3 = 2 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates05_02_eq]
  decide

def phi41GroupedExpandedPowerStates05_04 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli05 3
      phi41GroupedExpandedPowerStates05_03

theorem phi41GroupedExpandedPowerStates05_04_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli05 4 =
      phi41GroupedExpandedPowerStates05_04 := by
  rw [show 4 = 3 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates05_03_eq]
  decide

def phi41GroupedExpandedPowerStates05_05 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli05 4
      phi41GroupedExpandedPowerStates05_04

theorem phi41GroupedExpandedPowerStates05_05_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli05 5 =
      phi41GroupedExpandedPowerStates05_05 := by
  rw [show 5 = 4 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates05_04_eq]
  decide

def phi41GroupedExpandedPowerStates05_06 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli05 5
      phi41GroupedExpandedPowerStates05_05

theorem phi41GroupedExpandedPowerStates05_06_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli05 6 =
      phi41GroupedExpandedPowerStates05_06 := by
  rw [show 6 = 5 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates05_05_eq]
  decide

def phi41GroupedExpandedPowerSeeds05 : List Nat :=
  eval% phi41GroupedExpandedPowerSeedsFromStates
    phi41GroupedModuli05
      phi41GroupedExpandedPowerStates05_06

theorem phi41GroupedExpandedPowerSeeds05_eq :
    phi41GroupedExpandedPowerSeedsFor
        phi41GroupedModuli05 =
      phi41GroupedExpandedPowerSeeds05 := by
  rw [phi41GroupedExpandedPowerSeedsFor_eq,
    phi41GroupedExpandedPowerStates05_06_eq]
  decide

end Submission.Helpers
