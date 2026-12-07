import Submission.QFinalGroupedBatch01Power14

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedExpandedPowerStates01_00 :
    List (Nat × Nat) :=
  phi41GroupedModuli01.map fun _ => (0, 1)

theorem phi41GroupedExpandedPowerStates01_00_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli01 0 =
      phi41GroupedExpandedPowerStates01_00 := by
  rfl

def phi41GroupedExpandedPowerStates01_01 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli01 0
      phi41GroupedExpandedPowerStates01_00

theorem phi41GroupedExpandedPowerStates01_01_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli01 1 =
      phi41GroupedExpandedPowerStates01_01 := by
  rw [show 1 = 0 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates01_00_eq]
  decide

def phi41GroupedExpandedPowerStates01_02 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli01 1
      phi41GroupedExpandedPowerStates01_01

theorem phi41GroupedExpandedPowerStates01_02_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli01 2 =
      phi41GroupedExpandedPowerStates01_02 := by
  rw [show 2 = 1 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates01_01_eq]
  decide

def phi41GroupedExpandedPowerStates01_03 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli01 2
      phi41GroupedExpandedPowerStates01_02

theorem phi41GroupedExpandedPowerStates01_03_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli01 3 =
      phi41GroupedExpandedPowerStates01_03 := by
  rw [show 3 = 2 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates01_02_eq]
  decide

def phi41GroupedExpandedPowerStates01_04 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli01 3
      phi41GroupedExpandedPowerStates01_03

theorem phi41GroupedExpandedPowerStates01_04_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli01 4 =
      phi41GroupedExpandedPowerStates01_04 := by
  rw [show 4 = 3 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates01_03_eq]
  decide

def phi41GroupedExpandedPowerStates01_05 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli01 4
      phi41GroupedExpandedPowerStates01_04

theorem phi41GroupedExpandedPowerStates01_05_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli01 5 =
      phi41GroupedExpandedPowerStates01_05 := by
  rw [show 5 = 4 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates01_04_eq]
  decide

def phi41GroupedExpandedPowerStates01_06 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli01 5
      phi41GroupedExpandedPowerStates01_05

theorem phi41GroupedExpandedPowerStates01_06_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli01 6 =
      phi41GroupedExpandedPowerStates01_06 := by
  rw [show 6 = 5 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates01_05_eq]
  decide

def phi41GroupedExpandedPowerSeeds01 : List Nat :=
  eval% phi41GroupedExpandedPowerSeedsFromStates
    phi41GroupedModuli01
      phi41GroupedExpandedPowerStates01_06

theorem phi41GroupedExpandedPowerSeeds01_eq :
    phi41GroupedExpandedPowerSeedsFor
        phi41GroupedModuli01 =
      phi41GroupedExpandedPowerSeeds01 := by
  rw [phi41GroupedExpandedPowerSeedsFor_eq,
    phi41GroupedExpandedPowerStates01_06_eq]
  decide

end Submission.Helpers
