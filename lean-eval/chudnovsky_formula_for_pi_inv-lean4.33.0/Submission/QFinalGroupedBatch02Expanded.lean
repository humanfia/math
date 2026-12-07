import Submission.QFinalGroupedBatch02Power14

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedExpandedPowerStates02_00 :
    List (Nat × Nat) :=
  phi41GroupedModuli02.map fun _ => (0, 1)

theorem phi41GroupedExpandedPowerStates02_00_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli02 0 =
      phi41GroupedExpandedPowerStates02_00 := by
  rfl

def phi41GroupedExpandedPowerStates02_01 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli02 0
      phi41GroupedExpandedPowerStates02_00

theorem phi41GroupedExpandedPowerStates02_01_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli02 1 =
      phi41GroupedExpandedPowerStates02_01 := by
  rw [show 1 = 0 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates02_00_eq]
  decide

def phi41GroupedExpandedPowerStates02_02 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli02 1
      phi41GroupedExpandedPowerStates02_01

theorem phi41GroupedExpandedPowerStates02_02_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli02 2 =
      phi41GroupedExpandedPowerStates02_02 := by
  rw [show 2 = 1 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates02_01_eq]
  decide

def phi41GroupedExpandedPowerStates02_03 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli02 2
      phi41GroupedExpandedPowerStates02_02

theorem phi41GroupedExpandedPowerStates02_03_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli02 3 =
      phi41GroupedExpandedPowerStates02_03 := by
  rw [show 3 = 2 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates02_02_eq]
  decide

def phi41GroupedExpandedPowerStates02_04 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli02 3
      phi41GroupedExpandedPowerStates02_03

theorem phi41GroupedExpandedPowerStates02_04_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli02 4 =
      phi41GroupedExpandedPowerStates02_04 := by
  rw [show 4 = 3 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates02_03_eq]
  decide

def phi41GroupedExpandedPowerStates02_05 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli02 4
      phi41GroupedExpandedPowerStates02_04

theorem phi41GroupedExpandedPowerStates02_05_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli02 5 =
      phi41GroupedExpandedPowerStates02_05 := by
  rw [show 5 = 4 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates02_04_eq]
  decide

def phi41GroupedExpandedPowerStates02_06 :
    List (Nat × Nat) :=
  eval% phi41GroupedAdvanceExpandedPowerStatesFor
    phi41GroupedModuli02 5
      phi41GroupedExpandedPowerStates02_05

theorem phi41GroupedExpandedPowerStates02_06_eq :
    phi41GroupedExpandedPowerStatesFor
        phi41GroupedModuli02 6 =
      phi41GroupedExpandedPowerStates02_06 := by
  rw [show 6 = 5 + 1 by omega,
    phi41GroupedExpandedPowerStatesFor_succ,
    phi41GroupedExpandedPowerStates02_05_eq]
  decide

def phi41GroupedExpandedPowerSeeds02 : List Nat :=
  eval% phi41GroupedExpandedPowerSeedsFromStates
    phi41GroupedModuli02
      phi41GroupedExpandedPowerStates02_06

theorem phi41GroupedExpandedPowerSeeds02_eq :
    phi41GroupedExpandedPowerSeedsFor
        phi41GroupedModuli02 =
      phi41GroupedExpandedPowerSeeds02 := by
  rw [phi41GroupedExpandedPowerSeedsFor_eq,
    phi41GroupedExpandedPowerStates02_06_eq]
  decide

end Submission.Helpers
