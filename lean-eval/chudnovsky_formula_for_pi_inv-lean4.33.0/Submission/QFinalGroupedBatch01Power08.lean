import Submission.QFinalGroupedBatch01Power04

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates01_05 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 4 phi41GroupedPowerStates01_04

theorem phi41GroupedPowerStates01_05_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 5 =
      phi41GroupedPowerStates01_05 := by
  rw [show 5 = 4 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_04_eq]
  decide

def phi41GroupedPowerStates01_06 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 5 phi41GroupedPowerStates01_05

theorem phi41GroupedPowerStates01_06_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 6 =
      phi41GroupedPowerStates01_06 := by
  rw [show 6 = 5 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_05_eq]
  decide

def phi41GroupedPowerStates01_07 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 6 phi41GroupedPowerStates01_06

theorem phi41GroupedPowerStates01_07_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 7 =
      phi41GroupedPowerStates01_07 := by
  rw [show 7 = 6 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_06_eq]
  decide

def phi41GroupedPowerStates01_08 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 7 phi41GroupedPowerStates01_07

theorem phi41GroupedPowerStates01_08_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 8 =
      phi41GroupedPowerStates01_08 := by
  rw [show 8 = 7 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_07_eq]
  decide

end Submission.Helpers
