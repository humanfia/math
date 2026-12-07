import Submission.QFinalGroupedBatch02Power04

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates02_05 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 4 phi41GroupedPowerStates02_04

theorem phi41GroupedPowerStates02_05_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 5 =
      phi41GroupedPowerStates02_05 := by
  rw [show 5 = 4 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_04_eq]
  decide

def phi41GroupedPowerStates02_06 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 5 phi41GroupedPowerStates02_05

theorem phi41GroupedPowerStates02_06_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 6 =
      phi41GroupedPowerStates02_06 := by
  rw [show 6 = 5 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_05_eq]
  decide

def phi41GroupedPowerStates02_07 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 6 phi41GroupedPowerStates02_06

theorem phi41GroupedPowerStates02_07_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 7 =
      phi41GroupedPowerStates02_07 := by
  rw [show 7 = 6 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_06_eq]
  decide

def phi41GroupedPowerStates02_08 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 7 phi41GroupedPowerStates02_07

theorem phi41GroupedPowerStates02_08_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 8 =
      phi41GroupedPowerStates02_08 := by
  rw [show 8 = 7 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_07_eq]
  decide

end Submission.Helpers
