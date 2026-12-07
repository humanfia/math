import Submission.QFinalGroupedBatch02Power08

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates02_09 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 8 phi41GroupedPowerStates02_08

theorem phi41GroupedPowerStates02_09_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 9 =
      phi41GroupedPowerStates02_09 := by
  rw [show 9 = 8 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_08_eq]
  decide

def phi41GroupedPowerStates02_10 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 9 phi41GroupedPowerStates02_09

theorem phi41GroupedPowerStates02_10_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 10 =
      phi41GroupedPowerStates02_10 := by
  rw [show 10 = 9 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_09_eq]
  decide

def phi41GroupedPowerStates02_11 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 10 phi41GroupedPowerStates02_10

theorem phi41GroupedPowerStates02_11_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 11 =
      phi41GroupedPowerStates02_11 := by
  rw [show 11 = 10 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_10_eq]
  decide

def phi41GroupedPowerStates02_12 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 11 phi41GroupedPowerStates02_11

theorem phi41GroupedPowerStates02_12_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 12 =
      phi41GroupedPowerStates02_12 := by
  rw [show 12 = 11 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_11_eq]
  decide

end Submission.Helpers
