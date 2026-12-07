import Submission.QFinalGroupedBatch04Power08

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates04_09 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 8 phi41GroupedPowerStates04_08

theorem phi41GroupedPowerStates04_09_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 9 =
      phi41GroupedPowerStates04_09 := by
  rw [show 9 = 8 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_08_eq]
  decide

def phi41GroupedPowerStates04_10 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 9 phi41GroupedPowerStates04_09

theorem phi41GroupedPowerStates04_10_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 10 =
      phi41GroupedPowerStates04_10 := by
  rw [show 10 = 9 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_09_eq]
  decide

def phi41GroupedPowerStates04_11 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 10 phi41GroupedPowerStates04_10

theorem phi41GroupedPowerStates04_11_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 11 =
      phi41GroupedPowerStates04_11 := by
  rw [show 11 = 10 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_10_eq]
  decide

def phi41GroupedPowerStates04_12 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 11 phi41GroupedPowerStates04_11

theorem phi41GroupedPowerStates04_12_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 12 =
      phi41GroupedPowerStates04_12 := by
  rw [show 12 = 11 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_11_eq]
  decide

end Submission.Helpers
