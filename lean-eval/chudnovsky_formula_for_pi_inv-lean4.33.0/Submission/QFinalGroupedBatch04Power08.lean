import Submission.QFinalGroupedBatch04Power04

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates04_05 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 4 phi41GroupedPowerStates04_04

theorem phi41GroupedPowerStates04_05_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 5 =
      phi41GroupedPowerStates04_05 := by
  rw [show 5 = 4 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_04_eq]
  decide

def phi41GroupedPowerStates04_06 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 5 phi41GroupedPowerStates04_05

theorem phi41GroupedPowerStates04_06_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 6 =
      phi41GroupedPowerStates04_06 := by
  rw [show 6 = 5 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_05_eq]
  decide

def phi41GroupedPowerStates04_07 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 6 phi41GroupedPowerStates04_06

theorem phi41GroupedPowerStates04_07_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 7 =
      phi41GroupedPowerStates04_07 := by
  rw [show 7 = 6 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_06_eq]
  decide

def phi41GroupedPowerStates04_08 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 7 phi41GroupedPowerStates04_07

theorem phi41GroupedPowerStates04_08_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 8 =
      phi41GroupedPowerStates04_08 := by
  rw [show 8 = 7 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_07_eq]
  decide

end Submission.Helpers
