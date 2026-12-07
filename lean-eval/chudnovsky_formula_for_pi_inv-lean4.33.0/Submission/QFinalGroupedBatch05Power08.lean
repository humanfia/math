import Submission.QFinalGroupedBatch05Power04

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates05_05 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 4 phi41GroupedPowerStates05_04

theorem phi41GroupedPowerStates05_05_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 5 =
      phi41GroupedPowerStates05_05 := by
  rw [show 5 = 4 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_04_eq]
  decide

def phi41GroupedPowerStates05_06 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 5 phi41GroupedPowerStates05_05

theorem phi41GroupedPowerStates05_06_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 6 =
      phi41GroupedPowerStates05_06 := by
  rw [show 6 = 5 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_05_eq]
  decide

def phi41GroupedPowerStates05_07 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 6 phi41GroupedPowerStates05_06

theorem phi41GroupedPowerStates05_07_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 7 =
      phi41GroupedPowerStates05_07 := by
  rw [show 7 = 6 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_06_eq]
  decide

def phi41GroupedPowerStates05_08 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 7 phi41GroupedPowerStates05_07

theorem phi41GroupedPowerStates05_08_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 8 =
      phi41GroupedPowerStates05_08 := by
  rw [show 8 = 7 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_07_eq]
  decide

end Submission.Helpers
