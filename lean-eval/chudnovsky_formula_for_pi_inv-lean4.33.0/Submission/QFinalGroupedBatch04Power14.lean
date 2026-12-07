import Submission.QFinalGroupedBatch04Power12

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates04_13 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 12 phi41GroupedPowerStates04_12

theorem phi41GroupedPowerStates04_13_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 13 =
      phi41GroupedPowerStates04_13 := by
  rw [show 13 = 12 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_12_eq]
  decide

def phi41GroupedPowerStates04_14 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 13 phi41GroupedPowerStates04_13

theorem phi41GroupedPowerStates04_14_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 14 =
      phi41GroupedPowerStates04_14 := by
  rw [show 14 = 13 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_13_eq]
  decide

def phi41GroupedPowerSeeds04 : List Nat :=
  eval% phi41GroupedPowerSeedsFromStates
    phi41GroupedModuli04 phi41GroupedPowerStates04_14

theorem phi41GroupedPowerSeeds04_eq :
    phi41GroupedPowerSeedsFor phi41GroupedModuli04 =
      phi41GroupedPowerSeeds04 := by
  rw [phi41GroupedPowerSeedsFor_eq,
    phi41GroupedPowerStates04_14_eq]
  decide

end Submission.Helpers
