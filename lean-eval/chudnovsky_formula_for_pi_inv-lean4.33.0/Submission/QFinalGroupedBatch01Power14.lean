import Submission.QFinalGroupedBatch01Power12

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates01_13 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 12 phi41GroupedPowerStates01_12

theorem phi41GroupedPowerStates01_13_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 13 =
      phi41GroupedPowerStates01_13 := by
  rw [show 13 = 12 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_12_eq]
  decide

def phi41GroupedPowerStates01_14 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 13 phi41GroupedPowerStates01_13

theorem phi41GroupedPowerStates01_14_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 14 =
      phi41GroupedPowerStates01_14 := by
  rw [show 14 = 13 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_13_eq]
  decide

def phi41GroupedPowerSeeds01 : List Nat :=
  eval% phi41GroupedPowerSeedsFromStates
    phi41GroupedModuli01 phi41GroupedPowerStates01_14

theorem phi41GroupedPowerSeeds01_eq :
    phi41GroupedPowerSeedsFor phi41GroupedModuli01 =
      phi41GroupedPowerSeeds01 := by
  rw [phi41GroupedPowerSeedsFor_eq,
    phi41GroupedPowerStates01_14_eq]
  decide

end Submission.Helpers
