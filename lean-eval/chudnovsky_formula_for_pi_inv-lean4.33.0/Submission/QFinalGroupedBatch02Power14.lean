import Submission.QFinalGroupedBatch02Power12

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates02_13 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 12 phi41GroupedPowerStates02_12

theorem phi41GroupedPowerStates02_13_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 13 =
      phi41GroupedPowerStates02_13 := by
  rw [show 13 = 12 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_12_eq]
  decide

def phi41GroupedPowerStates02_14 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli02 13 phi41GroupedPowerStates02_13

theorem phi41GroupedPowerStates02_14_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli02 14 =
      phi41GroupedPowerStates02_14 := by
  rw [show 14 = 13 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates02_13_eq]
  decide

def phi41GroupedPowerSeeds02 : List Nat :=
  eval% phi41GroupedPowerSeedsFromStates
    phi41GroupedModuli02 phi41GroupedPowerStates02_14

theorem phi41GroupedPowerSeeds02_eq :
    phi41GroupedPowerSeedsFor phi41GroupedModuli02 =
      phi41GroupedPowerSeeds02 := by
  rw [phi41GroupedPowerSeedsFor_eq,
    phi41GroupedPowerStates02_14_eq]
  decide

end Submission.Helpers
