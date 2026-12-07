import Submission.QFinalGroupedBatch05Power12

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates05_13 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 12 phi41GroupedPowerStates05_12

theorem phi41GroupedPowerStates05_13_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 13 =
      phi41GroupedPowerStates05_13 := by
  rw [show 13 = 12 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_12_eq]
  decide

def phi41GroupedPowerStates05_14 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 13 phi41GroupedPowerStates05_13

theorem phi41GroupedPowerStates05_14_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 14 =
      phi41GroupedPowerStates05_14 := by
  rw [show 14 = 13 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_13_eq]
  decide

def phi41GroupedPowerSeeds05 : List Nat :=
  eval% phi41GroupedPowerSeedsFromStates
    phi41GroupedModuli05 phi41GroupedPowerStates05_14

theorem phi41GroupedPowerSeeds05_eq :
    phi41GroupedPowerSeedsFor phi41GroupedModuli05 =
      phi41GroupedPowerSeeds05 := by
  rw [phi41GroupedPowerSeedsFor_eq,
    phi41GroupedPowerStates05_14_eq]
  decide

end Submission.Helpers
