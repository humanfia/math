import Submission.QFinalGroupedBatch00Power12

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def phi41GroupedPowerStates00_13 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli00 12 phi41GroupedPowerStates00_12

theorem phi41GroupedPowerStates00_13_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli00 13 =
      phi41GroupedPowerStates00_13 := by
  rw [show 13 = 12 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates00_12_eq]
  decide

def phi41GroupedPowerStates00_14 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli00 13 phi41GroupedPowerStates00_13

theorem phi41GroupedPowerStates00_14_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli00 14 =
      phi41GroupedPowerStates00_14 := by
  rw [show 14 = 13 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates00_13_eq]
  decide

def phi41GroupedPowerSeeds00 : List Nat :=
  eval% phi41GroupedPowerSeedsFromStates
    phi41GroupedModuli00 phi41GroupedPowerStates00_14

theorem phi41GroupedPowerSeeds00_eq :
    phi41GroupedPowerSeedsFor phi41GroupedModuli00 =
      phi41GroupedPowerSeeds00 := by
  rw [phi41GroupedPowerSeedsFor_eq,
    phi41GroupedPowerStates00_14_eq]
  decide

end Submission.Helpers
