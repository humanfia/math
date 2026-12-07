import Submission.QFinalGroupedBatchBase41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

abbrev phi41GroupedModuli04 : List Nat :=
  phi41GroupedFactorModuliBatch 4

def phi41GroupedPowerStates04_00 : List (Nat × Nat) :=
  phi41GroupedModuli04.map fun _ => (0, 1)

theorem phi41GroupedPowerStates04_00_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 0 =
      phi41GroupedPowerStates04_00 := by
  rfl

def phi41GroupedPowerStates04_01 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 0 phi41GroupedPowerStates04_00

theorem phi41GroupedPowerStates04_01_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 1 =
      phi41GroupedPowerStates04_01 := by
  rw [show 1 = 0 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_00_eq]
  decide

def phi41GroupedPowerStates04_02 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 1 phi41GroupedPowerStates04_01

theorem phi41GroupedPowerStates04_02_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 2 =
      phi41GroupedPowerStates04_02 := by
  rw [show 2 = 1 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_01_eq]
  decide

def phi41GroupedPowerStates04_03 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 2 phi41GroupedPowerStates04_02

theorem phi41GroupedPowerStates04_03_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 3 =
      phi41GroupedPowerStates04_03 := by
  rw [show 3 = 2 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_02_eq]
  decide

def phi41GroupedPowerStates04_04 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli04 3 phi41GroupedPowerStates04_03

theorem phi41GroupedPowerStates04_04_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli04 4 =
      phi41GroupedPowerStates04_04 := by
  rw [show 4 = 3 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates04_03_eq]
  decide

end Submission.Helpers
