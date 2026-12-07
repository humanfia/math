import Submission.QFinalGroupedBatchBase41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

abbrev phi41GroupedModuli03 : List Nat :=
  phi41GroupedFactorModuliBatch 3

def phi41GroupedPowerStates03_00 : List (Nat × Nat) :=
  phi41GroupedModuli03.map fun _ => (0, 1)

theorem phi41GroupedPowerStates03_00_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli03 0 =
      phi41GroupedPowerStates03_00 := by
  rfl

def phi41GroupedPowerStates03_01 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli03 0 phi41GroupedPowerStates03_00

theorem phi41GroupedPowerStates03_01_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli03 1 =
      phi41GroupedPowerStates03_01 := by
  rw [show 1 = 0 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates03_00_eq]
  decide

def phi41GroupedPowerStates03_02 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli03 1 phi41GroupedPowerStates03_01

theorem phi41GroupedPowerStates03_02_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli03 2 =
      phi41GroupedPowerStates03_02 := by
  rw [show 2 = 1 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates03_01_eq]
  decide

def phi41GroupedPowerStates03_03 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli03 2 phi41GroupedPowerStates03_02

theorem phi41GroupedPowerStates03_03_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli03 3 =
      phi41GroupedPowerStates03_03 := by
  rw [show 3 = 2 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates03_02_eq]
  decide

def phi41GroupedPowerStates03_04 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli03 3 phi41GroupedPowerStates03_03

theorem phi41GroupedPowerStates03_04_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli03 4 =
      phi41GroupedPowerStates03_04 := by
  rw [show 4 = 3 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates03_03_eq]
  decide

end Submission.Helpers
