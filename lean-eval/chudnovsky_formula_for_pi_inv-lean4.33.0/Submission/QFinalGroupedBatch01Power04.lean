import Submission.QFinalGroupedBatchBase41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

abbrev phi41GroupedModuli01 : List Nat :=
  phi41GroupedFactorModuliBatch 1

def phi41GroupedPowerStates01_00 : List (Nat × Nat) :=
  phi41GroupedModuli01.map fun _ => (0, 1)

theorem phi41GroupedPowerStates01_00_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 0 =
      phi41GroupedPowerStates01_00 := by
  rfl

def phi41GroupedPowerStates01_01 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 0 phi41GroupedPowerStates01_00

theorem phi41GroupedPowerStates01_01_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 1 =
      phi41GroupedPowerStates01_01 := by
  rw [show 1 = 0 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_00_eq]
  decide

def phi41GroupedPowerStates01_02 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 1 phi41GroupedPowerStates01_01

theorem phi41GroupedPowerStates01_02_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 2 =
      phi41GroupedPowerStates01_02 := by
  rw [show 2 = 1 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_01_eq]
  decide

def phi41GroupedPowerStates01_03 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 2 phi41GroupedPowerStates01_02

theorem phi41GroupedPowerStates01_03_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 3 =
      phi41GroupedPowerStates01_03 := by
  rw [show 3 = 2 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_02_eq]
  decide

def phi41GroupedPowerStates01_04 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli01 3 phi41GroupedPowerStates01_03

theorem phi41GroupedPowerStates01_04_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli01 4 =
      phi41GroupedPowerStates01_04 := by
  rw [show 4 = 3 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates01_03_eq]
  decide

end Submission.Helpers
