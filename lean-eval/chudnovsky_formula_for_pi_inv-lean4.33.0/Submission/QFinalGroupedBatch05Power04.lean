import Submission.QFinalGroupedBatchBase41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

abbrev phi41GroupedModuli05 : List Nat :=
  phi41GroupedFactorModuliBatch 5

def phi41GroupedPowerStates05_00 : List (Nat × Nat) :=
  phi41GroupedModuli05.map fun _ => (0, 1)

theorem phi41GroupedPowerStates05_00_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 0 =
      phi41GroupedPowerStates05_00 := by
  rfl

def phi41GroupedPowerStates05_01 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 0 phi41GroupedPowerStates05_00

theorem phi41GroupedPowerStates05_01_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 1 =
      phi41GroupedPowerStates05_01 := by
  rw [show 1 = 0 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_00_eq]
  decide

def phi41GroupedPowerStates05_02 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 1 phi41GroupedPowerStates05_01

theorem phi41GroupedPowerStates05_02_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 2 =
      phi41GroupedPowerStates05_02 := by
  rw [show 2 = 1 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_01_eq]
  decide

def phi41GroupedPowerStates05_03 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 2 phi41GroupedPowerStates05_02

theorem phi41GroupedPowerStates05_03_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 3 =
      phi41GroupedPowerStates05_03 := by
  rw [show 3 = 2 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_02_eq]
  decide

def phi41GroupedPowerStates05_04 : List (Nat × Nat) :=
  eval% phi41GroupedAdvancePowerStatesFor
    phi41GroupedModuli05 3 phi41GroupedPowerStates05_03

theorem phi41GroupedPowerStates05_04_eq :
    phi41GroupedPowerStatesFor phi41GroupedModuli05 4 =
      phi41GroupedPowerStates05_04 := by
  rw [show 4 = 3 + 1 by omega,
    phi41GroupedPowerStatesFor_succ,
    phi41GroupedPowerStates05_03_eq]
  decide

end Submission.Helpers
