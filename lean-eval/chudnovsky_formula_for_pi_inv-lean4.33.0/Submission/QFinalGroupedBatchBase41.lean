import Submission.QFinalGroupedCertificateBase41

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

abbrev phi41GroupedBatchSize : Nat := 10

def phi41GroupedFactorBasesBatch
    (batchIndex : Nat) : List Nat :=
  (phi41GroupedFactorBases.drop
    (phi41GroupedBatchSize * batchIndex)).take
      phi41GroupedBatchSize

def phi41GroupedFactorModuliBatch
    (batchIndex : Nat) : List Nat :=
  (phi41GroupedFactorModuli.drop
    (phi41GroupedBatchSize * batchIndex)).take
      phi41GroupedBatchSize

def phi41GroupedPowerStatesFor
    (moduli : List Nat) (chunkCount : Nat) :
    List (Nat × Nat) :=
  moduli.map fun modulus =>
    phi41PowerFoldState modulus chunkCount

def phi41GroupedAdvancePowerStatesFor
    (moduli : List Nat) (chunkIndex : Nat)
    (states : List (Nat × Nat)) :
    List (Nat × Nat) :=
  List.zipWith (fun modulus state =>
    (phi41PowerChunks[chunkIndex]!).foldl
      (ofDigitsModStep phi41CertificateBase modulus) state)
    moduli states

lemma phi41GroupedPowerStatesFor_succ
    (moduli : List Nat) (chunkCount : Nat) :
    phi41GroupedPowerStatesFor moduli (chunkCount + 1) =
      phi41GroupedAdvancePowerStatesFor moduli chunkCount
        (phi41GroupedPowerStatesFor moduli chunkCount) := by
  unfold phi41GroupedPowerStatesFor
    phi41GroupedAdvancePowerStatesFor
  induction moduli with
  | nil => rfl
  | cons modulus moduli ih =>
      simp only [List.map_cons, List.zipWith_cons_cons,
        phi41PowerFoldState]
      congr 1

def phi41GroupedPowerSeedsFor
    (moduli : List Nat) : List Nat :=
  moduli.map phi41PowerSeed

def phi41GroupedPowerSeedsFromStates
    (moduli : List Nat) (states : List (Nat × Nat)) :
    List Nat :=
  List.zipWith (fun modulus state => state.1 % modulus)
    moduli states

lemma phi41GroupedPowerSeedsFor_eq
    (moduli : List Nat) :
    phi41GroupedPowerSeedsFor moduli =
      phi41GroupedPowerSeedsFromStates moduli
        (phi41GroupedPowerStatesFor moduli 14) := by
  unfold phi41GroupedPowerSeedsFor
    phi41GroupedPowerSeedsFromStates
    phi41GroupedPowerStatesFor
  induction moduli with
  | nil => rfl
  | cons modulus moduli ih =>
      simp only [List.map_cons, List.zipWith_cons_cons,
        phi41PowerSeed]
      congr 1

def phi41GroupedExpandedPowerStatesFor
    (moduli : List Nat) (chunkCount : Nat) :
    List (Nat × Nat) :=
  moduli.map fun modulus =>
    phi41ExpandedPowerFoldState modulus chunkCount

def phi41GroupedAdvanceExpandedPowerStatesFor
    (moduli : List Nat) (chunkIndex : Nat)
    (states : List (Nat × Nat)) :
    List (Nat × Nat) :=
  List.zipWith (fun modulus state =>
    (phi41ExpandedPowerChunks[chunkIndex]!).foldl
      (ofDigitsModStep
        (powMod41 phi41CertificateBase modulus) modulus) state)
    moduli states

lemma phi41GroupedExpandedPowerStatesFor_succ
    (moduli : List Nat) (chunkCount : Nat) :
    phi41GroupedExpandedPowerStatesFor moduli (chunkCount + 1) =
      phi41GroupedAdvanceExpandedPowerStatesFor moduli chunkCount
        (phi41GroupedExpandedPowerStatesFor moduli chunkCount) := by
  unfold phi41GroupedExpandedPowerStatesFor
    phi41GroupedAdvanceExpandedPowerStatesFor
  induction moduli with
  | nil => rfl
  | cons modulus moduli ih =>
      simp only [List.map_cons, List.zipWith_cons_cons,
        phi41ExpandedPowerFoldState]
      congr 1

def phi41GroupedExpandedPowerSeedsFor
    (moduli : List Nat) : List Nat :=
  moduli.map phi41ExpandedPowerSeed

def phi41GroupedExpandedPowerSeedsFromStates
    (moduli : List Nat) (states : List (Nat × Nat)) :
    List Nat :=
  List.zipWith (fun modulus state => state.1 % modulus)
    moduli states

lemma phi41GroupedExpandedPowerSeedsFor_eq
    (moduli : List Nat) :
    phi41GroupedExpandedPowerSeedsFor moduli =
      phi41GroupedExpandedPowerSeedsFromStates moduli
        (phi41GroupedExpandedPowerStatesFor moduli 6) := by
  unfold phi41GroupedExpandedPowerSeedsFor
    phi41GroupedExpandedPowerSeedsFromStates
    phi41GroupedExpandedPowerStatesFor
  induction moduli with
  | nil => rfl
  | cons modulus moduli ih =>
      simp only [List.map_cons, List.zipWith_cons_cons,
        phi41ExpandedPowerSeed]
      congr 1

end Submission.Helpers
