import Submission.QFinalFactorCertificate41
import Submission.QFinalArithmeticSpecs41
import Submission.QBigCbv41
import Submission.QStack41
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic

namespace Submission.Helpers

set_option maxRecDepth 10000000
set_option exponentiation.threshold 5000
set_option maxHeartbeats 0

def listChunks10Grouped :
    Nat → List Nat → List (List Nat)
  | 0, _ => []
  | chunkCount + 1, values =>
      values.take 10 ::
        listChunks10Grouped chunkCount (values.drop 10)

/-- Sixty coprime factors of the certificate base, each the product of ten
successive primes.  Arithmetic is batched across these smaller factors so
each modular multiplication stays reasonably small. -/
def phi41GroupedFactorBases : List Nat :=
  eval%
    (listChunks10Grouped 60
      ((List.range 4410).filter fun p =>
        decide (Nat.Prime p))).map List.prod

def phi41GroupedFactorModuliSpec : List Nat :=
  phi41GroupedFactorBases.map fun factorBase =>
    factorBase ^ phi41CertificateFactorExponent

def phi41GroupedFactorModuli : List Nat :=
  eval% phi41GroupedFactorModuliSpec

theorem phi41GroupedFactorModuliSpec_eq :
    phi41GroupedFactorModuliSpec =
      phi41GroupedFactorModuli := by
  rfl

theorem phi41GroupedCertificateFactors_eq :
    phi41GroupedFactorBases.map phi41CertificateFactor =
      phi41GroupedFactorModuli := by
  rw [← phi41GroupedFactorModuliSpec_eq]
  apply List.map_congr_left
  intro factorBase _
  simp [phi41CertificateFactor, powMod_eq]

def phi41GroupedPowerStates (chunkCount : Nat) :
    List (Nat × Nat) :=
  phi41GroupedFactorModuli.map fun modulus =>
    phi41PowerFoldState modulus chunkCount

def phi41GroupedAdvancePowerStates
    (chunkIndex : Nat) (states : List (Nat × Nat)) :
    List (Nat × Nat) :=
  List.zipWith (fun modulus state =>
    (phi41PowerChunks[chunkIndex]!).foldl
      (ofDigitsModStep phi41CertificateBase modulus) state)
    phi41GroupedFactorModuli states

lemma phi41GroupedPowerStates_succ (chunkCount : Nat) :
    phi41GroupedPowerStates (chunkCount + 1) =
      phi41GroupedAdvancePowerStates chunkCount
        (phi41GroupedPowerStates chunkCount) := by
  unfold phi41GroupedPowerStates phi41GroupedAdvancePowerStates
  induction phi41GroupedFactorModuli with
  | nil => rfl
  | cons modulus moduli ih =>
      simp only [List.map_cons, List.zipWith_cons_cons,
        phi41PowerFoldState]
      congr 1

theorem phi41GroupedFactorBases_product :
    phi41GroupedFactorBases.prod =
      phi41CertificatePrimeProduct := by
  decide

theorem phi41GroupedFactorBases_pairwise :
    phi41GroupedFactorBases.Pairwise Nat.Coprime := by
  decide

theorem phi41CertificateBase_explicit_bound :
    10 ^ 3560 < phi41CertificateBase := by
  decide

end Submission.Helpers
