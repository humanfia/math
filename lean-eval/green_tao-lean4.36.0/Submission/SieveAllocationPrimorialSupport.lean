import Submission.SieveAllocationCoprimeOuter
import Submission.WTrick

namespace Submission.SieveAllocationPrimorialSupport

open Submission.SieveAllocationCoprimeOuter

lemma cutoff_lt_of_prime_coprime_primorial
    {cutoff prime : ℕ} (hPrime : prime.Prime)
    (hCoprime : (primorial cutoff).Coprime prime) :
    cutoff < prime := by
  by_contra hNotCutoff
  have hDivides : prime ∣ primorial cutoff :=
    hPrime.dvd_primorial_iff.mpr (by omega)
  exact (hPrime.coprime_iff_not_dvd.mp hCoprime.symm) hDivides

lemma coprimeAllocationPrimeDecayWeight_eq_zero_of_le_cutoff
    {cutoff forms prime : ℕ} (hPrime : prime.Prime)
    (hPrimeCutoff : prime ≤ cutoff) :
    coprimeAllocationPrimeDecayWeight (primorial cutoff) forms prime = 0 := by
  unfold coprimeAllocationPrimeDecayWeight
  rw [if_neg]
  intro hCoprime
  exact (not_lt_of_ge hPrimeCutoff)
    (cutoff_lt_of_prime_coprime_primorial hPrime hCoprime)

lemma one_add_coprimeAllocationPrimeDecayWeight_eq_one_of_le_cutoff
    {cutoff forms prime : ℕ} (hPrime : prime.Prime)
    (hPrimeCutoff : prime ≤ cutoff) :
    1 + coprimeAllocationPrimeDecayWeight
      (primorial cutoff) forms prime = 1 := by
  rw [coprimeAllocationPrimeDecayWeight_eq_zero_of_le_cutoff hPrime hPrimeCutoff,
    add_zero]

end Submission.SieveAllocationPrimorialSupport
