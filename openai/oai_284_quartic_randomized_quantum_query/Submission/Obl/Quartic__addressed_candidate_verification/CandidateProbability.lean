import Submission.Obl.Quartic__addressed_candidate_verification.Decoder
import Submission.Obl.Quartic__addressed_candidate_verification.Search

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity Submission.Lib.QuarticCertificate
open Submission.Obl.Quartic__randomized_totalization

/-- The measurement law of decoding an address and running a fresh view verifier. -/
def candidateProbability {m r l N S wa qa wb qb : ℕ}
    (A : QuantumAlgorithm N wa qa)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (B : QuantumAlgorithm (Fintype.card (ViewIndex m r l N S)) wb qb)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool) (i : Fin m) : ℝ :=
  (addressLaw A norm (fun h => columnInput (readInput x) i h)).expect
    (fun z => B.acceptProb (viewInput x i (decodedAddress A z)))

/-- The branch average written without the probability-law record. -/
theorem candidateProbability_eq_average {m r l N S wa qa wb qb : ℕ}
    (A : QuantumAlgorithm N wa qa)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (B : QuantumAlgorithm (Fintype.card (ViewIndex m r l N S)) wb qb)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool) (i : Fin m) :
    candidateProbability A norm B x i =
      ∑ u : Fin r → QBasis N wa,
        (∏ h, Complex.normSq (A.finalState (columnInput (readInput x) i h) (u h))) *
          B.acceptProb (viewInput x i (fun h => A.accept (u h))) := by
  rfl

/-- Completeness uses only the correct address's mass and exact completeness of search. -/
theorem candidateProbability_complete {m r l N S wa qa wb qb : ℕ}
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin l → Bool) ≃ Fin m)
    (A : QuantumAlgorithm N wa qa)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (ε : ℝ)
    (hA : ∀ a b, P a = some b →
      (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ ε)
    (B : QuantumAlgorithm (Fintype.card (ViewIndex m r l N S)) wb qb)
    (hB : ∀ x i s, WinsAt P E decode (readInput x) i s →
      B.acceptProb (viewInput x i s) = 1)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool) (i : Fin m)
    (hwin : ∃ s, WinsAt P E decode (readInput x) i s) :
    1 - (r : ℝ) * ε ≤ candidateProbability A norm B x i := by
  obtain ⟨s, hs⟩ := hwin
  have hmass := decoded_address_success A norm
    (fun h => columnInput (readInput x) i h) s ε
    (fun h => hA _ _ (hs.2.1 h).1)
  apply hmass.trans
  apply verification_expect_complete
    (addressLaw A norm (fun h => columnInput (readInput x) i h))
    (decodedAddress A) s (fun u => B.acceptProb (viewInput x i u)) ?_ (hB x i s hs)
  intro u
  unfold QuantumAlgorithm.acceptProb
  apply Finset.sum_nonneg
  intro z _
  split
  · exact Complex.normSq_nonneg _
  · exact le_rfl

/-- No promise is needed for soundness: each retained proposed address is checked. -/
theorem candidateProbability_sound {m r l N S wa qa wb qb : ℕ}
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin l → Bool) ≃ Fin m)
    (A : QuantumAlgorithm N wa qa)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (B : QuantumAlgorithm (Fintype.card (ViewIndex m r l N S)) wb qb)
    (ε : ℝ)
    (hB : ∀ x i, (¬ ∃ s, WinsAt P E decode (readInput x) i s) →
      ∀ s, B.acceptProb (viewInput x i s) ≤ ε)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool) (i : Fin m)
    (hnot : ¬ ∃ s, WinsAt P E decode (readInput x) i s) :
    candidateProbability A norm B x i ≤ ε := by
  exact verification_expect_sound
    (addressLaw A norm (fun h => columnInput (readInput x) i h))
    (decodedAddress A) (fun s => B.acceptProb (viewInput x i s)) ε (hB x i hnot)

/-- The branch average is exactly the acceptance sum of the retained product state. -/
theorem candidateProbability_eq_sum {m r l N S wa qa wb qb : ℕ}
    (A : QuantumAlgorithm N wa qa)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (B : QuantumAlgorithm (Fintype.card (ViewIndex m r l N S)) wb qb)
    (x : Fin (Fintype.card (BitIndex m r l N S)) → Bool) (i : Fin m) :
    candidateProbability A norm B x i =
      ∑ z : Fin r → QBasis N wa,
        ∑ y : QBasis (Fintype.card (ViewIndex m r l N S)) wb,
          if B.accept y then
            Complex.normSq (B.finalState (viewInput x i (decodedAddress A z)) y *
              ∏ h, A.finalState (columnInput (readInput x) i h) (z h))
          else 0 := by
  simp only [candidateProbability, addressLaw, Law.expect, Law.pi, decoderLaw,
    QuantumAlgorithm.acceptProb, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  cases hy : B.accept y <;> simp [hy, Complex.normSq_mul, map_prod, mul_comm]

end Submission.Obl.Quartic__addressed_candidate_verification
