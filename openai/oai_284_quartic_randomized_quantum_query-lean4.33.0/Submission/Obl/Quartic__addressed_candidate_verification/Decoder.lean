import Submission.Obl.Quartic__addressed_candidate_verification.Probability
import ChallengeDeps

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity Submission.Obl.Quartic__randomized_totalization

/-- Measurement law of one fresh decoder. The normalization proof comes from
unitarity of the supplied standard-bit algorithm. -/
def decoderLaw {N w q : ℕ} (A : QuantumAlgorithm N w q)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (x : Fin N → Bool) : Law (QBasis N w) where
  weight z := Complex.normSq (A.finalState x z)
  nonneg z := Complex.normSq_nonneg _
  total := norm x

/-- The law of all retained fresh decoder workspaces. -/
def addressLaw {N w q r : ℕ} (A : QuantumAlgorithm N w q)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (input : Fin r → Fin N → Bool) : Law (Fin r → QBasis N w) :=
  Law.pi (fun h => decoderLaw A norm (input h))

def decodedAddress {N w q r : ℕ} (A : QuantumAlgorithm N w q)
    (z : Fin r → QBasis N w) : Fin r → Bool := fun h => A.accept (z h)

theorem decoderLaw_error {N w q : ℕ} (A : QuantumAlgorithm N w q)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (x : Fin N → Bool) (b : Bool) :
    (decoderLaw A norm x).expect (fun z => indicator (A.accept z ≠ b)) =
      if b then 1 - A.acceptProb x else A.acceptProb x := by
  cases b
  · unfold Law.expect decoderLaw QuantumAlgorithm.acceptProb
    apply Finset.sum_congr rfl
    intro z _
    cases h : A.accept z <;> simp [indicator, h]
  · change (∑ z, Complex.normSq (A.finalState x z) * indicator (A.accept z ≠ true)) =
      1 - A.acceptProb x
    calc
      _ = ∑ z, (Complex.normSq (A.finalState x z) -
          if A.accept z then Complex.normSq (A.finalState x z) else 0) := by
        apply Finset.sum_congr rfl
        intro z _
        cases h : A.accept z <;> simp [indicator, h]
      _ = 1 - A.acceptProb x := by
        rw [Finset.sum_sub_distrib, norm]
        rfl

/-- Each coordinate of the retained product law has the original decoder error. -/
theorem addressLaw_coordinate_error {N w q r : ℕ} (A : QuantumAlgorithm N w q)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (input : Fin r → Fin N → Bool) (s : Fin r → Bool) (h : Fin r) :
    (addressLaw A norm input).expect (fun z => indicator (decodedAddress A z h ≠ s h)) =
      if s h then 1 - A.acceptProb (input h) else A.acceptProb (input h) := by
  have he := Law.expect_resample (fun g => decoderLaw A norm (input g)) h
    (fun z => indicator (A.accept (z h) ≠ s h))
  simp only [Function.update_self] at he
  simpa only [addressLaw, decodedAddress, Law.expect_const, decoderLaw_error] using he

theorem decoded_address_success {N w q r : ℕ} (A : QuantumAlgorithm N w q)
    (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
    (input : Fin r → Fin N → Bool) (s : Fin r → Bool) (δ : ℝ)
    (herr : ∀ h, (if s h then 1 - A.acceptProb (input h) else A.acceptProb (input h)) ≤ δ) :
    1 - (r : ℝ) * δ ≤
      (addressLaw A norm input).expect (fun z => indicator (decodedAddress A z = s)) := by
  simpa only [Fintype.card_fin] using
    correct_address_mass (addressLaw A norm input) (decodedAddress A) s δ
      (fun h => by rw [addressLaw_coordinate_error]; exact herr h)

end Submission.Obl.Quartic__addressed_candidate_verification
