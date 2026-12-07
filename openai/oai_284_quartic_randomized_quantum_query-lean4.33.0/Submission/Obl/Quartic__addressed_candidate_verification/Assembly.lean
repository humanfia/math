import Submission.Obl.Quartic__addressed_candidate_verification.CandidateProbability
import Submission.Obl.Quartic__addressed_candidate_verification.Cost
import Submission.Obl.Quartic__addressed_candidate_verification.Rounds

set_option autoImplicit false

noncomputable section

namespace Submission.Obl.Quartic__addressed_candidate_verification

open QueryComplexity Submission.Lib.QuarticCertificate

/-- The normalization contract supplied by the unitary query model. -/
def NormalizedAlgorithms : Prop :=
  ∀ (n w q : ℕ) (A : QuantumAlgorithm n w q) x,
    ∑ z, Complex.normSq (A.finalState x z) = 1

/-- The exact implementation contract: fresh retained decoders followed by the
single virtual-input verifier, with common dimensions for every column. -/
def CandidateCompiler : Prop :=
  ∀ (m r l N S wa qa wb qb : ℕ), 1 ≤ m → 1 ≤ N →
    ∀ (A : QuantumAlgorithm N wa qa)
      (norm : ∀ x, ∑ z, Complex.normSq (A.finalState x z) = 1)
      (B : QuantumAlgorithm (Fintype.card (ViewIndex m r l N S)) wb qb),
    ∃ (w q : ℕ) (ver : Fin m → QuantumAlgorithm (Fintype.card (BitIndex m r l N S)) w q),
      q ≤ 2 * (r * qa + qb) ∧
      ∀ x i, (ver i).acceptProb x = candidateProbability A norm B x i

/-- All remaining semantics and quantitative estimates, separated from the
exact compiler construction. -/
theorem assemble_candidate_verifiers (hnorm : NormalizedAlgorithms)
    (hcompiler : CandidateCompiler) {K : ℕ} (hsearch : ConjunctionBound K)
    (c t N S : ℕ) (hc : 1 ≤ c) (hN : 1 ≤ N)
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (V : Fin (S + 2) → DecisionTree (N + S + 1))
    (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t))
    (hS : S ≤ c * 4 ^ t * (t + 1) ^ 2)
    (hdepth : ∀ j, (V j).depth ≤ 3)
    (hV : ∀ (a : Fin N → Bool) (y : Fin S → Bool) (b : Bool),
      (P a = some b ∧ y = E a) ↔
        ∀ j, (V j).eval (Fin.append (Fin.append a y) (fun _ : Fin 1 => b)) = true)
    (hpartial : ∀ d, ∃ (w q : ℕ) (A : QuantumAlgorithm N w q),
      q ≤ c * (d + 1) ∧ ∀ a b, P a = some b →
        (if b then 1 - A.acceptProb a else A.acceptProb a) ≤ (1 / 4 : ℝ) ^ d) :
    ∃ (w q : ℕ)
      (ver : Fin (4 ^ t) → QuantumAlgorithm
        (Fintype.card (BitIndex (4 ^ t) (40 * (t + 1)) (2 * t) N S)) w q),
      (q : ℝ) ≤ ((2 * (840 * c + 10248 * c * K) + 1 : ℕ) : ℝ) *
        2 ^ t * (t + 1 : ℝ) ^ 4 ∧
      (∀ x i, (∃ s, WinsAt P E decode (readInput x) i s) →
        1 - 1 / (1000 * (rounds t : ℝ)) ≤ (ver i).acceptProb x) ∧
      (∀ x i, (¬ ∃ s, WinsAt P E decode (readInput x) i s) →
        (ver i).acceptProb x ≤ 1 / (1000 * (rounds t : ℝ))) := by
  have hm : 1 ≤ 4 ^ t := one_le_pow₀ (by decide : 1 ≤ (4 : ℕ))
  obtain ⟨wa, qa, A, hqa, hA⟩ := hpartial (20 * (t + 1))
  let norm := hnorm N wa qa A
  obtain ⟨wb, qb, B, hqb, hByes, hBno⟩ :=
    exists_view_verifier hsearch hm (20 * (t + 1)) P E V hdepth hV decode
  obtain ⟨w, q, ver, hq, heq⟩ :=
    hcompiler (4 ^ t) (40 * (t + 1)) (2 * t) N S wa qa wb qb hm hN A norm B
  have hbound := compiled_query_bound c K t S qa qb q hc hS hqa
    (by simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using hqb) hq
  have herr := address_error_bound t (rounds t) (rounds_pos t)
    (by have := rounds_le t; omega)
  refine ⟨w, q, ver, ?_, ?_, ?_⟩
  · apply hbound.trans
    push_cast
    gcongr
    linarith
  · intro x i hw
    rw [heq]
    have hy := candidateProbability_complete P E decode A norm
      ((1 / 4 : ℝ) ^ (20 * (t + 1))) hA B hByes x i hw
    push_cast at hy
    linarith
  · intro x i hn
    rw [heq]
    have hn' := candidateProbability_sound P E decode A norm B
      ((1 / 4 : ℝ) ^ (20 * (t + 1))) hBno x i hn
    have hsmall : (1 / 4 : ℝ) ^ (20 * (t + 1)) ≤
        (40 * (t + 1) : ℝ) * (1 / 4 : ℝ) ^ (20 * (t + 1)) := by
      calc
        _ = 1 * (1 / 4 : ℝ) ^ (20 * (t + 1)) := by ring
        _ ≤ _ := by gcongr; nlinarith [show (0 : ℝ) ≤ (t : ℝ) from Nat.cast_nonneg t]
    exact hn'.trans (hsmall.trans herr)

end Submission.Obl.Quartic__addressed_candidate_verification
