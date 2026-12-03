import Submission.Obl.Quartic__randomized_totalization.Coupling
import Submission.Obl.Quartic__randomized_totalization.Randomized
import Submission.Obl.Quartic__randomized_totalization.Arithmetic

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

open QueryComplexity

variable {m r b N S : ℕ}

noncomputable def encode (x : BitIndex m r b N S → Bool) : Fin (Fintype.card (BitIndex m r b N S)) → Bool :=
  x ∘ (Fintype.equivFin (BitIndex m r b N S)).symm

noncomputable def encodedFunction (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin b → Bool) ≃ Fin m) :
    BoolFun (Fintype.card (BitIndex m r b N S)) := fun x =>
  totalFunction P E decode (fun q => x (Fintype.equivFin (BitIndex m r b N S) q))

@[simp] theorem encodedFunction_encode (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin b → Bool) ≃ Fin m)
    (x : BitIndex m r b N S → Bool) :
    encodedFunction P E decode (encode x) = totalFunction P E decode x := by
  simp [encodedFunction, encode]

/-- Proposition 4.2 in named coordinates, with its numerical condition explicit. -/
theorem totalization_lower_bound [Nonempty (Fin m)] (hc : CappedProduct) {G L : ℕ}
    (hr : 1 ≤ r) (hL : 1 ≤ L)
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin b → Bool) ≃ Fin m) (μ : Law (Fin N → Bool))
    (hsupp : ∀ a, P a = none → μ.weight a = 0) (beta : ℝ)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (hhard : ∀ T : DecisionTree N, T.depth ≤ L →
      (∑ a, if P a = some (T.eval a) then μ.weight a else 0) ≤ beta)
    (hnum : 2 * (G : ℝ) / (m : ℝ) ^ 2 + (G : ℝ) / ((m : ℝ) * L) +
      (G : ℝ) * beta ^ r < 1 / 3) :
    G < R (encodedFunction (r := r) P E decode) := by
  apply lower_bound_of_coupling (encodedFunction (r := r) P E decode) (sampleLaw (m := m) (r := r) μ)
    (fun z => encode (dummy (b := b) (S := S) z.1 z.2.1))
    (fun z => encode (planted P E decode z.1 z.2.1 z.2.2))
    (fun z _ => by simp) (fun z hz => by
      rw [encodedFunction_encode]
      exact total_planted P E decode _ _ _ (sample_supported P μ hsupp z hz)) hnum
  intro T hT
  let T' := (Tree.ofDecisionTree T).reindex (Fintype.equivFin (BitIndex m r b N S)).symm
  have ht : T'.depth ≤ G := by simpa [T'] using hT
  have hgap := distinguishing_gap hc hr hL P E decode μ hsupp beta hb0 hb1 hhard T' ht
  simpa only [T', Tree.eval_reindex, Tree.eval_ofDecisionTree, encode] using hgap

/-- Uniform specialization to the powers of four and repetitions used in the construction. -/
theorem quartic_lower_bound (hc : CappedProduct) (t N S L : ℕ)
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin (2 * t) → Bool) ≃ Fin (4 ^ t)) (mu : (Fin N → Bool) → ℝ)
    (ht : 1 ≤ t) (hL : 1 ≤ L) (hLm : L ≤ 4 ^ t)
    (hmu : ∀ a, 0 ≤ mu a) (hsum : ∑ a, mu a = 1)
    (hsupp : ∀ a, P a = none → mu a = 0)
    (hhard : ∀ T : DecisionTree N, T.depth ≤ L →
      (∑ a, if P a = some (T.eval a) then mu a else 0) ≤ (2 / 3 : ℝ)) :
    (4 ^ t) * L / 100 < R (encodedFunction (r := 40 * (t + 1)) P E decode) := by
  haveI : Nonempty (Fin (4 ^ t)) := ⟨⟨0, by positivity⟩⟩
  let μ : Law (Fin N → Bool) := ⟨mu, hmu, hsum⟩
  exact totalization_lower_bound hc (by omega) hL P E decode μ hsupp (2 / 3)
    (by norm_num) (by norm_num) hhard (distinguishing_bound t L hL hLm)

end Submission.Obl.Quartic__randomized_totalization
