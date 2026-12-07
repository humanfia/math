import Submission.Obl.Quartic__randomized_totalization.Search
import Submission.Obl.Quartic__randomized_totalization.Addresses

set_option autoImplicit false

namespace Submission.Obl.Quartic__randomized_totalization

open Finset

variable {m r b N S : ℕ}

abbrev Sample (m r N : ℕ) :=
  (Fin m → Fin m) × (Fin m → Fin r → Fin N → Bool) × Fin m

noncomputable def sampleLaw [Nonempty (Fin m)] (μ : Law (Fin N → Bool)) : Law (Sample m r N) :=
  (Law.pi (fun _ : Fin m => Law.uniform (Fin m))).prod
    ((Law.pi (fun _ : Fin m => Law.pi (fun _ : Fin r => μ))).prod (Law.uniform (Fin m)))

theorem sample_supported [Nonempty (Fin m)] (P : (Fin N → Bool) → Option Bool)
    (μ : Law (Fin N → Bool)) (hsupp : ∀ a, P a = none → μ.weight a = 0)
    (z : Sample m r N) (hz : (sampleLaw μ).weight z ≠ 0) (h : Fin r) :
    P (z.2.1 z.2.2 h) ≠ none := by
  have hA : (Law.pi (fun _ : Fin m => Law.pi (fun _ : Fin r => μ))).weight z.2.1 ≠ 0 := by
    intro ha
    exact hz (by simp [sampleLaw, Law.prod, ha])
  have hi := Law.weight_pi_ne_zero _ hA z.2.2
  have hh := Law.weight_pi_ne_zero _ hi h
  intro hp
  exact hh (hsupp _ hp)

/-- The two tree executions agree unless the dummy execution visits a changed location. -/
theorem coupling_events (P : (Fin N → Bool) → Option Bool)
    (E : (Fin N → Bool) → Fin S → Bool) (decode : (Fin b → Bool) ≃ Fin m)
    (T : Tree (BitIndex m r b N S) Bool) (Z : Fin m → Fin m)
    (A : Fin m → Fin r → Fin N → Bool) (i : Fin m) :
    indicator (T.eval (planted P E decode Z A i) = true) -
      indicator (T.eval (dummy Z A) = true) ≤
        indicator (flag i (Z i) ∈ T.trace (dummy Z A)) +
          indicator (∃ v, cell i (trueAddress P A i) v ∈ T.trace (dummy Z A)) := by
  classical
  by_cases hz : flag i (Z i) ∈ T.trace (dummy Z A)
  · have ha := indicator_le_one (T.eval (planted P E decode Z A i) = true)
    have hb := indicator_nonneg (T.eval (dummy Z A) = true)
    have hh := indicator_nonneg (∃ v, cell i (trueAddress P A i) v ∈ T.trace (dummy Z A))
    simp only [indicator, hz, if_true] at *
    linarith
  by_cases hc : ∃ v, cell i (trueAddress P A i) v ∈ T.trace (dummy Z A)
  · have ha := indicator_le_one (T.eval (planted P E decode Z A i) = true)
    have hb := indicator_nonneg (T.eval (dummy Z A) = true)
    simp only [indicator, hz, hc, if_true, if_false] at *
    linarith
  have he : T.eval (dummy Z A) = T.eval (planted P E decode Z A i) := by
    apply T.eval_eq_of_agree
    intro q hq
    apply dummy_planted_agree P E decode Z A i q
    · intro h; subst q; exact hz hq
    · intro v h; subst q; exact hc ⟨v, hq⟩
  rw [he, sub_self]
  exact add_nonneg (indicator_nonneg _) (indicator_nonneg _)

/-- A correct cell visit is heavy or occurs at one of at most G nonheavy proposals. -/
theorem cell_event_bound {G L : ℕ} (P : (Fin N → Bool) → Option Bool)
    (T : Tree (BitIndex m r b N S) Bool) (hT : T.depth ≤ G)
    (Z : Fin m → Fin m) (A : Fin m → Fin r → Fin N → Bool) (i : Fin m)
    (hdom : ∀ h, P (A i h) ≠ none) :
    indicator (∃ v, cell i (trueAddress P A i) v ∈ T.trace (dummy Z A)) ≤
      indicator (L < addressCount T (dummy Z A) i) +
        ∑ q : Fin G, indicator (addressCount T (dummy Z A) i ≤ L ∧
          CorrectCell P A i ((T.probe q.val).eval (dummy Z A))) := by
  classical
  by_cases hh : L < addressCount T (dummy Z A) i
  · have hsum : 0 ≤ ∑ q : Fin G, indicator (addressCount T (dummy Z A) i ≤ L ∧
        CorrectCell P A i ((T.probe q.val).eval (dummy Z A))) :=
      Finset.sum_nonneg fun _ _ => indicator_nonneg _
    have hi := indicator_le_one (∃ v, cell i (trueAddress P A i) v ∈ T.trace (dummy Z A))
    simp only [indicator, hh, if_true] at *
    linarith
  · have hmem : (∃ v, cell i (trueAddress P A i) v ∈ T.trace (dummy Z A)) →
        ∃ q : Fin G, addressCount T (dummy Z A) i ≤ L ∧
          CorrectCell P A i ((T.probe q.val).eval (dummy Z A)) := by
      rintro ⟨v, hv⟩
      obtain ⟨q, hq⟩ := List.mem_iff_getElem?.mp hv
      have hql : q < (T.trace (dummy Z A)).length := (List.getElem?_eq_some_iff.mp hq).choose
      have hqG : q < G := hql.trans_le ((T.trace_length_le _).trans hT)
      refine ⟨⟨q, hqG⟩, Nat.le_of_not_gt hh, trueAddress P A i, v, ?_, ?_⟩
      · simpa only [Tree.eval_probe] using hq
      · intro h
        exact option_answer (hdom h)
    have hi := (indicator_mono hmem).trans (indicator_exists_le_sum _)
    simpa only [indicator_eq_ite, hh, if_false, zero_add] using hi

/-- Uniformly bound each single nonheavy address proposal. -/
theorem proposal_bound [Nonempty (Fin m)] (hc : CappedProduct) {L : ℕ} (hr : 1 ≤ r)
    (P : (Fin N → Bool) → Option Bool) (μ : Law (Fin N → Bool)) (beta : ℝ)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (hhard : ∀ T : QueryComplexity.DecisionTree N, T.depth ≤ L →
      (∑ a, if P a = some (T.eval a) then μ.weight a else 0) ≤ beta)
    (T : Tree (BitIndex m r b N S) Bool) (q : ℕ) :
    (sampleLaw μ).expect (fun z => indicator
      (addressCount T (dummy z.1 z.2.1) z.2.2 ≤ L ∧
        CorrectCell P z.2.1 z.2.2 ((T.probe q).eval (dummy z.1 z.2.1)))) ≤ beta ^ r := by
  simp only [sampleLaw, Law.expect_prod]
  apply Law.expect_le_const
  intro Z
  rw [Law.expect_comm]
  apply Law.expect_le_const
  intro i
  exact capped_address hc hr P μ beta hb0 hb1 hhard T q Z i

/-- The quantitative distinguishing bound for every deterministic G-query tree. -/
theorem distinguishing_gap [Nonempty (Fin m)] (hc : CappedProduct) {G L : ℕ}
    (hr : 1 ≤ r) (hL : 1 ≤ L)
    (P : (Fin N → Bool) → Option Bool) (E : (Fin N → Bool) → Fin S → Bool)
    (decode : (Fin b → Bool) ≃ Fin m) (μ : Law (Fin N → Bool))
    (hsupp : ∀ a, P a = none → μ.weight a = 0) (beta : ℝ)
    (hb0 : 0 ≤ beta) (hb1 : beta ≤ 1)
    (hhard : ∀ T : QueryComplexity.DecisionTree N, T.depth ≤ L →
      (∑ a, if P a = some (T.eval a) then μ.weight a else 0) ≤ beta)
    (T : Tree (BitIndex m r b N S) Bool) (hT : T.depth ≤ G) :
    (sampleLaw μ).expect (fun z =>
      indicator (T.eval (planted P E decode z.1 z.2.1 z.2.2) = true) -
        indicator (T.eval (dummy z.1 z.2.1) = true)) ≤
      2 * (G : ℝ) / (m : ℝ) ^ 2 + (G : ℝ) / ((m : ℝ) * L) + (G : ℝ) * beta ^ r := by
  classical
  have hz : (sampleLaw μ).expect (fun z =>
      indicator (flag z.2.2 (z.1 z.2.2) ∈ T.trace (dummy z.1 z.2.1))) ≤
      2 * (G : ℝ) / (m : ℝ) ^ 2 := by
    simp only [sampleLaw, Law.expect_prod]
    rw [Law.expect_comm]
    apply Law.expect_le_const
    intro A
    exact (zero_hit_bound T A).trans (by gcongr)
  have hh : (sampleLaw μ).expect (fun z =>
      indicator (L < addressCount T (dummy z.1 z.2.1) z.2.2)) ≤ (G : ℝ) / ((m : ℝ) * L) := by
    simp only [sampleLaw, Law.expect_prod]
    apply Law.expect_le_const
    intro Z
    apply Law.expect_le_const
    intro A
    exact (heavy_bound T (dummy Z A) hL).trans (by gcongr)
  have hp : (∑ q : Fin G, (sampleLaw μ).expect (fun z => indicator
      (addressCount T (dummy z.1 z.2.1) z.2.2 ≤ L ∧
        CorrectCell P z.2.1 z.2.2 ((T.probe q.val).eval (dummy z.1 z.2.1))))) ≤
      (G : ℝ) * beta ^ r := by
    calc
      _ ≤ ∑ _q : Fin G, beta ^ r := Finset.sum_le_sum fun q _ =>
        proposal_bound hc hr P μ beta hb0 hb1 hhard T q.val
      _ = _ := by simp
  have hpoint := (sampleLaw μ).expect_mono_support (fun z hsupport =>
    (coupling_events P E decode T z.1 z.2.1 z.2.2).trans
      (add_le_add le_rfl (cell_event_bound (L := L) P T hT z.1 z.2.1 z.2.2
        (sample_supported P μ hsupp z hsupport))))
  simp only [Law.expect_add, Law.expect_sum] at hpoint
  linarith

end Submission.Obl.Quartic__randomized_totalization
