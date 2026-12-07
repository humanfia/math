import Submission.Obl.FixedPriceModels.Expansion
import Submission.Obl.FixedPriceModels.FromFinite

/-! # Simultaneous expanding and asymptotically free finite models -/

namespace Submission.Obl.FixedPriceModels

open Filter
open scoped BigOperators Classical

/-- Markov's inequality and a union bound combine expansion with all the
fixed-point constraints in a prescribed finite list. -/
theorem finite_models_of_fixed_expectation
    (hfree : ∀ g : FreeGroup (Fin 100), g ≠ 1 →
      Tendsto (fun n : ℕ =>
        𝔼 p : Fin 100 → Equiv.Perm (Fin n), fixedFraction (randomModel p) g)
        atTop (nhds 0)) :
    ∃ α : ℝ, 0 < α ∧ α < 1 / 200 ∧
      ∀ F : Finset (FreeGroup (Fin 100)), 1 ∉ F →
        ∀ ε : ℝ, 0 < ε → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ 0 < n ∧
          ∃ σ : FreeGroup (Fin 100) →* Equiv.Perm (Fin n),
            Expands α σ ∧ ∀ g ∈ F, fixedFraction σ g < ε := by
  classical
  obtain ⟨α, hαpos, hαsmall, hexp⟩ := exists_expansion_scale
  refine ⟨α, hαpos, hαsmall, ?_⟩
  intro F hF ε hε N
  have hsum : Tendsto (fun n : ℕ => ∑ g ∈ F,
      (𝔼 p : Fin 100 → Equiv.Perm (Fin n), fixedFraction (randomModel p) g) / ε)
      atTop (nhds 0) := by
    simpa using tendsto_finsetSum F (fun g hg =>
      (hfree g (fun h => hF (h ▸ hg))).div_const ε)
  let bad (n : ℕ) (p : Fin 100 → Equiv.Perm (Fin n)) :=
    ¬ Expands α (randomModel p) ∨ ∃ g ∈ F, ε ≤ fixedFraction (randomModel p) g
  have hbound (n : ℕ) : probability (bad n) ≤
      probability (fun p : Fin 100 → Equiv.Perm (Fin n) => ¬ Expands α (randomModel p)) +
        ∑ g ∈ F,
          (𝔼 p : Fin 100 → Equiv.Perm (Fin n), fixedFraction (randomModel p) g) / ε := by
    apply (probability_union_le _ _).trans
    apply add_le_add le_rfl
    apply (probability_exists_le F (fun g (p : Fin 100 → Equiv.Perm (Fin n)) =>
      ε ≤ fixedFraction (randomModel p) g)).trans
    exact Finset.sum_le_sum (fun g hg => probability_markov
      (fun p : Fin 100 → Equiv.Perm (Fin n) => fixedFraction (randomModel p) g)
      (fun p => fixedFraction_nonneg (randomModel p) g) hε)
  have hlim : Tendsto (fun n : ℕ => probability (bad n)) atTop (nhds 0) :=
    squeeze_zero (fun n => probability_nonneg _) hbound (by
      simpa only [add_zero] using hexp.add hsum)
  have hsmall : ∀ᶠ n in atTop, probability (bad n) < 1 :=
    hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
  obtain ⟨n, hnN, hnpos, hnbad⟩ :=
    ((eventually_ge_atTop N).and ((eventually_ge_atTop 1).and hsmall)).exists
  obtain ⟨p, hp⟩ := exists_of_probability_lt_one (bad n) hnbad
  refine ⟨n, hnN, hnpos, randomModel p, ?_, ?_⟩
  · exact not_not.mp (fun h => hp (Or.inl h))
  · intro g hg
    exact lt_of_not_ge (fun h => hp (Or.inr ⟨g, hg, h⟩))

end Submission.Obl.FixedPriceModels
