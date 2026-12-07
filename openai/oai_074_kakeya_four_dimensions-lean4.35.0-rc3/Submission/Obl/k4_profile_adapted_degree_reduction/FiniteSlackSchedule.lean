import Mathlib

namespace Submission.Obl.k4_profile_adapted_degree_reduction

/-- Make the actual one-stage choices BACKWARDS so each stage's fixed
slack inflation fits the already-chosen next stage. Every cutoff and
path slack is selected before any future original path/atlas data. -/
theorem exists_finite_slack_schedule (P : ℕ → ℝ → ℝ → ℕ → Prop)
    (chooseStage : ∀ n, ∀ upper : ℝ, 0 < upper → ∃ a σ : ℝ, ∃ k : ℕ,
      0 < a ∧ a ≤ upper ∧ 0 < σ ∧ P n a σ k)
    {factor upper : ℝ} (hfactor : 0 < factor) (hupper : 0 < upper) (count : ℕ) :
    ∃ a σ : ℕ → ℝ, ∃ k : ℕ → ℕ,
      (∀ n, n ≤ count → 0 < a n ∧ a n ≤ upper ∧ 0 < σ n ∧ P n (a n) (σ n) (k n)) ∧
      ∀ n, n < count → factor*a n ≤ a (n+1) := by
  classical
  induction count generalizing upper with
  | zero =>
      obtain ⟨a,σ,k,ha,haU,hσ,hP⟩ := chooseStage 0 upper hupper
      refine ⟨fun _ => a,fun _ => σ,fun _ => k,?_,fun n hn => by omega⟩
      intro n hn
      have he : n = 0 := by omega
      subst n
      exact ⟨ha,haU,hσ,hP⟩
  | succ count ih =>
      obtain ⟨aLast,σLast,kLast,haLast,haLastU,hσLast,hPLast⟩ := chooseStage (count+1) upper hupper
      obtain ⟨a,σ,k,hdata,hgrowth⟩ := ih (upper := min upper (aLast/factor))
        (lt_min hupper (div_pos haLast hfactor))
      let a' := Function.update a (count+1) aLast
      let σ' := Function.update σ (count+1) σLast
      let k' := Function.update k (count+1) kLast
      refine ⟨a',σ',k',?_,?_⟩
      · intro n hn
        by_cases he : n = count+1
        · subst n
          simpa only [a',σ',k',Function.update_self] using And.intro haLast ⟨haLastU,hσLast,hPLast⟩
        · have hn' : n ≤ count := by omega
          have hh := hdata n hn'
          have hU : a n ≤ upper := hh.2.1.trans (min_le_left _ _)
          simpa only [a',σ',k',Function.update_of_ne he] using And.intro hh.1 ⟨hU,hh.2.2⟩
      · intro n hn
        have hn' : n ≠ count+1 := by omega
        by_cases he : n+1 = count+1
        · have hncount : n = count := by omega
          subst n
          have ha := (hdata count le_rfl).2.1.trans (min_le_right _ _)
          have hg : factor*a count ≤ aLast := by
            have hh := (le_div_iff₀ hfactor).mp ha
            nlinarith
          simpa only [a',Function.update_of_ne hn',Function.update_self] using hg
        · simpa only [a',Function.update_of_ne hn',Function.update_of_ne he] using hgrowth n (by omega)

end Submission.Obl.k4_profile_adapted_degree_reduction
