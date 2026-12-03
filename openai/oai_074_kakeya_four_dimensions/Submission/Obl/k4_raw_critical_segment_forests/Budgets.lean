import Mathlib

namespace Submission.Obl.k4_raw_critical_segment_forests

/-- Choose the time precisions backwards: each prefix must be accurate enough
for the near-maximizer tolerance required by the next segment. -/
theorem backward_precision_budgets (P : ℝ → ℝ → Prop)
    (hP : ∀ a : ℝ, 0 < a → ∃ t : ℝ, 0 < t ∧ P a t)
    (m : ℕ) {e g : ℝ} (he : 0 < e) (hg : 0 < g) :
    ∃ a t : ℕ → ℝ,
      (∀ i, i < m → 0 < a i ∧ a i ≤ e ∧ 0 < t i ∧ P (a i) (t i)) ∧
      (∀ i, i + 1 < m → a i ≤ a (i + 1) / 4 ∧ a i ≤ t (i + 1) * g / 16) := by
  induction m generalizing e with
  | zero =>
      exact ⟨fun _ => e, fun _ => 1, by simp, by simp⟩
  | succ n ih =>
      obtain ⟨tn, htn, hPn⟩ := hP e he
      let ep := min (e / 4) (tn * g / 16)
      have hep : 0 < ep := by dsimp [ep]; positivity
      obtain ⟨ap, tp, hprefix, hadj⟩ := ih hep
      let a : ℕ → ℝ := fun i => if i < n then ap i else e
      let t : ℕ → ℝ := fun i => if i < n then tp i else tn
      refine ⟨a, t, ?_, ?_⟩
      · intro i hi
        by_cases hin : i < n
        · obtain ⟨ha, hae, ht, hP⟩ := hprefix i hin
          have hepe : ep ≤ e := (min_le_left _ _).trans (by linarith)
          simpa only [a, t, if_pos hin] using And.intro ha (And.intro (hae.trans hepe)
            (And.intro ht hP))
        · simpa only [a, t, if_neg hin] using And.intro he (And.intro le_rfl
            (And.intro htn hPn))
      · intro i hi
        have hin : i < n := by omega
        by_cases hip : i + 1 < n
        · simpa only [a, t, if_pos hin, if_pos hip] using hadj i hip
        · have hip' : i + 1 = n := by omega
          have hbound := (hprefix i hin).2.1
          have ha : ap i ≤ e / 4 := hbound.trans (min_le_left _ _)
          have ht : ap i ≤ tn * g / 16 := hbound.trans (min_le_right _ _)
          simpa only [a, t, if_pos hin, if_neg hip] using And.intro ha ht

end Submission.Obl.k4_raw_critical_segment_forests
