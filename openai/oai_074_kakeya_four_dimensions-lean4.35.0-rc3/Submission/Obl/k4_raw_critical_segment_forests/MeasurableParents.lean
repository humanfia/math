import Submission.Obl.k4_raw_critical_segment_forests.AnalyticLists
import Submission.Obl.k4_raw_critical_segment_forests.PreparedInterface

namespace Submission.Obl.k4_raw_critical_segment_forests

open MeasureTheory Set
open Submission.Obl.k4_finite_width_output_exclusion

noncomputable section

/-- Prepared parents admit a measurable decoder with the same exact list
bound, regardless of how the original decoder was chosen. -/
theorem PreparedParent.measurable_lists {p : Data} {k M D : ℕ}
    {r ε κ : ℝ} {a : Atlas p k} (ha : PreparedParent p M D r ε κ a) :
    ∃ Λ : Fin (p.W k) → Observation → Finset (Fin a.C),
      (∀ γ b, MeasurableSet {o | b ∈ Λ γ o}) ∧
      (∀ γ o, ((Λ γ o).card : ℝ) ≤ κ) ∧
      ∀ b z, z ∈ a.F b → b ∈ Λ (a.γ b) (obs (p.B k (a.γ b)) (δ (p.N k) r) z) := by
  classical
  have hdata (b : Fin a.C) : MeasurableSet (a.F b) ∧
      ∀ z ∈ a.F b, b ∈ a.lst (a.γ b) (obs (p.B k (a.γ b)) (δ (p.N k) r) z) := by
    obtain ⟨hdet, hc, hQ, hsum, hdeg, hcoeff, hA, hF, hfmt, hline,
      hpoint, hfloor, hupper, hmem⟩ := ha.2.2.2.2.1.2.2.1 b
    exact ⟨hF, hmem⟩
  let S : Fin (p.W k) → Fin a.C → Set Observation := fun γ b =>
    if a.γ b = γ then obs (p.B k γ) (δ (p.N k) r) '' a.F b else ∅
  have hworld (γ : Fin (p.W k)) :
      ∃ Λ : Observation → Finset (Fin a.C),
        (∀ b, MeasurableSet {o | b ∈ Λ o}) ∧ (∀ o, ((Λ o).card : ℝ) ≤ κ) ∧
        ∀ b o, o ∈ S γ b → b ∈ Λ o := by
    have hS : ∀ b, AnalyticSet (S γ b) := by
      intro b
      by_cases hb : a.γ b = γ
      · dsimp only [S]
        rw [if_pos hb]
        apply (hdata b).1.analyticSet_image
        exact k4_coarsened_outer_horizon_composition.measurable_obs (p.B k γ) (δ (p.N k) r)
      · simpa only [S, if_neg hb] using (analyticSet_empty : AnalyticSet (∅ : Set Observation))
    apply analytic_measurable_lists (S γ) hS κ (a.lst γ) (ha.2.2.2.2.2 γ)
    intro b o ho
    by_cases hb : a.γ b = γ
    · simp only [S, if_pos hb] at ho
      obtain ⟨z, hz, rfl⟩ := ho
      simpa only [hb] using (hdata b).2 z hz
    · simp only [S, if_neg hb, mem_empty_iff_false] at ho
  choose Λ hm hc hs using hworld
  refine ⟨Λ, hm, hc, ?_⟩
  intro b z hz
  apply hs (a.γ b) b
  simp only [S, ite_true]
  exact mem_image_of_mem _ hz

end
end Submission.Obl.k4_raw_critical_segment_forests
