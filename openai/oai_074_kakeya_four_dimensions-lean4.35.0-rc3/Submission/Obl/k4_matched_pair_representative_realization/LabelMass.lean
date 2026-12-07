import Submission.Obl.k4_quadratic_finite_greedy_cover.Terminal

namespace Submission.Obl.k4_matched_pair_representative_realization

open MeasureTheory Set

/-- Merging source identities into selected bin labels preserves original-law
mass when the source sections within each label are disjoint. A discarded
source is represented by `none` and has an empty retained event. -/
theorem tagged_mass_le {X ι : Type*} [MeasurableSpace X] [Fintype ι] {m : ℕ}
    (μs : Fin m → Measure X) (cs : Fin m → ENNReal)
    (μ : ι → Measure X) (c : ι → ENNReal) (tag : Fin m → Option ι)
    (S : Fin m → Set X) (F : ι → Set X)
    (hS : ∀ s, MeasurableSet (S s))
    (hnone : ∀ s, tag s = none → S s = ∅)
    (hμ : ∀ s b, tag s = some b → μs s = μ b)
    (hc : ∀ s b, tag s = some b → cs s = c b)
    (hdisj : ∀ s t, s ≠ t → tag s = tag t → Disjoint (S s) (S t))
    (hsub : ∀ s b, tag s = some b → S s ⊆ F b) :
    ∑ s, cs s * μs s (S s) ≤ ∑ b, c b * μ b (F b) := by
  classical
  let μ' : Option ι → Measure X := fun o => o.elim 0 μ
  let c' : Option ι → ENNReal := fun o => o.elim 0 c
  have hterm (s : Fin m) : cs s * μs s (S s) = c' (tag s) * μ' (tag s) (S s) := by
    cases hs : tag s with
    | none => simp [hs, hnone s hs, μ', c']
    | some b => simp [hs, μ', c', hμ s b hs, hc s b hs]
  have hh := Submission.Obl.k4_quadratic_finite_greedy_cover.weighted_assignment_union
    μ' c' (fun _ : Fin m => True) tag S (fun s _ => hS s)
    (fun s t _ _ hne ht => hdisj s t hne ht)
  have heq : (∑ s, cs s * μs s (S s)) =
      ∑ b, c b * μ b {p | ∃ s, tag s = some b ∧ p ∈ S s} := by
    rw [show (∑ s, cs s * μs s (S s)) =
      ∑ s, c' (tag s) * μ' (tag s) (S s) from Finset.sum_congr rfl (fun s _ => hterm s)]
    rw [← show (∑ o, c' o * μ' o {p | ∃ s, True ∧ tag s = o ∧ p ∈ S s}) =
      ∑ s, c' (tag s) * μ' (tag s) (S s) by simpa only [if_true] using hh]
    simp [Fintype.sum_option, c', μ']
  rw [heq]
  apply Finset.sum_le_sum
  intro b _
  have hm : μ b {p | ∃ s, tag s = some b ∧ p ∈ S s} ≤ μ b (F b) := by
    apply measure_mono
    rintro p ⟨s, hs, hp⟩
    exact hsub s b hs hp
  gcongr

end Submission.Obl.k4_matched_pair_representative_realization
