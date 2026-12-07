import Submission.Obl.br3_packet_preliminary_rate.TableBridge

namespace Submission.Obl.br3_packet_preliminary_rate

open scoped BigOperators

/-- Arbitrary finite root-label alphabets can be encoded by `Fin` without
changing any score, including when some columns have zero probability. -/
theorem frozenScore_reindex_right {I D D' : Type*} [Fintype I] [Fintype D] [Fintype D']
    (e : D ≃ D') (p : I → D' → ℝ) (m : I → ℝ) (wt : D' → ℝ) (ℓ : ℝ) :
    frozenScore (fun i d => p i (e d)) m (fun d => wt (e d)) ℓ = frozenScore p m wt ℓ := by
  have hrow (i : I) := e.sum_comp (fun d => p i d)
  have hcond (i : I) := e.sum_comp
    (fun d => p i d * Real.log ((∑ j, p j d) / p i d))
  have hmass (i : I) := e.sum_comp (fun d => p i d * Real.log (m i))
  have hweight (i : I) := e.sum_comp (fun d => p i d * wt d)
  simp only [frozenScore, hrow, hcond, hmass, hweight]

/-- Mass and aperture data on zero-probability entries do not affect a score.
This permits filling unused root columns with admissible zero depths. -/
theorem frozenScore_congr_on_support {I D : Type*} [Fintype I] [Fintype D]
    (p : I → D → ℝ) (hp : ∀ i d, 0 ≤ p i d) (m m' : I → ℝ) (wt wt' : D → ℝ) (ℓ : ℝ)
    (hm : ∀ i d, 0 < p i d → m i = m' i)
    (hw : ∀ i d, 0 < p i d → wt d = wt' d) :
    frozenScore p m wt ℓ = frozenScore p m' wt' ℓ := by
  have hmass : (∑ i, ∑ d, p i d * Real.log (m i)) =
      ∑ i, ∑ d, p i d * Real.log (m' i) := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    rcases (hp i d).eq_or_lt with hz | hpos
    · simp [← hz]
    · rw [hm i d hpos]
  have hweight : (∑ i, ∑ d, p i d * wt d) = ∑ i, ∑ d, p i d * wt' d := by
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro d _
    rcases (hp i d).eq_or_lt with hz | hpos
    · simp [← hz]
    · rw [hw i d hpos]
  simp only [frozenScore, hmass, hweight]

end Submission.Obl.br3_packet_preliminary_rate
