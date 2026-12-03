import Submission.Obl.br3_inward_smooth_realization_of_averaged_trace.InwardGradient

namespace Submission.Obl.br3_inward_smooth_realization_of_averaged_trace

open MeasureTheory Filter Topology

/-- The same measurable field satisfying the averaged gradient limit has compatible smooth traces. -/
theorem smooth_realization_of_averaged_trace :
    ∀ n : ℕ, 2 ≤ n → ∀ c : Fin n → ℝ, StrictMono c →
    ∀ E : Finset (Fin n × Fin n), (∀ e ∈ E, e.1 < e.2) →
    ∀ d : Fin (n + 1) → ℝ, (∀ j, 0 ≤ d j) →
    ∀ (K : NNReal) (f : (Fin (n + 1) → ℝ) → ℝ), LipschitzWith K f →
    ∀ C : Set (Fin (n + 1) → ℝ),
      C = {z | ∀ j k : Fin n, (j, k) ∈ E →
        z k.castSucc - z j.castSucc ≤ (c k - c j) * z (Fin.last n)} →
    ∀ Dm : Set (Fin (n + 1) → ℝ),
      Dm = {z | z ∈ C ∧ z (Fin.last n) ∈ Set.Ioo (0 : ℝ) 1} →
    ∀ W : Set (ℝ × ℝ), W = {q | q.2 ∈ Set.Ioo (0 : ℝ) 1} →
    ∀ P : (ℝ × ℝ) → Fin (n + 1) → ℝ,
      P = (fun q => Fin.snoc (fun j => q.1 + c j * q.2) q.2) →
    (∀ (z : Fin (n + 1) → ℝ) (j : Fin (n + 1)) (t : ℝ),
      z ∈ Dm → 0 ≤ t → z + t • Pi.single j 1 ∈ Dm →
      0 ≤ f (z + t • Pi.single j 1) - f z ∧
        f (z + t • Pi.single j 1) - f z ≤ d j * t) →
    (∀ (z : Fin (n + 1) → ℝ) (j k : Fin (n + 1)) (t s : ℝ),
      j ≠ k → 0 ≤ t → 0 ≤ s → z ∈ Dm → z + t • Pi.single j 1 ∈ Dm →
      z + s • Pi.single k 1 ∈ Dm → z + t • Pi.single j 1 + s • Pi.single k 1 ∈ Dm →
      f (z + t • Pi.single j 1 + s • Pi.single k 1) - f (z + t • Pi.single j 1) -
        f (z + s • Pi.single k 1) + f z ≤ 0) →
    ∀ A : Fin (n + 1) → (ℝ × ℝ) → ℝ, (∀ α, Measurable (A α)) →
    (∀ α q, 0 ≤ A α q ∧ A α q ≤ d α) →
    (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W → ∀ R : ℝ, 0 < R →
      Tendsto (fun h : ℝ => ∫ q in Q, ∫ ξ in C ∩ Metric.closedBall 0 R,
        ∑ α : Fin (n + 1), |fderiv ℝ f (P q + h • ξ) (Pi.single α 1) - A α q|)
        (nhdsWithin 0 (Set.Ioi 0)) (𝓝 0)) →
    ∃ g : ℕ → (Fin (n + 1) → ℝ) → ℝ, (∀ l, ContDiff ℝ 2 (g l)) ∧
      (∀ Q : Set (ℝ × ℝ), IsCompact Q → Q ⊆ W →
        Tendsto (fun l => ∫ q in Q, |g l (P q) - f (P q)|) atTop (𝓝 0) ∧
        (∀ α, Tendsto (fun l => ∫ q in Q,
          |fderiv ℝ (g l) (P q) (Pi.single α 1) - A α q|) atTop (𝓝 0)) ∧
        (∀ᶠ l in atTop, ∀ q ∈ Q,
          (∀ α, 0 ≤ fderiv ℝ (g l) (P q) (Pi.single α 1) ∧
            fderiv ℝ (g l) (P q) (Pi.single α 1) ≤ d α) ∧
          (∀ α β : Fin (n + 1), α ≠ β →
            fderiv ℝ (fun z => fderiv ℝ (g l) z (Pi.single α 1)) (P q) (Pi.single β 1) ≤ 0))) := by
  intro n hn c hc E hE d hd K f hf C hC Dm hDm W hW P hP hinc hrect A hAm hA havg
  subst C
  subst Dm
  subst W
  subst P
  obtain ⟨r, hr, g, hr1, hball, hgEq, hg, hpatch⟩ :=
    exists_signed_inward_approximants c hc E hE d hd f hf hinc hrect
  subst g
  refine ⟨inwardApproximation r hr f, (fun l => (hg l).of_le (by simp)), ?_⟩
  intro Q hQ hQW
  obtain ⟨hvalue, hsign⟩ := hpatch Q hQ hQW
  refine ⟨hvalue, ?_, hsign⟩
  intro α
  apply tendsto_inward_gradient_of_average hr hr1 hball hf hAm hA hQ
  simpa only [cone, plane, gradientError] using havg Q hQ hQW 2 (by norm_num)

end Submission.Obl.br3_inward_smooth_realization_of_averaged_trace
