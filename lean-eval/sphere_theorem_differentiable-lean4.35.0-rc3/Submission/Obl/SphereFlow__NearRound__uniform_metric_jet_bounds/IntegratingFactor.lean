import Mathlib

namespace Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds

open Set

/-- A smooth function on the positive time axis has a smooth primitive anchored
at any positive time. -/
lemma smooth_primitive_on_positive_axis {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    ContDiffOn ℝ (⊤ : ℕ∞) (fun t => ∫ s in a..t, ρ s) (Ioi 0) ∧
      ∀ t > 0, HasDerivAt (fun u => ∫ s in a..u, ρ s) (ρ t) t := by
  have hd (t : ℝ) (ht : 0 < t) :
      HasDerivAt (fun u => ∫ s in a..u, ρ s) (ρ t) t := by
    have hsub : uIcc a t ⊆ Ioi 0 := by
      intro s hs
      exact (lt_min ha ht).trans_le hs.1
    exact intervalIntegral.integral_hasDerivAt_right
      (hρ.continuousOn.mono hsub).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioi hρ.continuousOn t ht)
      (hρ.continuousOn.continuousAt (Ioi_mem_nhds ht))
  refine ⟨?_, hd⟩
  apply (contDiffOn_infty_iff_deriv_of_isOpen isOpen_Ioi).2
  refine ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt, ?_⟩
  exact hρ.congr (fun t ht => (hd t ht).deriv)

/-- A smooth positive integrating factor can be centered to have value one at
any evaluation time. Its reciprocal is smooth as well. -/
theorem exists_normalizing_factor {ρ : ℝ → ℝ}
    (hρ : ContDiffOn ℝ (⊤ : ℕ∞) ρ (Ioi 0)) {a : ℝ} (ha : 0 < a) :
    ∃ q r : ℝ → ℝ,
      ContDiffOn ℝ (⊤ : ℕ∞) q (Ioi 0) ∧
      ContDiffOn ℝ (⊤ : ℕ∞) r (Ioi 0) ∧
      (∀ t, 0 < q t) ∧ q a = 1 ∧ (∀ t, r t*q t = 1) ∧
      ∀ t > 0, HasDerivAt q (-2*ρ t*q t) t := by
  obtain ⟨hF, hdF⟩ := smooth_primitive_on_positive_axis hρ ha
  let F : ℝ → ℝ := fun t => ∫ s in a..t, ρ s
  let q : ℝ → ℝ := fun t => Real.exp (-2*F t)
  let r : ℝ → ℝ := fun t => Real.exp (2*F t)
  refine ⟨q, r, (contDiffOn_const.mul hF).exp, (contDiffOn_const.mul hF).exp,
    fun t => Real.exp_pos _, ?_, ?_, ?_⟩
  · simp [q, F]
  · intro t
    dsimp [r, q]
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  · intro t ht
    convert ((hdF t ht).const_mul (-2)).exp using 1
    dsimp [q, F]
    ring

end Submission.Obl.SphereFlow__NearRound__uniform_metric_jet_bounds
