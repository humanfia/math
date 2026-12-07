import Submission.Port.RealIrreducible
import Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation.QuadraticNormalization

open Set Filter Function Topology Metric

namespace Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation

private theorem punctured_ne_disk {f g : ℂ → ℂ}
    (h : ∀ᶠ t in 𝓝[≠] (0 : ℂ), f t ≠ g t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℂ, ‖t‖ < r → t ≠ 0 → f t ≠ g t := by
  obtain ⟨r, hr, hp⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp h)
  exact ⟨r, hr, fun t ht ht0 => hp (by simpa only [dist_zero_right] using ht)
    (by simpa using ht0)⟩

/-- A primitive quadratic parametrization cannot be even. -/
theorem not_even_of_square_pair_injective {q : ℂ → ℂ} {r : ℝ} (hr : 0 < r)
    (hi : InjOn (fun t : ℂ => (t ^ 2, q t)) (ball 0 r)) :
    ¬ ∀ᶠ t in 𝓝 (0 : ℂ), q (-t) = q t := by
  intro he
  have hev : ∀ᶠ t in 𝓝 (0 : ℂ), t ∈ ball 0 r ∧ q (-t) = q t :=
    inter_mem (Metric.ball_mem_nhds (0 : ℂ) hr) he
  have hev' : ∀ᶠ t in 𝓝[≠] (0 : ℂ), (t ∈ ball 0 r ∧ q (-t) = q t) ∧ t ≠ 0 :=
    (hev.filter_mono nhdsWithin_le_nhds).and (by
      filter_upwards [self_mem_nhdsWithin (s := ({0} : Set ℂ)ᶜ)] with t ht
      exact ht)
  obtain ⟨t, ⟨ht, heqt⟩, ht0⟩ := hev'.exists
  have hnt : -t ∈ ball (0 : ℂ) r := by simpa only [mem_ball_zero_iff, norm_neg] using ht
  have heq : -t = t := hi hnt ht (Prod.ext (neg_sq t) heqt)
  apply ht0
  linear_combination -heq / 2

/-- A primitive quadratic branch and an analytic graph have isolated
intersection at their common base point. -/
theorem linear_quadratic_pair_isolated_intersection {q v : ℂ → ℂ}
    (hq : AnalyticAt ℂ q 0) (hv : AnalyticAt ℂ v 0)
    {R : ℝ} (hR : 0 < R)
    (hvI : InjOn (fun t : ℂ => (t ^ 2, v t)) (ball 0 R)) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℂ, ‖s‖ < δ → ‖t‖ < δ →
      (s, q s) = (t ^ 2, v t) → s = 0 ∧ t = 0 := by
  have hq' : AnalyticAt ℂ q ((0 : ℂ) ^ 2) := by simpa using hq
  have ha : AnalyticAt ℂ (fun t : ℂ => q (t ^ 2)) 0 :=
    hq'.comp (f := fun t : ℂ => t ^ 2)
      (analyticAt_id.pow 2 : AnalyticAt ℂ (fun t : ℂ => t ^ 2) 0)
  have hnot : ¬ ∀ᶠ t in 𝓝 (0 : ℂ), q (t ^ 2) = v t := by
    intro he
    apply not_even_of_square_pair_injective hR hvI
    have htneg : Tendsto (fun t : ℂ => -t) (𝓝 0) (𝓝 0) := by
      simpa only [neg_zero] using (continuous_neg.continuousAt (x := (0 : ℂ))).tendsto
    filter_upwards [he, htneg.eventually he] with t ht hnt
    rw [← ht, ← hnt, neg_sq]
  obtain ⟨δ, hδ, hneq⟩ := punctured_ne_disk (ha.eventually_eq_or_eventually_ne hv |>.resolve_left hnot)
  refine ⟨δ, hδ, ?_⟩
  intro s t hs ht he
  have h₁ : s = t ^ 2 := congrArg Prod.fst he
  have h₂ : q s = v t := congrArg Prod.snd he
  have ht0 : t = 0 := by
    by_contra ht0
    exact hneq t ht ht0 (by simpa only [h₁] using h₂)
  exact ⟨by simpa only [ht0, zero_pow two_ne_zero] using h₁, ht0⟩

/-- Two quadratic parametrizations either describe the same germ (up to
changing the sign of the parameter) or have isolated intersection. -/
theorem quadratic_pair_intersection_dichotomy {q v : ℂ → ℂ}
    (hq : AnalyticAt ℂ q 0) (hv : AnalyticAt ℂ v 0) :
    (∀ᶠ t in 𝓝 (0 : ℂ), q t = v t) ∨
      (∀ᶠ t in 𝓝 (0 : ℂ), q t = v (-t)) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℂ, ‖s‖ < δ → ‖t‖ < δ →
        (s ^ 2, q s) = (t ^ 2, v t) → s = 0 ∧ t = 0 := by
  rcases hq.eventually_eq_or_eventually_ne hv with he | hn
  · exact Or.inl he
  have hvneg : AnalyticAt ℂ (fun t => v (-t)) 0 := by
    have hv' : AnalyticAt ℂ v (-(0 : ℂ)) := by simpa only [neg_zero] using hv
    exact hv'.comp (analyticAt_id.neg : AnalyticAt ℂ (fun t : ℂ => -t) 0)
  rcases hq.eventually_eq_or_eventually_ne hvneg with he | hn'
  · exact Or.inr (Or.inl he)
  obtain ⟨r, hr, hrp⟩ := punctured_ne_disk hn
  obtain ⟨r', hr', hrp'⟩ := punctured_ne_disk hn'
  refine Or.inr (Or.inr ⟨min r r', lt_min hr hr', ?_⟩)
  intro s t hs ht he
  have h₁ : s ^ 2 = t ^ 2 := congrArg Prod.fst he
  have h₂ : q s = v t := congrArg Prod.snd he
  have hs0 : s = 0 := by
    by_contra hs0
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp h₁ with heq | heq
    · exact hrp s (hs.trans_le (min_le_left _ _)) hs0 (by simpa only [← heq] using h₂)
    · have ht' : t = -s := by linear_combination heq
      exact hrp' s (hs.trans_le (min_le_right _ _)) hs0 (by simpa only [ht'] using h₂)
  exact ⟨hs0, sq_eq_zero_iff.mp (by simpa only [hs0, zero_pow two_ne_zero] using h₁.symm)⟩

/-- Ordinary analytic graphs have the same equality-or-isolated-intersection dichotomy. -/
theorem linear_pair_intersection_dichotomy {q v : ℂ → ℂ}
    (hq : AnalyticAt ℂ q 0) (hv : AnalyticAt ℂ v 0) :
    (∀ᶠ t in 𝓝 (0 : ℂ), q t = v t) ∨
      ∃ δ : ℝ, 0 < δ ∧ ∀ s t : ℂ, ‖s‖ < δ → ‖t‖ < δ →
        (s, q s) = (t, v t) → s = 0 ∧ t = 0 := by
  rcases hq.eventually_eq_or_eventually_ne hv with he | hn
  · exact Or.inl he
  obtain ⟨r, hr, hp⟩ := punctured_ne_disk hn
  refine Or.inr ⟨r, hr, ?_⟩
  intro s t hs ht he
  have hst : s = t := congrArg Prod.fst he
  subst t
  have heq : q s = v s := congrArg Prod.snd he
  have hs0 : s = 0 := by
    by_contra hs0
    exact hp s hs hs0 heq
  exact ⟨hs0, hs0⟩

end Submission.Obl.symmetric_basin_polynomial_correspondence.Continuation
