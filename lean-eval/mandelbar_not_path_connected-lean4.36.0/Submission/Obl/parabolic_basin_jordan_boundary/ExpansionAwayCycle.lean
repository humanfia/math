import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.UniformShrinking

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

lemma deriv_even_iterate_mul_deriv_inverse {c w a : ℂ} {D : Set ℂ} {g : ℂ → ℂ}
    (n : ℕ) (hD : IsOpen D) (hw : w ∈ D) (hg : DifferentiableOn ℂ g D)
    (hga : g w = a) (hi : ∀ v ∈ D, (Tantibar c)^[2 * n] (g v) = v) :
    deriv ((Tantibar c)^[2 * n]) a * deriv g w = 1 := by
  have he : (fun v => (evenPolynomial c n).eval v) = (Tantibar c)^[2 * n] :=
    funext (eval_evenPolynomial c n)
  have hd : Differentiable ℂ ((Tantibar c)^[2 * n]) :=
    he ▸ Polynomial.differentiable (evenPolynomial c n)
  have hchain := ((hd (g w)).hasDerivAt.comp w
    ((hg w hw).differentiableAt (hD.mem_nhds hw)).hasDerivAt).deriv
  have hloc : ((Tantibar c)^[2 * n] ∘ g) =ᶠ[𝓝 w] id :=
    (hD.eventually_mem hw).mono fun v hv => hi v hv
  rw [hloc.deriv_eq, deriv_id, hga] at hchain
  exact hchain.symm

/-- Deep iterates have arbitrarily large derivatives over the closed half of a
disk centered on the Julia set and avoiding the critical orbit. -/
lemma deriv_even_iterate_large_over_ball {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : w ∈ frontier (filledJulia c))
    (hball : Disjoint (ball w r) (criticalTail c)) (M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℂ,
      (Tantibar c)^[2 * n] a ∈ closedBall w (r / 2) →
      M < ‖deriv ((Tantibar c)^[2 * n]) a‖ := by
  have houtside : (ball w r ∩ (filledJulia c)ᶜ).Nonempty := by
    have hwcl : w ∈ closure (filledJulia c)ᶜ := by rw [closure_compl]; exact hw.2
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hwcl r hr
    exact ⟨v, by simpa only [mem_ball, dist_comm] using hdist, hv⟩
  have hED : closedBall w (r / 2) ⊆ ball w r := closedBall_subset_ball (half_lt_self hr)
  have hpos : 0 < |M| + 1 := by positivity
  obtain ⟨N, hN⟩ := inverse_branches_deriv_uniformly_shrink isOpen_ball
    (convex_ball w r).isPreconnected isBounded_ball houtside (isCompact_closedBall _ _) hED
    (one_div_pos.mpr hpos)
  refine ⟨N, fun n hn a ha => ?_⟩
  let v := (Tantibar c)^[2 * n] a
  obtain ⟨g, hgd, hga, hgi, _⟩ := polynomial_inverse_on_ball_at (evenPolynomial c n) hr
    (hED ha) (eval_evenPolynomial c n a) (by
      intro u hu hcrit
      exact Set.disjoint_left.mp hball hu (critical_evenPolynomial_value_mem_criticalTail hcrit))
  have hi : ∀ u ∈ ball w r, (Tantibar c)^[2 * n] (g u) = u := by
    intro u hu
    simpa only [eval_evenPolynomial] using hgi u hu
  have hsmall := hN n hn g hgd hi v ha
  have hprod := deriv_even_iterate_mul_deriv_inverse n isOpen_ball (hED ha) hgd hga hi
  have hnorm : ‖deriv ((Tantibar c)^[2 * n]) a‖ * ‖deriv g v‖ = 1 := by
    rw [← norm_mul, hprod, norm_one]
  by_contra hnM
  have hle : ‖deriv ((Tantibar c)^[2 * n]) a‖ ≤ |M| + 1 :=
    (le_of_not_gt hnM).trans ((le_abs_self M).trans (by linarith))
  have hmul := mul_lt_mul_of_pos_left hsmall hpos
  have hleprod := mul_le_mul_of_nonneg_right hle (norm_nonneg (deriv g v))
  have hone : (|M| + 1) * (1 / (|M| + 1)) = 1 := by field_simp
  rw [hone] at hmul
  linarith

/-- The expansion bound is uniform on compact parts of the Julia set that avoid
the closed critical orbit. -/
lemma deriv_even_iterate_large_over_compact {c : ℂ} {E : Set ℂ}
    (hE : IsCompact E) (hEJ : E ⊆ frontier (filledJulia c))
    (hEP : Disjoint E (closure (criticalTail c))) (M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℂ, (Tantibar c)^[2 * n] a ∈ E →
      M < ‖deriv ((Tantibar c)^[2 * n]) a‖ := by
  classical
  have hdisk : ∀ w : E, ∃ r : ℝ, 0 < r ∧ Disjoint (ball (w : ℂ) r) (criticalTail c) := by
    intro w
    have hw : (w : ℂ) ∉ closure (criticalTail c) := Set.disjoint_left.mp hEP w.property
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl (w : ℂ) hw
    exact ⟨r, hr, Set.disjoint_left.mpr (fun v hv hvP => hball hv (subset_closure hvP))⟩
  choose r hr hball using hdisk
  choose N hN using fun w : E => deriv_even_iterate_large_over_ball (hr w) (hEJ w.property)
    (hball w) M
  have hcov : E ⊆ ⋃ w : E, ball (w : ℂ) (r w / 2) := by
    intro w hw
    exact mem_iUnion.mpr ⟨⟨w, hw⟩, mem_ball_self (half_pos (hr ⟨w, hw⟩))⟩
  obtain ⟨s, hs⟩ := hE.elim_finite_subcover (fun w : E => ball (w : ℂ) (r w / 2))
    (fun _ => isOpen_ball) hcov
  refine ⟨s.sup N, fun n hn a ha => ?_⟩
  obtain ⟨w, hw, hva⟩ := mem_iUnion₂.mp (hs ha)
  exact hN w n ((Finset.le_sup hw).trans hn) a (ball_subset_closedBall hva)

lemma deriv_even_iterate_large_off_cycle {c z : ℂ} {E : Set ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hE : IsCompact E) (hEJ : E ⊆ frontier (filledJulia c))
    (hEcycle : Disjoint E (markedCycle c z)) (M : ℝ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℂ, (Tantibar c)^[2 * n] a ∈ E →
      M < ‖deriv ((Tantibar c)^[2 * n]) a‖ := by
  apply deriv_even_iterate_large_over_compact hE hEJ _ M
  exact Set.disjoint_left.mpr fun w hw hP => Set.disjoint_left.mp hEcycle hw
    (closure_criticalTail_inter_frontier_subset_cycle hinj hfix hd hd2 ht ⟨hP, hEJ hw⟩)

end Submission.Obl.parabolic_basin_jordan_boundary
