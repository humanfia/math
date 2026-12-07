import Submission.Port.RealIrreducible
import Submission.Obl.parabolic_basin_jordan_boundary.InverseBranches

open Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.parabolic_basin_jordan_boundary

/-- All sufficiently deep holomorphic inverse branches have small oscillation on
any fixed compact subset of a bounded connected domain meeting the escaping set. -/
lemma inverse_branches_uniformly_shrink {c : ℂ} {D E : Set ℂ}
    (hD : IsOpen D) (hDc : IsPreconnected D) (hDb : Bornology.IsBounded D)
    (houtside : (D ∩ (filledJulia c)ᶜ).Nonempty)
    (hE : IsCompact E) (hED : E ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g D →
      (∀ w ∈ D, (Tantibar c)^[2 * n] (g w) = w) →
      ∀ x ∈ E, ∀ y ∈ E, dist (g x) (g y) < ε := by
  classical
  by_contra hn
  push Not at hn
  choose ν hν g hg hi x hx y hy hdist using hn
  obtain ⟨w₀, hw₀, hwout⟩ := houtside
  have hνt : Tendsto ν atTop atTop := tendsto_atTop_mono hν tendsto_id
  have hshr := inverse_iterates_shrink hD hDc hDb ⟨w₀, hw₀, hwout⟩ hνt hg hi hw₀
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hE).mp
    (hshr.mono hED)
  have hevent : ∀ᶠ n in atTop, ∀ w ∈ E, ‖g n w - g n w₀‖ < ε / 2 := by
    have h := hu _ (Metric.dist_mem_uniformity (half_pos hε))
    simpa only [Set.mem_ofPred_eq, dist_zero_left, norm_neg] using h
  obtain ⟨n, hn⟩ := hevent.exists
  have hdx := hn (x n) (hx n)
  have hdy := hn (y n) (hy n)
  have htri := dist_triangle (g n (x n)) (g n w₀) (g n (y n))
  have hx' : dist (g n (x n)) (g n w₀) < ε / 2 := by
    simpa only [dist_eq_norm] using hdx
  have hy' : dist (g n w₀) (g n (y n)) < ε / 2 := by
    simpa only [dist_comm (g n w₀), dist_eq_norm] using hdy
  exact (not_lt_of_ge (hdist n)) (lt_of_le_of_lt htri (by linarith))

/-- Off the postcritical orbit, every deep inverse branch over a disk maps its
concentric closed half-disk into a small ball around the chosen inverse image. -/
lemma inverse_ball_branches_uniformly_shrink {c w : ℂ} {r : ℝ}
    (hr : 0 < r) (hw : w ∈ frontier (filledJulia c))
    (hball : Disjoint (ball w r) (criticalTail c)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℂ, (Tantibar c)^[2 * n] a = w →
      ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball w r) ∧ g w = a ∧
        (∀ v ∈ ball w r, (Tantibar c)^[2 * n] (g v) = v) ∧
        InjOn g (ball w r) ∧ MapsTo g (closedBall w (r / 2)) (ball a ε) := by
  have houtside : (ball w r ∩ (filledJulia c)ᶜ).Nonempty := by
    have hwcl : w ∈ closure (filledJulia c)ᶜ := by
      rw [closure_compl]
      exact hw.2
    obtain ⟨v, hv, hdist⟩ := Metric.mem_closure_iff.mp hwcl r hr
    exact ⟨v, by simpa only [mem_ball, dist_comm] using hdist, hv⟩
  have hED : closedBall w (r / 2) ⊆ ball w r := closedBall_subset_ball (half_lt_self hr)
  obtain ⟨N, hN⟩ := inverse_branches_uniformly_shrink isOpen_ball
    (convex_ball w r).isPreconnected isBounded_ball houtside (isCompact_closedBall _ _) hED hε
  refine ⟨N, fun n hn a ha => ?_⟩
  obtain ⟨g, hg, hga, hgi, hgj⟩ := even_iterate_inverse_on_ball n hr ha hball
  refine ⟨g, hg, hga, hgi, hgj, fun v hv => ?_⟩
  have hwE : w ∈ closedBall w (r / 2) := mem_closedBall_self (half_pos hr).le
  have hsmall := hN n hn g hg hgi v hv w hwE
  simpa only [mem_ball, hga] using hsmall

/-- Every Julia point outside the marked cycle has a fixed disk on which all
inverse iterates exist and their concentric half-disk images shrink uniformly. -/
lemma inverse_branches_shrink_off_cycle {c z w : ℂ}
    (hinj : Function.Injective (fun n : ℕ => (Tantibar c)^[n] 0))
    (hfix : (Tantibar c)^[5] z = z)
    (hd : deriv ((Tantibar c)^[10]) z = 1)
    (hd2 : deriv (deriv ((Tantibar c)^[10])) z ≠ 0)
    (ht : Tendsto (fun n : ℕ => (Tantibar c)^[5 * n] c) atTop (𝓝 z))
    (hw : w ∈ frontier (filledJulia c)) (hwcycle : w ∉ markedCycle c z) :
    ∃ r : ℝ, 0 < r ∧ ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∀ a : ℂ, (Tantibar c)^[2 * n] a = w →
        ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball w r) ∧ g w = a ∧
          (∀ v ∈ ball w r, (Tantibar c)^[2 * n] (g v) = v) ∧
          InjOn g (ball w r) ∧ MapsTo g (closedBall w (r / 2)) (ball a ε) := by
  have hwP : w ∉ closure (criticalTail c) := fun h =>
    hwcycle (closure_criticalTail_inter_frontier_subset_cycle hinj hfix hd hd2 ht ⟨h, hw⟩)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isClosed_closure.isOpen_compl w hwP
  have hdisj : Disjoint (ball w r) (criticalTail c) := Set.disjoint_left.mpr
    (fun v hv hvP => hball hv (subset_closure hvP))
  exact ⟨r, hr, fun ε hε => inverse_ball_branches_uniformly_shrink hr hw hdisj hε⟩

/-- Derivatives of deep inverse branches tend locally uniformly to zero. -/
lemma inverse_iterates_deriv_shrink {c : ℂ} {D : Set ℂ} {g : ℕ → ℂ → ℂ} {ν : ℕ → ℕ}
    (hD : IsOpen D) (hDc : IsPreconnected D) (hDb : Bornology.IsBounded D)
    (houtside : (D ∩ (filledJulia c)ᶜ).Nonempty)
    (hν : Tendsto ν atTop atTop)
    (hg : ∀ n : ℕ, DifferentiableOn ℂ (g n) D)
    (hinv : ∀ n : ℕ, ∀ w ∈ D, (Tantibar c)^[2 * ν n] (g n w) = w) :
    TendstoLocallyUniformlyOn (fun n => deriv (g n)) (fun _ => 0) atTop D := by
  obtain ⟨w₀, hw₀, hwout⟩ := houtside
  have ht := inverse_iterates_shrink hD hDc hDb ⟨w₀, hw₀, hwout⟩ hν hg hinv hw₀
  have hd := ht.deriv (Eventually.of_forall (fun n => (hg n).sub_const _)) hD
  have hder : ∀ n : ℕ, ∀ w ∈ D, deriv (fun v => g n v - g n w₀) w = deriv (g n) w := by
    intro n w hw
    exact ((hg n w hw).differentiableAt (hD.mem_nhds hw)).hasDerivAt.sub_const _ |>.deriv
  have hh := hd.congr (fun n w hw => hder n w hw)
  exact hh.congr_right (fun _ _ => deriv_const _ _)

/-- The inverse derivative estimate is uniform over all branches and over a
compact subset of their common domain. -/
lemma inverse_branches_deriv_uniformly_shrink {c : ℂ} {D E : Set ℂ}
    (hD : IsOpen D) (hDc : IsPreconnected D) (hDb : Bornology.IsBounded D)
    (houtside : (D ∩ (filledJulia c)ᶜ).Nonempty)
    (hE : IsCompact E) (hED : E ⊆ D) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ g : ℂ → ℂ, DifferentiableOn ℂ g D →
      (∀ w ∈ D, (Tantibar c)^[2 * n] (g w) = w) →
      ∀ w ∈ E, ‖deriv g w‖ < ε := by
  classical
  by_contra hn
  push Not at hn
  choose ν hν g hg hi w hw hder using hn
  have hνt : Tendsto ν atTop atTop := tendsto_atTop_mono hν tendsto_id
  have ht := inverse_iterates_deriv_shrink hD hDc hDb houtside hνt hg hi
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hE).mp (ht.mono hED)
  have hevent : ∀ᶠ n in atTop, ∀ v ∈ E, ‖deriv (g n) v‖ < ε := by
    have h := hu _ (Metric.dist_mem_uniformity hε)
    simpa only [Set.mem_ofPred_eq, dist_zero_left] using h
  obtain ⟨n, hn⟩ := hevent.exists
  exact (not_lt_of_ge (hder n)) (hn (w n) (hw n))

end Submission.Obl.parabolic_basin_jordan_boundary
