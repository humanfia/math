-- Adapted from this LOT tree, o173, session x0598, commit 73bbfb73,
-- Submission/Obl/k4_quadratic_cover_to_analytical_atlas/FiniteTails.lean (namespace renamed).

import Mathlib

namespace Submission.Obl.k4_clean_cover_graph_atlas

open Filter Finset MeasureTheory Set

/-- Finitely many fixed menu depths have one common positive power-decay exponent and
one common late-sample cutoff. No moving depth is substituted into a pointwise tail bound. -/
theorem finite_common_power_tail {ι : Type*} [Fintype ι]
    (N : ℕ → ℝ) (hN : ∀ k, 1 ≤ N k) (err : ι → ℕ → ENNReal)
    (h : ∀ i, ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, err i k ≤ ENNReal.ofReal (N k ^ (-c))) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in atTop, ∀ i, err i k ≤ ENNReal.ofReal (N k ^ (-c)) := by
  classical
  choose c hc ht using h
  cases isEmpty_or_nonempty ι with
  | inl hempty =>
    exact ⟨1, by norm_num, Filter.Eventually.of_forall fun _ i => isEmptyElim i⟩
  | inr hnonempty =>
    obtain ⟨i, _, hmin⟩ := (univ : Finset ι).exists_min_image c univ_nonempty
    refine ⟨c i, hc i, ?_⟩
    filter_upwards [Filter.eventually_all.mpr ht] with k hk j
    exact (hk j).trans (ENNReal.ofReal_le_ofReal
      (Real.rpow_le_rpow_of_exponent_le (hN k) (neg_le_neg (hmin j (mem_univ j)))))

/-- Original weighted losses for a finite menu are charged to the sum of its individual
losses, independently of how many selected candidate labels use each menu entry. -/
theorem weighted_menu_union_bound {Ω Γ ι : Type*} [MeasurableSpace Ω]
    [Fintype Γ] [Fintype ι] (μ : Γ → Measure Ω) (w : Γ → ENNReal)
    (E : ι → Γ → Set Ω) (a : ENNReal)
    (h : ∀ i, ∑ g, w g * μ g (E i g) ≤ a) :
    (∑ g, w g * μ g (⋃ i, E i g)) ≤ (Fintype.card ι : ENNReal) * a := by
  calc
    _ ≤ ∑ g, w g * ∑ i, μ g (E i g) := by
      apply sum_le_sum
      intro g _
      gcongr
      simpa only [tsum_fintype] using measure_iUnion_le (fun i => E i g)
    _ = ∑ i, ∑ g, w g * μ g (E i g) := by
      simp only [mul_sum]
      rw [sum_comm]
    _ ≤ ∑ _i : ι, a := sum_le_sum fun i _ => h i
    _ = _ := by simp

end Submission.Obl.k4_clean_cover_graph_atlas
