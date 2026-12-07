import Mathlib

open Finset Polynomial Topology Filter Metric

/--
Prove that no sequence $\{K_n\}_{n=0}^{\infty}$ of compact (closed and bounded) sets of rational numbers has the property that every compact set of rational numbers is contained by at least one $K_n$.
-/
theorem putnam_1968_b6
: ¬∃ K : ℕ → Set ℚ, (∀ n : ℕ, IsCompact (K n)) ∧ (∀ S : Set ℚ, IsCompact S → ∃ n : ℕ, S ⊆ K n) :=
by
  rintro ⟨K, hKcompact, hcover⟩
  have hchoose :
      ∀ n : ℕ,
        ∃ q : ℚ, q ∉ K n ∧ dist q 0 < ((n : ℝ) + 1)⁻¹ := by
    intro n
    have hpos : 0 < ((n : ℝ) + 1)⁻¹ := by positivity
    rcases (Rat.dense_compl_compact (hKcompact n)).exists_dist_lt (0 : ℚ) hpos with
      ⟨q, hqK, hqdist⟩
    exact ⟨q, hqK, by simpa [dist_comm] using hqdist⟩
  let q : ℕ → ℚ := fun n => Classical.choose (hchoose n)
  have hqK : ∀ n : ℕ, q n ∉ K n := fun n => (Classical.choose_spec (hchoose n)).1
  have hqdist :
      ∀ n : ℕ, dist (q n) 0 < ((n : ℝ) + 1)⁻¹ :=
    fun n => (Classical.choose_spec (hchoose n)).2
  have hqtendsto : Tendsto q atTop (𝓝 (0 : ℚ)) := by
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    have hbound :
        Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
      simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rcases Metric.tendsto_atTop.1 hbound ε hε with ⟨N, hN⟩
    refine ⟨N, fun n hn => ?_⟩
    have hden_nonneg : 0 ≤ (n : ℝ) + 1 := by positivity
    exact lt_trans (hqdist n) (by simpa [Real.dist_eq, abs_of_nonneg hden_nonneg] using hN n hn)
  have hScompact : IsCompact (insert (0 : ℚ) (Set.range q)) :=
    hqtendsto.isCompact_insert_range
  rcases hcover (insert (0 : ℚ) (Set.range q)) hScompact with ⟨n, hn⟩
  exact hqK n (hn (Or.inr ⟨n, rfl⟩))
