import Mathlib

noncomputable section

open Set
open scoped ContDiff Nat Topology

namespace Submission.Obl.br3_projective_slice_estimate

/-- Fixed smooth pullbacks and fixed compact cutoffs preserve uniform derivative bounds. -/
lemma uniform_compact_pullback
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {χ : E → ℂ} (hχ : ContDiff ℝ ∞ χ) (hχc : HasCompactSupport χ)
    {P : E → F} (hP : ContDiff ℝ ∞ P) (M : ℕ → ℝ) :
    ∃ Mb : ℕ → ℝ, ∀ a : F → ℂ, ContDiff ℝ ∞ a →
      (∀ k z, ‖iteratedFDeriv ℝ k a z‖ ≤ M k) →
      ∀ k q, ‖iteratedFDeriv ℝ k (fun q => χ q * a (P q)) q‖ ≤ Mb k := by
  have hPbound : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ q ∈ tsupport χ, ‖iteratedFDeriv ℝ i P q‖ ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := hχc.exists_bound_of_continuousOn
      (hP.continuous_iteratedFDeriv (by simp)).continuousOn
    exact ⟨max B 0, le_max_right _ _, fun q hq => (hB q hq).trans (le_max_left _ _)⟩
  have hχbound : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧
      ∀ q, ‖iteratedFDeriv ℝ i χ q‖ ≤ B := by
    intro i
    obtain ⟨B, hB⟩ := (hχ.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
      (hχc.iteratedFDeriv i)
    exact ⟨max B 0, le_max_right _ _, fun q => (hB q).trans (le_max_left _ _)⟩
  choose BP hBP0 hBP using hPbound
  choose Bχ hBχ0 hBχ using hχbound
  let C : ℕ → ℝ := fun k => ∑ i ∈ Finset.range (k + 1), |M i|
  let D : ℕ → ℝ := fun k => 1 + ∑ i ∈ Finset.range (k + 1), BP i
  have hC0 (k : ℕ) : 0 ≤ C k := Finset.sum_nonneg fun i _ => abs_nonneg _
  have hD1 (k : ℕ) : 1 ≤ D k := by
    have : 0 ≤ ∑ i ∈ Finset.range (k + 1), BP i := Finset.sum_nonneg fun i _ => hBP0 i
    dsimp [D]
    linarith
  refine ⟨fun k => ∑ i ∈ Finset.range (k + 1),
    (k.choose i : ℝ) * Bχ i * ((k - i)! * C k * D k ^ (k - i)), ?_⟩
  intro a ha hM k q
  have hnonneg : 0 ≤ ∑ i ∈ Finset.range (k + 1),
      (k.choose i : ℝ) * Bχ i * ((k - i)! * C k * D k ^ (k - i)) :=
    Finset.sum_nonneg fun i _ => by
      have := hBχ0 i
      have := hC0 k
      have := (hD1 k).trans' zero_le_one
      positivity
  by_cases hq : q ∈ tsupport χ
  · have hcomp : ∀ n ≤ k, ‖iteratedFDeriv ℝ n (a ∘ P) q‖ ≤ n ! * C k * D k ^ n := by
      intro n hn
      apply norm_iteratedFDeriv_comp_le ha hP (by simp) q
      · intro i hi
        exact (hM i _).trans ((le_abs_self _).trans
          (Finset.single_le_sum (fun j _ => abs_nonneg (M j))
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hi.trans hn)))))
      · intro i hi hin
        have hs : BP i ≤ ∑ j ∈ Finset.range (k + 1), BP j :=
          Finset.single_le_sum (fun j _ => hBP0 j)
            (Finset.mem_range.mpr (Nat.lt_succ_of_le (hin.trans hn)))
        exact (hBP i q hq).trans ((show BP i ≤ D k by dsimp [D]; linarith).trans
          (le_self_pow₀ (hD1 k) (by omega)))
    apply (norm_iteratedFDeriv_mul_le hχ (ha.comp hP) q (by simp)).trans
    apply Finset.sum_le_sum
    intro i hi
    have hi' : i ≤ k := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hBχi := hBχ0 i
    exact mul_le_mul
      (mul_le_mul_of_nonneg_left (hBχ i q) (by positivity))
      (hcomp (k - i) (Nat.sub_le _ _)) (norm_nonneg _) (by positivity)
  · have hz : q ∉ tsupport (iteratedFDeriv ℝ k (fun q => χ q * a (P q))) := by
      intro hz
      exact hq ((tsupport_mul_subset_left (f := χ) (g := a ∘ P)) (tsupport_iteratedFDeriv_subset k hz))
    rw [image_eq_zero_of_notMem_tsupport hz, norm_zero]
    exact hnonneg

end Submission.Obl.br3_projective_slice_estimate
