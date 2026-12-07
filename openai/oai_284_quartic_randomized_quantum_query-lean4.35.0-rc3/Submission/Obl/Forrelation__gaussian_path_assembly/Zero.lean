import Submission.Obl.Forrelation__gaussian_path_assembly.Basic

namespace Submission.Obl.Forrelation__gaussian_path_assembly

open MeasureTheory ProbabilityTheory
open Submission.Lib.GaussianStein
open Submission.Lib.ForrelationSupport

 theorem extension_expansion {I : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Bool) → ℝ) (y : I → ℝ) :
    extensionDerivative f y ∅ = ∑ S ∈ (Finset.univ : Finset I).powerset,
      cubeCoefficient f S * ∏ i ∈ S, y i := by
  classical
  rw [extension_eq]
  simp only [Finset.prod_empty, mul_one, Finset.sdiff_empty]
  simp_rw [Finset.prod_one_add, Finset.mul_sum]
  rw [Finset.sum_comm, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S hS
  rw [cubeCoefficient_eq, div_mul_eq_mul_div, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.prod_mul_distrib]
  simp only [bitSign]
  ring

 theorem integrable_monomial (k t : ℕ) (S : Finset (Coord k t)) {s : ℝ}
    (hs : 0 ≤ s) (hs' : s ≤ 1) :
    Integrable (fun G : Noise k t => ∏ i ∈ S, point k t s G i) (γ k t) := by
  have hm : Continuous (fun G : Noise k t => ∏ i ∈ S, point k t s G i) := by
    apply continuous_finsetProd
    intro i _
    exact (continuous_apply i).comp (continuous_point k t s)
  apply Integrable.of_bound hm.aestronglyMeasurable 1
  filter_upwards [] with G
  rw [Real.norm_eq_abs, Finset.abs_prod]
  exact Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) (fun i _ =>
    (point_half k t hs hs' G i).trans (by norm_num))

 theorem zero_monomial (k t : ℕ) (S : Finset (Coord k t)) (hS : S.Nonempty) :
    (∫ G, ∏ i ∈ S, point k t 0 G i ∂γ k t) = 0 := by
  classical
  by_cases hfirst : ∃ j : Fin (4 ^ t), finProdFinEquiv ((0 : Fin (k + 2)), j) ∈ S
  · obtain ⟨j,hj⟩ := hfirst
    have hz (G : Noise k t) : (∏ i ∈ S, point k t 0 G i) = 0 := by
      apply Finset.prod_eq_zero hj
      simp [point_eq]
    simp only [hz, integral_zero]
  · let T := S.map (finProdFinEquiv.symm.toEmbedding)
    have hT : T.Nonempty := hS.map
    have hmissing : blockSlice T (0 : Fin (k + 2)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro j hj
      have hj' : ((0 : Fin (k + 2)), j) ∈ T := (mem_blockSlice _ _ _).mp hj
      have : finProdFinEquiv ((0 : Fin (k + 2)), j) ∈ S := by
        simpa only [T, Finset.mem_map, Equiv.toEmbedding_apply, Equiv.symm_apply_eq,
          exists_eq_right] using hj'
      exact hfirst ⟨j,this⟩
    have heq (G : Noise k t) :
        (∏ i ∈ S, point k t 0 G i) = ∏ hj ∈ T, gaussianBias k t G hj.1 hj.2 := by
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro i hi
      obtain ⟨⟨h,j⟩,rfl⟩ := finProdFinEquiv.surjective i
      have hh : h.val ≠ 0 := by
        intro hz
        have he : h = 0 := Fin.ext hz
        subst h
        exact hfirst ⟨j,hi⟩
      simp [point_eq, hh]
    simp_rw [heq]
    change (∫ G : Noise k t, ∏ hj ∈ T, gaussianBias k t G hj.1 hj.2 ∂γ k t) = 0
    simp_rw [← prod_blockSlice T (fun hj => gaussianBias k t _ hj.1 hj.2)]
    apply gaussian_chain_moment_zero_of_missing_block k t (blockSlice T)
    · exact ⟨0, hmissing⟩
    · obtain ⟨⟨h,j⟩,hj⟩ := hT
      exact ⟨h,j,(mem_blockSlice _ _ _).mpr hj⟩

 theorem expectation_zero (k t : ℕ) (f : (Coord k t → Bool) → ℝ) :
    (∫ G, extensionDerivative f (point k t 0 G) ∅ ∂γ k t) =
      extensionDerivative f (fun _ => 0) ∅ := by
  classical
  simp_rw [extension_expansion]
  rw [integral_finsetSum _ (fun S _ => (integrable_monomial k t S (by norm_num) (by norm_num)).const_mul _)]
  apply Finset.sum_congr rfl
  intro S hS
  rw [integral_const_mul]
  by_cases hs : S = ∅
  · subst S
    simp
  · rw [zero_monomial k t S (Finset.nonempty_iff_ne_empty.mpr hs)]
    have hz : (∏ _i ∈ S, (0 : ℝ)) = 0 := by simp [hs]
    rw [hz]

end Submission.Obl.Forrelation__gaussian_path_assembly
