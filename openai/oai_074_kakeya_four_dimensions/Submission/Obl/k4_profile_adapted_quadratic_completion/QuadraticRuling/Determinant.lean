import Mathlib

/-! A quantitative obstruction to a three dimensional isotropic plane
for a homogeneous quadratic form in five variables. -/
namespace Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling

open Matrix

private theorem permutation_hits_corner (σ : Equiv.Perm (Fin 5)) :
    ∃ i : Fin 5, i.val < 3 ∧ (σ i).val < 3 := by
  classical
  by_contra h
  have hn : ∀ i : Fin 5, i.val < 3 → 3 ≤ (σ i).val := by
    intro i hi
    exact Nat.le_of_not_lt (fun hs => h ⟨i, hi, hs⟩)
  let I : Finset (Fin 5) := {0, 1, 2}
  have hsub : I.image σ ⊆ ({3, 4} : Finset (Fin 5)) := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
    have hi3 : i.val < 3 := by
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> norm_num
    have hs := hn i hi3
    have ht := (σ i).isLt
    have hd : σ i = 3 ∨ σ i = 4 := by
      have hv : (σ i).val = 3 ∨ (σ i).val = 4 := by omega
      rcases hv with hv | hv
      · exact Or.inl (Fin.ext hv)
      · exact Or.inr (Fin.ext hv)
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hd
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ σ.injective] at hc
  norm_num [I] at hc

/-- A small upper-left three by three corner forces a small determinant.
Every term of the five by five determinant meets that corner. -/
theorem abs_det_le_of_small_corner (A : Matrix (Fin 5) (Fin 5) ℝ)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hbound : ∀ i j, |A i j| ≤ M)
    (hcorner : ∀ i j, i.val < 3 → j.val < 3 → |A i j| ≤ ε) :
    |A.det| ≤ 120 * ε * M ^ 4 := by
  classical
  have hterm (σ : Equiv.Perm (Fin 5)) : (∏ i, |A (σ i) i|) ≤ ε * M ^ 4 := by
    obtain ⟨j, hj, hσj⟩ := permutation_hits_corner σ
    have hrest : (∏ i ∈ Finset.univ.erase j, |A (σ i) i|) ≤ M ^ 4 := by
      calc
        _ ≤ ∏ _i ∈ Finset.univ.erase j, M :=
          Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => hbound _ _)
        _ = M ^ 4 := by simp
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
    exact mul_le_mul (hcorner _ _ hσj hj) hrest
      (Finset.prod_nonneg (fun _ _ => abs_nonneg _)) hε
  rw [Matrix.det_apply]
  simp only [Units.smul_def, zsmul_eq_mul]
  calc
    _ ≤ ∑ σ : Equiv.Perm (Fin 5), |(Equiv.Perm.sign σ : ℝ) * ∏ i, A (σ i) i| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ σ : Equiv.Perm (Fin 5), ∏ i, |A (σ i) i| := by
      apply Finset.sum_congr rfl
      intro σ _
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
        simp [hs, Finset.abs_prod]
    _ ≤ ∑ _σ : Equiv.Perm (Fin 5), ε * M ^ 4 :=
      Finset.sum_le_sum (fun σ _ => hterm σ)
    _ = 120 * ε * M ^ 4 := by simp [Fintype.card_perm]; ring

/-- The determinant obstruction transported back from an actual basis.
The basis determinant is retained explicitly, so poor conditioning is
never hidden in the estimate. -/
theorem abs_det_le_of_small_gram_corner (A T : Matrix (Fin 5) (Fin 5) ℝ)
    {ε M : ℝ} (hε : 0 ≤ ε) (hM : 0 ≤ M)
    (hbound : ∀ i j, |(T.transpose * A * T) i j| ≤ M)
    (hcorner : ∀ i j, i.val < 3 → j.val < 3 →
      |(T.transpose * A * T) i j| ≤ ε) :
    |T.det| ^ 2 * |A.det| ≤ 120 * ε * M ^ 4 := by
  have h := abs_det_le_of_small_corner (T.transpose * A * T) hε hM hbound hcorner
  simpa only [Matrix.det_mul, Matrix.det_transpose, abs_mul, pow_two, mul_assoc,
    mul_comm, mul_left_comm] using h

end Submission.Obl.k4_profile_adapted_quadratic_completion.QuadraticRuling
