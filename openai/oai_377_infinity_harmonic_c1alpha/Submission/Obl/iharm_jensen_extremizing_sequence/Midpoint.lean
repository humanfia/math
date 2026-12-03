import Submission.Obl.iharm_jensen_extremizing_sequence.Configurations

namespace Submission.Obl.iharm_jensen_extremizing_sequence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma affine_of_midpoint (f : E → ℝ) (hc : Continuous f)
    (hm : ∀ x y, f (midpoint ℝ x y) = (f x + f y) / 2) :
    ∃ (p : E) (c : ℝ), ∀ x, f x = inner ℝ p x + c := by
  let g : E → ℝ := fun x => f x - f 0
  have hg0 : g 0 = 0 := sub_self _
  have hgm : ∀ x y, g (midpoint ℝ x y) = midpoint ℝ (g x) (g y) := by
    intro x y
    change f (midpoint ℝ x y) - f 0 = midpoint ℝ (f x - f 0) (f y - f 0)
    rw [hm]
    simp only [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
    ring
  let M := AddMonoidHom.ofMapMidpoint ℝ ℝ g hg0 hgm
  let L : E →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    (M.toRealLinearMap (hc.sub continuous_const))
  refine ⟨(InnerProductSpace.toDual ℝ E).symm L, f 0, ?_⟩
  intro x
  rw [InnerProductSpace.toDual_symm_apply]
  change f x = (f x - f 0) + f 0
  ring

omit [FiniteDimensional ℝ E] in
lemma mean_pair (x y : E) :
    mean (fun _ : Fin 2 => (1 / 2 : ℝ)) ![x, y] = midpoint ℝ x y := by
  simp [mean, Fin.sum_univ_two, midpoint_eq_smul_add, invOf_eq_inv]

lemma exists_nonzero_defect_of_nonaffine_slice (v : E × ℝ → ℝ)
    (hc : Continuous v) (t : ℝ)
    (hna : ¬ ∃ (p : E) (c : ℝ), ∀ x, v (x, t) = inner ℝ p x + c) :
    ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E),
      (∀ i, 0 < θ i) ∧ (∑ i, θ i) = 1 ∧ defect v t θ y ≠ 0 := by
  have hs : Continuous (fun x : E => v (x, t)) :=
    hc.comp (continuous_id.prodMk continuous_const)
  have hm : ∃ x y, v (midpoint ℝ x y, t) ≠ (v (x, t) + v (y, t)) / 2 := by
    by_contra h
    push Not at h
    exact hna (affine_of_midpoint (fun x => v (x, t)) hs h)
  obtain ⟨x, y, hxy⟩ := hm
  refine ⟨2, fun _ => 1 / 2, ![x, y], fun i => by norm_num, by norm_num, ?_⟩
  simp only [defect, mean_pair, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  intro h
  apply hxy
  linarith

end Submission.Obl.iharm_jensen_extremizing_sequence
