import Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation.IntCalc

/-!
# Components of multilinear forms in a basis (helpers for the interior estimates)

For a basis `b` of a two-dimensional space `E`, the Euclidean component sum
`intCS b Φ = ∑ ι, Φ (b ∘ ι) ^ 2` of a multilinear form `Φ` is comparable to `‖Φ‖ ^ 2`.
-/

open Set Filter Topology
open scoped ContDiff

set_option linter.unusedSectionVars false

namespace Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Norm of the coordinate map of `b`. -/
noncomputable def intCb (b : Module.Basis (Fin 2) ℝ E) : ℝ :=
  ‖(b.equivFunL : E →L[ℝ] (Fin 2 → ℝ))‖

/-- Sum of the norms of the basis vectors. -/
noncomputable def intMb (b : Module.Basis (Fin 2) ℝ E) : ℝ := ∑ i, ‖b i‖

/-- Euclidean component square-sum of a multilinear form in the basis `b`. -/
noncomputable def intCS (b : Module.Basis (Fin 2) ℝ E) {n : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) : ℝ :=
  ∑ ι : Fin n → Fin 2, (Φ (fun l => b (ι l))) ^ 2

theorem intCb_nonneg (b : Module.Basis (Fin 2) ℝ E) : 0 ≤ intCb b := norm_nonneg _

theorem intMb_nonneg (b : Module.Basis (Fin 2) ℝ E) : 0 ≤ intMb b :=
  Finset.sum_nonneg fun _ _ => norm_nonneg _

theorem int_norm_b_le (b : Module.Basis (Fin 2) ℝ E) (i : Fin 2) : ‖b i‖ ≤ intMb b :=
  Finset.single_le_sum (f := fun j => ‖b j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ i)

theorem intCS_nonneg (b : Module.Basis (Fin 2) ℝ E) {n : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) : 0 ≤ intCS b Φ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem int_abs_repr_le (b : Module.Basis (Fin 2) ℝ E) (x : E) (i : Fin 2) :
    |b.repr x i| ≤ intCb b * ‖x‖ := by
  have h1 : b.repr x i = (b.equivFunL : E →L[ℝ] (Fin 2 → ℝ)) x i := by
    simp [Module.Basis.equivFunL_apply]
  rw [h1, ← Real.norm_eq_abs]
  exact (norm_le_pi_norm _ i).trans (ContinuousLinearMap.le_opNorm _ _)

theorem int_norm_le_sum_apply (b : Module.Basis (Fin 2) ℝ E) {n : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) :
    ‖Φ‖ ≤ intCb b ^ n * ∑ ι : Fin n → Fin 2, |Φ (fun l => b (ι l))| := by
  apply ContinuousMultilinearMap.opNorm_le_bound
  · exact mul_nonneg (pow_nonneg (intCb_nonneg b) _)
      (Finset.sum_nonneg fun _ _ => abs_nonneg _)
  intro v
  have hv : v = fun l => ∑ i, b.repr (v l) i • b i := by
    funext l; exact (b.sum_repr (v l)).symm
  conv_lhs => rw [hv]
  rw [Φ.map_sum]
  simp_rw [Φ.map_smul_univ]
  calc ‖∑ r : Fin n → Fin 2, (∏ l, b.repr (v l) (r l)) • Φ (fun l => b (r l))‖
      ≤ ∑ r : Fin n → Fin 2, ‖(∏ l, b.repr (v l) (r l)) • Φ (fun l => b (r l))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ r : Fin n → Fin 2, (intCb b ^ n * ∏ l, ‖v l‖) * |Φ (fun l => b (r l))| := by
        apply Finset.sum_le_sum
        intro r _
        rw [norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
        apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
        rw [Finset.abs_prod]
        calc ∏ l, |b.repr (v l) (r l)| ≤ ∏ l, (intCb b * ‖v l‖) :=
              Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
                (fun l _ => int_abs_repr_le b (v l) (r l))
          _ = intCb b ^ n * ∏ l, ‖v l‖ := by
              rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = intCb b ^ n * (∑ ι : Fin n → Fin 2, |Φ (fun l => b (ι l))|) * ∏ l, ‖v l‖ := by
        rw [Finset.mul_sum, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro r _
        ring

theorem int_norm_sq_le_cs (b : Module.Basis (Fin 2) ℝ E) {n : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) :
    ‖Φ‖ ^ 2 ≤ intCb b ^ (2 * n) * 2 ^ n * intCS b Φ := by
  have h1 := int_norm_le_sum_apply b Φ
  have h2 : (∑ ι : Fin n → Fin 2, |Φ (fun l => b (ι l))|) ^ 2 ≤ 2 ^ n * intCS b Φ := by
    have := sq_sum_le_card_mul_sum_sq (s := Finset.univ)
      (f := fun ι : Fin n → Fin 2 => |Φ (fun l => b (ι l))|)
    simpa [intCS, sq_abs, Finset.card_univ, Fintype.card_fun, Fintype.card_fin] using this
  calc ‖Φ‖ ^ 2 ≤ (intCb b ^ n * ∑ ι : Fin n → Fin 2, |Φ (fun l => b (ι l))|) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = intCb b ^ (2 * n) * (∑ ι : Fin n → Fin 2, |Φ (fun l => b (ι l))|) ^ 2 := by ring
    _ ≤ intCb b ^ (2 * n) * (2 ^ n * intCS b Φ) :=
        mul_le_mul_of_nonneg_left h2 (by have := intCb_nonneg b; positivity)
    _ = intCb b ^ (2 * n) * 2 ^ n * intCS b Φ := by ring

theorem int_abs_apply_le (b : Module.Basis (Fin 2) ℝ E) {n : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) (ι : Fin n → Fin 2) :
    |Φ (fun l => b (ι l))| ≤ ‖Φ‖ * intMb b ^ n := by
  rw [← Real.norm_eq_abs]
  refine (Φ.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  calc ∏ l, ‖b (ι l)‖ ≤ ∏ _l : Fin n, intMb b :=
        Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun l _ => int_norm_b_le b (ι l))
    _ = intMb b ^ n := by simp

theorem int_sq_apply_le_cs (b : Module.Basis (Fin 2) ℝ E) {n : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) (ι : Fin n → Fin 2) :
    (Φ (fun l => b (ι l))) ^ 2 ≤ intCS b Φ :=
  Finset.single_le_sum (f := fun ι : Fin n → Fin 2 => (Φ (fun l => b (ι l))) ^ 2)
    (fun _ _ => sq_nonneg _) (Finset.mem_univ ι)

theorem int_cs_le (b : Module.Basis (Fin 2) ℝ E) {n : ℕ}
    (Φ : ContinuousMultilinearMap ℝ (fun _ : Fin n => E) ℝ) :
    intCS b Φ ≤ 2 ^ n * (‖Φ‖ * intMb b ^ n) ^ 2 := by
  unfold intCS
  calc ∑ ι : Fin n → Fin 2, (Φ (fun l => b (ι l))) ^ 2
      ≤ ∑ _ι : Fin n → Fin 2, (‖Φ‖ * intMb b ^ n) ^ 2 := by
        apply Finset.sum_le_sum
        intro ι _
        have h := int_abs_apply_le b Φ ι
        have h0 : 0 ≤ |Φ (fun l => b (ι l))| := abs_nonneg _
        calc (Φ (fun l => b (ι l))) ^ 2 = |Φ (fun l => b (ι l))| ^ 2 := (sq_abs _).symm
          _ ≤ (‖Φ‖ * intMb b ^ n) ^ 2 := pow_le_pow_left₀ h0 h 2
    _ = 2 ^ n * (‖Φ‖ * intMb b ^ n) ^ 2 := by
        simp [Finset.card_univ, Fintype.card_fin]

theorem int_cs_succ (b : Module.Basis (Fin 2) ℝ E) {n : ℕ}
    (Ψ : ContinuousMultilinearMap ℝ (fun _ : Fin (n + 1) => E) ℝ) :
    intCS b Ψ = ∑ i : Fin 2, ∑ ι : Fin n → Fin 2,
      (Ψ (Fin.cons (b i) (fun l => b (ι l)))) ^ 2 := by
  unfold intCS
  rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro ι _
  congr 2
  funext l
  simp only [Fin.consEquiv_apply]
  refine Fin.cases ?_ ?_ l
  · simp
  · intro j; simp

end Submission.Obl.SphereFlow__SurfaceParabolic__bounded_continuation
