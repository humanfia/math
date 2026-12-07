import Submission.Obl.Root.BoxDomain

/-! The initial integral is positive even after a small smooth perturbation. -/

open Set MeasureTheory Metric
open scoped Topology ContDiff

set_option backward.isDefEq.respectTransparency false

namespace Submission.Obl.Root.BoxHomotopy

variable {n : ℕ}

theorem continuous_tail : Continuous (Fin.tail : (Fin (n+1) → ℝ) → (Fin n → ℝ)) :=
  continuous_pi fun i => continuous_apply i.succ

theorem contDiff_tail {k : WithTop ℕ∞} :
    ContDiff ℝ k (Fin.tail : (Fin (n+1) → ℝ) → (Fin n → ℝ)) :=
  contDiff_pi.mpr fun i => contDiff_apply ℝ ℝ i.succ

theorem contDiff_cons_time (t : ℝ) {k : WithTop ℕ∞} :
    ContDiff ℝ k (fun x : Fin n → ℝ => Fin.cons (α := fun _ : Fin (n+1) => ℝ) t x) := by
  apply contDiff_pi.mpr
  intro i
  exact Fin.cases contDiff_const (fun j => contDiff_apply ℝ ℝ j) i

/-- Maps close to the identity have the identity's weighted degree integral. -/
theorem degreeIntegral_eq_id_of_close
    {ρ : (Fin n → ℝ) → ℝ} (hρ : Differentiable ℝ ρ)
    {r ε : ℝ} (hr : 0 ≤ r) (hεr : 2*ε ≤ r)
    (hρzero : ∀ y : Fin n → ℝ, ε ≤ ‖y‖ → ρ y = 0)
    {G : (Fin n → ℝ) → (Fin n → ℝ)} (hG : ContDiff ℝ 2 G)
    (hclose : ∀ x ∈ cube n r, ‖G x - x‖ ≤ ε) :
    degreeIntegral ρ G (fun _ => -r) (fun _ => r) = ∫ x in cube n r, ρ x := by
  let H : (Fin (n+1) → ℝ) → (Fin n → ℝ) :=
    fun z => Fin.tail z + z 0 • (G (Fin.tail z) - Fin.tail z)
  have hH : ContDiff ℝ 2 H :=
    contDiff_tail.add ((by fun_prop : ContDiff ℝ 2 (fun z : Fin (n+1) → ℝ => z 0)).smul
      ((hG.comp contDiff_tail).sub contDiff_tail))
  have hab := cylinderLower_le_upper (n := n) hr
  have hside (i : Fin (n+1)) (hi : i ≠ 0)
      (x : Fin n → ℝ)
      (hx : x ∈ Icc ((cylinderLower n r) ∘ i.succAbove)
        ((cylinderUpper n r) ∘ i.succAbove))
      (c : ℝ) (hc : c ∈ Icc (cylinderLower n r i) (cylinderUpper n r i))
      (hcr : |c| = r) : ρ (H (i.insertNth c x)) = 0 := by
    let z : Fin (n+1) → ℝ := i.insertNth c x
    have hz := mem_cylinder_iff.mp (face_mem_cylinder hc hx)
    change z 0 ∈ Icc (0 : ℝ) 1 ∧ Fin.tail z ∈ cube n r at hz
    have hn : ‖Fin.tail z‖ = r := side_face_tail_norm hr hi hc hcr hx
    have he : ‖H z - Fin.tail z‖ ≤ ε := by
      simp only [H, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_nonneg hz.1.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hz.1.2).trans (hclose _ hz.2)
    apply hρzero
    have h := norm_sub_norm_le (Fin.tail z) (H z)
    rw [norm_sub_rev, hn] at h
    linarith
  have h := degreeIntegral_eq_of_smooth_homotopy hρ hH
    (fun _ => -r) (fun _ => r) (fun _ => neg_le_self hr) (by
      intro i hi x hx
      have ha : |cylinderLower n r i| = r := by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp [cylinderLower, abs_of_nonneg hr]
      have hb : |cylinderUpper n r i| = r := by
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.mpr hi
        simp [cylinderUpper, abs_of_nonneg hr]
      exact ⟨hside i hi x hx _ (left_mem_Icc.mpr (hab i)) ha,
        hside i hi x hx _ (right_mem_Icc.mpr (hab i)) hb⟩)
  have h1 : (fun x => H (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 1 x)) = G := by
    funext x
    simp [H]
  have h0 : (fun x => H (Fin.cons (α := fun _ : Fin (n+1) => ℝ) 0 x)) = id := by
    funext x
    simp [H]
  rw [h1, h0, degreeIntegral_id] at h
  exact h

/-- A smooth nonnegative test weight can be supported in an arbitrarily small ball,
while retaining positive integral on a larger cube. -/
theorem exists_degree_weight {ε r : ℝ} (hε : 0 < ε) (hεr : ε ≤ r) :
    ∃ ρ : (Fin n → ℝ) → ℝ, Differentiable ℝ ρ ∧
      (∀ y, ε ≤ ‖y‖ → ρ y = 0) ∧ 0 < ∫ x in cube n r, ρ x := by
  let ρ : ContDiffBump (0 : Fin n → ℝ) :=
    ⟨ε/2, ε, half_pos hε, half_lt_self hε⟩
  have hz : ∀ y : Fin n → ℝ, ε ≤ ‖y‖ → ρ y = 0 := by
    intro y hy
    exact ρ.zero_of_le_dist (by simpa only [dist_zero_right] using hy)
  refine ⟨ρ, (ρ.contDiff : ContDiff ℝ 1 (ρ : _ → ℝ)).differentiable one_ne_zero, hz, ?_⟩
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun y hy => ?_)]
  · exact ρ.integral_pos
  · apply hz
    have h := not_le.mp (fun h => hy ((mem_cube_iff (hε.le.trans hεr)).mpr h))
    exact hεr.trans h.le

end Submission.Obl.Root.BoxHomotopy
