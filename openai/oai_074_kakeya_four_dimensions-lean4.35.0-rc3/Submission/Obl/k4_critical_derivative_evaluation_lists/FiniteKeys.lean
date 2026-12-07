import Submission.Obl.k4_critical_derivative_evaluation_lists.ObserverRecovery
import Submission.Lib.K4QuadraticSublevel

namespace Submission.Obl.k4_critical_derivative_evaluation_lists

open Set

noncomputable section

/-- Bounded physical coordinate families occupy finitely many fixed-mesh keys.
The coordinate finiteness is the accepted one-dimensional grid lemma. -/
theorem finite_grid_code_image {Y : Type*} {m : ℕ}
    (x : Y → Fin m → ℝ) (p : Fin m → ℝ) (D : Set Y) (R : ℝ)
    (hR : 0 ≤ R) (hp : ∀ j, 0 < p j) (hx : ∀ e ∈ D, ∀ j, |x e j| ≤ R) :
    ((fun e j => ⌊x e j / p j⌋) '' D).Finite := by
  classical
  have hc (j : Fin m) : ((fun r : ℝ => ⌊r / p j⌋) '' ((fun e => x e j) '' D)).Finite := by
    have h := Submission.Lib.K4QuadraticSublevel.grid_bins_of_pairwise_dist_le
      ((fun e => x e j) '' D) (show 0 ≤ 2 * R by positivity) (hp j) 0 (by
        rintro u ⟨e, he, rfl⟩ v ⟨e', he', rfl⟩
        rw [Real.dist_eq]
        exact (abs_sub _ _).trans (by linarith [hx e he j, hx e' he' j]))
    simpa only [sub_zero] using h.1
  apply (Fintype.piFinset (fun j => (hc j).toFinset)).finite_toSet.subset
  rintro q ⟨e, he, rfl⟩
  apply Fintype.mem_piFinset.mpr
  intro j
  exact (hc j).mem_toFinset.mpr ⟨x e j, ⟨e, he, rfl⟩, rfl⟩

theorem coarse_keys_finite {Y : Type*}
    (b : Y → Fin 6 → ℝ) (time : Y → ℝ) (G : Set Y) (D a δv δt K : ℝ)
    (hD : 0 < D) (ha : 0 < a) (hδv : 0 < δv) (hδt : 0 < δt) (hK : 1 ≤ K)
    (hb : ∀ e ∈ G, ∀ i, |b e i| ≤ K)
    (ht : ∀ e ∈ G, |time e| ≤ 1) :
    ((fun e => coarseKey D a δv δt (b e) (time e)) '' G).Finite := by
  let x : Y → Fin 5 → ℝ := fun e =>
    ![b e 0, b e 1, b e 3, time e, b e 2 + time e * b e 5]
  let p : Fin 5 → ℝ := ![D, D, δv, δt, a]
  have hx : ∀ e ∈ G, ∀ j, |x e j| ≤ 2 * K := by
    intro e he j
    have hK0 : 0 ≤ K := by linarith
    have hprod : |time e * b e 5| ≤ K := by
      rw [abs_mul]
      exact (mul_le_mul (ht e he) (hb e he 5) (abs_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)).trans_eq (one_mul _)
    fin_cases j
    · exact (hb e he 0).trans (by linarith)
    · exact (hb e he 1).trans (by linarith)
    · exact (hb e he 3).trans (by linarith)
    · exact (ht e he).trans (by linarith)
    · exact (abs_add_le _ _).trans (by linarith [hb e he 2])
  have hf := finite_grid_code_image x p G (2 * K) (by linarith)
    (by intro j; fin_cases j <;> assumption) hx
  have heq : (fun e j => ⌊x e j / p j⌋) = fun e => coarseKey D a δv δt (b e) (time e) := by
    funext e j
    fin_cases j <;> rfl
  rwa [heq] at hf

end
end Submission.Obl.k4_critical_derivative_evaluation_lists
