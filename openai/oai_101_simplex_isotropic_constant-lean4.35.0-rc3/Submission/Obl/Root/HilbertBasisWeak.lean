import Mathlib

/-! Bounded Hilbert-space families converge weakly once every basis coefficient
converges. The proof uses finite orthonormal approximations to arbitrary tests. -/

open Filter
open scoped Topology

namespace Submission.Obl.Root.HilbertBasisWeak

variable {H ι α : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- A uniform norm bound upgrades coefficient convergence in an orthonormal
Hilbert basis to convergence against every Hilbert-space test. -/
theorem tendsto_inner_of_coefficients (b : HilbertBasis ι ℝ H)
    {l : Filter α} {u : α → H} {v : H} {C : ℝ} (hC : 0 ≤ C)
    (hu : ∀ n, ‖u n‖ ≤ C)
    (hc : ∀ i, Tendsto (fun n => inner ℝ (u n) (b i)) l (𝓝 (inner ℝ v (b i))))
    (z : H) : Tendsto (fun n => inner ℝ (u n) z) l (𝓝 (inner ℝ v z)) := by
  classical
  have hc0 (i) : Tendsto (fun n => inner ℝ (u n-v) (b i)) l (𝓝 0) := by
    simpa only [inner_sub_left,sub_self] using (hc i).sub_const (inner ℝ v (b i))
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let D := C+‖v‖+1
  have hD : 0 < D := by dsimp [D]; positivity
  have happ : Tendsto (fun s : Finset ι => ‖z-∑ i ∈ s, b.repr z i • b i‖) atTop (𝓝 0) := by
    simpa only [SummationFilter.unconditional,sub_self,norm_zero] using ((tendsto_const_nhds (x := z)).sub (b.hasSum_repr z)).norm
  obtain ⟨s,hs⟩ := (happ.eventually (gt_mem_nhds (show (0:ℝ) < ε/(2*D) from div_pos hε (mul_pos (by norm_num) hD)))).exists
  let w : H := ∑ i ∈ s, b.repr z i • b i
  have hw : Tendsto (fun n => inner ℝ (u n-v) w) l (𝓝 0) := by
    have hh := tendsto_finsetSum s (fun i _ => (hc0 i).const_mul (b.repr z i))
    simpa only [w,inner_sum,inner_smul_right,mul_zero,Finset.sum_const_zero] using hh
  filter_upwards [Metric.tendsto_nhds.mp hw (ε/2) (half_pos hε)] with n hn
  simp only [dist_zero_right] at hn
  have hnorm : ‖u n-v‖ ≤ D := by
    exact (norm_sub_le _ _).trans (by dsimp [D]; linarith [hu n])
  have htail : D*‖z-w‖ < ε/2 := by
    have hh := mul_lt_mul_of_pos_left hs hD
    have he : D*(ε/(2*D))=ε/2 := by field_simp
    rwa [he] at hh
  have he : inner ℝ (u n-v) z = inner ℝ (u n-v) (z-w)+inner ℝ (u n-v) w := by
    rw [inner_sub_right]
    ring
  calc
    dist (inner ℝ (u n) z) (inner ℝ v z) = ‖inner ℝ (u n-v) z‖ := by
      rw [dist_eq_norm,inner_sub_left]
    _ ≤ ‖inner ℝ (u n-v) (z-w)‖+‖inner ℝ (u n-v) w‖ := by rw [he]; exact norm_add_le _ _
    _ ≤ ‖u n-v‖*‖z-w‖+‖inner ℝ (u n-v) w‖ :=
      add_le_add (norm_inner_le_norm (𝕜 := ℝ) (u n-v) (z-w)) le_rfl
    _ ≤ D*‖z-w‖+‖inner ℝ (u n-v) w‖ :=
      add_le_add (mul_le_mul_of_nonneg_right hnorm (norm_nonneg (z-w))) le_rfl
    _ < ε := by linarith

end Submission.Obl.Root.HilbertBasisWeak
