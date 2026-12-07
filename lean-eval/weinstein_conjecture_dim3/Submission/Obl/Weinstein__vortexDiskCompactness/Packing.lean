import Submission.Lib.MonopoleVortices

namespace Submission.Obl.Weinstein__vortexDiskCompactness

open Submission.Lib.MonopoleVortices Set Filter MeasureTheory Metric
open scoped InnerProductSpace Topology ContDiff

theorem normSq_variation {u : ℂ → ℂ} {A : ℂ → ℂ →L[ℝ] ℝ} {M L : ℝ}
    (hu : ContDiffOn ℝ ∞ u disk) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hm : ∀ x ∈ disk, ‖u x‖ ≤ M)
    (hd : ∀ x ∈ disk, ∀ v, ‖cov A u x v‖ ≤ L * ‖v‖)
    {x y : ℂ} (hx : x ∈ disk) (hy : y ∈ disk) :
    |‖u y‖ ^ 2 - ‖u x‖ ^ 2| ≤ (2 * M * L) * dist y x := by
  have hop : IsOpen disk := isOpen_ball
  have hf (p) (hp : p ∈ disk) := ((hu.contDiffAt (hop.mem_nhds hp)).differentiableAt
    (by simp)).hasFDerivAt.norm_sq
  rw [← Real.norm_eq_abs, dist_eq_norm]
  apply (convex_ball (0 : ℂ) (1 / 2)).norm_image_sub_le_of_norm_fderiv_le
    (f := fun p ↦ ‖u p‖ ^ 2) (fun p hp ↦ (hf p hp).differentiableAt) ?_ hx hy
  intro p hp
  rw [(hf p hp).fderiv]
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  have hinner : ⟪u p, cov A u p v⟫_ℝ = ⟪u p, fderiv ℝ u p v⟫_ℝ := by
    rw [cov, inner_add_right]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  change ‖(2 : ℕ) • ⟪u p, fderiv ℝ u p v⟫_ℝ‖ ≤ _
  rw [two_smul, ← two_mul, ← hinner, norm_mul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
  calc
    2 * ‖⟪u p, cov A u p v⟫_ℝ‖ ≤ 2 * (‖u p‖ * ‖cov A u p v‖) := by
      gcongr; exact abs_real_inner_le_norm _ _
    _ ≤ 2 * (M * (L * ‖v‖)) := by gcongr <;> first | apply hm _ hp | apply hd _ hp
    _ = _ := by ring

/-- At the scale of the gradient bound, every separated point uses a fixed amount of
the rescaled sublevel area. -/
theorem microscopic_packing {r : ℕ → ℝ} {u : ℕ → ℂ → ℂ}
    (hr : LargeScale r) {C : ℝ} (hC : 0 < C)
    (hv : ∀ n (x y : ℂ), x ∈ disk → y ∈ disk →
      |‖u n y‖ ^ 2 - ‖u n x‖ ^ 2| ≤ C * Real.sqrt (r n) * dist y x)
    (ha : ∀ c : ℝ, c < 1 → ∃ B : ℝ, ∀ n, r n * volume.real {z ∈ disk | ‖u n z‖ ≤ c} ≤ B) :
    ∃ d > (0 : ℝ), ∃ N : ℕ, ∀ n (S : Finset ℂ),
      (∀ x ∈ S, ‖x‖ ≤ 3 / 8 ∧ ‖u n x‖ ≤ 1 / 2) →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * d / Real.sqrt (r n) ≤ dist x y) → S.card ≤ N := by
  classical
  let d := min (1 / 8 : ℝ) (1 / (4 * C))
  have hdp : 0 < d := lt_min (by norm_num) (by positivity)
  have hdC : C * d ≤ 1 / 4 := by
    have := (le_div_iff₀ (by positivity : 0 < 4*C)).mp (min_le_right (1/8:ℝ) (1/(4*C)))
    dsimp [d]; linarith
  obtain ⟨B, hB⟩ := ha (3/4) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_ge (B / (d^2 * Real.pi))
  refine ⟨d, hdp, N, ?_⟩
  intro n S hS hsep
  let s := Real.sqrt (r n)
  have hs1 : 1 ≤ s := by simpa [s] using Real.sqrt_le_sqrt (hr.1 n)
  have hs : 0 < s := by linarith
  have hs2 : s ^ 2 = r n := Real.sq_sqrt (by linarith [hr.1 n])
  have hd8 : d / s ≤ 1 / 8 := (div_le_iff₀ hs).2 (by
    have hd := min_le_left (1 / 8 : ℝ) (1 / (4*C))
    dsimp [d]; linarith)
  have hsub : (⋃ x ∈ S, ball x (d/s)) ⊆ {z ∈ disk | ‖u n z‖ ≤ 3/4} := by
    intro y hy
    obtain ⟨x, hx, hy⟩ := mem_iUnion₂.mp hy
    have hdist := mem_ball.mp hy
    have hx3 := (hS x hx).1
    have hxD : x ∈ disk := by rw [disk, mem_ball_zero_iff]; linarith
    have hyD : y ∈ disk := by
      rw [disk, mem_ball_zero_iff]
      simpa only [dist_zero_right] using (dist_triangle y x 0).trans_lt (by simpa only [dist_zero_right] using (show dist y x + ‖x‖ < 1 / 2 by linarith))
    refine ⟨hyD, ?_⟩
    have hvar := (le_abs_self _).trans (hv n x y hxD hyD)
    have hd' := (lt_div_iff₀ hs).1 hdist
    have hdiff : C * s * dist y x ≤ 1 / 4 := by
      calc C * s * dist y x = C * (dist y x * s) := by ring
           _ ≤ C * d := by gcongr
           _ ≤ _ := hdC
    have hx2 := sq_le_sq' (by linarith [norm_nonneg (u n x)] : -(1/2:ℝ) ≤ ‖u n x‖) (hS x hx).2
    change _ ≤ C * s * dist y x at hvar
    nlinarith [sq_nonneg (‖u n y‖ - 3 / 4)]
  have hdisj : (S : Set ℂ).PairwiseDisjoint (fun x ↦ ball x (d/s)) := by
    intro x hx y hy hxy
    apply ball_disjoint_ball
    have := hsep x hx y hy hxy
    change 2*d/s ≤ _ at this
    linarith only [this, show d/s + d/s = 2*d/s by ring]
  have hfin : volume {z ∈ disk | ‖u n z‖ ≤ 3 / 4} ≠ ⊤ :=
    (measure_mono (s := {z ∈ disk | ‖u n z‖ ≤ 3/4}) (t := disk) (fun _ h ↦ h.1)).trans_lt
      measure_ball_lt_top |>.ne
  have hle := measureReal_mono (μ := volume) hsub hfin
  rw [measureReal_biUnion_finset hdisj (fun _ _ ↦ measurableSet_ball)] at hle
  simp [measureReal_def, ENNReal.toReal_ofReal (div_nonneg hdp.le hs.le)] at hle
  have hscaled := (mul_le_mul_of_nonneg_left hle (show 0 ≤ r n by linarith [hr.1 n])).trans (hB n)
  have hid : r n * ((S.card : ℝ) * ((d / s)^2 * Real.pi)) =
      S.card * (d^2 * Real.pi) := by rw [← hs2]; field_simp
  rw [hid] at hscaled
  exact_mod_cast ((le_div_iff₀ (by positivity)).2 hscaled).trans hN

end Submission.Obl.Weinstein__vortexDiskCompactness
