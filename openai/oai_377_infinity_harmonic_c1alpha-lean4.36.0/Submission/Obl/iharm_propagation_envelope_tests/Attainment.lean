import Submission.Obl.iharm_propagation_envelope_tests.Basic

namespace Submission.Obl.iharm_propagation_envelope_tests

open Filter Topology Set

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A common bounded set contains the superlevel sets relevant to all these maxima. -/
theorem Subquadratic.superlevel_bound {f : E × ℝ → ℝ} {I : Set ℝ}
    (hf : Subquadratic f I) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) :
    ∃ D : ℝ, B ≤ D ∧ 0 < D ∧ ∀ (r : ℝ) (x : E) (t : ℝ) (y : E),
      0 < r → r ≤ R → ‖x‖ ≤ B → t ∈ I → |t| ≤ B →
      f (x, t) ≤ f (y, t) - ‖y - x‖ ^ 2 / (2 * r) → ‖y‖ ≤ D := by
  obtain ⟨A, hA, ha⟩ := hf (1 / (8 * R)) (by positivity) B
  let Q : ℝ := 5 * B ^ 2 + 16 * R * A
  have hQ : 0 ≤ Q := by dsimp [Q]; positivity
  refine ⟨Real.sqrt Q + B + 1, by linarith [Real.sqrt_nonneg Q], by positivity, ?_⟩
  intro r x t y hr hrR hx ht htB hy
  have hfx := (abs_le.mp (ha x t ht htB)).1
  have hfy := (abs_le.mp (ha y t ht htB)).2
  have hx2 : ‖x‖ ^ 2 ≤ B ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hx 2
  have hq : ‖y - x‖ ^ 2 / (2 * R) ≤ ‖y - x‖ ^ 2 / (2 * r) :=
    div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith)
  have hcost : ‖y - x‖ ^ 2 / (2 * R) ≤
      (1 / (8 * R)) * (‖y‖ ^ 2 + B ^ 2) + 2 * A := by
    have hxp := mul_le_mul_of_nonneg_left hx2 (show 0 ≤ 1 / (8 * R) by positivity)
    linarith
  have hscale := (mul_le_mul_iff_right₀ (show 0 < 8 * R by positivity)).mpr hcost
  have hscale' : 4 * ‖y - x‖ ^ 2 ≤ ‖y‖ ^ 2 + B ^ 2 + 16 * R * A := by
    field_simp at hscale
    nlinarith [hscale]
  have htri : ‖y‖ ≤ ‖y - x‖ + B := by
    calc
      ‖y‖ = ‖y - x + x‖ := by rw [sub_add_cancel]
      _ ≤ ‖y - x‖ + ‖x‖ := norm_add_le _ _
      _ ≤ ‖y - x‖ + B := add_le_add_right hx _
  have htri2 := pow_le_pow_left₀ (norm_nonneg y) htri 2
  have hnorm2 : ‖y‖ ^ 2 ≤ Q := by
    dsimp [Q]
    nlinarith [sq_nonneg (‖y - x‖ - B)]
  have hsqrt := Real.sq_sqrt hQ
  have hysqrt : ‖y‖ ≤ Real.sqrt Q := by
    nlinarith [norm_nonneg y, Real.sqrt_nonneg Q]
  linarith

/-- The optimizing displacements are uniformly small as the length goes to zero. -/
theorem Subquadratic.optimizer_distance_bound {f : E × ℝ → ℝ} {I : Set ℝ}
    (hf : Subquadratic f I) {R B : ℝ} (hR : 0 < R) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (r : ℝ) (x : E) (t : ℝ) (y : E),
      0 < r → r ≤ R → ‖x‖ ≤ B → t ∈ I → |t| ≤ B →
      f (x, t) ≤ f (y, t) - ‖y - x‖ ^ 2 / (2 * r) →
      ‖y - x‖ ^ 2 ≤ C * r := by
  obtain ⟨D, hBD, hD, hd⟩ := hf.superlevel_bound hR hB
  obtain ⟨A, hA, ha⟩ := hf 1 zero_lt_one B
  let M := D ^ 2 + A
  have hM : 0 ≤ M := by dsimp [M]; positivity
  refine ⟨4 * M, by positivity, ?_⟩
  intro r x t y hr hrR hx ht htB hy
  have hyD := hd r x t y hr hrR hx ht htB hy
  have hxD := hx.trans hBD
  have hx2 := pow_le_pow_left₀ (norm_nonneg x) hxD 2
  have hy2 := pow_le_pow_left₀ (norm_nonneg y) hyD 2
  have hfx : -M ≤ f (x, t) := by
    have hh := (abs_le.mp (ha x t ht htB)).1
    dsimp [M]
    linarith
  have hfy : f (y, t) ≤ M := by
    have hh := (abs_le.mp (ha y t ht htB)).2
    dsimp [M]
    linarith
  have hh : ‖y - x‖ ^ 2 / (2 * r) ≤ 2 * M := by linarith
  have hh' := (div_le_iff₀ (by positivity : 0 < 2 * r)).mp hh
  nlinarith only [hh']

/-- The forward quadratic supremum is attained. -/
theorem Penv_attains [FiniteDimensional ℝ E] {f : E × ℝ → ℝ} {I : Set ℝ}
    (hc : ContinuousOn f {z : E × ℝ | z.2 ∈ I}) (hg : Subquadratic f I)
    {r : ℝ} {z : E × ℝ} (hr : 0 < r) (ht : z.2 + r ∈ I) :
    ∃ y : E, Penv r f z = f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r) ∧
      ∀ u : E, f (u, z.2 + r) - ‖u - z.1‖ ^ 2 / (2 * r) ≤ Penv r f z := by
  let B : ℝ := ‖z.1‖ + |z.2 + r|
  have hB : 0 ≤ B := by dsimp [B]; positivity
  obtain ⟨D, hBD, hD, hd⟩ := hg.superlevel_bound hr hB
  let g : E → ℝ := fun y => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r)
  have hc' : Continuous g := by
    apply Continuous.sub
    · exact hc.comp_continuous (by fun_prop) (fun y => ht)
    · show Continuous fun y : E => ‖y - z.1‖ ^ 2 / (2 * r)
      have heq : (fun y : E => ‖y - z.1‖ ^ 2 / (2 * r)) =
          fun y : E => ‖y - z.1‖ ^ 2 * (2 * r)⁻¹ :=
        funext fun y => by rw [div_eq_mul_inv]
      rw [heq]
      fun_prop
  have hzB : ‖z.1‖ ≤ B := by dsimp [B]; linarith [abs_nonneg (z.2 + r)]
  have htB : |z.2 + r| ≤ B := by dsimp [B]; linarith [norm_nonneg z.1]
  obtain ⟨y, hyD, hy⟩ := (isCompact_closedBall (0 : E) D).exists_isMaxOn
    ⟨z.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using hzB.trans hBD⟩
    hc'.continuousOn
  have hyall (u : E) : g u ≤ g y := by
    by_cases hu : u ∈ Metric.closedBall (0 : E) D
    · exact hy hu
    · have hux : g u < g z.1 := by
        by_contra h
        have hb := hd r z.1 (z.2 + r) u hr le_rfl hzB ht htB (by simpa [g] using le_of_not_gt h)
        exact hu (by simpa only [Metric.mem_closedBall, dist_zero_right] using hb)
      exact hux.le.trans (hy (by simpa only [Metric.mem_closedBall, dist_zero_right] using hzB.trans hBD))
  have he : Penv r f z = g y := le_antisymm
    (csSup_le (range_nonempty g) (by rintro _ ⟨u, rfl⟩; exact hyall u))
    (le_csSup ⟨g y, by rintro _ ⟨u, rfl⟩; exact hyall u⟩ (mem_range_self y))
  exact ⟨y, he, fun u => (hyall u).trans_eq he.symm⟩


end Submission.Obl.iharm_propagation_envelope_tests
