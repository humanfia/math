import Mathlib

open Set Metric
open scoped Matrix

namespace Submission.Obl.Root.CompactCoercivity

variable {T E : Type*} [TopologicalSpace T]
variable [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E]

/-- A compact continuous family of strictly positive quadratic forms has uniform bounds. -/
theorem uniform_quadratic_bounds {s : Set T} (hs : IsCompact s)
    {A : T → E →L[ℝ] E} (hA : ContinuousOn A s)
    (hpos : ∀ t ∈ s, ∀ v : E, v ≠ 0 → 0 < inner ℝ v (A t v)) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ t ∈ s, ∀ v : E,
      c * ‖v‖ ^ 2 ≤ inner ℝ v (A t v) ∧ inner ℝ v (A t v) ≤ C * ‖v‖ ^ 2 := by
  by_cases hne : s.Nonempty
  · let K := s ×ˢ sphere (0 : E) 1
    let q : T × E → ℝ := fun p => inner ℝ p.2 (A p.1 p.2)
    have hK : IsCompact K := hs.prod (isCompact_sphere (0 : E) 1)
    have hKn : K.Nonempty := hne.prod (NormedSpace.sphere_nonempty.mpr (by norm_num))
    have hcont : ContinuousOn q K := by
      apply ContinuousOn.inner continuousOn_snd
      exact (hA.comp continuousOn_fst (fun _ hp => hp.1)).clm_apply continuousOn_snd
    obtain ⟨p, hp, hmin⟩ := hK.exists_isMinOn hKn hcont
    obtain ⟨r, hr, hmax⟩ := hK.exists_isMaxOn hKn hcont
    have hpunit : ‖p.2‖ = 1 := by simpa [Metric.mem_sphere, dist_zero_right] using hp.2
    have hp0 : p.2 ≠ 0 := by intro h; simp [h] at hpunit
    refine ⟨q p, q r, hpos p.1 hp.1 p.2 hp0, hmin hr, ?_⟩
    intro t ht v
    by_cases hv : v = 0
    · simp [hv]
    have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let u := ‖v‖⁻¹ • v
    have hu : u ∈ sphere (0 : E) 1 := by
      simpa [u, Metric.mem_sphere, dist_zero_right] using norm_smul_inv_norm (𝕜 := ℝ) hv
    have hscale : ‖v‖ ^ 2 * q (t, u) = inner ℝ v (A t v) := by
      dsimp [q, u]
      rw [map_smul, real_inner_smul_left, real_inner_smul_right]
      field_simp [hvn]
    have hlo := mul_le_mul_of_nonneg_left (hmin (show (t, u) ∈ K from ⟨ht, hu⟩))
      (sq_nonneg ‖v‖)
    have hhi := mul_le_mul_of_nonneg_left (hmax (show (t, u) ∈ K from ⟨ht, hu⟩))
      (sq_nonneg ‖v‖)
    rw [hscale] at hlo hhi
    constructor <;> nlinarith
  · refine ⟨1, 1, by norm_num, le_rfl, ?_⟩
    intro t ht
    exact (hne ⟨t, ht⟩).elim

/-- Covariance paths on a compact parameter set admit common positive quadratic bounds. -/
theorem uniform_matrix_quadratic_bounds {ι : Type*} [Fintype ι] [DecidableEq ι]
    [Nonempty ι] {s : Set T} (hs : IsCompact s)
    {A : T → Matrix ι ι ℝ} (hA : ContinuousOn A s) (hpos : ∀ t ∈ s, (A t).PosDef) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∀ t ∈ s, ∀ v : EuclideanSpace ℝ ι,
      c * ‖v‖ ^ 2 ≤ v.ofLp ⬝ᵥ ((A t) *ᵥ v.ofLp) ∧
      v.ofLp ⬝ᵥ ((A t) *ᵥ v.ofLp) ≤ C * ‖v‖ ^ 2 := by
  have hc : Continuous (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) :=
    (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).toAlgEquiv.toLinearMap.continuous_of_finiteDimensional
  have hp (t : T) (ht : t ∈ s) (v : EuclideanSpace ℝ ι) (hv : v ≠ 0) :
      0 < inner ℝ v ((Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)) (A t) v) := by
    have hvp : v.ofLp ≠ 0 := by
      intro h
      apply hv
      ext i
      exact congrFun h i
    simpa only [Matrix.inner_toEuclideanCLM, star_trivial] using
      (hpos t ht).dotProduct_mulVec_pos hvp
  simpa only [Function.comp_apply, Matrix.inner_toEuclideanCLM] using
    uniform_quadratic_bounds hs (hc.comp_continuousOn hA) hp

end Submission.Obl.Root.CompactCoercivity
