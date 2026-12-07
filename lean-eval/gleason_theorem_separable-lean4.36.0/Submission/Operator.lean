import Submission.Polarization

open scoped ComplexConjugate InnerProductSpace

namespace Submission.Helpers

universe u v

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [TopologicalSpace.SeparableSpace H]

open LeanEval.Analysis RCLike

variable (f : SphereFrameFunction.{u, v} H)
  (hpar : ∀ x y : H,
    frameQuadratic f (x + y) + frameQuadratic f (x - y) =
      2 * (frameQuadratic f x + frameQuadratic f y))

include hpar

theorem framePolarization_add_right (x y z : H) :
    framePolarization f x (y + z) =
      framePolarization f x y + framePolarization f x z := by
  calc
    framePolarization f x (y + z) = conj (framePolarization f (y + z) x) :=
      (framePolarization_conj_symm f x (y + z)).symm
    _ = conj (framePolarization f y x + framePolarization f z x) := by
      rw [framePolarization_add_left f hpar]
    _ = framePolarization f x y + framePolarization f x z := by
      rw [map_add, framePolarization_conj_symm, framePolarization_conj_symm]

theorem framePolarization_smul_right (c : ℂ) (x y : H) :
    framePolarization f x (c • y) = c * framePolarization f x y := by
  calc
    framePolarization f x (c • y) = conj (framePolarization f (c • y) x) :=
      (framePolarization_conj_symm f x (c • y)).symm
    _ = conj (conj c * framePolarization f y x) := by
      rw [framePolarization_smul_left f hpar]
    _ = c * framePolarization f x y := by
      simp only [map_mul, starRingEnd_apply, star_star]
      rw [← starRingEnd_apply, framePolarization_conj_symm]

@[simp]
theorem framePolarization_zero_left (y : H) : framePolarization f 0 y = 0 := by
  simpa using framePolarization_smul_left f hpar (0 : ℂ) (0 : H) y

@[simp]
theorem framePolarization_zero_right (x : H) : framePolarization f x 0 = 0 := by
  calc
    framePolarization f x 0 = conj (framePolarization f 0 x) :=
      (framePolarization_conj_symm f x 0).symm
    _ = 0 := by
      rw [framePolarization_zero_left (f := f) (hpar := hpar), map_zero]

theorem norm_framePolarization_le_mul (x y : H) :
    ‖framePolarization f x y‖ ≤ 2 * ‖x‖ * ‖y‖ := by
  by_cases hx : x = 0
  · subst x
    rw [framePolarization_zero_left (f := f) (hpar := hpar)]
    simp
  by_cases hy : y = 0
  · subst y
    rw [framePolarization_zero_right (f := f) (hpar := hpar)]
    simp
  have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
  have h := norm_framePolarization_le f ((‖y‖ : ℂ) • x) ((‖x‖ : ℂ) • y)
  rw [framePolarization_smul_left f hpar,
    framePolarization_smul_right (f := f) (hpar := hpar)] at h
  simp only [Complex.conj_ofReal, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_norm, norm_smul] at h
  nlinarith [mul_pos hxpos hypos]

/-- The polarization, bundled as a conjugate-linear/linear map. -/
noncomputable def framePolarizationLinear : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ) (framePolarization f)
    (framePolarization_add_left f hpar)
    (fun c x y => by
      simpa only [smul_eq_mul] using framePolarization_smul_left f hpar c x y)
    (framePolarization_add_right (f := f) (hpar := hpar))
    (fun c x y => by
      simpa only [smul_eq_mul, RingHom.id_apply] using
        framePolarization_smul_right (f := f) (hpar := hpar) c x y)

@[simp]
theorem framePolarizationLinear_apply (x y : H) :
    framePolarizationLinear f hpar x y = framePolarization f x y := rfl

/-- The bounded sesquilinear form obtained by polarizing the frame function. -/
noncomputable def framePolarizationContinuous : H →L⋆[ℂ] H →L[ℂ] ℂ :=
  LinearMap.mkContinuous₂ (framePolarizationLinear f hpar) 2
    (norm_framePolarization_le_mul (f := f) (hpar := hpar))

@[simp]
theorem framePolarizationContinuous_apply (x y : H) :
    framePolarizationContinuous f hpar x y = framePolarization f x y := rfl

/-- The bounded operator represented by the polarized sesquilinear form. -/
noncomputable def frameOperator : H →L[ℂ] H :=
  InnerProductSpace.continuousLinearMapOfBilin (framePolarizationContinuous f hpar)

@[simp]
theorem inner_frameOperator_left (x y : H) :
    inner ℂ (frameOperator f hpar x) y = framePolarization f x y := by
  simp [frameOperator]

theorem frameOperator_isSymmetric : (frameOperator f hpar).IsSymmetric := by
  intro x y
  change inner ℂ (frameOperator f hpar x) y = inner ℂ x (frameOperator f hpar y)
  rw [inner_frameOperator_left, ← inner_conj_symm, inner_frameOperator_left]
  exact (framePolarization_conj_symm f x y).symm

theorem frameOperator_isPositive :
    ContinuousLinearMap.IsPositive (frameOperator f hpar) := by
  refine ⟨frameOperator_isSymmetric f hpar, ?_⟩
  intro x
  change 0 ≤ (inner ℂ (frameOperator f hpar x) x).re
  rw [inner_frameOperator_left, framePolarization_self]
  exact frameQuadratic_nonneg f x

theorem frameOperator_represents (x : Metric.sphere (0 : H) 1) :
    f.f x = (inner ℂ (x : H) (frameOperator f hpar (x : H))).re := by
  calc
    f.f x = frameQuadratic f (x : H) := (frameQuadratic_sphere f x).symm
    _ = (framePolarization f (x : H) (x : H)).re := by
      rw [framePolarization_self]
      rfl
    _ = (inner ℂ (frameOperator f hpar (x : H)) (x : H)).re := by
      rw [inner_frameOperator_left]
    _ = (inner ℂ (x : H) (frameOperator f hpar (x : H))).re :=
      by
        rw [← inner_conj_symm, Complex.conj_re]

/-- Once the global parallelogram identity is available, polarization supplies exactly the
operator required by the benchmark theorem. -/
theorem exists_positive_frameOperator :
    ∃ ρ : H →L[ℂ] H,
      ContinuousLinearMap.IsPositive ρ ∧
      ∀ x : Metric.sphere (0 : H) 1,
        f.f x = (inner ℂ (x : H) (ρ (x : H))).re :=
  ⟨frameOperator f hpar, frameOperator_isPositive f hpar,
    frameOperator_represents f hpar⟩

end Submission.Helpers
