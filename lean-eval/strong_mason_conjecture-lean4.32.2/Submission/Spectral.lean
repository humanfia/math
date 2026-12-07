import Mathlib.Analysis.InnerProductSpace.Spectrum
import Submission.Hyperbolic

namespace Submission.Spectral

open scoped InnerProductSpace
open LinearMap (BilinForm)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The symmetric bilinear form associated to a linear operator on a real
inner-product space. -/
def operatorForm (T : E →ₗ[ℝ] E) : BilinForm ℝ E :=
  LinearMap.mk₂ ℝ (fun x y ↦ ⟪x, T y⟫_ℝ)
    (fun x y z ↦ inner_add_left x y (T z))
    (fun c x y ↦ real_inner_smul_left x (T y) c)
    (fun x y z ↦ by
      rw [T.map_add]
      exact inner_add_right x (T y) (T z))
    (fun c x y ↦ by
      rw [T.map_smul]
      exact real_inner_smul_right x (T y) c)

@[simp] theorem operatorForm_apply (T : E →ₗ[ℝ] E) (x y : E) :
    operatorForm T x y = ⟪x, T y⟫_ℝ :=
  rfl

theorem operatorForm_isSymm {T : E →ₗ[ℝ] E} (hT : T.IsSymmetric) :
    (operatorForm T).IsSymm := by
  refine ⟨fun x y ↦ ?_⟩
  calc
    ⟪x, T y⟫_ℝ = ⟪T y, x⟫_ℝ := real_inner_comm _ _
    _ = ⟪y, T x⟫_ℝ := hT y x

section FiniteDimensional

variable [FiniteDimensional ℝ E]

/-- Spectral criterion for hyperbolicity.  A symmetric operator has one
positive direction when every positive eigenvector lies on its fixed line. -/
theorem operatorForm_hyperbolic_of_positive_eigenvectors {T : E →ₗ[ℝ] E}
    (hT : T.IsSymmetric) {w : E} (hw0 : w ≠ 0) (hw : T w = w)
    (hpositive : ∀ i : Fin (Module.finrank ℝ E),
      0 < hT.eigenvalues rfl i →
        ∃ c : ℝ, hT.eigenvectorBasis rfl i = c • w) :
    Hyperbolic.IsHyperbolicAt (operatorForm T) w := by
  refine ⟨?_, ?_⟩
  · simp only [operatorForm_apply, hw]
    exact real_inner_self_pos.mpr hw0
  intro x hx
  have hxorth : ⟪w, x⟫_ℝ = 0 := by
    rw [operatorForm_apply, ← hT w x, hw] at hx
    exact hx
  let b := hT.eigenvectorBasis (n := Module.finrank ℝ E) rfl
  let lam := hT.eigenvalues (n := Module.finrank ℝ E) rfl
  have hexpand : ⟪x, T x⟫_ℝ = ∑ i, lam i * ⟪b i, x⟫_ℝ ^ 2 := by
    calc
      ⟪x, T x⟫_ℝ = ∑ i, ⟪x, b i⟫_ℝ * ⟪b i, T x⟫_ℝ :=
        (b.sum_inner_mul_inner x (T x)).symm
      _ = ∑ i, lam i * ⟪b i, x⟫_ℝ ^ 2 := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← hT (b i) x]
        change ⟪x, b i⟫_ℝ * ⟪T (b i), x⟫_ℝ = _
        rw [hT.apply_eigenvectorBasis rfl i]
        simp only [inner_smul_real_left]
        rw [real_inner_comm x (b i)]
        ring
  rw [operatorForm_apply, hexpand]
  apply Finset.sum_nonpos
  intro i _
  by_cases hlam : lam i ≤ 0
  · exact mul_nonpos_of_nonpos_of_nonneg hlam (sq_nonneg _)
  · have hlampos : 0 < lam i := lt_of_not_ge hlam
    obtain ⟨c, hc⟩ := hpositive i hlampos
    have hi : ⟪b i, x⟫_ℝ = 0 := by
      rw [hc, real_inner_smul_left, hxorth, mul_zero]
    simp [hi]

end FiniteDimensional

end Submission.Spectral
