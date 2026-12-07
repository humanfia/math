import Mathlib
import Submission.Seed.SphereBridge

/-!
# An orthonormal pair of smooth vector fields at a point
-/

open Set Bundle
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] in
/-- Normalizing a vector of positive square length for a bilinear form. -/
private theorem bilin_normalize (B : E →L[ℝ] E →L[ℝ] ℝ) {v : E} (hv : 0 < B v v) :
    B ((√(B v v))⁻¹ • v) ((√(B v v))⁻¹ • v) = 1 := by
  have hs : 0 < √(B v v) := Real.sqrt_pos.mpr hv
  have hss : √(B v v) * √(B v v) = B v v := Real.mul_self_sqrt hv.le
  simp only [map_smul, smul_apply, smul_eq_mul]
  field_simp
  linarith [hss]

/-- Linear algebra: an orthonormal pair for a positive definite bilinear form, in dimension at
least two. -/
private theorem exists_orthonormal_pair_vec (B : E →L[ℝ] E →L[ℝ] ℝ)
    (hpos : ∀ v : E, v ≠ 0 → 0 < B v v) (hdim : 2 ≤ Module.finrank ℝ E) :
    ∃ X₀ Y₀ : E, B X₀ X₀ = 1 ∧ B Y₀ Y₀ = 1 ∧ B X₀ Y₀ = 0 := by
  have : Nontrivial E := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  set X₀ := (√(B e e))⁻¹ • e with hX₀
  have hker : LinearMap.ker ((B X₀ : E →L[ℝ] ℝ) : E →ₗ[ℝ] ℝ) ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by rw [Module.finrank_self]; omega)
  obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hy' : B X₀ y = 0 := by simpa using hy
  refine ⟨X₀, (√(B y y))⁻¹ • y, bilin_normalize B (hpos e he), bilin_normalize B (hpos y hy0), ?_⟩
  simp only [map_smul, smul_eq_mul, hy', mul_zero]

/-- In dimension at least two, there are smooth vector fields `X, Y` that are orthonormal at a
given point for a given metric. -/
theorem exists_orthonormal_pair (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hdim : 2 ≤ Module.finrank ℝ E) (x₀ : M) :
    ∃ X Y : Π y : M, TangentSpace I y,
      ContMDiff I I.tangent ∞ (T% X) ∧ ContMDiff I I.tangent ∞ (T% Y) ∧
      g.inner x₀ (X x₀) (X x₀) = 1 ∧ g.inner x₀ (Y x₀) (Y x₀) = 1 ∧
      g.inner x₀ (X x₀) (Y x₀) = 0 := by
  obtain ⟨X₀, Y₀, h1, h2, h3⟩ := exists_orthonormal_pair_vec (E := E) (g.inner x₀)
    (fun v hv => g.pos x₀ v hv) hdim
  obtain ⟨X, hX, hXx⟩ :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (x := x₀) X₀
  obtain ⟨Y, hY, hYx⟩ :=
    Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) (x := x₀) Y₀
  refine ⟨X, Y, hX, hY, ?_, ?_, ?_⟩
  · rw [hXx]; exact h1
  · rw [hYx]; exact h2
  · rw [hXx, hYx]; exact h3

end Submission.Obl.SphereFlow__SurfaceParabolic__unique_on_overlap
