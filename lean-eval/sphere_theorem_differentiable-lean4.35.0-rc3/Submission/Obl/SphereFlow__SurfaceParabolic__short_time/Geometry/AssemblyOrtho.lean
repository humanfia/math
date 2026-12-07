import Mathlib
import Submission.Seed.SphereBridge

/-!
# Orthonormal pairs of smooth vector fields

* `exists_orthonormal_pair`: a positive definite symmetric bilinear form on a real vector space of
  dimension two has an orthonormal pair (Gram–Schmidt);
* `exists_orthonormal_fields`: on a surface with a Riemannian metric `g₀`, for every point `x`
  there are globally smooth vector fields `X`, `Y` with `X x`, `Y x` orthonormal for `g₀ x`.
-/

open Set Filter Topology
open scoped ContDiff Manifold

namespace Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Assembly

/-- Gram–Schmidt for a positive definite symmetric bilinear form in dimension two. -/
theorem exists_orthonormal_pair {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (hsymm : ∀ v w, B v w = B w v) (hpos : ∀ v, v ≠ 0 → 0 < B v v)
    (hdim : Module.finrank ℝ V = 2) :
    ∃ v₁ v₂ : V, B v₁ v₁ = 1 ∧ B v₂ v₂ = 1 ∧ B v₁ v₂ = 0 := by
  have : Module.Finite ℝ V := Module.finite_of_finrank_eq_succ hdim
  let b := Module.finBasisOfFinrankEq ℝ V hdim
  have hli := b.linearIndependent
  -- normalize a vector `u ≠ 0`
  have hnorm : ∀ u : V, u ≠ 0 → B ((Real.sqrt (B u u))⁻¹ • u) ((Real.sqrt (B u u))⁻¹ • u) = 1 := by
    intro u hu
    have hc := hpos u hu
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hc.le, inv_mul_cancel₀ hc.ne']
  set u := b 0 with hu_def
  have hu : u ≠ 0 := b.ne_zero 0
  set v₁ := (Real.sqrt (B u u))⁻¹ • u with hv₁_def
  have hv₁ : B v₁ v₁ = 1 := hnorm u hu
  set u' := b 1 - (B (b 1) v₁) • v₁ with hu'_def
  have hu' : u' ≠ 0 := by
    intro h
    have hrel : (-(B (b 1) v₁ * (Real.sqrt (B u u))⁻¹)) • b 0 + (1 : ℝ) • b 1 = 0 := by
      rw [← h, hu'_def, hv₁_def, hu_def, smul_smul]
      module
    have := Fintype.linearIndependent_iff.mp hli ![-(B (b 1) v₁ * (Real.sqrt (B u u))⁻¹), 1]
      (by simpa [Fin.sum_univ_two] using hrel) 1
    simp at this
  have horth : B v₁ u' = 0 := by
    rw [hu'_def]
    simp only [map_sub, map_smul, smul_eq_mul]
    rw [hsymm v₁ (b 1), hv₁, mul_one, sub_self]
  refine ⟨v₁, (Real.sqrt (B u' u'))⁻¹ • u', hv₁, hnorm u' hu', ?_⟩
  simp only [map_smul, smul_eq_mul, horth, mul_zero]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- At every point of a surface there are globally smooth vector fields which are orthonormal for
the metric at that point. -/
theorem exists_orthonormal_fields (hdim : Module.finrank ℝ E = 2)
    (g₀ : Bundle.RiemannianMetric (TangentSpace I : M → Type _)) (x : M) :
    ∃ X Y : (y : M) → TangentSpace I y,
      ContMDiff I I.tangent ∞ (fun y : M => Bundle.TotalSpace.mk' E y (X y)) ∧
      ContMDiff I I.tangent ∞ (fun y : M => Bundle.TotalSpace.mk' E y (Y y)) ∧
      g₀.inner x (X x) (X x) = 1 ∧ g₀.inner x (Y x) (Y x) = 1 ∧ g₀.inner x (X x) (Y x) = 0 := by
  obtain ⟨v₁, v₂, h1, h2, h3⟩ :=
    exists_orthonormal_pair (V := TangentSpace I x) (g₀.inner x) (g₀.symm x) (g₀.pos x) hdim
  obtain ⟨X, hX, hXx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) v₁
  obtain ⟨Y, hY, hYx⟩ := Submission.Seed.SphereBridge.exists_smooth_vectorField_eq (I := I) v₂
  refine ⟨X, Y, hX, hY, ?_, ?_, ?_⟩
  · rw [hXx]; exact h1
  · rw [hYx]; exact h2
  · rw [hXx, hYx]; exact h3

end Submission.Obl.SphereFlow__SurfaceParabolic__short_time.Assembly
