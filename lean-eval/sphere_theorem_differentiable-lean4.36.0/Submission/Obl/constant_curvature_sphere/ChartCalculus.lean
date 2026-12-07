import Submission.Obl.constant_curvature_sphere.ChartConnection

open Bundle CovariantDerivative VectorField Set Filter ContinuousLinearMap
open scoped Manifold ContDiff Topology

namespace Submission.Obl.constant_curvature_sphere
namespace ChartConnection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

set_option backward.isDefEq.respectTransparency false in
/-- The coordinate-constant frame is the pullback of the constant frame by the chart. -/
theorem lift_const_eq_mpullback (x₀ : M) {x : M} (hx : x ∈ domain (I := I) x₀) (v : E) :
    lift (I := I) x₀ (fun _ ↦ v) x =
      mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (fun _ ↦ v) x := by
  have hxs : x ∈ (extChartAt I x₀).source := by
    simpa only [extChartAt_source, domain_eq] using hx
  rw [mpullback_apply]
  symm
  apply ((isInvertible_mfderiv_extChartAt hxs).inverse_apply_eq).mpr
  rw [← TangentBundle.continuousLinearMapAt_trivializationAt
    (show x ∈ (chartAt H x₀).source by simpa only [domain_eq] using hx)]
  exact ((triv (I := I) x₀).continuousLinearMapAt_symmL hx v).symm

variable [CompleteSpace E]

set_option backward.isDefEq.respectTransparency false in
/-- Coordinate vector fields commute. -/
theorem mlieBracket_lift_const (x₀ : M) {x : M}
    (hx : x ∈ domain (I := I) x₀) (h k : E) :
    mlieBracket I (lift x₀ (fun _ ↦ h)) (lift x₀ (fun _ ↦ k)) x = 0 := by
  have : IsManifold I (minSmoothness ℝ 2) M := by
    simpa using (inferInstance : IsManifold I 2 M)
  have he (v : E) : (fun y ↦ lift (I := I) x₀ (fun _ ↦ v) y) =ᶠ[𝓝 x]
      mpullback I 𝓘(ℝ, E) (extChartAt I x₀) (fun _ ↦ v) :=
    Filter.eventuallyEq_of_mem ((open_domain (I := I) x₀).mem_nhds hx)
      (fun y hy ↦ lift_const_eq_mpullback x₀ hy v)
  rw [(he h).mlieBracket_vectorField_eq (he k)]
  have hs (v : E) : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E).tangent
      (fun y : E ↦ (⟨y, v⟩ : TangentBundle 𝓘(ℝ, E) E)) (extChartAt I x₀ x) :=
    (contMDiffAt_vectorSpace_iff_contDiffAt.mpr (contDiffAt_const (𝕜 := ℝ) (n := ∞) (c := v) (x := extChartAt I x₀ x))).mdifferentiableAt (by simp)
  rw [← mpullback_mlieBracket (hs h) (hs k)
    (contMDiffAt_extChartAt' (I := I) (n := ∞)
      (show x ∈ (chartAt H x₀).source by simpa only [domain_eq] using hx)) (by simp)]
  simp only [mlieBracket, mlieBracketWithin_eq_lieBracketWithin, lieBracketWithin,
    fderivWithin_univ, mpullback]
  change (mfderiv I 𝓘(ℝ, E) (extChartAt I x₀) x).inverse
    ((NormedSpace.fromTangentSpace (𝕜 := ℝ) (extChartAt I x₀ x)).symm
      ((fderiv ℝ (fun _ : E ↦ k) (extChartAt I x₀ x)) h -
        (fderiv ℝ (fun _ : E ↦ h) (extChartAt I x₀ x)) k)) = 0
  simp only [fderiv_const_apply, zero_apply, sub_self, map_zero]

variable [I.Boundaryless]

omit [CompleteSpace E] in
set_option backward.isDefEq.respectTransparency false in
/-- A vector-valued function differentiated along a coordinate vector is its coordinate derivative. -/
theorem mvfderiv_lift_const {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (x₀ : M) {f : M → F} {x : M} (hx : x ∈ domain (I := I) x₀)
    (hf : MDifferentiableAt I 𝓘(ℝ, F) f x) (h : E) :
    mvfderiv I f x (lift x₀ (fun _ ↦ h) x) =
      fderiv ℝ (f ∘ (extChartAt I x₀).symm) (extChartAt I x₀ x) h := by
  have hxs : x ∈ (extChartAt I x₀).source := by
    simpa only [extChartAt_source, domain_eq] using hx
  have hxt := (extChartAt I x₀).map_source hxs
  have ha : MDifferentiableAt 𝓘(ℝ, E) I (extChartAt I x₀).symm (extChartAt I x₀ x) :=
    ((contMDiffOn_extChartAt_symm (I := I) (n := ∞) x₀).contMDiffAt
      ((isOpen_extChartAt_target x₀).mem_nhds hxt)).mdifferentiableAt (by simp)
  have hf' : MDifferentiableAt I 𝓘(ℝ, F) f ((extChartAt I x₀).symm (extChartAt I x₀ x)) := by
    rwa [(extChartAt I x₀).left_inv hxs]
  have hd := congrArg (fun L ↦ L ((NormedSpace.fromTangentSpace (𝕜 := ℝ)
    (extChartAt I x₀ x)).symm h)) (mvfderiv_comp (extChartAt I x₀ x) hf' ha)
  simp only [mvfderiv_eq_fderiv, comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.apply_symm_apply] at hd
  rw [hd]
  congr 1
  · congr 1
    exact ((extChartAt I x₀).left_inv hxs).symm
  · unfold lift triv
    rw [TangentBundle.symmL_trivializationAt
      (show x ∈ (chartAt H x₀).source by simpa only [domain_eq] using hx),
      I.range_eq_univ, mfderivWithin_univ]
    rfl

variable [FiniteDimensional ℝ E]
  (cov : CovariantDerivative I E (TangentSpace I : M → Type _))

omit [I.Boundaryless] in
/-- Torsion freeness is symmetry of the Christoffel coefficients. -/
theorem gamma_symmetric (htor : cov.torsion = 0) (x₀ : M) {x : M}
    (hx : x ∈ domain (I := I) x₀) (h k : E) : gamma cov x₀ x h k = gamma cov x₀ x k h := by
  have hs (v : E) := (contMDiffAt_lift (I := I) x₀ hx (contMDiffAt_const (c := v))).mdifferentiableAt
    (by simp)
  have ht := (cov.torsion_eq_zero_iff.mp htor) (hs h) (hs k)
  rw [mlieBracket_lift_const x₀ hx h k, sub_eq_zero] at ht
  rw [gamma_apply cov x₀ hx, gamma_apply cov x₀ hx]
  exact congrArg ((triv (I := I) x₀).continuousLinearMapAt ℝ x) ht

end ChartConnection
end Submission.Obl.constant_curvature_sphere
