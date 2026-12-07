-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/FiniteDimensional/TransverseSpectralGap.lean, DifferentialGeometry/Analysis/Spectral/FiniteDimensional/LeastEigenvalueGap.lean, DifferentialGeometry/Topology/Manifold/OpenFunctionExtension.lean, DifferentialGeometry/Geometry/VectorField/OpenExtension.lean, DifferentialGeometry/Geometry/Curvature/LeastRicciRestriction.lean, DifferentialGeometry/Geometry/Metric/RestrictedCylinderHeight.lean, DifferentialGeometry/Geometry/Gradient/ScaledChartDifferential.lean, DifferentialGeometry/Geometry/Gradient/ScaledChart.lean, DifferentialGeometry/Geometry/Curvature/LeastRicciScaling.lean, DifferentialGeometry/Geometry/Curvature/LeastRicciTransport.lean, DifferentialGeometry/Geometry/Curvature/RicciEigenpairUniqueness.lean, DifferentialGeometry/Geometry/Curvature/LeastRicciGap.lean, DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderRicciGap.lean, DifferentialGeometry/Geometry/Curvature/SmoothRicciEigenpair.lean, DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderLeastRicci.lean, DifferentialGeometry/Geometry/Curvature/SmoothRestrictedRoundCylinderLeastRicci.lean, DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderLeastRicciField.lean, DifferentialGeometry/Geometry/Curvature/NeckChartLeastRicci.lean, DifferentialGeometry/Geometry/Curvature/AmbientNeckChartLeastRicci.lean, DifferentialGeometry/Geometry/Neck/Chart.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Tactic.Linarith
import Submission.DG.Analysis.Spectral.FiniteDimensional.LeastEigenvector
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Submission.DG.Geometry.Curvature.RicciRestriction
import Submission.DG.Geometry.Metric.RestrictedCylinderAxis
import Submission.DG.Geometry.Metric.RoundCylinder
import Submission.DG.Geometry.Metric.LengthPerturbation
import Mathlib.Geometry.Manifold.Diffeomorph
import Mathlib.Geometry.Manifold.Algebra.Structures
import Submission.DG.Geometry.Metric.PullbackScaling
import Submission.DG.Geometry.Operator.Gradient.Basic
import Submission.DG.Geometry.Curvature.Metric.Scaling
import Submission.DG.Geometry.Curvature.RicciPullback
import Submission.DG.Tensor.LinearAlgebra.OrientedUnitLine
import Submission.DG.Geometry.Curvature.CurvatureOperator.Identities.Ricci
import Submission.DG.Geometry.Curvature.LeastRicciDirection
import Submission.DG.Geometry.Curvature.RestrictedRoundCylinder
import Submission.DG.Geometry.Metric.AxisOperatorPerturbation
import Submission.DG.Geometry.Metric.NormalizedAxisPerturbation
import Submission.DG.Geometry.Metric.Eigenpair
import Submission.DG.Geometry.Curvature.RicciSharpSmooth
import Submission.DG.Geometry.Gradient.CylinderPerturbation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/FiniteDimensional/TransverseSpectralGap.lean ======
section


noncomputable section
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem eigenvalue_eq_of_lt_transverse_lower_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : E →L[ℝ] E) (hA : A.toLinearMap.IsSymmetric) (v : E) (b : ℝ)
    (hlower : ∀ x : E, ⟪v, x⟫_ℝ = 0 → b * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ)
    (u w : E) (hu : ‖u‖ = 1) (hw : ‖w‖ = 1) {μ ν : ℝ}
    (heu : A u = μ • u) (hew : A w = ν • w) (hμ : μ < b) (hν : ν < b) :
    μ = ν := by
  by_contra hne
  have horth : ⟪u, w⟫_ℝ = 0 := by
    have hs := hA u w
    change ⟪A u, w⟫_ℝ = ⟪u, A w⟫_ℝ at hs
    rw [heu, hew, real_inner_smul_left, real_inner_smul_right] at hs
    exact (mul_eq_zero.mp (show (μ - ν) * ⟪u, w⟫_ℝ = 0 by nlinarith)).resolve_left
      (sub_ne_zero.mpr hne)
  have horth' : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm, horth]
  let α := ⟪v, u⟫_ℝ
  let β := ⟪v, w⟫_ℝ
  have hα : α ≠ 0 := by
    intro hz
    have h := hlower u hz
    rw [heu, real_inner_smul_left, real_inner_self_eq_norm_sq, hu] at h
    norm_num at h
    exact (not_le_of_gt hμ) h
  let x := β • u - α • w
  have hx : ⟪v, x⟫_ℝ = 0 := by
    simp only [x, inner_sub_right, real_inner_smul_right]
    change β * α - α * β = 0
    ring
  have hnorm : ‖x‖ ^ 2 = β ^ 2 + α ^ 2 := by
    simp only [x, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, hu, hw,
      real_inner_smul_left, real_inner_smul_right, horth, mul_zero, sub_zero, mul_one,
      sq_abs]
  have hform : ⟪A x, x⟫_ℝ = μ * β ^ 2 + ν * α ^ 2 := by
    simp only [x, map_sub, map_smul, heu, hew, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right, horth, horth',
      real_inner_self_eq_norm_sq, hu, hw]
    ring
  have h := hlower x hx
  rw [hnorm, hform] at h
  nlinarith [mul_pos (sub_pos.mpr hν) (sq_pos_of_ne_zero hα),
    mul_nonneg (sub_nonneg.mpr hμ.le) (sq_nonneg β)]

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/FiniteDimensional/TransverseSpectralGap.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/FiniteDimensional/LeastEigenvalueGap.lean ======
section


noncomputable section
open scoped InnerProductSpace

namespace DifferentialGeometry.Analysis

theorem is_least_eigenvalue_of_axis_error
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (A : E →L[ℝ] E) (hA : IsSelfAdjoint A) (v : E) {κ ε μ : ℝ}
    (herror : ∀ x : E, ‖A x - κ • (x - ⟪v, x⟫_ℝ • v)‖ ≤ ε * ‖x‖)
    (w : E) (hw : ‖w‖ = 1) (heigen : A w = μ • w) (hμ : μ < κ - ε) :
    ∀ x : E, ‖x‖ = 1 → μ ≤ ⟪A x, x⟫_ℝ := by
  have hlower (x : E) (hx : ⟪v, x⟫_ℝ = 0) :
      (κ - ε) * ‖x‖ ^ 2 ≤ ⟪A x, x⟫_ℝ := by
    have herr := herror x
    rw [hx, zero_smul, sub_zero] at herr
    have hb := (abs_real_inner_le_norm (A x - κ • x) x).trans
      (mul_le_mul_of_nonneg_right herr (norm_nonneg x))
    rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hb
    have hh := (abs_le.mp hb).1
    nlinarith
  have hwne : w ≠ 0 := fun hz ↦ by simp [hz] at hw
  let : Nontrivial E := nontrivial_of_ne w 0 hwne
  obtain ⟨ν, u, hu, heu, hmin⟩ := exists_unit_least_eigenvector A hA
  have hν : ν ≤ μ := by
    have h := hmin w hw
    simpa [heigen, real_inner_smul_left, real_inner_self_eq_norm_sq, hw] using h
  have heq := eigenvalue_eq_of_lt_transverse_lower_bound A hA.isSymmetric v (κ - ε)
    hlower u w hu hw heu heigen (hν.trans_lt hμ) hμ
  exact heq ▸ hmin

end DifferentialGeometry.Analysis
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/FiniteDimensional/LeastEigenvalueGap.lean ======

-- ====== begin DifferentialGeometry/Topology/Manifold/OpenFunctionExtension.lean ======
section


noncomputable section
open Set
open scoped Manifold ContDiff

namespace DifferentialGeometry.Topology.Manifold

theorem contMDiffOn_extend_from_open
    {E F H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    (U : TopologicalSpace.Opens M) (f : U → N) (d : M → N)
    {A : Set U} (hA : IsOpen A) (hf : ContMDiffOn I J ∞ f A) :
    ContMDiffOn I J ∞ (Subtype.val.extend f d) (Subtype.val '' A) := by
  rintro x ⟨y, hy, rfl⟩
  have hlocal : ContMDiffAt I J ∞ (fun z : U ↦ Subtype.val.extend f d (z : M)) y := by
    change ContMDiffAt I J ∞ ((Subtype.val.extend f d) ∘ Subtype.val) y
    rw [Function.extend_comp Subtype.val_injective]
    exact (hf y hy).contMDiffAt (hA.mem_nhds hy)
  exact (contMDiffAt_subtype_iff.mp hlocal).contMDiffWithinAt

theorem mvfderiv_extend_from_open
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M]
    (U : TopologicalSpace.Opens M) (f : U → ℝ) (d : M → ℝ)
    (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : U) (v : TangentSpace I x) :
    mvfderiv I (Subtype.val.extend f d) (x : M) (mfderiv I I (Subtype.val : U → M) x v) =
      mvfderiv I f x v := by
  have hlocal : ContMDiffAt I 𝓘(ℝ) ∞ (Subtype.val.extend f d) (x : M) := by
    rw [← contMDiffAt_subtype_iff (x := x)]
    change ContMDiffAt I 𝓘(ℝ) ∞ ((Subtype.val.extend f d) ∘ Subtype.val) x
    rw [Function.extend_comp Subtype.val_injective]
    exact hf.contMDiffAt
  have h := mvfderiv_comp_apply x (hlocal.mdifferentiableAt (by decide))
    ((contMDiff_subtype_val (I := I) (n := ∞)).mdifferentiable (by decide) x) v
  rw [Function.extend_comp Subtype.val_injective] at h
  exact h.symm

end DifferentialGeometry.Topology.Manifold
end
end
-- ====== end DifferentialGeometry/Topology/Manifold/OpenFunctionExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/VectorField/OpenExtension.lean ======
section


noncomputable section
open Set Bundle
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.VectorField

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M]

def extendOpenTangentField (U : TopologicalSpace.Opens M)
    (X : ∀ x : U, TangentSpace I x) (x : M) : TangentSpace I x := by
  classical
  exact if hx : x ∈ U then mfderiv I I (Subtype.val : U → M) ⟨x, hx⟩ (X ⟨x, hx⟩) else 0

theorem extendOpenTangentField_apply (U : TopologicalSpace.Opens M)
    (X : ∀ x : U, TangentSpace I x) (x : U) :
    extendOpenTangentField U X (x : M) = mfderiv I I (Subtype.val : U → M) x (X x) := by
  simp only [extendOpenTangentField, dite_eq_left x.property]

theorem contMDiffOn_extendOpenTangentField [IsManifold I ∞ M]
    (U : TopologicalSpace.Opens M) (X : ∀ x : U, TangentSpace I x)
    {A : Set U} (hA : IsOpen A)
    (hX : ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle I U)) A) :
    ContMDiffOn I I.tangent ∞
      (fun x ↦ (⟨x, extendOpenTangentField U X x⟩ : TangentBundle I M))
      (Subtype.val '' A) := by
  have hT : ContMDiff I.tangent I.tangent ∞ (tangentMap I I (Subtype.val : U → M)) :=
    (contMDiff_subtype_val (I := I) (n := ∞)).contMDiff_tangentMap (by simp)
  have heq : (fun x : U ↦ (⟨(x : M), extendOpenTangentField U X (x : M)⟩ : TangentBundle I M)) =
      tangentMap I I (Subtype.val : U → M) ∘ (fun x ↦ (⟨x, X x⟩ : TangentBundle I U)) := by
    funext x
    rw [extendOpenTangentField_apply]
    rfl
  rintro x ⟨y, hy, rfl⟩
  have hlocal : ContMDiffAt I I.tangent ∞
      (fun x : U ↦ (⟨(x : M), extendOpenTangentField U X (x : M)⟩ : TangentBundle I M)) y := by
    rw [heq]
    exact hT.contMDiffAt.comp y ((hX y hy).contMDiffAt (hA.mem_nhds hy))
  exact (contMDiffAt_subtype_iff.mp hlocal).contMDiffWithinAt

end DifferentialGeometry.Geometry.VectorField
end
end
-- ====== end DifferentialGeometry/Geometry/VectorField/OpenExtension.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/LeastRicciRestriction.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [BoundarylessManifold I M]

omit [BoundarylessManifold I M] in
private theorem restrict_inner (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (x : U) (v w : TangentSpace I x) :
    (g.restrictOpen U).inner x v w = g.inner (x : M)
      (mfderiv I I (Subtype.val : U → M) x v) (mfderiv I I (Subtype.val : U → M) x w) := by
  rw [SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply, mfderiv_subtype_val_apply]

theorem least_ricci_eigenpair_restrictOpen
    (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    (x : U) (μ : ℝ) (w : TangentSpace I x)
    (hunit : (g.restrictOpen U).inner x w w = 1)
    (heigen : ricciSharp (g.restrictOpen U) x w = μ • w)
    (hmin : ∀ z, (g.restrictOpen U).inner x z z = 1 →
      μ ≤ ricciTensor (g.restrictOpen U) x z z)
    (hsimple : Module.End.eigenspace
      (ricciSharp (g.restrictOpen U) x).toLinearMap μ =
        Submodule.span ℝ {w}) :
    let u := mfderiv I I (Subtype.val : U → M) x w
    g.inner (x : M) u u = 1 ∧ ricciSharp g (x : M) u = μ • u ∧
      (∀ z, g.inner (x : M) z z = 1 → μ ≤ ricciTensor g (x : M) z z) ∧
      Module.End.eigenspace (ricciSharp g (x : M)).toLinearMap μ = Submodule.span ℝ {u} := by
  let e : TangentSpace I x ≃L[ℝ] TangentSpace I (x : M) := ContinuousLinearEquiv.refl ℝ E
  have he (z : TangentSpace I x) : e z = mfderiv I I (Subtype.val : U → M) x z := by
    rw [mfderiv_subtype_val]
    rfl
  have hi (z : TangentSpace I x) :
      e (ricciSharp (g.restrictOpen U) x z) = ricciSharp g (x : M) (e z) := by
    simpa only [he] using ricciSharp_restrictOpen g U x z
  have heu : ricciSharp g (x : M) (e w) = μ • e w := by rw [← hi, heigen, map_smul]
  change g.inner (x : M) (mfderiv I I (Subtype.val : U → M) x w) (mfderiv I I (Subtype.val : U → M) x w) = 1 ∧ _
  refine ⟨by rwa [← restrict_inner], ?_, ?_, ?_⟩
  · simpa only [he] using heu
  · intro z hz
    obtain ⟨v, rfl⟩ := e.surjective z
    have hv : (g.restrictOpen U).inner x v v = 1 := by
      rwa [restrict_inner, ← he]
    simpa only [ricciTensor_restrictOpen, ← he] using hmin v hv
  · apply le_antisymm
    · intro z hz
      obtain ⟨v, rfl⟩ := e.surjective z
      have hv : v ∈ Module.End.eigenspace
          (ricciSharp (g.restrictOpen U) x).toLinearMap μ := by
        apply Module.End.mem_eigenspace_iff.mpr
        change ricciSharp (g.restrictOpen U) x v = μ • v
        apply e.injective
        rw [hi, map_smul]
        exact Module.End.mem_eigenspace_iff.mp hz
      rw [hsimple] at hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
      apply Submodule.mem_span_singleton.mpr
      exact ⟨c, by simpa only [map_smul, he] using congrArg e hc⟩
    · apply Submodule.span_le.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      apply Module.End.mem_eigenspace_iff.mpr
      change ricciSharp g (x : M) (mfderiv I I (Subtype.val : U → M) x w) = μ • mfderiv I I (Subtype.val : U → M) x w
      simpa only [he] using heu

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/LeastRicciRestriction.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/RestrictedCylinderHeight.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Riemannian

namespace DifferentialGeometry.Geometry.Metric

theorem restricted_roundCylinder_height_differential_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (x : O) (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    |mvfderiv ((𝓡 2).prod 𝓘(ℝ)) (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x w - 1| ≤
      Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen O).inner x
        (w - restrictedCylinderAxis O x) (w - restrictedCylinderAxis O x)) := by
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  let gRef := (roundCylinderMetric (E := E) (n := 2)).restrictOpen O
  let v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x := restrictedCylinderAxis O x
  have hv : gRef.inner x v v = 1 := restrictedCylinderAxis_unit gS O x
  have h := SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic gRef x v (w - v)
  rw [hv, Real.sqrt_one, one_mul, map_sub, hv] at h
  have he : gRef.inner x v w =
      mvfderiv ((𝓡 2).prod 𝓘(ℝ)) (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x w :=
    restrictedCylinderAxis_inner gS O x w
  rwa [he] at h

end DifferentialGeometry.Geometry.Metric
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/RestrictedCylinderHeight.lean ======

-- ====== begin DifferentialGeometry/Geometry/Gradient/ScaledChartDifferential.lean ======
section


noncomputable section
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Gradient

theorem mvfderiv_scaled_chart_coordinate_of_mdifferentiableAt
    {E F H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    (Φ : M ≃ₘ⟮I, J⟯ N) (f : M → ℝ)
    (c : ℝ) (hc : 0 < c) (x : M) (hf : MDifferentiableAt I 𝓘(ℝ) f x)
    (w : TangentSpace I x) :
    mvfderiv J (fun y ↦ (Real.sqrt c)⁻¹ * f (Φ.symm y)) (Φ x)
      (Real.sqrt c • mfderiv I J Φ x w) = mvfderiv I f x w := by
  let h : N → ℝ := fun y ↦ (Real.sqrt c)⁻¹ * f (Φ.symm y)
  have hfx : MDifferentiableAt I 𝓘(ℝ) f (Φ.symm (Φ x)) := by
    simpa only [Φ.symm_apply_apply] using hf
  have hh : MDifferentiableAt J 𝓘(ℝ) h (Φ x) :=
    mdifferentiableAt_const.mul
      (hfx.comp (Φ x) (Φ.symm.mdifferentiable (by decide) (Φ x)))
  have heq : h ∘ Φ = fun y ↦ (Real.sqrt c)⁻¹ * f y := by
    funext y
    simp only [Function.comp_apply, h, Φ.symm_apply_apply]
  have hd := mvfderiv_comp_apply x hh
    (Φ.mdifferentiable (by decide) x) w
  rw [heq] at hd
  have hs : (Real.sqrt c)⁻¹ * mvfderiv I f x w =
      mvfderiv J h (Φ x) (mfderiv I J Φ x w) := by
    rw [mvfderiv_fun_mul mdifferentiableAt_const hf,
      mvfderiv_const] at hd
    simpa only [smul_zero, add_zero, smul_apply, smul_eq_mul] using hd
  change mvfderiv J h (Φ x) (Real.sqrt c • mfderiv I J Φ x w) = _
  rw [map_smul, smul_eq_mul, ← hs, ← mul_assoc,
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_mul]

theorem mvfderiv_scaled_chart_coordinate
    {E F H H' M N : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [TopologicalSpace H] [TopologicalSpace H']
    {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
    [TopologicalSpace M] [ChartedSpace H M]
    [TopologicalSpace N] [ChartedSpace H' N]
    (Φ : M ≃ₘ⟮I, J⟯ N) (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f)
    (c : ℝ) (hc : 0 < c) (x : M) (w : TangentSpace I x) :
    mvfderiv J (fun y ↦ (Real.sqrt c)⁻¹ * f (Φ.symm y)) (Φ x)
      (Real.sqrt c • mfderiv I J Φ x w) = mvfderiv I f x w :=
  mvfderiv_scaled_chart_coordinate_of_mdifferentiableAt Φ f c hc x
    (hf.mdifferentiable (by decide) x) w

end DifferentialGeometry.Geometry.Gradient
end
end
-- ====== end DifferentialGeometry/Geometry/Gradient/ScaledChartDifferential.lean ======

-- ====== begin DifferentialGeometry/Geometry/Gradient/ScaledChart.lean ======
section


noncomputable section

open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Gradient

variable {E F H H' M N : Type*}
variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
variable [TopologicalSpace H] [TopologicalSpace H']
variable {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
variable [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
variable [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

theorem gradFun_scaled_chart_coordinate
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (f : M → ℝ) (c : ℝ) (hc : 0 < c) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) :
    gradFun g (fun y ↦ (Real.sqrt c)⁻¹ * f (Φ.symm y)) (Φ x) =
      Real.sqrt c • mfderiv I J Φ x
        (gradFun (Diffeomorph.pullbackMetricCross (scaleMetric c hc g) Φ) f x) := by
  apply metricFlatLinear_injective g (Φ x)
  ext v
  rw [metricFlatLinear_apply, metricFlatLinear_apply]
  let e := Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have he (w : TangentSpace I x) : e w = mfderiv I J Φ x w := by
    exact congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) ↦ A w)
      (Φ.mfderivToContinuousLinearEquiv_coe (by decide))
  obtain ⟨w, hw⟩ := e.surjective ((Real.sqrt c)⁻¹ • v)
  have hv : v = Real.sqrt c • mfderiv I J Φ x w := by
    rw [← he, hw, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.mpr hc).ne', one_smul]
  rw [hv, inner_gradFun, Diffeomorph.inner_sqrt_smul_mfderiv g Φ c hc x, inner_gradFun]
  exact mvfderiv_scaled_chart_coordinate_of_mdifferentiableAt Φ f c hc x hf w

theorem sqrt_inner_sub_gradFun_scaled_chart
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (f : M → ℝ) (c : ℝ) (hc : 0 < c) (x : M)
    (hf : MDifferentiableAt I 𝓘(ℝ) f x) (w : TangentSpace I x) :
    let gC := Diffeomorph.pullbackMetricCross (scaleMetric c hc g) Φ
    let u := fun y ↦ (Real.sqrt c)⁻¹ * f (Φ.symm y)
    Real.sqrt (g.inner (Φ x)
      (Real.sqrt c • mfderiv I J Φ x w - gradFun g u (Φ x))
      (Real.sqrt c • mfderiv I J Φ x w - gradFun g u (Φ x))) =
        Real.sqrt (gC.inner x (w - gradFun gC f x) (w - gradFun gC f x)) := by
  dsimp only
  rw [gradFun_scaled_chart_coordinate g Φ f c hc x hf,
    ← smul_sub, ← map_sub, Diffeomorph.inner_sqrt_smul_mfderiv g Φ c hc x]

end DifferentialGeometry.Geometry.Gradient
end
end
-- ====== end DifferentialGeometry/Geometry/Gradient/ScaledChart.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/LeastRicciScaling.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

theorem least_ricci_eigenpair_of_scaleMetric
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (c : ℝ) (hc : 0 < c) (x : M)
    (μ : ℝ) (w : TangentSpace I x)
    (hunit : (scaleMetric c hc g).inner x w w = 1)
    (heigen : ricciSharp (scaleMetric c hc g) x w = μ • w)
    (hmin : ∀ z, (scaleMetric c hc g).inner x z z = 1 →
      μ ≤ ricciTensor (scaleMetric c hc g) x z z)
    (hsimple : Module.End.eigenspace (ricciSharp (scaleMetric c hc g) x).toLinearMap μ =
      Submodule.span ℝ {w}) :
    let u := Real.sqrt c • w
    g.inner x u u = 1 ∧ ricciSharp g x u = (c * μ) • u ∧
      (∀ z, g.inner x z z = 1 → c * μ ≤ ricciTensor g x z z) ∧
      Module.End.eigenspace (ricciSharp g x).toLinearMap (c * μ) = Submodule.span ℝ {u} := by
  have hs : 0 < Real.sqrt c := Real.sqrt_pos.mpr hc
  have hsq : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc.le
  have hinv : c * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹) = 1 := by
    rw [← mul_inv, hsq, mul_inv_cancel₀ hc.ne']
  have he (z : TangentSpace I x) :
      ricciSharp (scaleMetric c hc g) x z = μ • z ↔ ricciSharp g x z = (c * μ) • z := by
    rw [ricciSharp_scaleMetric]
    constructor
    · intro h
      change c⁻¹ • ricciSharp g x z = μ • z at h
      calc
        ricciSharp g x z = c • (c⁻¹ • ricciSharp g x z) := by
          rw [smul_smul, mul_inv_cancel₀ hc.ne', one_smul]
        _ = c • (μ • z) := congrArg (fun v : TangentSpace I x ↦ c • v) h
        _ = (c * μ) • z := by rw [smul_smul]
    · intro h
      change c⁻¹ • ricciSharp g x z = μ • z
      rw [h, smul_smul, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]
  have heu : ricciSharp g x (Real.sqrt c • w) = (c * μ) • (Real.sqrt c • w) := by
    rw [map_smul, (he w).mp heigen, smul_comm]
  refine ⟨?_, heu, ?_, ?_⟩
  · rw [scaleMetric_inner] at hunit
    simp only [map_smul, smul_apply, smul_eq_mul]
    rw [← mul_assoc, hsq]
    exact hunit
  · intro z hz
    have hn : (scaleMetric c hc g).inner x ((Real.sqrt c)⁻¹ • z) ((Real.sqrt c)⁻¹ • z) = 1 := by
      rw [scaleMetric_inner]
      simp only [map_smul, smul_apply, smul_eq_mul, hz, mul_one]
      exact hinv
    have hm := mul_le_mul_of_nonneg_left (hmin _ hn) hc.le
    rw [ricciTensor_scaleMetric] at hm
    simp only [map_smul, smul_apply, smul_eq_mul] at hm
    have hcoeff : c * ((Real.sqrt c)⁻¹ * ((Real.sqrt c)⁻¹ * ricciTensor g x z z)) =
        ricciTensor g x z z := by
      calc
        _ = (c * ((Real.sqrt c)⁻¹ * (Real.sqrt c)⁻¹)) * ricciTensor g x z z := by ring
        _ = _ := by rw [hinv, one_mul]
    exact hm.trans_eq hcoeff
  · rw [Submodule.span_singleton_smul_eq hs.ne'.isUnit, ← hsimple]
    ext z
    rw [Module.End.mem_eigenspace_iff, Module.End.mem_eigenspace_iff]
    exact (he z).symm

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/LeastRicciScaling.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/LeastRicciTransport.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

variable {E F H H' M N : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F H'}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N] [T2Space N]
  [BoundarylessManifold I M] [BoundarylessManifold J N]

theorem least_ricci_eigenpair_pullback
    (g : SmoothRiemannianMetric J N) (Φ : M ≃ₘ⟮I, J⟯ N)
    (x : M) (μ : ℝ) (w : TangentSpace I x)
    (hunit : (Diffeomorph.pullbackMetricCross g Φ).inner x w w = 1)
    (heigen : ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x w = μ • w)
    (hmin : ∀ z, (Diffeomorph.pullbackMetricCross g Φ).inner x z z = 1 →
      μ ≤ ricciTensor (Diffeomorph.pullbackMetricCross g Φ) x z z)
    (hsimple : Module.End.eigenspace
      (ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x).toLinearMap μ =
        Submodule.span ℝ {w}) :
    let u := mfderiv I J Φ x w
    g.inner (Φ x) u u = 1 ∧ ricciSharp g (Φ x) u = μ • u ∧
      (∀ z, g.inner (Φ x) z z = 1 → μ ≤ ricciTensor g (Φ x) z z) ∧
      Module.End.eigenspace (ricciSharp g (Φ x)).toLinearMap μ = Submodule.span ℝ {u} := by
  let e := Φ.mfderivToContinuousLinearEquiv (by decide : (∞ : WithTop ℕ∞) ≠ 0) x
  have he (z : TangentSpace I x) : e z = mfderiv I J Φ x z :=
    congrArg (fun A : TangentSpace I x →L[ℝ] TangentSpace J (Φ x) ↦ A z)
      (Φ.mfderivToContinuousLinearEquiv_coe (by decide))
  have hi (z : TangentSpace I x) :
      e (ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x z) = ricciSharp g (Φ x) (e z) := by
    simpa only [he] using ricciSharp_pullbackMetricCross g Φ x z
  have heu : ricciSharp g (Φ x) (e w) = μ • e w := by rw [← hi, heigen, map_smul]
  change g.inner (Φ x) (mfderiv I J Φ x w) (mfderiv I J Φ x w) = 1 ∧ _
  refine ⟨by rwa [← Diffeomorph.pullbackMetricCross_inner], ?_, ?_, ?_⟩
  · simpa only [he] using heu
  · intro z hz
    obtain ⟨v, rfl⟩ := e.surjective z
    have hv : (Diffeomorph.pullbackMetricCross g Φ).inner x v v = 1 := by
      rwa [Diffeomorph.pullbackMetricCross_inner, ← he]
    simpa only [ricciTensor_pullbackMetricCross, ← he] using hmin v hv
  · apply le_antisymm
    · intro z hz
      obtain ⟨v, rfl⟩ := e.surjective z
      have hv : v ∈ Module.End.eigenspace
          (ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x).toLinearMap μ := by
        apply Module.End.mem_eigenspace_iff.mpr
        change ricciSharp (Diffeomorph.pullbackMetricCross g Φ) x v = μ • v
        apply e.injective
        rw [hi, map_smul]
        exact Module.End.mem_eigenspace_iff.mp hz
      rw [hsimple] at hv
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hv
      apply Submodule.mem_span_singleton.mpr
      exact ⟨c, by simpa only [map_smul, he] using congrArg e hc⟩
    · apply Submodule.span_le.mpr
      intro z hz
      obtain rfl := Set.mem_singleton_iff.mp hz
      apply Module.End.mem_eigenspace_iff.mpr
      change ricciSharp g (Φ x) (mfderiv I J Φ x w) = μ • mfderiv I J Φ x w
      simpa only [he] using heu

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/LeastRicciTransport.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RicciEigenpairUniqueness.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

theorem least_ricci_eigenpair_eq_or_eq_neg
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (μ ν : ℝ) (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hev : ricciSharp g x v = μ • v) (hew : ricciSharp g x w = ν • w)
    (hminv : ∀ z : TangentSpace I x, g.inner x z z = 1 → μ ≤ ricciTensor g x z z)
    (hminw : ∀ z : TangentSpace I x, g.inner x z z = 1 → ν ≤ ricciTensor g x z z)
    (hsimple : Module.End.eigenspace (ricciSharp g x).toLinearMap ν = Submodule.span ℝ {w}) :
    μ = ν ∧ (v = w ∨ v = -w) := by
  have hRayleigh (a : ℝ) (z : TangentSpace I x) (hz : g.inner x z z = 1)
      (he : ricciSharp g x z = a • z) : ricciTensor g x z z = a := by
    rw [← inner_ricciSharp, he, map_smul, smul_apply, hz]
    exact mul_one a
  have heval : μ = ν := le_antisymm
    ((hminv w hw).trans_eq (hRayleigh ν w hw hew))
    ((hminw v hv).trans_eq (hRayleigh μ v hv hev))
  refine ⟨heval, ?_⟩
  apply DifferentialGeometry.Analysis.eq_or_eq_neg_of_unit_of_mem_span
    (g.inner x).toBilinForm v w hv hw
  rw [← hsimple]
  exact Module.End.mem_eigenspace_iff.mpr (hev.trans (congrArg (fun a : ℝ ↦ a • v) heval))

theorem least_ricci_eigenpair_eq_of_positive_functional
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M) (ℓ : TangentSpace I x →ₗ[ℝ] ℝ)
    (μ ν : ℝ) (v w : TangentSpace I x)
    (hv : g.inner x v v = 1) (hw : g.inner x w w = 1)
    (hev : ricciSharp g x v = μ • v) (hew : ricciSharp g x w = ν • w)
    (hminv : ∀ z : TangentSpace I x, g.inner x z z = 1 → μ ≤ ricciTensor g x z z)
    (hminw : ∀ z : TangentSpace I x, g.inner x z z = 1 → ν ≤ ricciTensor g x z z)
    (hsimple : Module.End.eigenspace (ricciSharp g x).toLinearMap ν = Submodule.span ℝ {w})
    (hvpos : 0 < ℓ v) (hwpos : 0 < ℓ w) : μ = ν ∧ v = w := by
  obtain ⟨hμ, h | h⟩ :=
    least_ricci_eigenpair_eq_or_eq_neg g x μ ν v w hv hw hev hew hminv hminw hsimple
  · exact ⟨hμ, h⟩
  · rw [h, map_neg] at hvpos
    linarith

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RicciEigenpairUniqueness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/LeastRicciGap.lean ======
section


noncomputable section
open scoped Manifold ContDiff InnerProductSpace
open DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

theorem least_ricci_eigenpair_of_axis_error
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    [BoundarylessManifold I M]
    (g : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) (hv : g.inner x v v = 1)
    (κ ε : ℝ) (hκ : 0 < κ) (hε : ε < κ / 2)
    (herror : ∀ z : TangentSpace I x,
      let d := ricciSharp g x z - κ • (z - (g.inner x v z) • v)
      Real.sqrt (g.inner x d d) ≤ ε * Real.sqrt (g.inner x z z))
    (μ : ℝ) (w : TangentSpace I x) (hw : g.inner x w w = 1)
    (heigen : ricciSharp g x w = μ • w) (hμ : μ < κ - ε) :
    (∀ z : TangentSpace I x, g.inner x z z = 1 → μ ≤ ricciTensor g x z z) ∧
      |μ| ≤ ε ∧ Module.End.eigenspace (ricciSharp g x).toLinearMap μ = Submodule.span ℝ {w} := by
  let D := (tangentMetricData (I := I) g x).metric
  let : InnerProductSpace.Core ℝ (TangentSpace I x) := D.toCore
  let : NormedAddCommGroup (TangentSpace I x) :=
    @InnerProductSpace.Core.toNormedAddCommGroup ℝ (TangentSpace I x) _ _ _ D.toCore
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    @InnerProductSpace.ofCore ℝ (TangentSpace I x) _ _ _ D.toCore.toCore
  have hi (a b : TangentSpace I x) : ⟪a, b⟫_ℝ = g.inner x a b :=
    (MetricFiberData.toCore_inner D a b).trans
      (TangentMetricData.inner_eq (tangentMetricData g x) a b)
  have hn (a : TangentSpace I x) : ‖a‖ = Real.sqrt (g.inner x a a) := by
    rw [← hi, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  let : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ (TangentSpace I x)
  let A := Module.End.toContinuousLinearMap (TangentSpace I x) (ricciSharp g x).toLinearMap
  have hA : IsSelfAdjoint A := by
    apply ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr
    intro a b
    change ⟪A a, b⟫_ℝ = ⟪a, A b⟫_ℝ
    rw [hi, hi]
    change g.inner x (ricciSharp g x a) b = g.inner x a (ricciSharp g x b)
    rw [inner_ricciSharp, inner_ricciSharp_right, ricciTensor_symm g x a b]
  have hvn : ‖v‖ = 1 := by rw [hn, hv, Real.sqrt_one]
  have hwn : ‖w‖ = 1 := by rw [hn, hw, Real.sqrt_one]
  have he (z : TangentSpace I x) :
      ‖A z - κ • (z - ⟪v, z⟫_ℝ • v)‖ ≤ ε * ‖z‖ := by
    rw [hn, hn, hi]
    exact herror z
  have hmin := DifferentialGeometry.Analysis.is_least_eigenvalue_of_axis_error A hA v he w hwn heigen hμ
  have habs := DifferentialGeometry.Analysis.abs_least_eigenvalue_le_axis_error A v hvn hκ.le he w hwn heigen hmin
  refine ⟨?_, habs, ?_⟩
  · intro z hz
    have hzn : ‖z‖ = 1 := by rw [hn, hz, Real.sqrt_one]
    have h := hmin z hzn
    rw [hi] at h
    exact h.trans_eq (inner_ricciSharp g x z z)
  · apply DifferentialGeometry.Analysis.eigenspace_eq_span_of_axis_error A v hκ he
      (by linarith only [habs, hε]) w _ heigen
    intro hz
    simp [hz] at hwn

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/LeastRicciGap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderRicciGap.lean ======
section


noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

theorem ricciSharp_restricted_roundCylinder_normalized_axis_bound
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) U)
    (x : U) (ε : ℝ) (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U) x ≤ ε) :
    let e : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x :=
      (Real.sqrt (g.inner x (restrictedCylinderAxis U x) (restrictedCylinderAxis U x)))⁻¹ • restrictedCylinderAxis U x
    g.inner x e e = 1 ∧ ∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
      let d := ricciSharp g x z - (1 / 2 : ℝ) • (z - (g.inner x e z) • e)
      Real.sqrt (g.inner x d d) ≤ 5772 * ε * Real.sqrt (g.inner x z z) := by
  let IC := (𝓡 2).prod 𝓘(ℝ)
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  let gRef := (roundCylinderMetric (E := E) (n := 2)).restrictOpen U
  let v : TangentSpace IC x := restrictedCylinderAxis U x
  have hv : gRef.inner x v v = 1 := restrictedCylinderAxis_unit gS U x
  have hmodel (z : TangentSpace IC x) :
      ricciSharp gRef x z = (1 / 2 : ℝ) • (z - (gRef.inner x v z) • v) := by
    have haxis : gRef.inner x v z = z.2 := by
      change (cylinderMetric gS).inner (x : Metric.sphere (0 : E) 1 × ℝ)
        (cylinderAxis (x : Metric.sphere (0 : E) 1 × ℝ))
        (show TangentSpace IC (x : Metric.sphere (0 : E) 1 × ℝ) from z) = z.2
      rw [cylinderMetric_inner]
      change gS.inner (x : Metric.sphere (0 : E) 1 × ℝ).1 0 z.1 + (1 : ℝ) * z.2 = z.2
      rw [map_zero]
      change (0 : ℝ) + 1 * z.2 = z.2
      ring
    rw [haxis]
    refine (ricciSharp_restricted_roundCylinder (E := E) (n := 2) U x z).trans ?_
    apply Prod.ext
    · change (((2 : ℝ) - 1) / 2) • z.1 = (1 / 2 : ℝ) •
        (z.1 - z.2 • (0 : EuclideanSpace ℝ (Fin 2)))
      norm_num
    · change (0 : ℝ) = (1 / 2 : ℝ) * (z.2 - z.2 * 1)
      ring
  have hreference (z : TangentSpace IC x) :
      let d := ricciSharp g x z - (1 / 2 : ℝ) • (z - (gRef.inner x v z) • v)
      Real.sqrt (gRef.inner x d d) ≤ 1441 * ε * Real.sqrt (gRef.inner x z z) := by
    dsimp only
    rw [← hmodel z]
    exact ricciSharp_restricted_roundCylinder_difference_bound U g x ε hε hsmall z
  obtain ⟨heunit, heproj, _⟩ :=
    normalized_axis_for_perturbed_metric g gRef x ε hε (hsmall 0 (by norm_num)) v hv
  refine ⟨heunit, ?_⟩
  intro z
  dsimp only
  rw [heproj]
  have h := axis_operator_error_for_perturbed_metric g gRef x ε (1441 * ε) (1 / 2)
    hε (hsmall 0 (by norm_num)) v hv (ricciSharp g x).toLinearMap hreference z
  norm_num only [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at h
  convert h using 1; first | rfl | ring

theorem exists_unit_ricciTensor_bound_of_small_metric_derivatives_on_restricted_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) U)
    (x : U) {ε : ℝ} (hε : ε ≤ 1 / 2)
    (hsmall : ∀ k : ℕ, k ≤ 2 →
      DifferentialGeometry.CheegerGromovCompactness.metricDerivNorm k g
        ((Geometry.Metric.roundCylinderMetric (E := E) (n := 2)).restrictOpen U)
        ((Geometry.Metric.roundCylinderMetric (E := E) (n := 2)).restrictOpen U) x ≤ ε) :
    ∃ v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
      g.inner x v v = 1 ∧ |ricciTensor g x v v| ≤ 5772 * ε := by
  let v : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x :=
    (Real.sqrt (g.inner x (Geometry.Metric.restrictedCylinderAxis U x)
      (Geometry.Metric.restrictedCylinderAxis U x)))⁻¹ • Geometry.Metric.restrictedCylinderAxis U x
  obtain ⟨hunit, herror⟩ := ricciSharp_restricted_roundCylinder_normalized_axis_bound U g x ε hε hsmall
  change g.inner x v v = 1 at hunit
  have hnorm := herror v
  change Real.sqrt (g.inner x
    (ricciSharp g x v - (1 / 2 : ℝ) • (v - g.inner x v v • v))
    (ricciSharp g x v - (1 / 2 : ℝ) • (v - g.inner x v v • v))) ≤
    5772 * ε * Real.sqrt (g.inner x v v) at hnorm
  rw [hunit, one_smul, sub_self, smul_zero, sub_zero, Real.sqrt_one, mul_one] at hnorm
  have hupper := DifferentialGeometry.SmoothRiemannianMetric.abs_metric_inner_le_sqrt_metric_quadratic
    g x (ricciSharp g x v) v
  rw [inner_ricciSharp, hunit, Real.sqrt_one, mul_one] at hupper
  exact ⟨v, hunit, hupper.trans hnorm⟩

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderRicciGap.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SmoothRicciEigenpair.lean ======
section


noncomputable section
open Set Bundle
open scoped ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_smooth_ricci_eigenpair_near_simple
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
    (g : SmoothRiemannianMetric I M) {U : Set M} (hU : IsOpen U)
    {x₀ : M} (hx₀ : x₀ ∈ U) (μ₀ : ℝ) (w₀ : TangentSpace I x₀)
    (hw₀ : g.inner x₀ w₀ w₀ = 1) (heigen : ricciSharp g x₀ w₀ = μ₀ • w₀)
    (hsimple : Module.End.eigenspace (ricciSharp g x₀).toLinearMap μ₀ = Submodule.span ℝ {w₀}) :
    ∃ V : Set M, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : M → ℝ) (w : ∀ x : M, TangentSpace I x),
        ContMDiffOn I 𝓘(ℝ) ∞ μ V ∧
        ContMDiffOn I I.tangent ∞ (fun x ↦ (⟨x, w x⟩ : TangentBundle I M)) V ∧
        μ x₀ = μ₀ ∧ w x₀ = w₀ ∧ ∀ x ∈ V,
          g.inner x (w x) (w x) = 1 ∧ ricciSharp g x (w x) = μ x • w x := by
  apply DifferentialGeometry.Geometry.VectorBundle.exists_smooth_metric_normalized_eigenpair g (ricciSharp g)
    hU (ricciSharp_contMDiff g).contMDiffOn hx₀ _ μ₀ w₀ hw₀ heigen hsimple
  intro u v
  rw [inner_ricciSharp, inner_ricciSharp_right, ricciTensor_symm g x₀ u v]

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SmoothRicciEigenpair.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderLeastRicci.lean ======
section


open DifferentialGeometry.SmoothRiemannianMetric
  (abs_metric_inner_le_sqrt_metric_quadratic)

noncomputable section
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

set_option backward.isDefEq.respectTransparency false in
theorem exists_least_ricci_direction_on_restricted_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (U : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) U)
    (x : U) (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen U) x ≤ ε) :
    ∃ (μ : ℝ) (w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x),
      g.inner x w w = 1 ∧ ricciSharp g x w = μ • w ∧
      (∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
        g.inner x z z = 1 → μ ≤ ricciTensor g x z z) ∧
      |μ| ≤ 5772 * ε ∧
      Module.End.eigenspace (ricciSharp g x).toLinearMap μ = Submodule.span ℝ {w} ∧
      0 < mvfderiv ((𝓡 2).prod 𝓘(ℝ)) (fun y : U ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x w ∧
      Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen U).inner x
        (w - restrictedCylinderAxis U x) (w - restrictedCylinderAxis U x)) ≤ 92354 * ε := by
  let IC := (𝓡 2).prod 𝓘(ℝ)
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  let gRef := (roundCylinderMetric (E := E) (n := 2)).restrictOpen U
  let v : TangentSpace IC x := restrictedCylinderAxis U x
  have hv : gRef.inner x v v = 1 := restrictedCylinderAxis_unit gS U x
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans (hsmall 0 (by norm_num))
  have hεhalf : ε ≤ 1 / 2 := by linarith
  let e : TangentSpace IC x := (Real.sqrt (g.inner x v v))⁻¹ • v
  obtain ⟨heunit, _, heclose⟩ :=
    normalized_axis_for_perturbed_metric g gRef x ε hεhalf (hsmall 0 (by norm_num)) v hv
  have hactual := (ricciSharp_restricted_roundCylinder_normalized_axis_bound U g x ε hεhalf hsmall).2
  obtain ⟨μ, w, hw, heig, hmin, hμ, _, hdist, hspace⟩ :=
    exists_least_ricci_direction_of_axis_error g x e heunit (1 / 2) (5772 * ε)
      (by norm_num) (by linarith) hactual
  have hdist' : Real.sqrt (g.inner x (w - e) (w - e)) ≤ 46176 * ε := by
    exact hdist.trans_eq (by ring)
  have hrefdist : Real.sqrt (gRef.inner x (w - e) (w - e)) ≤ 92352 * ε := by
    have hlen := (sqrt_inner_comparison_of_metric_difference g gRef x ε (by linarith)
      (hsmall 0 (by norm_num)) (w - e)).1
    have hhalf : 1 / 2 ≤ Real.sqrt (1 - ε) :=
      (Real.le_sqrt (by norm_num) (by linarith only [hεhalf])).mpr
        (by nlinarith only [hεhalf])
    have hb := mul_le_mul_of_nonneg_right hhalf
      (Real.sqrt_nonneg (gRef.inner x (w - e) (w - e)))
    nlinarith only [hlen, hb, hdist']
  have hclose : Real.sqrt (gRef.inner x (w - v) (w - v)) ≤ 92354 * ε := by
    let a : TangentSpace IC x := w - e
    let b : TangentSpace IC x := e - v
    have ht := sqrt_inner_add_le gRef x a b
    dsimp only [a, b] at ht
    rw [sub_add_sub_cancel] at ht
    linarith only [ht, hrefdist, heclose]
  have hpos : 0 < gRef.inner x v w := by
    have hcs := abs_metric_inner_le_sqrt_metric_quadratic gRef x v (w - v)
    have hinner : gRef.inner x v (w - v) = gRef.inner x v w - 1 := by
      rw [map_sub, hv]
    rw [hinner, hv, Real.sqrt_one, one_mul] at hcs
    have hcs' : |gRef.inner x v w - 1| ≤ 92354 * ε := hcs.trans hclose
    have hl := (abs_le.mp hcs').1
    linarith only [hl, hε]
  refine ⟨μ, w, hw, heig, hmin, hμ, hspace, ?_, hclose⟩
  exact (restrictedCylinderAxis_inner gS U x w) ▸ hpos

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderLeastRicci.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/SmoothRestrictedRoundCylinderLeastRicci.lean ======
section


noncomputable section
open Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_smooth_least_ricci_direction_on_restricted_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) O)
    {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε)
    {x₀ : O} (hx₀ : x₀ ∈ U) :
    ∃ V : Set O, IsOpen V ∧ x₀ ∈ V ∧ V ⊆ U ∧
      ∃ (μ : O → ℝ)
        (w : ∀ x : O, TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x),
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ μ V ∧
        ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞
          (fun x ↦ (⟨x, w x⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) O)) V ∧
        ∀ x ∈ V, g.inner x (w x) (w x) = 1 ∧ ricciSharp g x (w x) = μ x • w x ∧
          (∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
            g.inner x z z = 1 → μ x ≤ ricciTensor g x z z) ∧
          |μ x| ≤ 5772 * ε ∧
          Module.End.eigenspace (ricciSharp g x).toLinearMap (μ x) = Submodule.span ℝ {w x} ∧
          0 < mvfderiv ((𝓡 2).prod 𝓘(ℝ)) (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x (w x) ∧
          Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen O).inner x
            (w x - restrictedCylinderAxis O x) (w x - restrictedCylinderAxis O x)) ≤ 92354 * ε := by
  let IC := (𝓡 2).prod 𝓘(ℝ)
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  let gRef := (roundCylinderMetric (E := E) (n := 2)).restrictOpen O
  obtain ⟨μ₀, w₀, hw₀, heig₀, _, hμ₀, hsimple₀, hpos₀, _⟩ :=
    exists_least_ricci_direction_on_restricted_roundCylinder O g x₀ ε hε (hsmall x₀ hx₀)
  obtain ⟨V, hVo, hxV, hVU, μ, w, hμ, hw, hμbase, hwbase, heq⟩ :=
    exists_smooth_ricci_eigenpair_near_simple g hU hx₀ μ₀ w₀ hw₀ heig₀ hsimple₀
  let f : O → ℝ := fun x ↦ gRef.inner x (restrictedCylinderAxis O x) (w x)
  have hf : ContMDiffOn IC 𝓘(ℝ) ∞ f V := by
    have ht := ContMDiffOn.clm_bundle_apply₂ (E₁ := TangentSpace IC) (E₂ := TangentSpace IC)
      (E₃ := fun _ : O ↦ ℝ) (b := id) (ψ := gRef.inner)
      (v := restrictedCylinderAxis O) (w := w) gRef.contMDiff.contMDiffOn
      (contMDiff_restrictedCylinderAxis O).contMDiffOn hw
    intro x hx
    exact (contMDiffWithinAt_totalSpace.mp (ht x hx)).2
  have hfderiv (x : O) :
      f x = mvfderiv IC (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x (w x) := restrictedCylinderAxis_inner gS O x (w x)
  let W := (V ∩ μ ⁻¹' Iio (1 / 2 - 5772 * ε)) ∩ (V ∩ f ⁻¹' Ioi 0)
  have hWo : IsOpen W :=
    (hμ.continuousOn.isOpen_inter_preimage hVo isOpen_Iio).inter
      (hf.continuousOn.isOpen_inter_preimage hVo isOpen_Ioi)
  have hxW : x₀ ∈ W := by
    refine ⟨⟨hxV, ?_⟩, hxV, ?_⟩
    · change μ x₀ < 1 / 2 - 5772 * ε
      rw [hμbase]
      have hb := (le_abs_self μ₀).trans hμ₀
      linarith only [hb, hε]
    · change 0 < f x₀
      rw [hfderiv, hwbase]
      exact hpos₀
  have hWV : W ⊆ V := fun _ hx ↦ hx.1.1
  refine ⟨W, hWo, hxW, hWV.trans hVU, μ, w, hμ.mono hWV, hw.mono hWV, ?_⟩
  intro x hx
  have hxU := hVU (hWV hx)
  obtain ⟨hwunit, hweigen⟩ := heq x (hWV hx)
  have haxis := ricciSharp_restricted_roundCylinder_normalized_axis_bound O g x ε (by linarith only [hε])
    (hsmall x hxU)
  obtain ⟨hmin, habs, hspace⟩ := least_ricci_eigenpair_of_axis_error g x _ haxis.1
    (1 / 2) (5772 * ε) (by norm_num) (by linarith only [hε]) haxis.2
    (μ x) (w x) hwunit hweigen hx.1.2
  have hpos : 0 < mvfderiv IC (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x (w x) := (hfderiv x) ▸ hx.2.2
  refine ⟨hwunit, hweigen, hmin, habs, hspace, hpos, ?_⟩
  obtain ⟨ν, u, hu, hueigen, humin, _, _, hupos, huclose⟩ :=
    exists_least_ricci_direction_on_restricted_roundCylinder O g x ε hε (hsmall x hxU)
  have hRayleigh (a : ℝ) (v : TangentSpace IC x) (hv : g.inner x v v = 1)
      (he : ricciSharp g x v = a • v) : ricciTensor g x v v = a := by
    rw [← inner_ricciSharp, he, map_smul, smul_apply, hv]
    exact mul_one a
  have heval : ν = μ x := le_antisymm
    ((humin (w x) hwunit).trans_eq (hRayleigh (μ x) (w x) hwunit hweigen))
    ((hmin u hu).trans_eq (hRayleigh ν u hu hueigen))
  have hmem : u ∈ Submodule.span ℝ {w x} := by
    rw [← hspace]
    apply Module.End.mem_eigenspace_iff.mpr
    exact hueigen.trans (congrArg (fun a : ℝ ↦ a • u) heval)
  have heqw : u = w x := DifferentialGeometry.Analysis.eq_of_unit_of_mem_span_of_positive_functional
    (g.inner x).toBilinForm (mvfderiv IC (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x).toLinearMap
    u (w x) hu hwunit hmem hupos hpos
  rwa [heqw] at huclose

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/SmoothRestrictedRoundCylinderLeastRicci.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderLeastRicciField.lean ======
section


noncomputable section
open Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_smooth_least_ricci_field_on_restricted_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) O)
    {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε) :
    ∃ (μ : O → ℝ)
      (w : ∀ x : O, TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x),
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ μ U ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞
        (fun x ↦ (⟨x, w x⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) O)) U ∧
      ∀ x ∈ U, g.inner x (w x) (w x) = 1 ∧ ricciSharp g x (w x) = μ x • w x ∧
        (∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
          g.inner x z z = 1 → μ x ≤ ricciTensor g x z z) ∧
        |μ x| ≤ 5772 * ε ∧
        Module.End.eigenspace (ricciSharp g x).toLinearMap (μ x) = Submodule.span ℝ {w x} ∧
        0 < mvfderiv ((𝓡 2).prod 𝓘(ℝ)) (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x (w x) ∧
        Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen O).inner x
          (w x - restrictedCylinderAxis O x) (w x - restrictedCylinderAxis O x)) ≤ 92354 * ε := by
  classical
  let IC := (𝓡 2).prod 𝓘(ℝ)
  choose a v hv he hmin ha hs hp hd using fun x (hx : x ∈ U) ↦
    exists_least_ricci_direction_on_restricted_roundCylinder O g x ε hε (hsmall x hx)
  let μ := fun x ↦ if hx : x ∈ U then a x hx else 0
  let w : ∀ x : O, TangentSpace IC x :=
    fun x ↦ if hx : x ∈ U then v x hx else 0
  have hμeq (x) (hx : x ∈ U) : μ x = a x hx := dite_eq_left hx
  have hweq (x) (hx : x ∈ U) : w x = v x hx := dite_eq_left hx
  have hlocal (x) (hx : x ∈ U) :
      ContMDiffAt IC 𝓘(ℝ) ∞ μ x ∧
      ContMDiffAt IC IC.tangent ∞
        (fun y ↦ (⟨y, w y⟩ : TangentBundle IC O)) x := by
    obtain ⟨V, hVo, hxV, hVU, b, z, hb, hz, hprop⟩ :=
      exists_smooth_least_ricci_direction_on_restricted_roundCylinder O g hU ε hε hsmall hx
    have heq (y) (hy : y ∈ V) : μ y = b y ∧ w y = z y := by
      have hyU := hVU hy
      rw [hμeq y hyU, hweq y hyU]
      obtain ⟨hzn, hze, hzm, _, hzs, hzp, _⟩ := hprop y hy
      exact least_ricci_eigenpair_eq_of_positive_functional g y (mvfderiv IC (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) y).toLinearMap
        (a y hyU) (b y) (v y hyU) (z y) (hv y hyU) hzn (he y hyU) hze
        (hmin y hyU) hzm hzs (hp y hyU) hzp
    refine ⟨?_, ?_⟩
    · exact (hb.congr (fun y hy ↦ (heq y hy).1)).contMDiffAt (hVo.mem_nhds hxV)
    · exact (hz.congr (fun y hy ↦ by rw [(heq y hy).2])).contMDiffAt (hVo.mem_nhds hxV)
  refine ⟨μ, w, (fun x hx ↦ (hlocal x hx).1.contMDiffWithinAt),
    (fun x hx ↦ (hlocal x hx).2.contMDiffWithinAt), ?_⟩
  intro x hx
  rw [hμeq x hx, hweq x hx]
  exact ⟨hv x hx, he x hx, hmin x hx, ha x hx, hs x hx, hp x hx, hd x hx⟩

theorem exists_smooth_least_ricci_field_close_to_gradient_on_restricted_roundCylinder
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) O)
    {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k g ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε) :
    ∃ (μ : O → ℝ)
      (w : ∀ x : O, TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x),
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) 𝓘(ℝ) ∞ μ U ∧
      ContMDiffOn ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)).tangent ∞
        (fun x ↦ (⟨x, w x⟩ : TangentBundle ((𝓡 2).prod 𝓘(ℝ)) O)) U ∧
      ∀ x ∈ U, g.inner x (w x) (w x) = 1 ∧ ricciSharp g x (w x) = μ x • w x ∧
        (∀ z : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x,
          g.inner x z z = 1 → μ x ≤ ricciTensor g x z z) ∧
        |μ x| ≤ 5772 * ε ∧
        Module.End.eigenspace (ricciSharp g x).toLinearMap (μ x) = Submodule.span ℝ {w x} ∧
        0 < mvfderiv ((𝓡 2).prod 𝓘(ℝ)) (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x (w x) ∧
        Real.sqrt (((roundCylinderMetric (E := E) (n := 2)).restrictOpen O).inner x
          (w x - restrictedCylinderAxis O x) (w x - restrictedCylinderAxis O x)) ≤ 92354 * ε ∧
        let d := w x - DifferentialGeometry.Geometry.Operator.gradFun g
          (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) x
        Real.sqrt (g.inner x d d) ≤ 184712 * ε := by
  obtain ⟨μ, w, hμ, hw, hprop⟩ :=
    exists_smooth_least_ricci_field_on_restricted_roundCylinder O g hU ε hε hsmall
  refine ⟨μ, w, hμ, hw, ?_⟩
  intro x hx
  obtain ⟨hwn, hwe, hwm, hwa, hws, hwp, hwd⟩ := hprop x hx
  refine ⟨hwn, hwe, hwm, hwa, hws, hwp, hwd, ?_⟩
  let gS := scaleMetric 2 (by norm_num) (roundMetric (E := E) (n := 2))
  have hsmall₀ := hsmall x hx 0 (by decide)
  have hε0 : 0 ≤ ε := (Real.sqrt_nonneg _).trans hsmall₀
  have hb := DifferentialGeometry.Geometry.Gradient.sqrt_inner_sub_gradFun_restricted_height_le
    gS O g x ε (by linarith) hsmall₀ (w x) (92354 * ε) hwd
  have hsqrt : Real.sqrt (1 + ε) ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
  calc
    _ ≤ Real.sqrt (1 + ε) * (92354 * ε + 2 * ε) := hb
    _ ≤ 2 * (92354 * ε + 2 * ε) := mul_le_mul_of_nonneg_right hsqrt (by positivity)
    _ = _ := by ring

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RestrictedRoundCylinderLeastRicciField.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/NeckChartLeastRicci.lean ======
section


noncomputable section
open Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Gradient
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_smooth_least_ricci_field_close_to_gradient_from_neck_chart
    {E F H N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
    [BoundarylessManifold J N]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric J N) (Φ : O ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), J⟯ N)
    (Q : ℝ) (hQ : 0 < Q) {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k (Diffeomorph.pullbackMetricCross (scaleMetric Q hQ g) Φ)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε) :
    let u : N → ℝ := fun y ↦ (Real.sqrt Q)⁻¹ * (Φ.symm y : Metric.sphere (0 : E) 1 × ℝ).2
    ∃ (ν : N → ℝ) (Y : ∀ y : N, TangentSpace J y),
      ContMDiffOn J 𝓘(ℝ) ∞ ν (Φ '' U) ∧
      ContMDiffOn J J.tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle J N)) (Φ '' U) ∧
      ∀ y ∈ Φ '' U, g.inner y (Y y) (Y y) = 1 ∧
        ricciSharp g y (Y y) = ν y • Y y ∧
        (∀ z : TangentSpace J y, g.inner y z z = 1 → ν y ≤ ricciTensor g y z z) ∧
        |ν y| ≤ 5772 * Q * ε ∧
        Module.End.eigenspace (ricciSharp g y).toLinearMap (ν y) = Submodule.span ℝ {Y y} ∧
        0 < mvfderiv J u y (Y y) ∧ |mvfderiv J u y (Y y) - 1| ≤ 92354 * ε ∧
        Real.sqrt (g.inner y (Y y - gradFun g u y) (Y y - gradFun g u y)) ≤ 184712 * ε := by
  let : CompleteSpace F := FiniteDimensional.complete ℝ F
  let IC := (𝓡 2).prod 𝓘(ℝ)
  let gC := Diffeomorph.pullbackMetricCross (scaleMetric Q hQ g) Φ
  obtain ⟨μ, w, hμ, hw, hprop⟩ :=
    exists_smooth_least_ricci_field_close_to_gradient_on_restricted_roundCylinder
      O gC hU ε hε hsmall
  let Z := VectorField.mpullback J IC (Φ.symm : N → O) w
  let ν : N → ℝ := fun y ↦ Q * μ (Φ.symm y)
  let Y : ∀ y : N, TangentSpace J y := fun y ↦ Real.sqrt Q • Z y
  have hZ : ContMDiffOn J J.tangent ∞
      (fun y ↦ (⟨y, Z y⟩ : TangentBundle J N)) (Φ.symm ⁻¹' U) := by
    apply hw.mpullback_vectorField_preimage Φ.symm.contMDiff
    · intro y _
      rw [← Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ.symm) (by decide)]
      exact ContinuousLinearMap.isInvertible_equiv
    · simp
  have himage : Φ '' U ⊆ Φ.symm ⁻¹' U := by
    rintro y ⟨x, hx, rfl⟩
    simpa only [mem_preimage, Φ.symm_apply_apply] using hx
  have hν : ContMDiffOn J 𝓘(ℝ) ∞ ν (Φ '' U) :=
    contMDiffOn_const.mul (hμ.comp Φ.symm.contMDiff.contMDiffOn himage)
  have hY : ContMDiffOn J J.tangent ∞
      (fun y ↦ (⟨y, Y y⟩ : TangentBundle J N)) (Φ '' U) :=
    contMDiffOn_const.smul_section (hZ.mono himage)
  refine ⟨ν, Y, hν, hY, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hYeq : Y (Φ x) = Real.sqrt Q • mfderiv IC J Φ x (w x) := by
    change Real.sqrt Q • VectorField.mpullback J IC (Φ.symm : N → O) w (Φ x) = _
    rw [mpullback_symm_applyCross]
  have hνeq : ν (Φ x) = Q * μ x := by simp only [ν, Φ.symm_apply_apply]
  obtain ⟨hwn, hwe, hwm, hwa, hws, _, hwd, hwgrad⟩ := hprop x hx
  obtain ⟨hzn, hze, hzm, hzs⟩ :=
    least_ricci_eigenpair_pullback (scaleMetric Q hQ g) Φ x (μ x) (w x) hwn hwe hwm hws
  obtain ⟨hyn, hye, hym, hys⟩ :=
    least_ricci_eigenpair_of_scaleMetric g Q hQ (Φ x) (μ x) (mfderiv IC J Φ x (w x))
      hzn hze hzm hzs
  rw [hYeq, hνeq]
  refine ⟨hyn, hye, hym, ?_, hys, ?_, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hQ]
    have h := mul_le_mul_of_nonneg_left hwa hQ.le
    nlinarith only [h]
  · have hf : ContMDiff IC 𝓘(ℝ) ∞
        (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) :=
      contMDiff_snd.comp contMDiff_subtype_val
    rw [mvfderiv_scaled_chart_coordinate Φ _ hf Q hQ]
    have hb := (restricted_roundCylinder_height_differential_bound O x (w x)).trans hwd
    have hl := (abs_le.mp hb).1
    linarith only [hl, hε]
  · have hf : ContMDiff IC 𝓘(ℝ) ∞
        (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) :=
      contMDiff_snd.comp contMDiff_subtype_val
    rw [mvfderiv_scaled_chart_coordinate Φ _ hf Q hQ]
    exact (restricted_roundCylinder_height_differential_bound O x (w x)).trans hwd
  · have hf : ContMDiff IC 𝓘(ℝ) ∞
        (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) :=
      contMDiff_snd.comp contMDiff_subtype_val
    exact (sqrt_inner_sub_gradFun_scaled_chart g Φ
      (fun y : O ↦ (y : Metric.sphere (0 : E) 1 × ℝ).2) Q hQ x
      (hf.mdifferentiable (by decide) x) (w x)).trans_le hwgrad

theorem exists_smooth_least_ricci_field_from_neck_chart
    {E F H N : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace N] [ChartedSpace H N] [IsManifold J ∞ N] [T2Space N]
    [BoundarylessManifold J N]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (g : SmoothRiemannianMetric J N) (Φ : O ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), J⟯ N)
    (Q : ℝ) (hQ : 0 < Q) {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k (Diffeomorph.pullbackMetricCross (scaleMetric Q hQ g) Φ)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε) :
    let u : N → ℝ := fun y ↦ (Real.sqrt Q)⁻¹ * (Φ.symm y : Metric.sphere (0 : E) 1 × ℝ).2
    ∃ (ν : N → ℝ) (Y : ∀ y : N, TangentSpace J y),
      ContMDiffOn J 𝓘(ℝ) ∞ ν (Φ '' U) ∧
      ContMDiffOn J J.tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle J N)) (Φ '' U) ∧
      ∀ y ∈ Φ '' U, g.inner y (Y y) (Y y) = 1 ∧
        ricciSharp g y (Y y) = ν y • Y y ∧
        (∀ z : TangentSpace J y, g.inner y z z = 1 → ν y ≤ ricciTensor g y z z) ∧
        |ν y| ≤ 5772 * Q * ε ∧
        Module.End.eigenspace (ricciSharp g y).toLinearMap (ν y) = Submodule.span ℝ {Y y} ∧
        0 < mvfderiv J u y (Y y) ∧ |mvfderiv J u y (Y y) - 1| ≤ 92354 * ε := by
  obtain ⟨ν, Y, hν, hY, hprop⟩ :=
    exists_smooth_least_ricci_field_close_to_gradient_from_neck_chart
      O g Φ Q hQ hU ε hε hsmall
  refine ⟨ν, Y, hν, hY, ?_⟩
  intro y hy
  obtain ⟨hu, he, hm, hb, hs, hp, hd, _⟩ := hprop y hy
  exact ⟨hu, he, hm, hb, hs, hp, hd⟩

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/NeckChartLeastRicci.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/AmbientNeckChartLeastRicci.lean ======
section


noncomputable section
open Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.VectorField
open DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Curvature

theorem exists_ambient_least_ricci_field_close_to_gradient_from_neck_chart
    {E F H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [BoundarylessManifold J M]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (V : TopologicalSpace.Opens M) (g : SmoothRiemannianMetric J M)
    (Φ : O ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), J⟯ V)
    (Q : ℝ) (hQ : 0 < Q) {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k (Diffeomorph.pullbackMetricCross (scaleMetric Q hQ (g.restrictOpen V)) Φ)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε) :
    let uV : V → ℝ := fun y ↦ (Real.sqrt Q)⁻¹ * (Φ.symm y : Metric.sphere (0 : E) 1 × ℝ).2
    let u : M → ℝ := Subtype.val.extend uV (fun _ ↦ 0)
    ∃ (ν : M → ℝ) (Y : ∀ y : M, TangentSpace J y),
      ContMDiffOn J 𝓘(ℝ) ∞ u V ∧
      ContMDiffOn J 𝓘(ℝ) ∞ ν (Subtype.val '' (Φ '' U)) ∧
      ContMDiffOn J J.tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle J M)) (Subtype.val '' (Φ '' U)) ∧
      ∀ y ∈ Subtype.val '' (Φ '' U), g.inner y (Y y) (Y y) = 1 ∧
        ricciSharp g y (Y y) = ν y • Y y ∧
        (∀ z : TangentSpace J y, g.inner y z z = 1 → ν y ≤ ricciTensor g y z z) ∧
        |ν y| ≤ 5772 * Q * ε ∧
        Module.End.eigenspace (ricciSharp g y).toLinearMap (ν y) = Submodule.span ℝ {Y y} ∧
        0 < mvfderiv J u y (Y y) ∧ |mvfderiv J u y (Y y) - 1| ≤ 92354 * ε ∧
        Real.sqrt (g.inner y (Y y - gradFun g u y) (Y y - gradFun g u y)) ≤ 184712 * ε := by
  let : FiniteDimensional ℝ E := FiniteDimensional.of_finrank_pos (by
    rw [show Module.finrank ℝ E = 2 + 1 from Fact.out]
    norm_num)
  let : SigmaCompactSpace O := isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen ((𝓡 2).prod 𝓘(ℝ)) O.isOpen)
  have hrange : range (Φ : O → V) = univ := Φ.surjective.range_eq
  let : SigmaCompactSpace V := isSigmaCompact_univ_iff.mp
    (hrange ▸ isSigmaCompact_range Φ.continuous)
  let uV : V → ℝ := fun y ↦ (Real.sqrt Q)⁻¹ * (Φ.symm y : Metric.sphere (0 : E) 1 × ℝ).2
  have huV : ContMDiff J 𝓘(ℝ) ∞ uV :=
    contMDiff_const.mul ((contMDiff_snd.comp contMDiff_subtype_val).comp Φ.symm.contMDiff)
  obtain ⟨ν₀, Y₀, hν₀, hY₀, hprop⟩ :=
    exists_smooth_least_ricci_field_close_to_gradient_from_neck_chart
      O (g.restrictOpen V) Φ Q hQ hU ε hε hsmall
  let ν : M → ℝ := Subtype.val.extend ν₀ (fun _ ↦ 0)
  let Y := extendOpenTangentField V Y₀
  have hA : IsOpen (Φ '' U) := Φ.toHomeomorph.isOpenMap _ hU
  have hu : ContMDiffOn J 𝓘(ℝ) ∞ (Subtype.val.extend uV (fun _ : M ↦ (0 : ℝ))) V := by
    have h := contMDiffOn_extend_from_open V uV (fun _ : M ↦ (0 : ℝ)) isOpen_univ huV.contMDiffOn
    have hi : (Subtype.val : V → M) '' (univ : Set V) = (V : Set M) := by
      ext x
      simp
    rwa [hi] at h
  refine ⟨ν, Y, hu, contMDiffOn_extend_from_open V ν₀ _ hA hν₀,
    contMDiffOn_extendOpenTangentField V Y₀ hA hY₀, ?_⟩
  rintro y ⟨x, hx, rfl⟩
  have hνeq : ν (x : M) = ν₀ x := Subtype.val_injective.extend_apply _ _ x
  have hYeq : Y (x : M) = mfderiv J J (Subtype.val : V → M) x (Y₀ x) :=
    extendOpenTangentField_apply V Y₀ x
  rw [hνeq, hYeq]
  obtain ⟨hunit, heig, hmin, hbound, hsimple, hpos, hderiv, hgrad⟩ := hprop x hx
  obtain ⟨hn, he, hm, hs⟩ :=
    least_ricci_eigenpair_restrictOpen g V x (ν₀ x) (Y₀ x) hunit heig hmin hsimple
  refine ⟨hn, he, hm, hbound, hs, ?_, ?_, ?_⟩
  · rwa [mvfderiv_extend_from_open V uV _ huV]
  · rwa [mvfderiv_extend_from_open V uV _ huV]
  · have hgrad_eq : gradFun g (Subtype.val.extend uV (fun _ : M ↦ 0)) (x : M) =
        gradFun (g.restrictOpen V) uV x := by
      apply metricFlatLinear_injective g (x : M)
      ext v
      change g.inner (x : M) (gradFun g (Subtype.val.extend uV (fun _ : M ↦ 0)) (x : M)) v =
        (g.restrictOpen V).inner x (gradFun (g.restrictOpen V) uV x) v
      erw [inner_gradFun, inner_gradFun]
      have h := mvfderiv_extend_from_open V uV (fun _ : M ↦ 0) huV x v
      change mfderiv J 𝓘(ℝ) (Subtype.val.extend uV (fun _ : M ↦ 0)) (x : M)
        (mfderiv J J (Subtype.val : V → M) x v) = mfderiv J 𝓘(ℝ) uV x v at h
      erw [mfderiv_subtype_val_apply] at h
      exact h
    rw [hgrad_eq, mfderiv_subtype_val_apply]
    exact hgrad

theorem exists_ambient_least_ricci_field_from_neck_chart
    {E F H M : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fact (Module.finrank ℝ E = 2 + 1)]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [TopologicalSpace H] {J : ModelWithCorners ℝ F H}
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M] [T2Space M]
    [BoundarylessManifold J M]
    (O : TopologicalSpace.Opens (Metric.sphere (0 : E) 1 × ℝ))
    (V : TopologicalSpace.Opens M) (g : SmoothRiemannianMetric J M)
    (Φ : O ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), J⟯ V)
    (Q : ℝ) (hQ : 0 < Q) {U : Set O} (hU : IsOpen U)
    (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
      metricDerivNorm k (Diffeomorph.pullbackMetricCross (scaleMetric Q hQ (g.restrictOpen V)) Φ)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O)
        ((roundCylinderMetric (E := E) (n := 2)).restrictOpen O) x ≤ ε) :
    let uV : V → ℝ := fun y ↦ (Real.sqrt Q)⁻¹ * (Φ.symm y : Metric.sphere (0 : E) 1 × ℝ).2
    let u : M → ℝ := Subtype.val.extend uV (fun _ ↦ 0)
    ∃ (ν : M → ℝ) (Y : ∀ y : M, TangentSpace J y),
      ContMDiffOn J 𝓘(ℝ) ∞ u V ∧
      ContMDiffOn J 𝓘(ℝ) ∞ ν (Subtype.val '' (Φ '' U)) ∧
      ContMDiffOn J J.tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle J M)) (Subtype.val '' (Φ '' U)) ∧
      ∀ y ∈ Subtype.val '' (Φ '' U), g.inner y (Y y) (Y y) = 1 ∧
        ricciSharp g y (Y y) = ν y • Y y ∧
        (∀ z : TangentSpace J y, g.inner y z z = 1 → ν y ≤ ricciTensor g y z z) ∧
        |ν y| ≤ 5772 * Q * ε ∧
        Module.End.eigenspace (ricciSharp g y).toLinearMap (ν y) = Submodule.span ℝ {Y y} ∧
        0 < mvfderiv J u y (Y y) ∧ |mvfderiv J u y (Y y) - 1| ≤ 92354 * ε := by
  obtain ⟨ν, Y, hu, hν, hY, hprop⟩ :=
    exists_ambient_least_ricci_field_close_to_gradient_from_neck_chart
      O V g Φ Q hQ hU ε hε hsmall
  refine ⟨ν, Y, hu, hν, hY, ?_⟩
  intro y hy
  obtain ⟨hn, he, hm, hb, hs, hp, hd, _⟩ := hprop y hy
  exact ⟨hn, he, hm, hb, hs, hp, hd⟩

end DifferentialGeometry.Geometry.Curvature
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/AmbientNeckChartLeastRicci.lean ======

-- ====== begin DifferentialGeometry/Geometry/Neck/Chart.lean ======
section


noncomputable section
open Set Bundle
open scoped Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Operator

namespace DifferentialGeometry.Geometry.Neck

private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) = 2 + 1) := ⟨by simp⟩

variable {F H M : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] (J : ModelWithCorners ℝ F H)
  [TopologicalSpace M] [ChartedSpace H M]

structure cylindricalChart where
  domain : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ)
  target : TopologicalSpace.Opens M
  chart : domain ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), J⟯ target
  scale : ℝ
  scale_pos : 0 < scale

variable {J}

def cylindricalChart.region (C : cylindricalChart J (M := M)) (U : Set C.domain) : Set M :=
  Subtype.val '' (C.chart '' U)

theorem cylindricalChart.isOpen_region (C : cylindricalChart J (M := M))
    {U : Set C.domain} (hU : IsOpen U) : IsOpen (C.region U) :=
  C.target.isOpenEmbedding'.isOpenMap _ (C.chart.toHomeomorph.isOpenMap _ hU)

def cylindricalChart.axial (C : cylindricalChart J (M := M)) : M → ℝ :=
  Subtype.val.extend
    (fun y : C.target ↦ (Real.sqrt C.scale)⁻¹ *
      (C.chart.symm y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ).2)
    (fun _ ↦ 0)

variable [FiniteDimensional ℝ F] [IsManifold J ∞ M] [T2Space M]

def cylindricalChart.metricCloseOn (C : cylindricalChart J (M := M))
    (g : SmoothRiemannianMetric J M) (ε : ℝ) (U : Set C.domain) : Prop :=
  ∀ x ∈ U, ∀ k : ℕ, k ≤ 2 →
    metricDerivNorm k
      (Diffeomorph.pullbackMetricCross (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart)
      ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain)
      ((roundCylinderMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2)).restrictOpen C.domain) x ≤ ε

theorem cylindricalChart.exists_least_ricci_field_close_to_gradient [BoundarylessManifold J M]
    (C : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U : Set C.domain} (hU : IsOpen U) (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : C.metricCloseOn g ε U) :
    ∃ (ν : M → ℝ) (Y : ∀ y : M, TangentSpace J y),
      ContMDiffOn J 𝓘(ℝ) ∞ C.axial C.target ∧
      ContMDiffOn J 𝓘(ℝ) ∞ ν (C.region U) ∧
      ContMDiffOn J J.tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle J M)) (C.region U) ∧
      ∀ y ∈ C.region U, g.inner y (Y y) (Y y) = 1 ∧
        ricciSharp g y (Y y) = ν y • Y y ∧
        (∀ z : TangentSpace J y, g.inner y z z = 1 → ν y ≤ ricciTensor g y z z) ∧
        |ν y| ≤ 5772 * C.scale * ε ∧
        Module.End.eigenspace (ricciSharp g y).toLinearMap (ν y) = Submodule.span ℝ {Y y} ∧
        0 < mvfderiv J C.axial y (Y y) ∧ |mvfderiv J C.axial y (Y y) - 1| ≤ 92354 * ε ∧
        Real.sqrt (g.inner y (Y y - gradFun g C.axial y)
          (Y y - gradFun g C.axial y)) ≤ 184712 * ε :=
  DifferentialGeometry.Geometry.Curvature.exists_ambient_least_ricci_field_close_to_gradient_from_neck_chart
    C.domain C.target g C.chart C.scale C.scale_pos hU ε hε hsmall

theorem cylindricalChart.exists_least_ricci_field [BoundarylessManifold J M]
    (C : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U : Set C.domain} (hU : IsOpen U) (ε : ℝ) (hε : ε < 1 / 200000)
    (hsmall : C.metricCloseOn g ε U) :
    ∃ (ν : M → ℝ) (Y : ∀ y : M, TangentSpace J y),
      ContMDiffOn J 𝓘(ℝ) ∞ C.axial C.target ∧
      ContMDiffOn J 𝓘(ℝ) ∞ ν (C.region U) ∧
      ContMDiffOn J J.tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle J M)) (C.region U) ∧
      ∀ y ∈ C.region U, g.inner y (Y y) (Y y) = 1 ∧
        ricciSharp g y (Y y) = ν y • Y y ∧
        (∀ z : TangentSpace J y, g.inner y z z = 1 → ν y ≤ ricciTensor g y z z) ∧
        |ν y| ≤ 5772 * C.scale * ε ∧
        Module.End.eigenspace (ricciSharp g y).toLinearMap (ν y) = Submodule.span ℝ {Y y} ∧
        0 < mvfderiv J C.axial y (Y y) ∧ |mvfderiv J C.axial y (Y y) - 1| ≤ 92354 * ε := by
  obtain ⟨ν, Y, hu, hν, hY, hprop⟩ := C.exists_least_ricci_field_close_to_gradient g hU ε hε hsmall
  refine ⟨ν, Y, hu, hν, hY, ?_⟩
  intro y hy
  obtain ⟨hn, he, hm, hb, hs, hp, hd, _⟩ := hprop y hy
  exact ⟨hn, he, hm, hb, hs, hp, hd⟩

theorem cylindricalChart.not_mem_region_of_ricci_lower_bound [BoundarylessManifold J M]
    (C : cylindricalChart J (M := M)) (g : SmoothRiemannianMetric J M)
    {U : Set C.domain} {ε κ : ℝ} (hε : ε ≤ 1 / 2)
    (hsmall : C.metricCloseOn g ε U) {x : M}
    (hRic : ∀ v : TangentSpace J x, κ * g.inner x v v ≤ ricciTensor g x v v)
    (hκ : 5772 * C.scale * ε < κ) : x ∉ C.region U := by
  rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩
  let G := Diffeomorph.pullbackMetricCross
    (scaleMetric C.scale C.scale_pos (g.restrictOpen C.target)) C.chart
  obtain ⟨v, hunit, hupper⟩ :=
    exists_unit_ricciTensor_bound_of_small_metric_derivatives_on_restricted_roundCylinder
      C.domain G z hε (hsmall z hz)
  let w := mfderiv ((𝓡 2).prod 𝓘(ℝ)) J C.chart z v
  have hRicEq : ricciTensor G z v v = ricciTensor g (C.chart z).val w w := by
    rw [ricciTensor_pullbackMetricCross, ricciTensor_scaleMetric,
      DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen,
      mfderiv_subtype_val_apply]
  have hunit' : C.scale * g.inner (C.chart z).val w w = 1 := by
    exact hunit
  have hlow := mul_le_mul_of_nonneg_left (hRic w) C.scale_pos.le
  have hmul := mul_le_mul_of_nonneg_left
    ((le_abs_self _).trans hupper) C.scale_pos.le
  rw [hRicEq] at hmul
  have heq : C.scale * (κ * g.inner (C.chart z).val w w) = κ := by
    rw [mul_left_comm, hunit', mul_one]
  rw [heq] at hlow
  exact (not_lt_of_ge ((hlow.trans hmul).trans_eq (by ring))) hκ

end DifferentialGeometry.Geometry.Neck
end
end
-- ====== end DifferentialGeometry/Geometry/Neck/Chart.lean ======
