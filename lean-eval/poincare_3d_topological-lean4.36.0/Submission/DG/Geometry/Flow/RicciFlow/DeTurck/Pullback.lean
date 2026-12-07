-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/Pullback/Evaluation/Derivative.lean, DifferentialGeometry/Geometry/Metric/Pullback/Evaluation/DerivativeDecomposition.lean, DifferentialGeometry/Geometry/Metric/LieDerivative/Naturality.lean, DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Ricci/Naturality.lean, DifferentialGeometry/Geometry/Metric/DeTurck/PullbackEvaluation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DeTurck/Pullback.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Basic
import Submission.DG.Geometry.Metric.Pullback.Basic
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Submission.DG.Tensor.RSTensor.Defs
import Submission.DG.Geometry.Connection.LeviCivita.CovariantDerivative.Pointwise
import Submission.DG.Bundle.VectorField.Pushforward
import Submission.DG.Geometry.Metric.LieDerivative.Cartan
import Mathlib.LinearAlgebra.Trace
import Submission.DG.Geometry.Curvature.CurvatureOperator.Ricci.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.Defs
import Submission.DG.Geometry.Curvature.CurvatureOperator.Sections
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Submission.DG.Geometry.Metric.DeTurck.VectorField
import Submission.DG.Analysis.Parabolic.DeTurckRicci.RHS.Defs
import Submission.DG.Analysis.ODE.TimeDependentFlow.VariationalEquation.VariationalFlow
import Submission.DG.Analysis.ODE.TimeDependentFlow.Regularity.PushforwardSmooth
import Submission.DG.Analysis.ODE.TimeDependentFlow.DiffeomorphismFamily.ManifoldIntegralFlow

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/Pullback/Evaluation/Derivative.lean ======
section


namespace DifferentialGeometry.PDE.RicciFlow.Pullback

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_eq_inner_mfderiv
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w : TangentSpace I x) (s : ℝ) :
    (Diffeomorph.pullbackMetric (g_fam s) (Φ_fam s)).inner x v w
      = (g_fam s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w) := by
  change Diffeomorph.pullbackInner (g_fam s) (Φ_fam s) x v w
      = (g_fam s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w)
  unfold Diffeomorph.pullbackInner
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.precomp_apply]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_funext
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w : TangentSpace I x) :
    (fun s : ℝ => (Diffeomorph.pullbackMetric (g_fam s) (Φ_fam s)).inner x v w)
      = (fun s : ℝ => (g_fam s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w)) := by
  funext s
  exact pullbackMetric_inner_eq_inner_mfderiv g_fam Φ_fam x v w s

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_hasDerivWithinAt_of_eval
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    {s : Set ℝ} {t : ℝ} {G' : ℝ}
    (x : M) (v w : TangentSpace I x)
    (h_eval : HasDerivWithinAt
      (fun u : ℝ => (g_fam u).inner (Φ_fam u x)
        (mfderiv I I (Φ_fam u : M → M) x v)
        (mfderiv I I (Φ_fam u : M → M) x w))
      G' s t) :
    HasDerivWithinAt
      (fun u : ℝ => (Diffeomorph.pullbackMetric (g_fam u) (Φ_fam u)).inner x v w)
      G' s t := by
  refine h_eval.congr ?_ ?_
  · intro u _
    exact (pullbackMetric_inner_eq_inner_mfderiv g_fam Φ_fam x v w u).symm
  · exact (pullbackMetric_inner_eq_inner_mfderiv g_fam Φ_fam x v w t).symm

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_hasDerivWithinAt_to_eval
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    {s : Set ℝ} {t : ℝ} {G' : ℝ}
    (x : M) (v w : TangentSpace I x)
    (h_pullback : HasDerivWithinAt
      (fun u : ℝ => (Diffeomorph.pullbackMetric (g_fam u) (Φ_fam u)).inner x v w)
      G' s t) :
    HasDerivWithinAt
      (fun u : ℝ => (g_fam u).inner (Φ_fam u x)
        (mfderiv I I (Φ_fam u : M → M) x v)
        (mfderiv I I (Φ_fam u : M → M) x w))
      G' s t := by
  refine h_pullback.congr ?_ ?_
  · intro u _
    exact pullbackMetric_inner_eq_inner_mfderiv g_fam Φ_fam x v w u
  · exact pullbackMetric_inner_eq_inner_mfderiv g_fam Φ_fam x v w t

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_hasDerivWithinAt_iff
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    {s : Set ℝ} {t : ℝ} {G' : ℝ}
    (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt
      (fun u : ℝ => (Diffeomorph.pullbackMetric (g_fam u) (Φ_fam u)).inner x v w)
      G' s t
    ↔ HasDerivWithinAt
      (fun u : ℝ => (g_fam u).inner (Φ_fam u x)
        (mfderiv I I (Φ_fam u : M → M) x v)
        (mfderiv I I (Φ_fam u : M → M) x w))
      G' s t :=
  ⟨pullbackMetric_inner_hasDerivWithinAt_to_eval g_fam Φ_fam x v w,
    pullbackMetric_inner_hasDerivWithinAt_of_eval g_fam Φ_fam x v w⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_hasDerivAt_of_eval
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    {t G' : ℝ}
    (x : M) (v w : TangentSpace I x)
    (h_eval : HasDerivAt
      (fun u : ℝ => (g_fam u).inner (Φ_fam u x)
        (mfderiv I I (Φ_fam u : M → M) x v)
        (mfderiv I I (Φ_fam u : M → M) x w))
      G' t) :
    HasDerivAt
      (fun u : ℝ => (Diffeomorph.pullbackMetric (g_fam u) (Φ_fam u)).inner x v w)
      G' t := by
  rw [← hasDerivWithinAt_univ] at h_eval ⊢
  exact pullbackMetric_inner_hasDerivWithinAt_of_eval g_fam Φ_fam x v w h_eval

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_hasDerivAt_to_eval
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    {t G' : ℝ}
    (x : M) (v w : TangentSpace I x)
    (h_pullback : HasDerivAt
      (fun u : ℝ => (Diffeomorph.pullbackMetric (g_fam u) (Φ_fam u)).inner x v w)
      G' t) :
    HasDerivAt
      (fun u : ℝ => (g_fam u).inner (Φ_fam u x)
        (mfderiv I I (Φ_fam u : M → M) x v)
        (mfderiv I I (Φ_fam u : M → M) x w))
      G' t := by
  rw [← hasDerivWithinAt_univ] at h_pullback ⊢
  exact pullbackMetric_inner_hasDerivWithinAt_to_eval g_fam Φ_fam x v w h_pullback

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_hasDerivAt_iff
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    {t G' : ℝ}
    (x : M) (v w : TangentSpace I x) :
    HasDerivAt
      (fun u : ℝ => (Diffeomorph.pullbackMetric (g_fam u) (Φ_fam u)).inner x v w)
      G' t
    ↔ HasDerivAt
      (fun u : ℝ => (g_fam u).inner (Φ_fam u x)
        (mfderiv I I (Φ_fam u : M → M) x v)
        (mfderiv I I (Φ_fam u : M → M) x w))
      G' t :=
  ⟨pullbackMetric_inner_hasDerivAt_to_eval g_fam Φ_fam x v w,
    pullbackMetric_inner_hasDerivAt_of_eval g_fam Φ_fam x v w⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_hasDerivWithinAt_product_rule
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    {s : Set ℝ} {t : ℝ} {G' A' B' : ℝ}
    (x : M) (v w : TangentSpace I x)
    (h_total : HasDerivWithinAt
      (fun u : ℝ => (g_fam u).inner (Φ_fam u x)
        (mfderiv I I (Φ_fam u : M → M) x v)
        (mfderiv I I (Φ_fam u : M → M) x w))
      (G' + A' + B') s t) :
    HasDerivWithinAt
      (fun u : ℝ => (Diffeomorph.pullbackMetric (g_fam u) (Φ_fam u)).inner x v w)
      (G' + A' + B') s t :=
  pullbackMetric_inner_hasDerivWithinAt_of_eval g_fam Φ_fam x v w h_total

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem pullbackMetric_inner_hasDerivWithinAt_sum
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    {s : Set ℝ} {t : ℝ} {G' L' : ℝ}
    (x : M) (v w : TangentSpace I x)
    (h_total : HasDerivWithinAt
      (fun u : ℝ => (g_fam u).inner (Φ_fam u x)
        (mfderiv I I (Φ_fam u : M → M) x v)
        (mfderiv I I (Φ_fam u : M → M) x w))
      (G' + L') s t) :
    HasDerivWithinAt
      (fun u : ℝ => (Diffeomorph.pullbackMetric (g_fam u) (Φ_fam u)).inner x v w)
      (G' + L') s t :=
  pullbackMetric_inner_hasDerivWithinAt_of_eval g_fam Φ_fam x v w h_total

end DifferentialGeometry.PDE.RicciFlow.Pullback
end
-- ====== end DifferentialGeometry/Geometry/Metric/Pullback/Evaluation/Derivative.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/Pullback/Evaluation/DerivativeDecomposition.lean ======
section


namespace DifferentialGeometry.PDE.RicciFlow.Pullback

open Bundle
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
theorem mfderiv_time_derivative_along_flow
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v : TangentSpace I x)
    {V : ℝ → TangentSpace I (Φ_fam t x)}
    {V' : TangentSpace I (Φ_fam t x)}
    (h_eq : V =ᶠ[nhds t] fun s => mfderiv I I (Φ_fam s : M → M) x v)
    (h_deriv : HasDerivAt V V' t) :
    HasDerivAt (fun s => mfderiv I I (Φ_fam s : M → M) x v) V' t :=
  h_deriv.congr_of_eventuallyEq h_eq.symm

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem pullback_metric_derivative_decomposition
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (G' : ℝ)
    (h_G : HasDerivAt
      (fun s : ℝ => (g_fam s).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w))
      G' t)
    (A' : ℝ)
    (h_A : HasDerivAt
      (fun s : ℝ => (g_fam t).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w))
      A' t)
    (B' : ℝ)
    (h_B : HasDerivAt
      (fun s : ℝ => (g_fam t).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam s : M → M) x w))
      B' t)
    (h_total_eval : HasDerivAt
      (fun s : ℝ => (g_fam s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (G' + A' + B') t) :
    HasDerivAt
      (fun s : ℝ => (Diffeomorph.pullbackMetric (g_fam s) (Φ_fam s)).inner x v w)
      (G' + A' + B') t := by
  let _ := h_G; let _ := h_A; let _ := h_B
  exact pullbackMetric_inner_hasDerivAt_of_eval g_fam Φ_fam x v w h_total_eval

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem combine_pullback_derivative_pieces
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (G' L' : ℝ)
    (h_chain_eval : HasDerivAt
      (fun s : ℝ => (g_fam s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (G' + L') t) :
    HasDerivAt
      (fun s : ℝ => (Diffeomorph.pullbackMetric (g_fam s) (Φ_fam s)).inner x v w)
      (G' + L') t :=
  pullbackMetric_inner_hasDerivAt_of_eval g_fam Φ_fam x v w h_chain_eval

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem pullback_time_derivative_chain_rule
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (G' L' : ℝ)
    (h_chain_eval : HasDerivAt
      (fun s : ℝ => (g_fam s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (G' + L') t) :
    HasDerivAt
      (fun s : ℝ => (Diffeomorph.pullbackMetric (g_fam s) (Φ_fam s)).inner x v w)
      (G' + L') t :=
  combine_pullback_derivative_pieces g_fam Φ_fam t x v w G' L' h_chain_eval

end DifferentialGeometry.PDE.RicciFlow.Pullback
end
-- ====== end DifferentialGeometry/Geometry/Metric/Pullback/Evaluation/DerivativeDecomposition.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/LieDerivative/Naturality.lean ======
section

open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.PDE.RicciFlow.Pullback

open Bundle
open scoped Manifold ContDiff

open DifferentialGeometry.PDE.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem lie_derivative_metric_pullback_natural_under_diffeomorphism_pointwise
    (g : SmoothRiemannianMetric I M)
    (Φ : M ≃ₘ⟮I, I⟯ M)
    (Y : ∀ x : M, TangentSpace I x)
    (hY_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x (Y x)))
    (hPush_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun x : M => TotalSpace.mk' E (E := TangentSpace I) x
        (Diffeomorph.pushforward Φ Y x)))
    (x : M) (v w : TangentSpace I x) :
    lieDerivMetric (I := I) (Diffeomorph.pullbackMetric g Φ)
        ⟨Y, hY_smooth⟩ x v w
      = lieDerivMetric (I := I) g
          ⟨Diffeomorph.pushforward Φ Y, hPush_smooth⟩ (Φ x)
            (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  rw [cartan_formula_for_lie_deriv_metric (I := I)
    (Diffeomorph.pullbackMetric g Φ) ⟨Y, hY_smooth⟩ x v w]
  rw [cartan_formula_for_lie_deriv_metric (I := I) g
    ⟨Diffeomorph.pushforward Φ Y, hPush_smooth⟩ (Φ x)
    (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w)]
  change (Diffeomorph.pullbackMetric g Φ).inner x
        ((LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) Y x v) w
      + (Diffeomorph.pullbackMetric g Φ).inner x v
        ((LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) Y x w)
    = g.inner (Φ x) ((LeviCivita (I := I) g)
        (Diffeomorph.pushforward Φ Y) (Φ x) (mfderiv I I (⇑Φ) x v))
        (mfderiv I I (⇑Φ) x w)
      + g.inner (Φ x) (mfderiv I I (⇑Φ) x v) ((LeviCivita (I := I) g)
        (Diffeomorph.pushforward Φ Y) (Φ x) (mfderiv I I (⇑Φ) x w))
  rw [Diffeomorph.pullbackMetric_inner (I := I) g Φ x
        ((LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) Y x v) w,
      Diffeomorph.pullbackMetric_inner (I := I) g Φ x v
        ((LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) Y x w)]
  have hinfty : (∞ : WithTop ℕ∞) ≠ 0 := by decide
  have hY_mdiff : MDifferentiableAt I I.tangent
      (fun y : M => (TotalSpace.mk' E y (Y y) : TangentBundle I M)) x :=
    (hY_smooth x).mdifferentiableAt hinfty
  rw [LeviCivita_covariantDerivative_pullback_pointwise (I := I) g Φ v
    hY_mdiff,
      LeviCivita_covariantDerivative_pullback_pointwise (I := I) g Φ w
        hY_mdiff]

end DifferentialGeometry.PDE.RicciFlow.Pullback
end
-- ====== end DifferentialGeometry/Geometry/Metric/LieDerivative/Naturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Ricci/Naturality.lean ======
section


open DifferentialGeometry.Geometry.Curvature


open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Geometry.Curvature

open Bundle
open scoped Manifold ContDiff

open VectorField

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

private lemma infty_ne_zero_ricci : (∞ : WithTop ℕ∞) ≠ 0 := by decide

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma pushforward_eval_at_image
    (Φ : M ≃ₘ⟮I, I⟯ M) (Y : ∀ x : M, TangentSpace I x) (x : M) :
    Diffeomorph.pushforward Φ Y (Φ x) = mfderiv I I (⇑Φ) x (Y x) := by
  change (Φ.apply_symm_apply (Φ x)) ▸
    (mfderiv I I (⇑Φ) (Φ.symm (Φ x))) (Y (Φ.symm (Φ x))) = mfderiv I I (⇑Φ) x (Y x)
  have hbase : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
  refine eq_of_heq ?_
  refine (eqRec_heq (φ := fun z => TangentSpace I z)
    (Φ.apply_symm_apply (Φ x))
    ((mfderiv I I (⇑Φ) (Φ.symm (Φ x))) (Y (Φ.symm (Φ x))))).trans ?_
  rw [hbase]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
private lemma pushforward_eval
    (Φ : M ≃ₘ⟮I, I⟯ M) (Y : ∀ x : M, TangentSpace I x) (b : M) :
    Diffeomorph.pushforward Φ Y b = mfderiv I I (⇑Φ) (Φ.symm b) (Y (Φ.symm b)) := by
  conv_lhs => rw [show b = Φ (Φ.symm b) from (Φ.apply_symm_apply b).symm]
  exact pushforward_eval_at_image (I := I) Φ Y (Φ.symm b)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma mfderiv_symm_compose
    (Φ : M ≃ₘ⟮I, I⟯ M) (x : M) (v : TangentSpace I x) :
    mfderiv I I (⇑Φ.symm) (Φ x) (mfderiv I I (⇑Φ) x v) = v := by
  have hΦ : MDifferentiableAt I I (⇑Φ) x := Φ.mdifferentiable infty_ne_zero_ricci x
  have hΦsymm : MDifferentiableAt I I (⇑Φ.symm) (Φ x) :=
    Φ.symm.mdifferentiable infty_ne_zero_ricci (Φ x)
  have hcomp : (⇑Φ.symm) ∘ (⇑Φ) = (id : M → M) := by
    funext z; exact Φ.symm_apply_apply z
  have hchain := mfderiv_comp x hΦsymm hΦ
  rw [hcomp, mfderiv_id] at hchain
  have := congrArg (fun f : TangentSpace I x →L[ℝ] TangentSpace I x => f v) hchain.symm
  change ((mfderiv I I (⇑Φ.symm) (Φ x)).comp (mfderiv I I (⇑Φ) x)) v = v
  exact this

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [SigmaCompactSpace M]
    [T2Space M] [BoundarylessManifold I M] in
private lemma mfderiv_compose_symm
    (Φ : M ≃ₘ⟮I, I⟯ M) (x : M) (w : TangentSpace I (Φ x)) :
    mfderiv I I (⇑Φ) x (mfderiv I I (⇑Φ.symm) (Φ x) w) = w := by
  have hΦsymm : MDifferentiableAt I I (⇑Φ.symm) (Φ x) :=
    Φ.symm.mdifferentiable infty_ne_zero_ricci (Φ x)
  have hΦ : MDifferentiableAt I I (⇑Φ) (Φ.symm (Φ x)) := by
    have : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
    rw [this]; exact Φ.mdifferentiable infty_ne_zero_ricci x
  have hcomp : (⇑Φ) ∘ (⇑Φ.symm) = (id : M → M) := by
    funext z; exact Φ.apply_symm_apply z
  have hchain := mfderiv_comp (Φ x) hΦ hΦsymm
  rw [hcomp, mfderiv_id] at hchain
  have hsym : Φ.symm (Φ x) = x := Φ.symm_apply_apply x
  have hΦatx : mfderiv I I (⇑Φ) (Φ.symm (Φ x)) = mfderiv I I (⇑Φ) x := by congr 1
  rw [hΦatx] at hchain
  have := congrArg (fun f : TangentSpace I (Φ x) →L[ℝ] TangentSpace I (Φ x) => f w) hchain.symm
  change ((mfderiv I I (⇑Φ) x).comp (mfderiv I I (⇑Φ.symm) (Φ x))) w = w
  exact this


omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma pushforward_covApply_eq
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {Y Z : ∀ x : M, TangentSpace I x}
    (_hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) :
    Diffeomorph.pushforward Φ
        (covApply (LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) Y Z)
      = covApply (LeviCivita (I := I) g) (Diffeomorph.pushforward Φ Y)
          (Diffeomorph.pushforward Φ Z) := by
  funext b
  let y := Φ.symm b
  have hb : Φ y = b := Φ.apply_symm_apply b
  have hLHS_eval : Diffeomorph.pushforward Φ
        (covApply (LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) Y Z) b
      = mfderiv I I (⇑Φ) y
          ((LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)).toFun Z y (Y y)) :=
    pushforward_eval (I := I) Φ _ b
  have hRHS_pf_Y : Diffeomorph.pushforward Φ Y b = mfderiv I I (⇑Φ) y (Y y) :=
    pushforward_eval (I := I) Φ Y b
  change Diffeomorph.pushforward Φ
        (covApply (LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) Y Z) b
    = (LeviCivita (I := I) g).toFun (Diffeomorph.pushforward Φ Z) b
        (Diffeomorph.pushforward Φ Y b)
  rw [hLHS_eval, hRHS_pf_Y]
  have hZ_at : MDifferentiableAt I I.tangent (T% Z) y :=
    (hZ y).mdifferentiableAt (by simp)
  have hchain := LeviCivita_covariantDerivative_pullback_pointwise (I := I) g Φ
    (Y y) hZ_at
  rw [hchain, hb]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma riemannSec_pullback_pointwise
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    {X Y Z : ∀ x : M, TangentSpace I x} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y))
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z)) :
    mfderiv I I (⇑Φ) x
        (riemannSec (LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) X Y Z x)
      = riemannSec (LeviCivita (I := I) g)
          (Diffeomorph.pushforward Φ X) (Diffeomorph.pushforward Φ Y)
            (Diffeomorph.pushforward Φ Z) (Φ x) := by
  set cov₁ := LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ) with hcov₁_def
  set cov₂ := LeviCivita (I := I) g with hcov₂_def
  set X' := Diffeomorph.pushforward Φ X with hX'_def
  set Y' := Diffeomorph.pushforward Φ Y with hY'_def
  set Z' := Diffeomorph.pushforward Φ Z with hZ'_def
  rw [riemannSec_def, riemannSec_def]
  rw [ContinuousLinearMap.map_sub, ContinuousLinearMap.map_sub]
  have hcovYZ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply cov₁ Y Z)) := by
    have hZ_le : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% Z) := by simpa using hZ
    intro x'
    exact (covApply_contMDiffOn (cov := cov₁) hY hZ_le).contMDiffAt (Filter.univ_mem)
  have hcovYZ_at : MDifferentiableAt I I.tangent (T% (covApply cov₁ Y Z)) x :=
    (hcovYZ_smooth x).mdifferentiableAt (by simp)
  have hterm1 : mfderiv I I (⇑Φ) x (cov₁.toFun (covApply cov₁ Y Z) x (X x))
      = cov₂.toFun (Diffeomorph.pushforward Φ (covApply cov₁ Y Z)) (Φ x)
          (mfderiv I I (⇑Φ) x (X x)) :=
    LeviCivita_covariantDerivative_pullback_pointwise (I := I) g Φ (X x)
      hcovYZ_at
  have hcovXZ_smooth : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (covApply cov₁ X Z)) := by
    have hZ_le : ContMDiff I (I.prod 𝓘(ℝ, E)) ((∞ : WithTop ℕ∞) + 1) (T% Z) := by simpa using hZ
    intro x'
    exact (covApply_contMDiffOn (cov := cov₁) hX hZ_le).contMDiffAt (Filter.univ_mem)
  have hcovXZ_at : MDifferentiableAt I I.tangent (T% (covApply cov₁ X Z)) x :=
    (hcovXZ_smooth x).mdifferentiableAt (by simp)
  have hterm2 : mfderiv I I (⇑Φ) x (cov₁.toFun (covApply cov₁ X Z) x (Y x))
      = cov₂.toFun (Diffeomorph.pushforward Φ (covApply cov₁ X Z)) (Φ x)
          (mfderiv I I (⇑Φ) x (Y x)) :=
    LeviCivita_covariantDerivative_pullback_pointwise (I := I) g Φ (Y x)
      hcovXZ_at
  have hZ_at : MDifferentiableAt I I.tangent (T% Z) x :=
    (hZ x).mdifferentiableAt (by simp)
  have hterm3 : mfderiv I I (⇑Φ) x (cov₁.toFun Z x (mlieBracket I X Y x))
      = cov₂.toFun Z' (Φ x) (mfderiv I I (⇑Φ) x (mlieBracket I X Y x)) := by
    have h := LeviCivita_covariantDerivative_pullback_pointwise (I := I) g Φ
      (mlieBracket I X Y x) hZ_at
    exact h
  rw [hterm1, hterm2, hterm3]
  have hcovYZ_eq := pushforward_covApply_eq (I := I) g Φ hY hZ
  have hcovXZ_eq := pushforward_covApply_eq (I := I) g Φ hX hZ
  have hX_eval : mfderiv I I (⇑Φ) x (X x) = X' (Φ x) := by
    rw [hX'_def]; exact (pushforward_eval_at_image (I := I) Φ X x).symm
  have hY_eval : mfderiv I I (⇑Φ) x (Y x) = Y' (Φ x) := by
    rw [hY'_def]; exact (pushforward_eval_at_image (I := I) Φ Y x).symm
  have hX_at : MDifferentiableAt I I.tangent (T% X) (Φ.symm (Φ x)) := by
    rw [Φ.symm_apply_apply]
    exact (hX x).mdifferentiableAt (by simp)
  have hY_at : MDifferentiableAt I I.tangent (T% Y) (Φ.symm (Φ x)) := by
    rw [Φ.symm_apply_apply]
    exact (hY x).mdifferentiableAt (by simp)
  have hbracket_pf : Diffeomorph.pushforward Φ (mlieBracket I X Y) (Φ x)
      = mfderiv I I (⇑Φ) x (mlieBracket I X Y x) :=
    pushforward_eval_at_image (I := I) Φ (mlieBracket I X Y) x
  have hbracket_nat :
      mlieBracket I X' Y' (Φ x) = Diffeomorph.pushforward Φ (mlieBracket I X Y) (Φ x) := by
    rw [hX'_def, hY'_def]
    exact Diffeomorph.pushforward_mlieBracket (I := I) Φ X Y (Φ x) hX_at hY_at
  have hbracket_eq : mfderiv I I (⇑Φ) x (mlieBracket I X Y x) = mlieBracket I X' Y' (Φ x) := by
    rw [← hbracket_pf, hbracket_nat]
  rw [hcovYZ_eq, hcovXZ_eq, hX_eval, hY_eval, hbracket_eq]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma riemannOp_pullback_pointwise
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w u : TangentSpace I x) :
    mfderiv I I (⇑Φ) x
        (riemannOp (LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) x u v w)
      = riemannOp (LeviCivita (I := I) g) (Φ x)
          (mfderiv I I (⇑Φ) x u)
          (mfderiv I I (⇑Φ) x v)
          (mfderiv I I (⇑Φ) x w) := by
  classical
  set U := smoothExtensionTangent (I := I) x u
  set V := smoothExtensionTangent (I := I) x v
  set W := smoothExtensionTangent (I := I) x w
  have hU : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% U) := smoothExtensionTangent_contMDiff x u
  have hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V) := smoothExtensionTangent_contMDiff x v
  have hW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% W) := smoothExtensionTangent_contMDiff x w
  have hU_eq : U x = u := smoothExtensionTangent_eq x u
  have hV_eq : V x = v := smoothExtensionTangent_eq x v
  have hW_eq : W x = w := smoothExtensionTangent_eq x w
  rw [show u = U x from hU_eq.symm, show v = V x from hV_eq.symm, show w = W x from hW_eq.symm]
  rw [riemannOp_apply_smooth (cov := LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ))
        hU hV hW]
  rw [riemannSec_pullback_pointwise (I := I) g Φ hU hV hW]
  have hPushU : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (Diffeomorph.pushforward Φ U)) :=
    Diffeomorph.pushforward_contMDiff (I := I) Φ hU
  have hPushV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (Diffeomorph.pushforward Φ V)) :=
    Diffeomorph.pushforward_contMDiff (I := I) Φ hV
  have hPushW : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (Diffeomorph.pushforward Φ W)) :=
    Diffeomorph.pushforward_contMDiff (I := I) Φ hW
  rw [← riemannOp_apply_smooth (cov := LeviCivita (I := I) g) hPushU hPushV hPushW]
  rw [pushforward_eval_at_image (I := I) Φ U x,
      pushforward_eval_at_image (I := I) Φ V x,
      pushforward_eval_at_image (I := I) Φ W x]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma ricciEndo_conjugation
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w : TangentSpace I x) :
    ricciEndo (I := I) (Diffeomorph.pullbackMetric g Φ) x v w
      = ((mfderiv I I (⇑Φ.symm) (Φ x)).toLinearMap.comp
            ((ricciEndo (I := I) g (Φ x)
                (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w)).comp
              (mfderiv I I (⇑Φ) x).toLinearMap)) := by
  apply LinearMap.ext
  intro Z
  change riemannOp (LeviCivita (I := I) (Diffeomorph.pullbackMetric g Φ)) x Z v w
    = mfderiv I I (⇑Φ.symm) (Φ x)
        (riemannOp (LeviCivita (I := I) g) (Φ x)
          (mfderiv I I (⇑Φ) x Z)
          (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w))
  rw [← riemannOp_pullback_pointwise (I := I) g Φ x v w Z]
  rw [mfderiv_symm_compose (I := I) Φ x]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem ricciTensor_pullback
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (x : M) (v w : TangentSpace I x) :
    ricciTensor (I := I) (Diffeomorph.pullbackMetric g Φ) x v w
      = ricciTensor (I := I) g (Φ x) (mfderiv I I Φ x v) (mfderiv I I Φ x w) := by
  classical
  rw [ricciTensor_apply (I := I) (Diffeomorph.pullbackMetric g Φ) x v w,
      ricciTensor_apply (I := I) g (Φ x) (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w)]
  rw [ricciEndo_conjugation (I := I) g Φ x v w]
  set e : TangentSpace I x ≃L[ℝ] TangentSpace I (Φ x) :=
    Diffeomorph.mfderivToContinuousLinearEquiv (I := I) Φ infty_ne_zero_ricci x with he_def
  have he_coe : (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) = mfderiv I I (⇑Φ) x :=
    Diffeomorph.mfderivToContinuousLinearEquiv_coe (Φ := Φ) (x := x) infty_ne_zero_ricci
  have hsymm_coe : (e.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x)
      = mfderiv I I (⇑Φ.symm) (Φ x) := by
    apply ContinuousLinearMap.ext
    intro y
    have h2 : mfderiv I I (⇑Φ) x (mfderiv I I (⇑Φ.symm) (Φ x) y) = y :=
      mfderiv_compose_symm (I := I) Φ x y
    have hee : (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) (e.symm y) = y := e.right_inv y
    have h1' : mfderiv I I (⇑Φ) x (e.symm y) = y := by
      rw [← he_coe]; exact hee
    have hinj : Function.Injective (mfderiv I I (⇑Φ) x) := by
      intro a₁ a₂ h
      have h' : (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) a₁
          = (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)) a₂ := by rw [he_coe]; exact h
      exact e.injective h'
    exact hinj (h1'.trans h2.symm)
  set F := ricciEndo (I := I) g (Φ x) (mfderiv I I (⇑Φ) x v) (mfderiv I I (⇑Φ) x w) with hF_def
  have hreplace_outer : ((mfderiv I I (⇑Φ.symm) (Φ x)).toLinearMap.comp
        (F.comp (mfderiv I I (⇑Φ) x).toLinearMap)) =
      ((e.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x).toLinearMap.comp
        (F.comp (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)).toLinearMap)) := by
    have h1 : ((e.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x).toLinearMap :
        TangentSpace I (Φ x) →ₗ[ℝ] TangentSpace I x) =
        (mfderiv I I (⇑Φ.symm) (Φ x)).toLinearMap := by rw [hsymm_coe]
    have h2 : ((e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)).toLinearMap :
        TangentSpace I x →ₗ[ℝ] TangentSpace I (Φ x)) =
        (mfderiv I I (⇑Φ) x).toLinearMap := by rw [he_coe]
    exact congrArg₂
      (fun (Lout : TangentSpace I (Φ x) →ₗ[ℝ] TangentSpace I x)
          (Lin : TangentSpace I x →ₗ[ℝ] TangentSpace I (Φ x)) =>
        Lout.comp (F.comp Lin)) h1.symm h2.symm
  rw [hreplace_outer]
  have hconj : (e.toLinearEquiv.symm.conj F :
      TangentSpace I x →ₗ[ℝ] TangentSpace I x) =
      ((e.symm : TangentSpace I (Φ x) →L[ℝ] TangentSpace I x).toLinearMap.comp
        (F.comp (e : TangentSpace I x →L[ℝ] TangentSpace I (Φ x)).toLinearMap)) := by
    rw [LinearEquiv.conj_apply]
    rfl
  rw [← hconj]
  exact LinearMap.trace_conj' F e.toLinearEquiv.symm

end DifferentialGeometry.Geometry.Curvature
end
-- ====== end DifferentialGeometry/Geometry/Curvature/CurvatureOperator/Ricci/Naturality.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/DeTurck/PullbackEvaluation.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow
namespace Pullback

open Bundle
open scoped Manifold Topology ContDiff

open DifferentialGeometry.PDE.DeTurck

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hasDerivAt_deTurck_pullback_eval_form
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (g_bg : SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (Lpush : ℝ)
    (h_DT_PDE : HasDerivAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w))
      ((-2 : ℝ) *
          ricciTensor (I := I) (g_DT t) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)
        + lieDerivMetric (I := I) (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg)
            (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)) t)
    (h_pushforward_total : HasDerivAt
      (fun s : ℝ => (g_DT t).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      Lpush t)
    (h_cartan_cancellation :
      Lpush = - lieDerivMetric (I := I) (g_DT t)
        (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w))
    (h_total_eval : HasDerivAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (((-2 : ℝ) *
            ricciTensor (I := I) (g_DT t) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w)
          + lieDerivMetric (I := I) (g_DT t) (deTurckVF (I := I) (g_DT t) g_bg)
              (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w))
        + Lpush) t) :
    HasDerivAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      ((-2 : ℝ) *
        ricciTensor (I := I) (Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w) t := by
  let _ := h_DT_PDE; let _ := h_pushforward_total
  set L : ℝ := lieDerivMetric (I := I) (g_DT t)
      (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w) with hL_def
  set R_DT : ℝ := ricciTensor (I := I) (g_DT t) (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w) with hR_DT_def
  set R_fam : ℝ := ricciTensor (I := I)
      (Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w with hR_fam_def
  have h_cancel :
      (((-2 : ℝ) * R_DT + L) + Lpush) = (-2 : ℝ) * R_DT := by
    rw [h_cartan_cancellation]
    ring
  have h_ric_nat : R_DT = R_fam := by
    rw [hR_fam_def, hR_DT_def]
    exact (DifferentialGeometry.Geometry.Curvature.ricciTensor_pullback (I := I) (g_DT t) (Φ_fam t) x v
      w).symm
  have h_value :
      (((-2 : ℝ) * R_DT + L) + Lpush) = (-2 : ℝ) * R_fam := by
    rw [h_cancel, h_ric_nat]
  have h_total_eval' :
      HasDerivAt
        (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w))
        ((-2 : ℝ) * R_fam) t := by
    convert h_total_eval using 1
    exact h_value.symm
  exact h_total_eval'

end Pullback
end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/DeTurck/PullbackEvaluation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DeTurck/Pullback.lean ======
section

open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.Geometry.Curvature

noncomputable section

namespace DifferentialGeometry
namespace PDE
namespace RicciFlow

open Bundle Set
open scoped Manifold Topology ContDiff

open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.PDE.RicciFlow.Pullback

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurck_metric_slot_hasDerivWithinAt
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (hDT_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_DT s).inner x v w)
        (deTurckRicciRHS (I := I) g_bg (g_DT t) x v w) (Set.Ici 0) t)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) T) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam t : M → M) x v)
        (mfderiv I I (Φ_fam t : M → M) x w))
      ((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)
        + lieDerivMetric (I := I) (g_DT t)
            (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t := by
  have h := hDT_deriv t ht (Φ_fam t x)
    (mfderiv I I (Φ_fam t : M → M) x v) (mfderiv I I (Φ_fam t : M → M) x w)
  rwa [deTurckRicciRHS_apply] at h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurck_pushforward_slot_hasDerivWithinAt
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (hv_raw : RawVariationalIdentity (I := I) (g_DT t)
      (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v)
    (hw_raw : RawVariationalIdentity (I := I) (g_DT t)
      (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x w) :
    HasDerivWithinAt
      (fun s : ℝ => (g_DT t).inner (Φ_fam t x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (- lieDerivMetric (I := I) (g_DT t)
          (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
          (mfderiv I I (Φ_fam t : M → M) x v)
          (mfderiv I I (Φ_fam t : M → M) x w)) (Set.Ici 0) t :=
  (hasDerivAt_metric_inner_of_rawVariationalIdentity (I := I) (g_DT t)
    (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v w hv_raw hw_raw).hasDerivWithinAt

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem deTurck_pullback_eval_value_hasDerivWithinAt
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (t : ℝ) (x : M) (v w : TangentSpace I x)
    (h_total_eval : HasDerivWithinAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      (((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
            (mfderiv I I (Φ_fam t : M → M) x v)
            (mfderiv I I (Φ_fam t : M → M) x w)
          + lieDerivMetric (I := I) (g_DT t)
              (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w))
        + (- lieDerivMetric (I := I) (g_DT t)
              (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w))) (Set.Ici 0) t) :
    HasDerivWithinAt
      (fun s : ℝ => (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w)
      ((-2 : ℝ) * ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w) (Set.Ici 0) t := by
  set L : ℝ := lieDerivMetric (I := I) (g_DT t)
      (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w) with hL_def
  set R_DT : ℝ := ricciTensor (I := I) (g_DT t) (Φ_fam t x)
      (mfderiv I I (Φ_fam t : M → M) x v)
      (mfderiv I I (Φ_fam t : M → M) x w) with hR_DT_def
  set R_fam : ℝ := ricciTensor (I := I)
      (Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w with hR_fam_def
  have h_cancel : (((-2 : ℝ) * R_DT + L) + (-L)) = (-2 : ℝ) * R_DT := by ring
  have h_ric_nat : R_DT = R_fam := by
    rw [hR_fam_def, hR_DT_def]
    exact (DifferentialGeometry.Geometry.Curvature.ricciTensor_pullback (I := I) (g_DT t) (Φ_fam t) x v
      w).symm
  have h_value : (((-2 : ℝ) * R_DT + L) + (-L)) = (-2 : ℝ) * R_fam := by
    rw [h_cancel, h_ric_nat]
  have h_eval' : HasDerivWithinAt
      (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
        (mfderiv I I (Φ_fam s : M → M) x v)
        (mfderiv I I (Φ_fam s : M → M) x w))
      ((-2 : ℝ) * R_fam) (Set.Ici 0) t := by
    convert h_total_eval using 1
    exact h_value.symm
  exact pullbackMetric_inner_hasDerivWithinAt_of_eval (I := I) g_DT Φ_fam x v w h_eval'

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem hamilton_deturck_pullback_solves_ricci_flow
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (hDT_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_DT s).inner x v w)
        (deTurckRicciRHS (I := I) g_bg (g_DT t) x v w) (Set.Ici 0) t)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hv_raw : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      RawVariationalIdentity (I := I) (g_DT t)
        (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v)
    (h_total_eval : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w))
        (((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w)
            + lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))
          + (- lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))) (Set.Ici 0) t)
    (t : ℝ) (ht : t ∈ Set.Ico (0 : ℝ) T) (x : M) (v w : TangentSpace I x) :
    HasDerivWithinAt
      (fun s : ℝ => (Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)).inner x v w)
      ((-2 : ℝ) * ricciTensor (I := I)
        (Diffeomorph.pullbackMetric (g_DT t) (Φ_fam t)) x v w) (Set.Ici 0) t := by
  have _h_metric := deTurck_metric_slot_hasDerivWithinAt (I := I)
    g_bg g_DT T hDT_deriv Φ_fam t ht x v w
  have _h_push := deTurck_pushforward_slot_hasDerivWithinAt (I := I)
    g_bg g_DT Φ_fam t x v w (hv_raw t ht x v) (hv_raw t ht x w)
  exact deTurck_pullback_eval_value_hasDerivWithinAt (I := I)
    g_bg g_DT Φ_fam t x v w (h_total_eval t ht x v w)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem hamiltonDeTurck_pullback_ricciFlow_family
    (g_bg : SmoothRiemannianMetric I M)
    (g_DT : ℝ → SmoothRiemannianMetric I M) (T : ℝ)
    (hDT_deriv : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt (fun s : ℝ => (g_DT s).inner x v w)
        (deTurckRicciRHS (I := I) g_bg (g_DT t) x v w) (Set.Ici 0) t)
    (Φ_fam : ℝ → M ≃ₘ⟮I, I⟯ M)
    (hv_raw : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v : TangentSpace I x,
      RawVariationalIdentity (I := I) (g_DT t)
        (deTurckVF (I := I) (g_DT t) g_bg) Φ_fam t x v)
    (h_total_eval : ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
      HasDerivWithinAt
        (fun s : ℝ => (g_DT s).inner (Φ_fam s x)
          (mfderiv I I (Φ_fam s : M → M) x v)
          (mfderiv I I (Φ_fam s : M → M) x w))
        (((-2 : ℝ) * ricciTensor (I := I) (g_DT t) (Φ_fam t x)
              (mfderiv I I (Φ_fam t : M → M) x v)
              (mfderiv I I (Φ_fam t : M → M) x w)
            + lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))
          + (- lieDerivMetric (I := I) (g_DT t)
                (deTurckVF (I := I) (g_DT t) g_bg) (Φ_fam t x)
                (mfderiv I I (Φ_fam t : M → M) x v)
                (mfderiv I I (Φ_fam t : M → M) x w))) (Set.Ici 0) t) :
    ∃ g_fam : ℝ → SmoothRiemannianMetric I M,
      (∀ s : ℝ, g_fam s = Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s)) ∧
      ∀ t ∈ Set.Ico (0 : ℝ) T, ∀ x : M, ∀ v w : TangentSpace I x,
        HasDerivWithinAt (fun s : ℝ => (g_fam s).inner x v w)
          ((-2 : ℝ) * ricciTensor (I := I) (g_fam t) x v w) (Set.Ici 0) t := by
  refine ⟨fun s => Diffeomorph.pullbackMetric (g_DT s) (Φ_fam s), fun _ => rfl, ?_⟩
  intro t ht x v w
  exact hamilton_deturck_pullback_solves_ricci_flow (I := I)
    g_bg g_DT T hDT_deriv Φ_fam hv_raw h_total_eval t ht x v w

end RicciFlow
end PDE
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DeTurck/Pullback.lean ======
