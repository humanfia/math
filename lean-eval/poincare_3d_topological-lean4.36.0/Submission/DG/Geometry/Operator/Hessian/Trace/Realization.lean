-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Operator/Gradient/Regularity.lean, DifferentialGeometry/Tensor/RSTensor/OutputLowering.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor0S/ConnectionDifference.lean, DifferentialGeometry/Geometry/Connection/TensorNabla/Regularity/TotalNabla0S.lean, DifferentialGeometry/Tensor/Contraction/ProductRules.lean, DifferentialGeometry/Geometry/Coordinates/NablaComponents/TensorRS/RankOneTwo.lean, DifferentialGeometry/Geometry/Connection/RicciIdentity/MixedComponents.lean, DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/CurvatureAction.lean, DifferentialGeometry/Tensor/SlotAlgebra.lean, DifferentialGeometry/Geometry/Connection/RicciIdentity/OneForm/Realization.lean, DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/Realization.lean, DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/Formula.lean, DifferentialGeometry/Geometry/Operator/Hessian/Trace/Realization.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Coordinates.MetricCompatibility.Inverse
import Submission.DG.Geometry.Coordinates.MetricCompatibility.Coordinate
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.InverseMetric
import Submission.DG.Geometry.Connection.LocalFrameRegularity
import Submission.DG.Tensor.RSTensor.Defs
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Basic
import Submission.DG.Tensor.RSTensor.Coordinates.FieldComponents
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame
import Mathlib.Geometry.Manifold.BumpFunction
import Submission.DG.Geometry.Connection.TensorNabla.Iterated.Basic
import Submission.DG.Geometry.Connection.TensorNabla.Regularity.Tensor0S
import Submission.DG.Bundle.Frame
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Abel
import Submission.DG.Geometry.Coordinates.Fields.Tensor
import Submission.DG.Geometry.Coordinates.NablaComponents.TensorRS.Formula
import Submission.DG.Geometry.Coordinates.NablaComponents.TensorRS.Basic
import Submission.DG.Geometry.Coordinates.NablaComponents.TensorRS.ApplyInput
import Submission.DG.Geometry.Coordinates.NablaComponents.TensorRS.ModelBridge
import Submission.DG.Geometry.Operator.Laplacian.Rough
import Submission.DG.Geometry.Curvature.Sections.Connection
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Torsion
import Submission.DG.Geometry.Connection.MetricCompatibility.Defs
import Submission.DG.Geometry.Operator.Scalar.Calculus
import Submission.DG.Geometry.Coordinates.NablaComponents.OneForm.Smoothness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Operator/Gradient/Regularity.lean ======
section


open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped BigOperators Manifold ContDiff Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem gradientFun_coeff_eq_sum
    (g : SmoothRiemannianMetric I M) (f : M -> Real)
    {x₀ y : M} (hy : y ∈ coordinateFrameSet (I := I) x₀)
    (k : CoordinateIdx (𝕜 := Real) E) :
    (coordinateFrameAt_isLocalFrame (I := I) x₀).coeff k y
        (gradientFun (I := I) g f y) =
      ∑ l : CoordinateIdx (𝕜 := Real) E,
        inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
            (extChartAt I x₀ y) *
          mvfderiv (I := I) f y (coordinateFrameAt (I := I) x₀ l y) := by
  classical
  let basis : Module.Basis (CoordinateIdx (𝕜 := Real) E) Real (TangentSpace I y) :=
    (coordinateFrameAt_isLocalFrame (I := I) x₀).toBasisAt hy
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun a b =>
      inverseMetricFlatModelInChartComponent (I := I) g x₀ a b
        (extChartAt I x₀ y)
  have hbasis :
      basis = coordinateFrameAtBasis (I := I) x₀ hy := by
    rfl
  have hinv : MetricInverseInBasis (I := I) g y basis gInv := by
    simpa [basis, hbasis, gInv] using
      gInvBasisAt (I := I) g x₀ (x := y) hy
  rw [(coordinateFrameAt_isLocalFrame (I := I) x₀).coeff_apply_of_mem
    hy (fun z : M => gradientFun (I := I) g f z) k]
  change basis.coord k (gradientFun (I := I) g f y) = _
  rw [coord_eq_sum_inverseMetric_mul_inner (I := I) g y basis gInv hinv k
    (gradientFun (I := I) g f y)]
  apply Finset.sum_congr rfl
  intro l _
  have hbasis_l : basis l = coordinateFrameAt (I := I) x₀ l y := by
    exact (coordinateFrameAt_isLocalFrame (I := I) x₀).toBasisAt_coe hy l
  have hinner :
      g.inner y (gradientFun (I := I) g f y) (basis l) =
        mvfderiv (I := I) f y (basis l) := by
    rw [inner_gradientFun (I := I) g f y (basis l)]
  calc
    gInv k l * g.inner y (basis l) (gradientFun (I := I) g f y)
        = gInv k l * g.inner y (gradientFun (I := I) g f y) (basis l) := by
          rw [g.symm y (basis l) (gradientFun (I := I) g f y)]
    _ = gInv k l * mvfderiv (I := I) f y (basis l) := by
          rw [hinner]
    _ =
          inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
            (extChartAt I x₀ y) *
          mvfderiv (I := I) f y (coordinateFrameAt (I := I) x₀ l y) := by
          rw [hbasis_l]

theorem gradientFun_contMDiffAt
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(Real, Real) ∞ f x₀) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
      (T% fun y : M => gradientFun (I := I) g f y) x₀ := by
  classical
  let frame := coordinateFrameAt_isLocalFrame (I := I) x₀
  refine frame.contMDiffAt_of_coeff_aux ?_ (coordinateFrameSet_open (I := I) x₀)
    (coordinateFrameAt_mem (I := I) x₀)
  intro k
  let rhs : M -> Real := fun y =>
    ∑ l : CoordinateIdx (𝕜 := Real) E,
      inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
          (extChartAt I x₀ y) *
        mvfderiv (I := I) f y (coordinateFrameAt (I := I) x₀ l y)
  have hrhs : ContMDiffAt I 𝓘(Real, Real) ∞ rhs x₀ := by
    refine ContMDiffAt.sum fun l _ => ?_
    have hginv :
        ContMDiffAt I 𝓘(Real, Real) ∞
          (fun y : M =>
            inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
              (extChartAt I x₀ y)) x₀ :=
      gInvComp_contMDiffAt (I := I) g x₀ k l
    have hframe :
        ContMDiffAt I (I.prod 𝓘(Real, E)) ∞
          (fun y : M =>
            (⟨y, coordinateFrameAt (I := I) x₀ l y⟩ :
              TotalSpace E (TangentSpace I : M -> Type _))) x₀ :=
      (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
        (coordinateFrameSet_open (I := I) x₀)
        (coordinateFrameAt_mem (I := I) x₀) l
    have hderiv :
        ContMDiffAt I 𝓘(Real, Real) ∞
          (fun y : M =>
            mvfderiv (I := I) f y (coordinateFrameAt (I := I) x₀ l y)) x₀ :=
      mvfderiv_apply_contMDiffAt_of_section (I := I)
        (f := f) (X := coordinateFrameAt (I := I) x₀ l)
        hf hframe
    exact hginv.mul hderiv
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀)] with y hy
  exact gradientFun_coeff_eq_sum (I := I) g f hy k

theorem gradientFun_contMDiffAt_one
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x₀ : M}
    (hf : ContMDiffAt I 𝓘(Real, Real) 2 f x₀) :
    ContMDiffAt I (I.prod 𝓘(Real, E)) 1
      (T% fun y : M => gradientFun (I := I) g f y) x₀ := by
  classical
  let frameTop := coordinateFrameAt_isLocalFrame (I := I) x₀
  let frame : IsLocalFrameOn I E 1 (coordinateFrameAt (I := I) x₀)
      (coordinateFrameSet (I := I) x₀) := {
    linearIndependent := frameTop.linearIndependent
    generating := frameTop.generating
    contMDiffOn := fun i => (frameTop.contMDiffOn i).of_le (by simp) }
  refine frame.contMDiffAt_of_coeff_aux ?_ (coordinateFrameSet_open (I := I) x₀)
    (coordinateFrameAt_mem (I := I) x₀)
  intro k
  let rhs : M -> Real := fun y =>
    ∑ l : CoordinateIdx (𝕜 := Real) E,
      inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
          (extChartAt I x₀ y) *
        mvfderiv (I := I) f y (coordinateFrameAt (I := I) x₀ l y)
  have hrhs : ContMDiffAt I 𝓘(Real, Real) 1 rhs x₀ := by
    refine ContMDiffAt.sum fun l _ => ?_
    have hginv :
        ContMDiffAt I 𝓘(Real, Real) 1
          (fun y : M =>
            inverseMetricFlatModelInChartComponent (I := I) g x₀ k l
              (extChartAt I x₀ y)) x₀ :=
      (gInvComp_contMDiffAt (I := I) g x₀ k l).of_le (by simp)
    have hframe :
        ContMDiffAt I (I.prod 𝓘(Real, E)) 1
          (fun y : M =>
            (⟨y, coordinateFrameAt (I := I) x₀ l y⟩ :
              TotalSpace E (TangentSpace I : M -> Type _))) x₀ :=
      frame.contMDiffAt (coordinateFrameSet_open (I := I) x₀)
        (coordinateFrameAt_mem (I := I) x₀) l
    have hderiv :
        ContMDiffAt I 𝓘(Real, Real) 1
          (fun y : M =>
            mvfderiv (I := I) f y (coordinateFrameAt (I := I) x₀ l y)) x₀ :=
      mvfderiv_apply_contMDiffAt_of_section_one (I := I)
        (f := f) (X := coordinateFrameAt (I := I) x₀ l)
        hf hframe
    exact hginv.mul hderiv
  refine hrhs.congr_of_eventuallyEq ?_
  filter_upwards [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀)] with y hy
  exact gradientFun_coeff_eq_sum (I := I) g f hy k

theorem gradientFun_smooth
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f) :
    ContMDiff I (I.prod 𝓘(Real, E)) ∞
      (T% fun y : M => gradientFun (I := I) g f y) := by
  intro x₀
  exact gradientFun_contMDiffAt (I := I) g hf.contMDiffAt

theorem gradientFun_mdiffOn
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {U : Set M} (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(Real, Real) ∞ f U)
    {x : M} (hx : x ∈ U) :
    MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x := by
  have hfx : ContMDiffAt I 𝓘(Real, Real) ∞ f x :=
    (hf x hx).contMDiffAt (hU.mem_nhds hx)
  exact
    (gradientFun_contMDiffAt (I := I) g hfx).mdifferentiableAt
      (by simp)

theorem gradientFun_mdiffAt
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} (hf : ContMDiff I 𝓘(Real, Real) ∞ f) (x : M) :
    MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x :=
  (gradientFun_smooth (I := I) g hf).contMDiffAt.mdifferentiableAt (by simp)

theorem laplacian_congr_of_eventuallyEq
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) {f h : M → Real} {x : M}
    (hf : ContMDiffAt I 𝓘(Real, Real) ∞ f x)
    (hh : ContMDiffAt I 𝓘(Real, Real) ∞ h x)
    (heq : f =ᶠ[nhds x] h) :
    laplacian (I := I) cov g f x = laplacian (I := I) cov g h x := by
  have hgrad_eq :
      (fun y : M => gradientFun (I := I) g f y) =ᶠ[nhds x]
        (fun y : M => gradientFun (I := I) g h y) := by
    filter_upwards [heq.eventuallyEq_nhds] with y hy
    have hmf := Filter.EventuallyEq.mfderiv_eq
      (I := I) (I' := 𝓘(Real, Real)) hy
    have hvalue := hy.eq_of_nhds
    unfold gradientFun metricSharp mvfderiv
    rw [hmf, hvalue]
    rfl
  have hgrad_f : MDiffAt
      (T% fun y : M => gradientFun (I := I) g f y) x :=
    (gradientFun_contMDiffAt (I := I) g hf).mdifferentiableAt (by simp)
  have hgrad_h : MDiffAt
      (T% fun y : M => gradientFun (I := I) g h y) x :=
    (gradientFun_contMDiffAt (I := I) g hh).mdifferentiableAt (by simp)
  have hcov :
      cov (fun y : M => gradientFun (I := I) g f y) x =
        cov (fun y : M => gradientFun (I := I) g h y) x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hgrad_f hgrad_h Filter.univ_mem hgrad_eq
  unfold laplacian divergence
  rw [hcov]

theorem laplacian_sub_at_of_contMDiffAt
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    {f h : M → Real} {x : M}
    (hf : ContMDiffAt I 𝓘(Real, Real) ∞ f x)
    (hh : ContMDiffAt I 𝓘(Real, Real) ∞ h x) :
    laplacian (I := I) cov g (fun y : M ↦ f y - h y) x =
      laplacian (I := I) cov g f x - laplacian (I := I) cov g h x := by
  have hf_one : ContMDiffAt I 𝓘(Real, Real) 1 f x :=
    hf.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hh_one : ContMDiffAt I 𝓘(Real, Real) 1 h x :=
    hh.of_le (WithTop.coe_le_coe.mpr (le_top : (1 : ℕ∞) ≤ ⊤))
  have hf_mdiff : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) f y := by
    have hf_near : ∀ᶠ y in nhds x,
        ContMDiffAt I 𝓘(Real, Real) 1 f y :=
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp hf_one
    filter_upwards [hf_near] with y hy
    exact hy.mdifferentiableAt (by decide)
  have hh_mdiff : ∀ᶠ y in nhds x,
      MDifferentiableAt I 𝓘(Real, Real) h y := by
    have hh_near : ∀ᶠ y in nhds x,
        ContMDiffAt I 𝓘(Real, Real) 1 h y :=
      (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by decide)).mp hh_one
    filter_upwards [hh_near] with y hy
    exact hy.mdifferentiableAt (by decide)
  have hgrad_eq :
      (fun y : M ↦ gradientFun (I := I) g (fun z : M ↦ f z - h z) y) =ᶠ[nhds x]
        (fun y : M ↦
          gradientFun (I := I) g f y - gradientFun (I := I) g h y) := by
    filter_upwards [hf_mdiff, hh_mdiff] with y hfy hhy
    exact gradientFun_sub (I := I) g hfy hhy
  have hgrad_f : MDiffAt
      (T% fun y : M ↦ gradientFun (I := I) g f y) x :=
    (gradientFun_contMDiffAt (I := I) g hf).mdifferentiableAt (by simp)
  have hgrad_h : MDiffAt
      (T% fun y : M ↦ gradientFun (I := I) g h y) x :=
    (gradientFun_contMDiffAt (I := I) g hh).mdifferentiableAt (by simp)
  have hgrad_sub : MDiffAt
      (T% fun y : M ↦
        gradientFun (I := I) g f y - gradientFun (I := I) g h y) x :=
    mdifferentiableAt_sub_section hgrad_f hgrad_h
  have hgrad_f_sub_h : MDiffAt
      (T% fun y : M ↦ gradientFun (I := I) g (fun z : M ↦ f z - h z) y) x :=
    (gradientFun_contMDiffAt (I := I) g (hf.sub hh)).mdifferentiableAt (by simp)
  have hcov :
      cov (fun y : M ↦ gradientFun (I := I) g (fun z : M ↦ f z - h z) y) x =
        cov (fun y : M ↦
          gradientFun (I := I) g f y - gradientFun (I := I) g h y) x :=
    cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      hgrad_f_sub_h hgrad_sub Filter.univ_mem hgrad_eq
  calc
    laplacian (I := I) cov g (fun y : M ↦ f y - h y) x =
        divergence (I := I) cov
          (fun y : M ↦
            gradientFun (I := I) g f y - gradientFun (I := I) g h y) x := by
      unfold laplacian divergence
      rw [hcov]
    _ = laplacian (I := I) cov g f x - laplacian (I := I) cov g h x := by
      change divergence (I := I) cov
          ((fun y : M ↦ gradientFun (I := I) g f y) -
            fun y : M ↦ gradientFun (I := I) g h y) x =
        divergence (I := I) cov (gradientFun (I := I) g f) x -
          divergence (I := I) cov (gradientFun (I := I) g h) x
      exact divergence_sub (I := I) cov hgrad_f hgrad_h

theorem grad_comp_mdiffAt
    [VectorBundle Real E (TangentSpace I : M → Type _)]
    (g : SmoothRiemannianMetric I M)
    {φ : Real → Real} {f : M → Real} {x : M}
    (hφ : Differentiable Real φ)
    (hφ' : DifferentiableAt Real (deriv φ) (f x))
    (hf : ∀ᶠ y in 𝓝 x,
      MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : MDiffAt
      (T% fun y : M => gradientFun (I := I) g f y) x) :
    MDiffAt
      (T% fun y : M =>
        gradientFun (I := I) g (fun z => φ (f z)) y) x := by
  let c : M → Real := fun y => deriv φ (f y)
  have hc : MDifferentiableAt I 𝓘(Real, Real) c x :=
    hφ'.mdifferentiableAt.comp x hf.self_of_nhds
  have hs :
      MDiffAt
        (T% fun y : M => c y • gradientFun (I := I) g f y) x :=
    hc.smul_section hgrad
  refine hs.congr_of_eventuallyEq ?_
  filter_upwards [hf] with y hy
  exact congrArg
    (fun v => (⟨y, v⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    (gradientFun_comp (I := I) g (hφ (f y)) hy)

theorem scalar_mul_grad_mdiffAt
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x : M}
    (hf : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : ∀ y : M,
      MDiffAt (T% fun z : M => gradientFun (I := I) g f z) y) :
    MDiffAt (T% (f • fun y : M => gradientFun (I := I) g f y)) x := by
  simpa using (hf x).smul_section (hgrad x)

theorem mdiffAt_smul_gradientFun
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x : M}
    (hf : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) f y)
    (hgrad : ∀ y : M,
      MDiffAt (T% fun z : M => gradientFun (I := I) g f z) y) :
    MDiffAt (T% (f • fun y : M => gradientFun (I := I) g f y)) x :=
  scalar_mul_grad_mdiffAt (I := I) g hf hgrad

theorem mdiffAt_const_mul_sub_const_smul_gradientFun
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    (g : SmoothRiemannianMetric I M)
    {f : M -> Real} {x : M} (a c : Real)
    (hf : ContMDiff I 𝓘(Real, Real) ∞ f) :
    MDiffAt
      (T% ((fun y : M => a * (f y - c)) • fun y : M =>
        gradientFun (I := I) g (fun z : M => a * (f z - c)) y)) x := by
  let u : M -> Real := fun y => a * (f y - c)
  have hu : ContMDiff I 𝓘(Real, Real) ∞ u := by
    let h : ContMDiff I 𝓘(Real, Real) ∞
        (fun y : M => a * (f y - c)) :=
      contMDiff_const.mul (hf.sub contMDiff_const)
    exact h
  have hudiff : ∀ y : M, MDifferentiableAt I 𝓘(Real, Real) u y := by
    intro y
    exact hu.contMDiffAt.mdifferentiableAt (by simp)
  have hugrad : ∀ y : M,
      MDiffAt (T% fun z : M => gradientFun (I := I) g u z) y := by
    intro y
    exact gradientFun_mdiffAt (I := I) g hu y
  simpa [u] using scalar_mul_grad_mdiffAt (I := I) g hudiff hugrad

theorem mdifferentiableAt_gradientFun_finset_sum
    (g : SmoothRiemannianMetric I M) {κ : Type*}
    (s : Finset κ) (u : κ → M → ℝ) (x : M)
    (hu : ∀ i ∈ s, ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) y)
    (hgrad : ∀ i ∈ s, MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% fun y : M => gradientFun (I := I) g (u i) y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% fun y : M => gradientFun (I := I) g (fun z => ∑ i ∈ s, u i z) y) x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      rw [show (T% fun y : M => gradientFun (I := I) g
          (fun z => ∑ i ∈ (∅ : Finset κ), u i z) y) =
          (T% fun y : M => (0 : TangentSpace I y)) by
        funext y
        simp only [Finset.sum_empty, gradientFun_const]]
      exact mdifferentiableAt_zeroSection (𝕜 := ℝ) (F := E)
        (E := (TangentSpace I : M → Type _)) (x := x)
  | @insert a s ha ih =>
      have hsa := hu a (Finset.mem_insert_self a s)
      have hss : ∀ i ∈ s, ∀ᶠ y in 𝓝 x,
          MDifferentiableAt I 𝓘(ℝ, ℝ) (u i) y :=
        fun i hi => hu i (Finset.mem_insert_of_mem hi)
      have hgs := ih hss (fun i hi => hgrad i (Finset.mem_insert_of_mem hi))
      have hs : ∀ᶠ y in 𝓝 x,
          MDifferentiableAt I 𝓘(ℝ, ℝ) (fun z => ∑ i ∈ s, u i z) y := by
        filter_upwards [(Filter.eventually_all_finset s).mpr hss] with y hy
        clear hss hgs hsa hu hgrad ih ha
        induction s using Finset.induction_on with
        | empty => simpa only [Finset.sum_empty] using mdifferentiableAt_const
        | @insert i s hi ih =>
            have hhead := hy i (Finset.mem_insert_self i s)
            have htail := ih (fun j hj => hy j (Finset.mem_insert_of_mem hj))
            rw [show (fun z => ∑ j ∈ insert i s, u j z) =
                u i + (fun z => ∑ j ∈ s, u j z) by
              funext z
              simp only [Finset.sum_insert hi, Pi.add_apply]]
            exact hhead.add htail
      refine (mdifferentiableAt_add_section
        (hgrad a (Finset.mem_insert_self a s)) hgs).congr_of_eventuallyEq ?_
      filter_upwards [hsa, hs] with y hay hsy
      apply congrArg (fun v => (⟨y, v⟩ : TotalSpace E (TangentSpace I : M → Type _)))
      rw [show (fun z => ∑ i ∈ insert a s, u i z) =
        (fun z => u a z + ∑ i ∈ s, u i z) by
          funext z
          rw [Finset.sum_insert ha]]
      exact gradientFun_add (I := I) g hay hsy

theorem mdifferentiableAt_gradientFun_mul
    (g : SmoothRiemannianMetric I M) {u v : M → ℝ} {x : M}
    (hus : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y)
    (hvs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) v y)
    (hug : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% fun y : M => gradientFun g u y) x)
    (hvg : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% fun y : M => gradientFun g v y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% fun y : M => gradientFun g (fun z => u z * v z) y) x := by
  have h := mdifferentiableAt_add_section
    (hus.self_of_nhds.smul_section hvg) (hvs.self_of_nhds.smul_section hug)
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [hus, hvs] with y huy hvy
  exact congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    (gradientFun_mul g huy hvy)

theorem mdifferentiableAt_gradientFun_const_mul
    (g : SmoothRiemannianMetric I M) {u : M → ℝ} {x : M} (a : ℝ)
    (hus : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y)
    (hug : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% fun y : M => gradientFun g u y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% fun y : M => gradientFun g (fun z => a * u z) y) x := by
  refine (hug.smul_const_section (a := a)).congr_of_eventuallyEq ?_
  filter_upwards [hus] with y hy
  exact congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    (gradientFun_const_smul g a hy)

theorem mdifferentiableAt_gradientFun_add
    (g : SmoothRiemannianMetric I M) {u v : M → ℝ} {x : M}
    (hus : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y)
    (hvs : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) v y)
    (hug : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% fun y : M => gradientFun g u y) x)
    (hvg : MDifferentiableAt I (I.prod 𝓘(ℝ, E)) (T% fun y : M => gradientFun g v y) x) :
    MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (T% fun y : M => gradientFun g (fun z => u z + v z) y) x := by
  refine (mdifferentiableAt_add_section hug hvg).congr_of_eventuallyEq ?_
  filter_upwards [hus, hvs] with y huy hvy
  exact congrArg (fun w => (⟨y, w⟩ : TotalSpace E (TangentSpace I : M → Type _)))
    (gradientFun_add g huy hvy)

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Gradient/Regularity.lean ======

-- ====== begin DifferentialGeometry/Tensor/RSTensor/OutputLowering.lean ======
section


noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section Lowering

variable {x : M}

omit [FiniteDimensional ℝ E] in
private theorem tensor0S_one_apply_add
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y : TangentSpace I x) :
    α (fun _ : Fin 1 => X + Y) =
      α (fun _ : Fin 1 => X) + α (fun _ : Fin 1 => Y) := by
  let base : Fin 1 -> TangentSpace I x := fun _ => 0
  have h := α.map_update_add base (0 : Fin 1) X Y
  have hleft :
      Function.update base (0 : Fin 1) (X + Y) =
        (fun _ : Fin 1 => X + Y) := by
    funext i
    fin_cases i
    simp [base]
  have hX :
      Function.update base (0 : Fin 1) X =
        (fun _ : Fin 1 => X) := by
    funext i
    fin_cases i
    simp [base]
  have hY :
      Function.update base (0 : Fin 1) Y =
        (fun _ : Fin 1 => Y) := by
    funext i
    fin_cases i
    simp [base]
  rw [← hleft, ← hX, ← hY]
  exact h

omit [FiniteDimensional ℝ E] in
private theorem tensor0S_one_apply_smul
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (c : Real) (X : TangentSpace I x) :
    α (fun _ : Fin 1 => c • X) =
      c • α (fun _ : Fin 1 => X) := by
  let base : Fin 1 -> TangentSpace I x := fun _ => 0
  have h := α.map_update_smul base (0 : Fin 1) c X
  have hleft :
      Function.update base (0 : Fin 1) (c • X) =
        (fun _ : Fin 1 => c • X) := by
    funext i
    fin_cases i
    simp [base]
  have hX :
      Function.update base (0 : Fin 1) X =
        (fun _ : Fin 1 => X) := by
    funext i
    fin_cases i
    simp [base]
  rw [← hleft, ← hX]
  exact h

private noncomputable def bilinearCovectorCompSlot
    (A :
      TangentSpace I x →L[Real]
        TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X : TangentSpace I x) :
    TangentSpace I x →L[Real] Real :=
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => α (fun _ : Fin 1 => (A Y) X)
      map_add' := by
        intro Y Z
        change α (fun _ : Fin 1 => (A (Y + Z)) X) =
          α (fun _ : Fin 1 => (A Y) X) + α (fun _ : Fin 1 => (A Z) X)
        rw [map_add]
        exact tensor0S_one_apply_add (I := I) α ((A Y) X) ((A Z) X)
      map_smul' := by
        intro c Y
        change α (fun _ : Fin 1 => (A (c • Y)) X) =
          c • α (fun _ : Fin 1 => (A Y) X)
        rw [map_smul]
        exact tensor0S_one_apply_smul (I := I) α c ((A Y) X) }

noncomputable def bilinearCovectorComp
    (A :
      TangentSpace I x →L[Real]
        TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x).symm
    (ContinuousLinearMap.uncurryLeft
      (𝕜 := Real) (n := 1) (Ei := fun _ : Fin 2 => TangentSpace I x) (G := Real)
      (LinearMap.toContinuousLinearMap
        { toFun := fun X =>
            (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
              (bilinearCovectorCompSlot (I := I) A α X)
          map_add' := by
            intro X Y
            apply (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).injective
            ext Z
            change α (fun _ : Fin 1 => (A Z) (X + Y)) =
              α (fun _ : Fin 1 => (A Z) X) + α (fun _ : Fin 1 => (A Z) Y)
            rw [map_add]
            exact tensor0S_one_apply_add (I := I) α ((A Z) X) ((A Z) Y)
          map_smul' := by
            intro c X
            apply (continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).injective
            ext Z
            change α (fun _ : Fin 1 => (A Z) (c • X)) =
              c • α (fun _ : Fin 1 => (A Z) X)
            rw [map_smul]
            exact tensor0S_one_apply_smul (I := I) α c ((A Z) X) }))

@[simp]
theorem bilinearCovectorComp_apply
    (A :
      TangentSpace I x →L[Real]
        TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (v : Fin 2 -> TangentSpace I x) :
    Tensor0SSpace.eval (bilinearCovectorComp (I := I) A α) v =
      Tensor0SSpace.eval α (fun _ : Fin 1 => (A (v 1)) (v 0)) := by
  unfold bilinearCovectorComp Tensor0SSpace.eval
  rw [ContinuousLinearEquiv.apply_symm_apply]
  rw [ContinuousLinearMap.uncurryLeft_apply]
  change
    ((continuousMultilinearCurryFin1 Real (TangentSpace I x) Real).symm
        (bilinearCovectorCompSlot (I := I) A α (v 0))) (fun i : Fin 1 => v i.succ) =
      α (fun _ : Fin 1 => (A (v 1)) (v 0))
  have htail : (fun i : Fin 1 => v i.succ) = fun _ : Fin 1 => v 1 := by
    funext i
    fin_cases i
    rfl
  rw [htail]
  rfl

theorem bilinearCovectorComp_apply_slots
    (A :
      TangentSpace I x →L[Real]
        TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y : TangentSpace I x) :
    Tensor0SSpace.eval (bilinearCovectorComp (I := I) A α)
        (fun q : Fin 2 => if q = 0 then X else Y) =
      Tensor0SSpace.eval α (fun _ : Fin 1 => (A Y) X) := by
  rw [bilinearCovectorComp_apply]
  simp

def bilinearToTensor
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun α => bilinearCovectorComp (I := I) A α
      map_add' := by
        intro α β
        apply ContinuousMultilinearMap.ext
        intro v
        change Tensor0SSpace.eval (bilinearCovectorComp (I := I) A (α + β)) v =
          Tensor0SSpace.eval
            (bilinearCovectorComp (I := I) A α + bilinearCovectorComp (I := I) A β) v
        rw [bilinearCovectorComp_apply]
        change Tensor0SSpace.eval (α + β) (fun _ : Fin 1 => (A (v 1)) (v 0)) = _
        rw [Tensor0SSpace.eval_add]
        rw [Tensor0SSpace.eval_add, bilinearCovectorComp_apply,
          bilinearCovectorComp_apply]
      map_smul' := by
        intro c α
        apply ContinuousMultilinearMap.ext
        intro v
        change Tensor0SSpace.eval (bilinearCovectorComp (I := I) A (c • α)) v =
          Tensor0SSpace.eval (c • bilinearCovectorComp (I := I) A α) v
        rw [bilinearCovectorComp_apply]
        change Tensor0SSpace.eval (c • α) (fun _ : Fin 1 => (A (v 1)) (v 0)) = _
        rw [Tensor0SSpace.eval_smul]
        rw [Tensor0SSpace.eval_smul, bilinearCovectorComp_apply] }

@[simp]
theorem bilinearToTensor_apply
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (v : Fin 2 -> TangentSpace I x) :
    Tensor0SSpace.eval (bilinearToTensor (I := I) A α) v =
      Tensor0SSpace.eval α (fun _ : Fin 1 => (A (v 1)) (v 0)) := by
  change Tensor0SSpace.eval (bilinearCovectorComp (I := I) A α) v = _
  rw [bilinearCovectorComp_apply]

private def lowerBilinOut (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x :=
  (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x).symm
    (ContinuousLinearMap.uncurryLeft (𝕜 := Real) (n := 2)
      (Ei := fun _ : Fin 3 => TangentSpace I x) (G := Real)
      (LinearMap.toContinuousLinearMap
        { toFun := fun W =>
            tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x
              (bilinearToTensor (I := I) A
                ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
                  (ContinuousMultilinearMap.curryLeft
                    (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x q) W)))
          map_add' := by
            intro W₁ W₂
            rw [map_add, map_add, map_add, map_add]
          map_smul' := by
            intro c W
            rw [map_smul, map_smul, map_smul, map_smul, RingHom.id_apply] }))

private theorem lowerBilinOut_apply
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (w : Fin 3 -> TangentSpace I x) :
    Tensor0SSpace.eval (lowerBilinOut (I := I) q A) w =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then w 0 else (A (w 2)) (w 1)) := by
  have h : Tensor0SSpace.eval (lowerBilinOut (I := I) q A) w =
      Tensor0SSpace.eval
        (bilinearToTensor (I := I) A
          ((tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 x).symm
            (ContinuousMultilinearMap.curryLeft
              (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 2 x q) (w 0))))
        (Fin.tail w) := by
    unfold lowerBilinOut Tensor0SSpace.eval
    rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearMap.uncurryLeft_apply]
    rw [LinearMap.coe_toContinuousLinearMap']
    rfl
  rw [h, bilinearToTensor_apply, Tensor0SSpace.eval_fiber_equiv_symm,
    ContinuousMultilinearMap.curryLeft_apply]
  change Tensor0SSpace.eval q
      (Fin.cons (w 0) (fun x_1 => (A (Fin.tail w 1)) (Fin.tail w 0))) = _
  congr 1
  funext a
  fin_cases a <;> simp [Fin.tail]

private def lowerStdPerm : Equiv.Perm (Fin 3) where
  toFun i := if i = 0 then 2 else if i = 1 then 0 else 1
  invFun i := if i = 0 then 1 else if i = 1 then 2 else 0
  left_inv i := by fin_cases i <;> simp
  right_inv i := by fin_cases i <;> simp

def lowerBilin (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x :=
  Tensor0SSpace.domDomCongr
    (lowerBilinOut (I := I)
      (Tensor0SSpace.domDomCongr q (Equiv.swap (0 : Fin 2) 1)) A)
    lowerStdPerm

theorem lowerBilin_apply
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (v : Fin 3 -> TangentSpace I x) :
    Tensor0SSpace.eval (lowerBilin (I := I) q A) v =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then (A (v 1)) (v 0) else v 2) := by
  have h : Tensor0SSpace.eval (lowerBilin (I := I) q A) v =
      Tensor0SSpace.eval
        (lowerBilinOut (I := I)
          (Tensor0SSpace.domDomCongr q (Equiv.swap (0 : Fin 2) 1)) A)
        (fun i : Fin 3 => v (lowerStdPerm i)) := rfl
  rw [h, lowerBilinOut_apply]
  rw [Tensor0SSpace.eval_domDomCongr]
  congr 1
  funext a
  fin_cases a <;> simp [lowerStdPerm]

end Lowering

section Expansion

variable {x : M}

omit [FiniteDimensional ℝ E] in
theorem tensor02_expand {ι : Type*} [Fintype ι]
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (b : Module.Basis ι Real (TangentSpace I x)) (W Z : TangentSpace I x) :
    q (fun a : Fin 2 => if a = 0 then W else Z) =
      ∑ k, b.repr W k * q (fun a : Fin 2 => if a = 0 then b k else Z) := by
  classical
  set m : Fin 2 -> TangentSpace I x := fun a => if a = 0 then W else Z with hm
  have hupd : ∀ W' : TangentSpace I x,
      Function.update m 0 W' = (fun a : Fin 2 => if a = 0 then W' else Z) := by
    intro W'
    funext a
    fin_cases a <;> simp [hm]
  have hW : (∑ k, b.repr W k • b k) = W := b.sum_repr W
  calc q (fun a : Fin 2 => if a = 0 then W else Z)
      = q (Function.update m 0 (∑ k, b.repr W k • b k)) := by rw [hupd, hW]
    _ = ∑ k, q (Function.update m 0 (b.repr W k • b k)) :=
        q.toMultilinearMap.map_update_sum Finset.univ 0 (fun k => b.repr W k • b k) m
    _ = ∑ k, b.repr W k * q (fun a : Fin 2 => if a = 0 then b k else Z) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [q.map_update_smul, hupd, smul_eq_mul]

omit [FiniteDimensional ℝ E] [IsManifold I 1 M] in
theorem bilin_expand {ι : Type*} [Fintype ι]
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x)
    (b : Module.Basis ι Real (TangentSpace I x)) (X Y : TangentSpace I x) :
    (A Y) X = ∑ j, ∑ i, (b.repr Y j * b.repr X i) • (A (b j)) (b i) := by
  classical
  have hY : (∑ j, b.repr Y j • b j) = Y := b.sum_repr Y
  have hX : (∑ i, b.repr X i • b i) = X := b.sum_repr X
  have step1 : (A Y) X = ∑ j, b.repr Y j • ((A (b j)) X) := by
    conv_lhs => rw [← hY]
    simp only [map_sum, map_smul, sum_apply,
      smul_apply]
  have step2 : ∀ j : ι, (A (b j)) X = ∑ i, b.repr X i • (A (b j)) (b i) := by
    intro j
    conv_lhs => rw [← hX]
    simp only [map_sum, map_smul]
  rw [step1]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [step2 j, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_smul]

end Expansion

end DifferentialGeometry.Tensor0SBundle

end

noncomputable section

namespace DifferentialGeometry.Tensor0SBundle

open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

section Lowering

variable {x : M}

omit [FiniteDimensional ℝ E] in
private theorem tensor02_add_left
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (u₁ u₂ Z : TangentSpace I x) :
    Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₁ + u₂ else Z) =
      Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₁ else Z) +
        Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u₂ else Z) := by
  classical
  set m : Fin 2 -> TangentSpace I x := fun a => if a = 0 then u₁ else Z with hm
  have hupd : ∀ u : TangentSpace I x,
      Function.update m 0 u = (fun a : Fin 2 => if a = 0 then u else Z) := by
    intro u
    funext a
    fin_cases a <;> simp [hm]
  rw [Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq]
  calc q (fun a : Fin 2 => if a = 0 then u₁ + u₂ else Z)
      = q (Function.update m 0 (u₁ + u₂)) := by rw [hupd]
    _ = q (Function.update m 0 u₁) + q (Function.update m 0 u₂) := q.map_update_add m 0 u₁ u₂
    _ = q (fun a : Fin 2 => if a = 0 then u₁ else Z) +
          q (fun a : Fin 2 => if a = 0 then u₂ else Z) := by rw [hupd, hupd]

omit [FiniteDimensional ℝ E] in
private theorem tensor02_smul_left
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (c : Real) (u Z : TangentSpace I x) :
    Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then c • u else Z) =
      c * Tensor0SSpace.eval q (fun a : Fin 2 => if a = 0 then u else Z) := by
  classical
  set m : Fin 2 -> TangentSpace I x := fun a => if a = 0 then u else Z with hm
  have hupd : ∀ u' : TangentSpace I x,
      Function.update m 0 u' = (fun a : Fin 2 => if a = 0 then u' else Z) := by
    intro u'
    funext a
    fin_cases a <;> simp [hm]
  rw [Tensor0SSpace.eval_eq, Tensor0SSpace.eval_eq]
  calc q (fun a : Fin 2 => if a = 0 then c • u else Z)
      = q (Function.update m 0 (c • u)) := by rw [hupd]
    _ = c • q (Function.update m 0 u) := q.map_update_smul m 0 c u
    _ = c * q (fun a : Fin 2 => if a = 0 then u else Z) := by rw [hupd, smul_eq_mul]

private theorem lowerBilin_add
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A B : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    lowerBilin (I := I) q (A + B) =
      lowerBilin (I := I) q A + lowerBilin (I := I) q B := by
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x).injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.eval (lowerBilin (I := I) q (A + B)) v =
    Tensor0SSpace.eval (lowerBilin (I := I) q A + lowerBilin (I := I) q B) v
  rw [Tensor0SSpace.eval_add, lowerBilin_apply, lowerBilin_apply, lowerBilin_apply]
  have hAB : ((A + B) (v 1)) (v 0) = (A (v 1)) (v 0) + (B (v 1)) (v 0) := rfl
  rw [hAB, tensor02_add_left]

private theorem lowerBilin_smul
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (c : Real)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x) :
    lowerBilin (I := I) q (c • A) = c • lowerBilin (I := I) q A := by
  apply (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 3 x).injective
  apply ContinuousMultilinearMap.ext
  intro v
  change Tensor0SSpace.eval (lowerBilin (I := I) q (c • A)) v =
    Tensor0SSpace.eval (c • lowerBilin (I := I) q A) v
  rw [Tensor0SSpace.eval_smul, lowerBilin_apply, lowerBilin_apply]
  have hA : ((c • A) (v 1)) (v 0) = c • ((A (v 1)) (v 0)) := rfl
  rw [hA, tensor02_smul_left, smul_eq_mul]

private def lowerTriOut
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  ContinuousLinearMap.uncurryLeft (𝕜 := Real) (n := 3)
    (Ei := fun _ : Fin 4 => TangentSpace I x) (G := Real)
    (LinearMap.toContinuousLinearMap
      { toFun := fun X =>
          (lowerBilin (I := I) q (A X) :
            ContinuousMultilinearMap Real (fun _ : Fin 3 => TangentSpace I x) Real)
        map_add' := by
          intro X₁ X₂
          rw [map_add]
          exact lowerBilin_add (I := I) q (A X₁) (A X₂)
        map_smul' := by
          intro c X
          rw [map_smul]
          exact lowerBilin_smul (I := I) q c (A X) })

private theorem lowerTriOut_apply
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    (w : Fin 4 -> TangentSpace I x) :
    Tensor0SSpace.eval (lowerTriOut (I := I) q A) w =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then ((A (w 0)) (w 2)) (w 1) else w 3) := by
  have h : Tensor0SSpace.eval (lowerTriOut (I := I) q A) w =
      Tensor0SSpace.eval (lowerBilin (I := I) q (A (w 0))) (Fin.tail w) := by
    rfl
  rw [h, lowerBilin_apply]
  congr 1

def lowerTri
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 4 x :=
  ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 4) 2)
    (lowerTriOut (I := I) q A)

theorem lowerTri_apply
    (q : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (A : TangentSpace I x →L[Real] TangentSpace I x →L[Real] TangentSpace I x →L[Real]
      TangentSpace I x)
    (v : Fin 4 -> TangentSpace I x) :
    Tensor0SSpace.eval (lowerTri (I := I) q A) v =
      Tensor0SSpace.eval q
        (fun a : Fin 2 => if a = 0 then ((A (v 0)) (v 1)) (v 2) else v 3) := by
  have h : Tensor0SSpace.eval (lowerTri (I := I) q A) v =
      Tensor0SSpace.eval (lowerTriOut (I := I) q A)
        (fun i : Fin 4 => v (Equiv.swap (1 : Fin 4) 2 i)) := rfl
  rw [h, lowerTriOut_apply]
  congr 1

end Lowering

end DifferentialGeometry.Tensor0SBundle

end
end
-- ====== end DifferentialGeometry/Tensor/RSTensor/OutputLowering.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor0S/ConnectionDifference.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry
namespace Tensor0SBundle


open Bundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M]
variable {x : M}

noncomputable def connectionDifferenceTensorAt
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (x : M) :
    TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 2 x :=
  bilinearToTensor (I := I) (CovariantDerivative.difference cov cov' x)

@[simp]
theorem connectionDifferenceTensorAt_apply
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    {x : M}
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (v : Fin 2 -> TangentSpace I x) :
    Tensor0SSpace.eval (connectionDifferenceTensorAt (I := I) cov cov' x α) v =
      Tensor0SSpace.eval α (fun _ : Fin 1 =>
        ((CovariantDerivative.difference cov cov' x) (v 1)) (v 0)) := by
  change Tensor0SSpace.eval (bilinearCovectorComp (I := I)
      (CovariantDerivative.difference cov cov' x) α) v =
    Tensor0SSpace.eval α (fun _ : Fin 1 =>
      ((CovariantDerivative.difference cov cov' x) (v 1)) (v 0))
  rw [bilinearCovectorComp_apply]

theorem connectionDifferenceTensorAt_apply_slots
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    {x : M}
    (α : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (X Y : TangentSpace I x) :
    Tensor0SSpace.eval (connectionDifferenceTensorAt (I := I) cov cov' x α)
        (fun q : Fin 2 => if q = 0 then X else Y) =
      Tensor0SSpace.eval α (fun _ : Fin 1 =>
        ((CovariantDerivative.difference cov cov' x) Y) X) := by
  rw [connectionDifferenceTensorAt_apply]
  simp

theorem componentRS_connectionDifferenceTensorAt
    [VectorBundle Real E (TangentSpace I : M -> Type _)]
    [ContMDiffVectorBundle 1 E (TangentSpace I : M -> Type _) I]
    {Idx : Type*} [Fintype Idx]
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (i j k : Idx) :
    componentRSField (I := I) basis (connectionDifferenceTensorAt (I := I) cov cov' x)
        (fun _ : Fin 1 => k)
        (fun q : Fin 2 => if q = 0 then i else j) =
      basis.coord k
        (((CovariantDerivative.difference cov cov' x) (basis j)) (basis i)) := by
  classical
  rw [componentRSField_apply]
  change Tensor0SSpace.eval
      (connectionDifferenceTensorAt (I := I) cov cov' x
        (basisTensor0S (I := I) basis fun _ => k))
      (fun a => basis (if a = 0 then i else j)) = _
  rw [connectionDifferenceTensorAt_apply]
  rw [Tensor0SSpace.eval_eq, basisTensor0S_apply]
  simp

end Tensor0SBundle
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Tensor0S/ConnectionDifference.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/TensorNabla/Regularity/TotalNabla0S.lean ======
section

open DifferentialGeometry.Tensor.Multilinear

namespace DifferentialGeometry
namespace Tensor0SBundle

open Bundle Set DifferentialGeometry.TensorLieDeriv
open scoped Manifold ContDiff Topology

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [T2Space M]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]

theorem totalNabla0S_eval_tangentConstInChart_contMDiffAt
    {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (α : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s)
    (x₀ : M) (slots : Fin (s + 1) -> Fin (Module.finrank Real E)) :
    ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun p : M =>
        (totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          s cov α p)
          (fun a : Fin (s + 1) =>
            tangentConstInChart (𝕜 := Real) (I := I) x₀
              ((Module.finBasis Real E) (slots a)) p)) x₀ := by
  classical
  let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
  let b : Module.Basis (Fin (Module.finrank Real E)) Real E :=
    Module.finBasis Real E
  have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
  let hframe := e.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
  obtain ⟨Xext, hXext⟩ :=
    hframe.exists_contMDiffSection_eqOn_nhd e.open_baseSet hx₀
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    Xext (slots 0)
  have hcoeff :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            s cov X α p)
            (fun a : Fin s =>
              tangentConstInChart (𝕜 := Real) (I := I) x₀
                (b (slots a.succ)) p)) x₀ := by
    simpa [b] using
      nabla0SFun_eval_tangentConstInChart_contMDiffAt
        (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (s := s) cov hcov X α x₀ (fun a : Fin s => slots a.succ)
  refine hcoeff.congr_of_eventuallyEq ?_
  filter_upwards [hXext, e.open_baseSet.mem_nhds hx₀] with p hXeq hp
  have hX :
      X p =
        tangentConstInChart (𝕜 := Real) (I := I) x₀
          (b (slots 0)) p := by
    calc
      X p = e.localFrame b (slots 0) p := hXeq (slots 0)
      _ = e.symmL Real p (b (slots 0)) := by
        rw [e.localFrame_apply_of_mem_baseSet (b := b) (i := slots 0) hp]
        change e.symm p (b (slots 0)) = e.symmL Real p (b (slots 0))
        exact (e.symmL_apply hp (b (slots 0))).symm
      _ = tangentConstInChart (𝕜 := Real) (I := I) x₀
          (b (slots 0)) p := by
        rfl
  have hslots :
      (fun a : Fin (s + 1) =>
          tangentConstInChart (𝕜 := Real) (I := I) x₀
            (b (slots a)) p) =
        Fin.cons (X p)
          (fun a : Fin s =>
            tangentConstInChart (𝕜 := Real) (I := I) x₀
              (b (slots a.succ)) p) := by
    funext a
    cases a using Fin.cases with
    | zero =>
        simpa [Fin.cons_zero] using hX.symm
    | succ a =>
        simp [Fin.cons_succ]
  rw [hslots]
  exact totalNabla0SFun_apply_section
    (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    s cov X α p
    (fun a : Fin s =>
      tangentConstInChart (𝕜 := Real) (I := I) x₀
        (b (slots a.succ)) p)

theorem totalNabla0S_regularity (s : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (α : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    TotalNabla0SRegular (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      s cov α := by
  let := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) (s + 1)
  let F : (p : M) -> Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (s + 1) p :=
    fun p : M =>
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov α p
  let d := Module.finrank Real E
  let b : Module.Basis (Fin d) Real E := Module.finBasis Real E
  have hsec :
      ContMDiff I (I.prod 𝓘(Real, Tensor0SModel (s + 1) Real E))
        (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, F p⟩ :
            TotalSpace (Tensor0SModel (s + 1) Real E)
              (fun p : M => Tensor0SSpace (s + 1) I p))) := by
    refine (contMDiff_multilinearSection_iff_coord (TangentSpace I)
      (∞ : WithTop ℕ∞) b F).mpr ?_
    intro σ x₀
    have hcoeff :=
      totalNabla0S_eval_tangentConstInChart_contMDiffAt
        (E := E) (H := H) (I := I) (M := M)
        (s := s) cov hcov α x₀ σ
    refine hcoeff.congr_of_eventuallyEq ?_
    let e := trivializationAt E (TangentSpace I : M -> Type _) x₀
    have hx₀ : x₀ ∈ e.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    filter_upwards [e.open_baseSet.mem_nhds hx₀] with p hp
    rw [continuousMultilinearMap_basis_repr]
    change ((trivializationAt (Tensor0SModel (s + 1) Real E)
        (fun p : M => Tensor0SSpace (s + 1) I p) x₀
        ⟨p, F p⟩).2)
        (fun a : Fin (s + 1) => b (σ a)) =
      F p
        (fun a : Fin (s + 1) =>
          tangentConstInChart (𝕜 := Real) (I := I) x₀ (b (σ a)) p)
    change (tensor0SSpaceFiberContinuousLinearEquiv (I := I) (s + 1) p
        (F p)).compContinuousLinearMap
        (fun _ : Fin (s + 1) =>
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real p)
        (fun a : Fin (s + 1) => b (σ a)) =
      F p
        (fun a : Fin (s + 1) =>
          tangentConstInChart (𝕜 := Real) (I := I) x₀ (b (σ a)) p)
    rw [ContinuousMultilinearMap.compContinuousLinearMap_apply,
      tensor0SSpaceFiberContinuousLinearEquiv_apply_apply]
    congr
  exact hsec

noncomputable def CanonicalSpatialDerivs0S.ofSmoothConnection {s : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (A : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) s) :
    CanonicalSpatialDerivs0S (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) cov A := by
  let hreg1 := totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
    s cov hcov A
  let nablaA := totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) s cov A hreg1
  let hreg2 := totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
    (s + 1) cov hcov nablaA
  refine
    { nablaA := nablaA
      nabla2A := totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I)
        (M := M) (s + 1) cov nablaA hreg2
      first := ?_
      second := ?_ }
  · exact totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) s cov A hreg1
  · exact totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) (s + 1) cov nablaA hreg2

end

end Tensor0SBundle
end DifferentialGeometry
end
-- ====== end DifferentialGeometry/Geometry/Connection/TensorNabla/Regularity/TotalNabla0S.lean ======

-- ====== begin DifferentialGeometry/Tensor/Contraction/ProductRules.lean ======
section


open scoped BigOperators

namespace DifferentialGeometry.Tensor.Contraction

def contractUpper {R Idx : Type*} [AddCommMonoid R] [Mul R] [Fintype Idx]
    {r s : Nat}
    (theta : (Fin r -> Idx) -> R)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (K : Fin s -> Idx) : R :=
  ∑ L : Fin r -> Idx, theta L * beta L K

theorem contractUpper_commutator_of_second_product_rules
    {R Idx : Type*} [NonUnitalNonAssocRing R] [Fintype Idx] {r s : Nat}
    (theta theta_i theta_j theta_ij theta_ji : (Fin r -> Idx) -> R)
    (beta beta_i beta_j beta_ij beta_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (contract_ij contract_ji : (Fin s -> Idx) -> R)
    (hij : ∀ K,
      contract_ij K =
        contractUpper theta_ij beta K +
          contractUpper theta_j beta_i K +
          contractUpper theta_i beta_j K +
          contractUpper theta beta_ij K)
    (hji : ∀ K,
      contract_ji K =
        contractUpper theta_ji beta K +
          contractUpper theta_i beta_j K +
          contractUpper theta_j beta_i K +
          contractUpper theta beta_ji K)
    (K : Fin s -> Idx) :
    contractUpper theta (fun L K => beta_ij L K - beta_ji L K) K =
      (contract_ij K - contract_ji K) -
        contractUpper (fun L => theta_ij L - theta_ji L) beta K := by
  classical
  have hright :
      contractUpper theta (fun L K => beta_ij L K - beta_ji L K) K =
        contractUpper theta beta_ij K - contractUpper theta beta_ji K := by
    unfold contractUpper
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib]
  have hleft :
      contractUpper (fun L => theta_ij L - theta_ji L) beta K =
        contractUpper theta_ij beta K - contractUpper theta_ji beta K := by
    unfold contractUpper
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
  rw [hright, hleft, hij K, hji K]
  abel

theorem contractUpper_second_product_of_first_product_rules
    {R Idx : Type*} [AddCommMonoid R] [Mul R] [Fintype Idx] {r s : Nat}
    (theta theta_i theta_j theta_ij : (Fin r -> Idx) -> R)
    (beta beta_i beta_j beta_ij :
      (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (contract_ij left right : (Fin s -> Idx) -> R)
    (hcontract : ∀ K, contract_ij K = left K + right K)
    (hleft : ∀ K,
      left K =
        contractUpper theta_ij beta K +
          contractUpper theta_j beta_i K)
    (hright : ∀ K,
      right K =
        contractUpper theta_i beta_j K +
          contractUpper theta beta_ij K)
    (K : Fin s -> Idx) :
    contract_ij K =
      contractUpper theta_ij beta K +
        contractUpper theta_j beta_i K +
        contractUpper theta_i beta_j K +
        contractUpper theta beta_ij K := by
  rw [hcontract K, hleft K, hright K]
  simp only [add_assoc]

theorem contractUpper_first_product_of_local_rules
    {R Ω Idx : Type*} [AddCommMonoid R] [Mul R] [Fintype Idx] {r s : Nat}
    (D : (Ω -> R) -> R) (z₀ : Ω)
    (theta : Ω -> (Fin r -> Idx) -> R)
    (beta : Ω -> (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (thetaD : (Fin r -> Idx) -> R)
    (betaD : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (K : Fin s -> Idx)
    (hDsum :
      D (fun z => ∑ A : Fin r -> Idx, theta z A * beta z A K) =
        ∑ A : Fin r -> Idx, D (fun z => theta z A * beta z A K))
    (hDmul : ∀ A : Fin r -> Idx,
      D (fun z => theta z A * beta z A K) =
        thetaD A * beta z₀ A K + theta z₀ A * betaD A K) :
    D (fun z => contractUpper (theta z) (beta z) K) =
      contractUpper thetaD (fun A K => beta z₀ A K) K +
        contractUpper (theta z₀) betaD K := by
  classical
  calc
    D (fun z => contractUpper (theta z) (beta z) K)
        = D (fun z => ∑ A : Fin r -> Idx, theta z A * beta z A K) := by
            rfl
    _ = ∑ A : Fin r -> Idx, D (fun z => theta z A * beta z A K) := hDsum
    _ = ∑ A : Fin r -> Idx,
          (thetaD A * beta z₀ A K + theta z₀ A * betaD A K) := by
            refine Finset.sum_congr rfl fun A _ => ?_
            rw [hDmul A]
    _ = (∑ A : Fin r -> Idx, thetaD A * beta z₀ A K) +
          ∑ A : Fin r -> Idx, theta z₀ A * betaD A K := by
            rw [Finset.sum_add_distrib]
    _ = contractUpper thetaD (fun A K => beta z₀ A K) K +
          contractUpper (theta z₀) betaD K := by
            rfl

theorem contractUpper_first_product_of_scalar_derivation
    {R Ω Idx : Type*} [AddCommMonoid R] [Mul R] [Fintype Idx] {r s : Nat}
    (D : (Ω -> R) -> R) (z₀ : Ω)
    (theta : Ω -> (Fin r -> Idx) -> R)
    (beta : Ω -> (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (thetaD : (Fin r -> Idx) -> R)
    (betaD : (Fin r -> Idx) -> (Fin s -> Idx) -> R)
    (hDsum : ∀ f : (Fin r -> Idx) -> Ω -> R,
      D (fun z => ∑ A : Fin r -> Idx, f A z) =
        ∑ A : Fin r -> Idx, D (f A))
    (hDmul : ∀ f g : Ω -> R,
      D (fun z => f z * g z) = D f * g z₀ + f z₀ * D g)
    (hthetaD : ∀ A, D (fun z => theta z A) = thetaD A)
    (hbetaD : ∀ A K, D (fun z => beta z A K) = betaD A K)
    (K : Fin s -> Idx) :
    D (fun z => contractUpper (theta z) (beta z) K) =
      contractUpper thetaD (fun A K => beta z₀ A K) K +
        contractUpper (theta z₀) betaD K := by
  exact contractUpper_first_product_of_local_rules
    (Idx := Idx) (r := r) (s := s) D z₀ theta beta thetaD betaD K
    (hDsum (fun A z => theta z A * beta z A K))
    (fun A => by rw [hDmul, hthetaD A, hbetaD A K])

end DifferentialGeometry.Tensor.Contraction
end
-- ====== end DifferentialGeometry/Tensor/Contraction/ProductRules.lean ======

-- ====== begin DifferentialGeometry/Geometry/Coordinates/NablaComponents/TensorRS/RankOneTwo.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor.Coordinates

open Bundle Set DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorLieDeriv
open scoped BigOperators Manifold ContDiff Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
variable [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
variable [IsManifold I 1 M] [IsManifold I 2 M] [IsManifold I ∞ M]

theorem nablaRS_coordFrame_1_2_of_smooth
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (A : TensorRSField (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) 1 2)
    (x₀ : M)
    (k i j : CoordinateIdx (𝕜 := 𝕜) E) :
    coordComponentRSAt (I := I)
      (nablaRSFun (𝕜 := 𝕜) (E := E) (H := H) (I := I) (M := M)
        1 2 cov X A x₀)
      (upperIdx1 k)
      (lowerIdx2 i j)
    =
      coordDerivRSAt (I := I) (fun x => X x) x₀ (fun x => A x)
        (upperIdx1 k)
        (lowerIdx2 i j)
      +
      ∑ m : CoordinateIdx (𝕜 := 𝕜) E,
        christoffelAlongInFrame cov
          (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) m k
        *
        coordComponentRSAt (I := I)
          (A x₀)
          (upperIdx1 m)
          (lowerIdx2 i j)
      -
      ∑ m : CoordinateIdx (𝕜 := 𝕜) E,
        christoffelAlongInFrame cov
          (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) i m
        *
        coordComponentRSAt (I := I)
          (A x₀)
          (upperIdx1 k)
          (lowerIdx2 m j)
      -
      ∑ m : CoordinateIdx (𝕜 := 𝕜) E,
        christoffelAlongInFrame cov
          (coordinateFrameAt (I := I) x₀)
          (coordinateFrameAt_isLocalFrame_one (I := I) x₀)
          x₀ (X x₀) j m
        *
        coordComponentRSAt (I := I)
          (A x₀)
          (upperIdx1 k)
          (lowerIdx2 i m) := by
  classical
  have h := nablaRS_coordFrame_slots_of_smooth
    (I := I) cov X A x₀ (upperIdx1 k) (lowerIdx2 i j)
  rw [h]
  simp only [Fin.sum_univ_one, Fin.sum_univ_two, upperIdx1_apply,
    lowerIdx2_zero, lowerIdx2_one, Function_update_upperIdx1,
    Function_update_lowerIdx2_zero, Function_update_lowerIdx2_one]
  abel

end DifferentialGeometry.Tensor.Coordinates
end
end
-- ====== end DifferentialGeometry/Geometry/Coordinates/NablaComponents/TensorRS/RankOneTwo.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/RicciIdentity/MixedComponents.lean ======
section


set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Tensor.RicciIdentity

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Contraction (contractUpper
  contractUpper_commutator_of_second_product_rules contractUpper_second_product_of_first_product_rules)
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

section MixedComponentAlgebra

def deltaMulti {Idx : Type*} {r : ℕ} [DecidableEq Idx]
    (L A : Fin r -> Idx) : Real :=
  if A = L then 1 else 0

def covariantCurvAction {Idx : Type*} [Fintype Idx] {n : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (A : (Fin n -> Idx) -> Real) (K : Fin n -> Idx) : Real :=
  -∑ q : Fin n, ∑ m : Idx,
    R i j m (K q) * A (Function.update K q m)

theorem contractUpper_components_eq_component_applyInput
    {Idx : Type*} [Fintype Idx] {r s : ℕ} {x : M}
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (T : TensorRSSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) r s x)
    (theta :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) r x)
    (K : Fin s -> Idx) :
    contractUpper
        (fun L : Fin r -> Idx => component0S (I := I) basis theta L)
        (fun L : Fin r -> Idx => fun K : Fin s -> Idx =>
          componentRSField (I := I) basis T L K) K =
      component0S (I := I) basis (T theta) K := by
  classical
  rw [Tensor0SBundle.componentRSField_apply_input_eq_sum (I := I) basis T theta K]
  rfl

@[simp] theorem deltaMulti_self {Idx : Type*} {r : ℕ} [DecidableEq Idx]
    (L : Fin r -> Idx) :
    deltaMulti L L = 1 := by
  simp [deltaMulti]

theorem deltaMulti_eq_zero_of_ne {Idx : Type*} {r : ℕ} [DecidableEq Idx]
    {L A : Fin r -> Idx} (h : A ≠ L) :
    deltaMulti L A = 0 := by
  simp [deltaMulti, h]

@[simp] theorem contractUpper_deltaMulti {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (L : Fin r -> Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (K : Fin s -> Idx) :
    contractUpper (deltaMulti L) beta K = beta L K := by
  classical
  unfold contractUpper
  change (∑ A : Fin r -> Idx, deltaMulti L A * beta A K) = beta L K
  calc
    (∑ A : Fin r -> Idx, deltaMulti L A * beta A K)
        = deltaMulti L L * beta L K := by
          exact Fintype.sum_eq_single (α := Fin r -> Idx) (M := Real)
            (f := fun A : Fin r -> Idx => deltaMulti L A * beta A K) L
            (by
              intro A hA
              simp [deltaMulti, hA])
    _ = beta L K := by
          simp [deltaMulti]

private lemma deltaMulti_update_eq_one_iff {Idx : Type*}
    [DecidableEq Idx] {r : ℕ}
    (L A : Fin r -> Idx) (p : Fin r) (m : Idx) :
    deltaMulti L (Function.update A p m) = 1 ↔
      Function.update A p m = L := by
  by_cases h : Function.update A p m = L
  · simp [deltaMulti, h]
  · simp [deltaMulti, h]

private lemma update_eq_of_update_eq {Idx : Type*}
    {r : ℕ}
    {L A : Fin r -> Idx} {p : Fin r} {m : Idx}
    (h : Function.update A p m = L) :
    A = Function.update L p (A p) := by
  funext q
  by_cases hpq : q = p
  · subst hpq
    simp
  · have hq := congrFun h q
    simpa [Function.update, hpq] using hq

private lemma update_value_eq_of_update_eq {Idx : Type*}
    {r : ℕ}
    {L A : Fin r -> Idx} {p : Fin r} {m : Idx}
    (h : Function.update A p m = L) :
    m = L p := by
  have hp := congrFun h p
  simpa using hp

private lemma update_update_same_apply {Idx : Type*}
    {r : ℕ}
    (L : Fin r -> Idx) (p : Fin r) (m : Idx) :
    Function.update (Function.update L p m) p (L p) = L := by
  funext q
  by_cases hpq : q = p
  · subst hpq
    simp
  · simp [Function.update, hpq]

private def updateSwapEquiv {Idx : Type*} {r : ℕ}
    (p : Fin r) : ((Fin r -> Idx) × Idx) ≃ ((Fin r -> Idx) × Idx) where
  toFun Am := (Function.update Am.1 p Am.2, Am.1 p)
  invFun Am := (Function.update Am.1 p Am.2, Am.1 p)
  left_inv := by
    intro Am
    cases Am with
    | mk A m =>
        ext q <;> simp
  right_inv := by
    intro Am
    cases Am with
    | mk A m =>
        ext q <;> simp

private lemma sum_delta_update_pair {Idx : Type*}
    [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (L : Fin r -> Idx) (p : Fin r)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (K : Fin s -> Idx) :
    (∑ A : Fin r -> Idx, ∑ m : Idx,
      R i j m (A p) * deltaMulti L (Function.update A p m) * beta A K)
      =
    ∑ m : Idx, R i j (L p) m *
      beta (Function.update L p m) K := by
  classical
  let F : ((Fin r -> Idx) × Idx) -> Real := fun Am =>
    R i j Am.2 (Am.1 p) *
      deltaMulti L (Function.update Am.1 p Am.2) * beta Am.1 K
  let G : ((Fin r -> Idx) × Idx) -> Real := fun Bm =>
    R i j (Bm.1 p) Bm.2 * deltaMulti L Bm.1 *
      beta (Function.update Bm.1 p Bm.2) K
  have hFG : ∑ Am, F Am = ∑ Bm, G Bm := by
    refine Fintype.sum_equiv (updateSwapEquiv (Idx := Idx) p) F G ?_
    intro Am
    cases Am with
    | mk A m =>
        simp [F, G, updateSwapEquiv]
  have hG :
      (∑ Bm, G Bm) =
        ∑ m : Idx, R i j (L p) m *
          beta (Function.update L p m) K := by
    calc
      (∑ Bm : (Fin r -> Idx) × Idx, G Bm)
          = ∑ B : Fin r -> Idx, ∑ m : Idx, G (B, m) := by
              rw [Fintype.sum_prod_type]
      _ = ∑ B : Fin r -> Idx,
            (if B = L then
              ∑ m : Idx, R i j (L p) m *
                beta (Function.update L p m) K
            else 0) := by
              refine Fintype.sum_congr _ _ ?_
              intro B
              by_cases hB : B = L
              · subst hB
                simp [G, deltaMulti]
              · simp [G, deltaMulti, hB]
      _ = ∑ m : Idx, R i j (L p) m *
            beta (Function.update L p m) K := by
              let S : Real := ∑ m : Idx, R i j (L p) m *
                beta (Function.update L p m) K
              change (∑ B : Fin r -> Idx,
                (if B = L then S else 0)) = S
              calc
                (∑ B : Fin r -> Idx, (if B = L then S else 0))
                    = (if L = L then S else 0) := by
                      refine Fintype.sum_eq_single
                        (α := Fin r -> Idx) (M := Real)
                        (f := fun B : Fin r -> Idx =>
                          if B = L then S else 0) L ?_
                      intro B hB
                      simp [hB]
                _ = S := by simp
  calc
    (∑ A : Fin r -> Idx, ∑ m : Idx,
      R i j m (A p) * deltaMulti L (Function.update A p m) * beta A K)
        = ∑ Am : (Fin r -> Idx) × Idx, F Am := by
            rw [Fintype.sum_prod_type]
    _ = ∑ Bm : (Fin r -> Idx) × Idx, G Bm := hFG
    _ = ∑ m : Idx, R i j (L p) m *
          beta (Function.update L p m) K := hG

private lemma contractUpper_covariantCurvAction_deltaMulti
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (L : Fin r -> Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (K : Fin s -> Idx) :
    contractUpper (covariantCurvAction R i j (deltaMulti L)) beta K =
      -∑ p : Fin r, ∑ m : Idx,
        R i j (L p) m * beta (Function.update L p m) K := by
  classical
  unfold contractUpper covariantCurvAction
  simp_rw [neg_mul]
  calc
    (∑ A : Fin r -> Idx,
      -((∑ q : Fin r, ∑ m : Idx,
          R i j m (A q) * deltaMulti L (Function.update A q m)) *
        beta A K))
        = -∑ A : Fin r -> Idx, (∑ q : Fin r, ∑ m : Idx,
          R i j m (A q) * deltaMulti L (Function.update A q m)) *
            beta A K := by
            simp [Finset.sum_neg_distrib]
    _ = -∑ A : Fin r -> Idx, ∑ q : Fin r, ∑ m : Idx,
          R i j m (A q) * deltaMulti L (Function.update A q m) *
            beta A K := by
            congr 1
            refine Fintype.sum_congr _ _ ?_
            intro A
            simp [Finset.sum_mul, mul_assoc]
    _ = -∑ q : Fin r, ∑ A : Fin r -> Idx, ∑ m : Idx,
          R i j m (A q) * deltaMulti L (Function.update A q m) *
            beta A K := by
            rw [Finset.sum_comm]
    _ = -∑ q : Fin r, ∑ m : Idx,
          R i j (L q) m * beta (Function.update L q m) K := by
            congr 1
            refine Fintype.sum_congr _ _ ?_
            intro q
            exact sum_delta_update_pair R i j L q beta K

theorem contract_covariantCurvAction_deltaMulti_eq_mixedCurvAction
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (L : Fin r -> Idx) (K : Fin s -> Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real) :
    covariantCurvAction R i j
        (contractUpper (deltaMulti L) beta) K -
      contractUpper
        (covariantCurvAction R i j (deltaMulti L)) beta K
      =
        (∑ p : Fin r, ∑ m : Idx,
          R i j (L p) m * beta (Function.update L p m) K) -
        (∑ q : Fin s, ∑ m : Idx,
          R i j m (K q) * beta L (Function.update K q m)) := by
  classical
  rw [contractUpper_covariantCurvAction_deltaMulti]
  unfold covariantCurvAction
  simp_rw [contractUpper_deltaMulti]
  ring

def mixedCurvAction {Idx : Type*} [Fintype Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (L : Fin r -> Idx) (K : Fin s -> Idx) : Real :=
  (∑ p : Fin r, ∑ m : Idx,
    R i j (L p) m * beta (Function.update L p m) K) -
  (∑ q : Fin s, ∑ m : Idx,
    R i j m (K q) * beta L (Function.update K q m))

def MixedRicciIdentityCoord {Idx : Type*} [Fintype Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (commBeta beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real) : Prop :=
  ∀ L K, commBeta L K = mixedCurvAction R i j beta L K

theorem mixedRicciIdentityCoord_of_contract_probe_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (commBeta beta : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commContract : (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commProbe : (Fin r -> Idx) -> (Fin r -> Idx) -> Real)
    (hcontract : ∀ L K,
      contractUpper (deltaMulti L) commBeta K =
        commContract L K - contractUpper (commProbe L) beta K)
    (hcontractCov : ∀ L K,
      commContract L K =
        covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K)
    (hprobeCov : ∀ L A,
      commProbe L A = covariantCurvAction R i j (deltaMulti L) A) :
    MixedRicciIdentityCoord R i j commBeta beta := by
  classical
  intro L K
  have hprobeContract :
      contractUpper (commProbe L) beta K =
        contractUpper (covariantCurvAction R i j (deltaMulti L)) beta K := by
    unfold contractUpper
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [hprobeCov L A]
  have hcomm :
      commBeta L K =
        covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K -
          contractUpper (covariantCurvAction R i j (deltaMulti L)) beta K := by
    calc
      commBeta L K = contractUpper (deltaMulti L) commBeta K := by
          rw [contractUpper_deltaMulti]
      _ = commContract L K - contractUpper (commProbe L) beta K := hcontract L K
      _ = covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K -
            contractUpper (covariantCurvAction R i j (deltaMulti L)) beta K := by
          rw [hcontractCov L K, hprobeContract]
  rw [hcomm, mixedCurvAction]
  exact contract_covariantCurvAction_deltaMulti_eq_mixedCurvAction R i j L K beta

theorem mixedRicciIdentityCoord_of_second_product_identities
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (commBeta beta beta_i beta_j beta_ij beta_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commContract contract_ij contract_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commProbe probe_i probe_j probe_ij probe_ji :
      (Fin r -> Idx) -> (Fin r -> Idx) -> Real)
    (hcommBeta : ∀ L K, commBeta L K = beta_ij L K - beta_ji L K)
    (hcommContract : ∀ L K, commContract L K = contract_ij L K - contract_ji L K)
    (hcommProbe : ∀ L A, commProbe L A = probe_ij L A - probe_ji L A)
    (hprod_ij : ∀ L K,
      contract_ij L K =
        contractUpper (probe_ij L) beta K +
          contractUpper (probe_j L) beta_i K +
          contractUpper (probe_i L) beta_j K +
          contractUpper (deltaMulti L) beta_ij K)
    (hprod_ji : ∀ L K,
      contract_ji L K =
        contractUpper (probe_ji L) beta K +
          contractUpper (probe_i L) beta_j K +
          contractUpper (probe_j L) beta_i K +
          contractUpper (deltaMulti L) beta_ji K)
    (hcontractCov : ∀ L K,
      commContract L K =
        covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K)
    (hprobeCov : ∀ L A,
      commProbe L A = covariantCurvAction R i j (deltaMulti L) A) :
    MixedRicciIdentityCoord R i j commBeta beta := by
  classical
  refine mixedRicciIdentityCoord_of_contract_probe_identities
    R i j commBeta beta commContract commProbe ?_ hcontractCov hprobeCov
  intro L K
  have hprod :=
    contractUpper_commutator_of_second_product_rules
      (Idx := Idx) (r := r) (s := s)
      (theta := deltaMulti L)
      (theta_i := probe_i L)
      (theta_j := probe_j L)
      (theta_ij := probe_ij L)
      (theta_ji := probe_ji L)
      (beta := beta)
      (beta_i := beta_i)
      (beta_j := beta_j)
      (beta_ij := beta_ij)
      (beta_ji := beta_ji)
      (contract_ij := contract_ij L)
      (contract_ji := contract_ji L)
      (hij := hprod_ij L)
      (hji := hprod_ji L)
      K
  calc
    contractUpper (deltaMulti L) commBeta K =
        contractUpper (deltaMulti L)
          (fun A K => beta_ij A K - beta_ji A K) K := by
          unfold contractUpper
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [hcommBeta A K]
    _ = (contract_ij L K - contract_ji L K) -
        contractUpper (fun A => probe_ij L A - probe_ji L A) beta K := hprod
    _ = commContract L K - contractUpper (commProbe L) beta K := by
          rw [hcommContract L K]
          congr 1
          unfold contractUpper
          refine Finset.sum_congr rfl fun A _ => ?_
          rw [hcommProbe L A]

omit [IsManifold I ∞ M] in
theorem coordDeriv_applyInput_eq_contractUpper
    [IsManifold I 1 M]
    [IsManifold I (∞ : WithTop ℕ∞) M]
    {r s : ℕ}
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (T : TensorRSField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r s)
    (theta : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞)) r)
    (x₀ : M) (K : Fin s -> DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E) :
    DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I) (fun x => X x) x₀
        (fun y : M =>
          tensorRSFieldApplyInput (𝕜 := Real) (E := E) (H := H) (I := I)
            (M := M) (∞ : WithTop ℕ∞) T theta y)
        K =
      contractUpper
        (fun L : Fin r -> DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt (I := I) (fun x => X x) x₀
            (fun x => theta x) L)
        (fun L : Fin r -> DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          fun K : Fin s -> DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
            DifferentialGeometry.Tensor.Coordinates.coordComponentRSAt (I := I) (T x₀) L K)
        K +
      contractUpper
        (fun L : Fin r -> DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          DifferentialGeometry.Tensor.Coordinates.coordComponent0SAt (I := I) (theta x₀) L)
        (fun L : Fin r -> DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
          fun K : Fin s -> DifferentialGeometry.Tensor.Coordinates.CoordinateIdx (𝕜 := Real) E =>
            DifferentialGeometry.Tensor.Coordinates.coordDerivRSAt (I := I) (fun x => X x) x₀
              (fun x => T x) L K)
        K := by
  rw [DifferentialGeometry.Tensor.Coordinates.coordDeriv0SAt_applyInput_eq_sum (I := I) X T theta x₀
    K]
  rfl

theorem mixedRicciIdentityCoord_of_coordinate_second_product
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx] {r s : ℕ}
    (R : Idx -> Idx -> Idx -> Idx -> Real) (i j : Idx)
    (commBeta beta beta_i beta_j beta_ij beta_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commContract contract_ij contract_ji :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (commProbe probe_i probe_j probe_ij probe_ji :
      (Fin r -> Idx) -> (Fin r -> Idx) -> Real)
    (prod_ij_left prod_ij_right prod_ji_left prod_ji_right :
      (Fin r -> Idx) -> (Fin s -> Idx) -> Real)
    (hcommBeta : ∀ L K, commBeta L K = beta_ij L K - beta_ji L K)
    (hcommContract : ∀ L K, commContract L K = contract_ij L K - contract_ji L K)
    (hcommProbe : ∀ L A, commProbe L A = probe_ij L A - probe_ji L A)
    (hcontract_ij : ∀ L K,
      contract_ij L K = prod_ij_left L K + prod_ij_right L K)
    (hprod_ij_left : ∀ L K,
      prod_ij_left L K =
        contractUpper (probe_ij L) beta K +
          contractUpper (probe_j L) beta_i K)
    (hprod_ij_right : ∀ L K,
      prod_ij_right L K =
        contractUpper (probe_i L) beta_j K +
          contractUpper (deltaMulti L) beta_ij K)
    (hcontract_ji : ∀ L K,
      contract_ji L K = prod_ji_left L K + prod_ji_right L K)
    (hprod_ji_left : ∀ L K,
      prod_ji_left L K =
        contractUpper (probe_ji L) beta K +
          contractUpper (probe_i L) beta_j K)
    (hprod_ji_right : ∀ L K,
      prod_ji_right L K =
        contractUpper (probe_j L) beta_i K +
          contractUpper (deltaMulti L) beta_ji K)
    (hcontractCov : ∀ L K,
      commContract L K =
        covariantCurvAction R i j (contractUpper (deltaMulti L) beta) K)
    (hprobeCov : ∀ L A,
      commProbe L A = covariantCurvAction R i j (deltaMulti L) A) :
    MixedRicciIdentityCoord R i j commBeta beta := by
  classical
  refine mixedRicciIdentityCoord_of_second_product_identities
    R i j commBeta beta beta_i beta_j beta_ij beta_ji
    commContract contract_ij contract_ji
    commProbe probe_i probe_j probe_ij probe_ji
    hcommBeta hcommContract hcommProbe ?_ ?_ hcontractCov hprobeCov
  · intro L K
    exact contractUpper_second_product_of_first_product_rules
      (Idx := Idx) (r := r) (s := s)
      (theta := deltaMulti L)
      (theta_i := probe_i L)
      (theta_j := probe_j L)
      (theta_ij := probe_ij L)
      (beta := beta)
      (beta_i := beta_i)
      (beta_j := beta_j)
      (beta_ij := beta_ij)
      (contract_ij := contract_ij L)
      (left := prod_ij_left L)
      (right := prod_ij_right L)
      (hcontract := hcontract_ij L)
      (hleft := hprod_ij_left L)
      (hright := hprod_ij_right L)
      K
  · intro L K
    exact contractUpper_second_product_of_first_product_rules
      (Idx := Idx) (r := r) (s := s)
      (theta := deltaMulti L)
      (theta_i := probe_j L)
      (theta_j := probe_i L)
      (theta_ij := probe_ji L)
      (beta := beta)
      (beta_i := beta_j)
      (beta_j := beta_i)
      (beta_ij := beta_ji)
      (contract_ij := contract_ji L)
      (left := prod_ji_left L)
      (right := prod_ji_right L)
      (hcontract := hcontract_ji L)
      (hleft := hprod_ji_left L)
      (hright := hprod_ji_right L)
      K

end MixedComponentAlgebra

end DifferentialGeometry.Tensor.RicciIdentity
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/RicciIdentity/MixedComponents.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/CurvatureAction.lean ======
section

open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Tensor.RSTensor

open Bundle DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def oneFormAtSlot0S {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (slots : Fin s → TangentSpace I x) (q : Fin s) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  dualToCotangent (I := I)
    { toFun := fun W : TangentSpace I x => alpha (Function.update slots q W)
      map_add' := by
        intro A B
        exact alpha.map_update_add slots q A B
      map_smul' := by
        intro c A
        rw [alpha.map_update_smul]
        simp [smul_eq_mul] }

abbrev freezeSlot0SAt {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (slots : Fin s → TangentSpace I x) (q : Fin s) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  oneFormAtSlot0S (I := I) alpha slots q

@[simp] theorem oneFormAtSlot0S_apply {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (slots : Fin s → TangentSpace I x) (q : Fin s) (W : TangentSpace I x) :
    oneFormAtSlot0S (I := I) alpha slots q (fun _ : Fin 1 => W) =
      alpha (Function.update slots q W) := by
  change Tensor0SSpace.eval
      (dualToCotangent (I := I)
        { toFun := fun W : TangentSpace I x => alpha (Function.update slots q W)
          map_add' := by
            intro A B
            exact alpha.map_update_add slots q A B
          map_smul' := by
            intro c A
            rw [alpha.map_update_smul]
            simp [smul_eq_mul] })
      (fun _ : Fin 1 => W) = alpha (Function.update slots q W)
  exact dualToCotangent_apply _ W

def curvatureAction0SAtSlots {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (slots : Fin s → TangentSpace I x)
    (Rslot : Fin s → TangentSpace I x) : Real :=
  -∑ q : Fin s, alpha (Function.update slots q (Rslot q))

def curvatureAction0SOperatorAt {x : M} {s : ℕ}
    (R :
      TangentSpace I x → TangentSpace I x → TangentSpace I x →
        TangentSpace I x)
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (X Y : TangentSpace I x) (slots : Fin s → TangentSpace I x) : Real :=
  curvatureAction0SAtSlots (I := I) alpha slots
    (fun q : Fin s => R X Y (slots q))

def curvatureAction0SAt
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (X Y : TangentSpace I x) (slots : Fin s → TangentSpace I x) : Real :=
  -∑ q : Fin s,
    Rm13 x (oneFormAtSlot0S (I := I) alpha slots q)
      (vec3 X Y (slots q))

def torsionCorrection0SAt {x : M} {s : ℕ}
    (nablaAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 1) x)
    (T : TangentSpace I x) (slots : Fin s → TangentSpace I x) : Real :=
  nablaAlpha (Fin.cons T slots)

def Tensor0SRicciIdentityAt
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x) :
    Prop :=
  ∀ X Y : TangentSpace I x, ∀ slots : Fin s → TangentSpace I x,
    nabla2Alpha (metricTraceInput (I := I) X Y slots) -
        nabla2Alpha (metricTraceInput (I := I) Y X slots) =
      curvatureAction0SAt (I := I) Rm13 alpha X Y slots

def Tensor0SRicciIdentityWithTorsionAt
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 1) x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (torsion : TangentSpace I x → TangentSpace I x → TangentSpace I x) :
    Prop :=
  ∀ X Y : TangentSpace I x, ∀ slots : Fin s → TangentSpace I x,
    nabla2Alpha (metricTraceInput (I := I) X Y slots) -
        nabla2Alpha (metricTraceInput (I := I) Y X slots) =
      curvatureAction0SAt (I := I) Rm13 alpha X Y slots -
        torsionCorrection0SAt (I := I) nablaAlpha (torsion X Y) slots

@[simp] theorem oneFormAtSlot0S_fin1_eq {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (slots : Fin 1 → TangentSpace I x) :
    oneFormAtSlot0S (I := I) alpha slots 0 = alpha := by
  ext v
  have hv : (fun _ : Fin 1 => v 0) = v := by
    funext q
    fin_cases q
    rfl
  rw [← hv, oneFormAtSlot0S_apply]
  have hupdate :
      Function.update slots (0 : Fin 1) (v 0) = fun _ : Fin 1 => v 0 := by
    funext q
    fin_cases q
    simp
  simp [hupdate]

theorem curvatureAction0SAt_eq_slots_of_apply
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (X Y : TangentSpace I x) (slots : Fin s → TangentSpace I x)
    (Rslot : Fin s → TangentSpace I x)
    (hR : ∀ q : Fin s,
      Rm13 x (oneFormAtSlot0S (I := I) alpha slots q)
          (vec3 X Y (slots q)) =
        alpha (Function.update slots q (Rslot q))) :
    curvatureAction0SAt (I := I) Rm13 alpha X Y slots =
      curvatureAction0SAtSlots (I := I) alpha slots Rslot := by
  change
    -∑ q : Fin s,
      Rm13 x (oneFormAtSlot0S (I := I) alpha slots q)
        (vec3 X Y (slots q)) =
    -∑ q : Fin s, alpha (Function.update slots q (Rslot q))
  congr 1
  refine Finset.sum_congr rfl ?_
  intro q _
  exact hR q

theorem curvatureAction0SAt_eq_operator_of_apply
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M} {s : ℕ}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (R :
      TangentSpace I x → TangentSpace I x → TangentSpace I x →
        TangentSpace I x)
    (X Y : TangentSpace I x) (slots : Fin s → TangentSpace I x)
    (hR : ∀ q : Fin s,
      Rm13 x (oneFormAtSlot0S (I := I) alpha slots q)
          (vec3 X Y (slots q)) =
        alpha (Function.update slots q (R X Y (slots q)))) :
    curvatureAction0SAt (I := I) Rm13 alpha X Y slots =
      curvatureAction0SOperatorAt (I := I) R alpha X Y slots := by
  simpa [curvatureAction0SOperatorAt] using
    curvatureAction0SAt_eq_slots_of_apply (I := I) Rm13 alpha X Y slots
      (fun q : Fin s => R X Y (slots q)) hR

theorem curvatureAction0SAt_eq_slots_connectionRiemannCurvature
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {Rm13 : Tensor13Section (I := I) (M := M)}
    {s : ℕ} {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (Xsec Ysec : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (Vsec : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hRm13 : rm13RealizesConnection (I := I) cov Rm13) :
    curvatureAction0SAt (I := I) Rm13 alpha (Xsec x) (Ysec x)
        (fun q : Fin s => Vsec q x) =
      curvatureAction0SAtSlots (I := I) alpha (fun q : Fin s => Vsec q x)
        (fun q : Fin s =>
          (connectionRiemannCurvatureField (I := I) cov
            (fun p : M => Xsec p) (fun p : M => Ysec p)
            (fun p : M => Vsec q p)) x) := by
  refine curvatureAction0SAt_eq_slots_of_apply
    (I := I) Rm13 alpha (Xsec x) (Ysec x) (fun q : Fin s => Vsec q x)
    (fun q : Fin s =>
      (connectionRiemannCurvatureField (I := I) cov
        (fun p : M => Xsec p) (fun p : M => Ysec p)
        (fun p : M => Vsec q p)) x) ?_
  intro q
  have hRm := hRm13 Xsec Ysec (Vsec q) x
    (oneFormAtSlot0S (I := I) alpha (fun r : Fin s => Vsec r x) q)
  simpa [cotangentToDual_apply, oneFormAtSlot0S_apply] using hRm

theorem curvatureAction0SAt_eq_neg_sum_connectionRiemannCurvature
    {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {Rm13 : Tensor13Section (I := I) (M := M)}
    {s : ℕ} {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (Xsec Ysec : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (Vsec : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hRm13 : rm13RealizesConnection (I := I) cov Rm13) :
    curvatureAction0SAt (I := I) Rm13 alpha (Xsec x) (Ysec x)
        (fun q : Fin s => Vsec q x) =
      -∑ q : Fin s,
        alpha
          (Function.update (fun r : Fin s => Vsec r x) q
            ((connectionRiemannCurvatureField (I := I) cov
              (fun p : M => Xsec p) (fun p : M => Ysec p)
              (fun p : M => Vsec q p)) x)) := by
  simpa [curvatureAction0SAtSlots] using
    curvatureAction0SAt_eq_slots_connectionRiemannCurvature
      (I := I) (cov := cov) (Rm13 := Rm13)
      alpha Xsec Ysec Vsec hRm13

end DifferentialGeometry.Tensor.RSTensor
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/CurvatureAction.lean ======

-- ====== begin DifferentialGeometry/Tensor/SlotAlgebra.lean ======
section


open scoped BigOperators

namespace DifferentialGeometry.Tensor.SlotAlgebra

lemma sum_fin3_fun_eq_triple
    {R ι : Type*} [AddCommMonoid R] [Mul R] [Fintype ι]
    (A B C : ι -> R) (K : ι -> ι -> ι -> R) :
    (∑ r : Fin 3 -> ι, A (r 0) * B (r 1) * C (r 2) * K (r 0) (r 1) (r 2)) =
      ∑ i : ι, ∑ k : ι, ∑ j : ι, A i * B k * C j * K i k j := by
  classical
  let e : (Fin 3 -> ι) ≃ ((ι × ι) × ι) := {
    toFun := fun r => ((r 0, r 1), r 2)
    invFun := fun p q =>
      if q = (0 : Fin 3) then p.1.1
      else if q = (1 : Fin 3) then p.1.2
      else p.2
    left_inv := by
      intro r
      funext q
      fin_cases q <;> simp
    right_inv := by
      intro p
      rcases p with ⟨⟨i, k⟩, j⟩
      simp }
  calc
    (∑ r : Fin 3 -> ι, A (r 0) * B (r 1) * C (r 2) * K (r 0) (r 1) (r 2))
        =
      ∑ p : (ι × ι) × ι,
        A p.1.1 * B p.1.2 * C p.2 * K p.1.1 p.1.2 p.2 := by
        exact Fintype.sum_equiv e _ _ (by
          intro r
          simp [e])
    _ = ∑ i : ι, ∑ k : ι, ∑ j : ι, A i * B k * C j * K i k j := by
      simp [Fintype.sum_prod_type]

lemma double_sum_sub_eq_diag_sub_diag_of_offdiag_swap
    {ι A : Type*} [Fintype ι] [AddCommGroup A]
    (F G : ι → ι → A)
    (h : ∀ q p, q ≠ p → F q p = G p q) :
    (∑ q, ∑ p, F q p) - (∑ q, ∑ p, G q p) =
      (∑ q, F q q) - (∑ q, G q q) := by
  classical
  have hdecomp (H : ι → ι → A) :
      (∑ q, ∑ p, H q p) =
        (∑ q, H q q) + (∑ q, ∑ p, if p = q then 0 else H q p) := by
    calc
      (∑ q, ∑ p, H q p)
          =
          ∑ q, ∑ p,
            ((if p = q then H q p else 0) + (if p = q then 0 else H q p)) := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            refine Finset.sum_congr rfl ?_
            intro p hp
            by_cases hpq : p = q <;> simp [hpq]
      _ =
          ∑ q,
            ((∑ p, if p = q then H q p else 0) +
              (∑ p, if p = q then 0 else H q p)) := by
            simp [Finset.sum_add_distrib]
      _ =
          ∑ q, (H q q + (∑ p, if p = q then 0 else H q p)) := by
            refine Finset.sum_congr rfl ?_
            intro q hq
            have hsingle :
                (∑ p : ι, if p = q then H q p else (0 : A)) = H q q := by
              simp
            rw [hsingle]
      _ =
          (∑ q, H q q) + (∑ q, ∑ p, if p = q then 0 else H q p) := by
            simp [Finset.sum_add_distrib]
  have hoff :
      (∑ q, ∑ p, if p = q then 0 else F q p) =
        (∑ q, ∑ p, if p = q then 0 else G q p) := by
    calc
      (∑ q, ∑ p, if p = q then 0 else F q p)
          = (∑ p, ∑ q, if p = q then 0 else F q p) := by
            rw [Finset.sum_comm]
      _ = (∑ p, ∑ q, if p = q then 0 else G p q) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            refine Finset.sum_congr rfl ?_
            intro q hq
            by_cases hpq : p = q
            · simp [hpq]
            · have hqp : q ≠ p := fun h' => hpq h'.symm
              simp [hpq, h q p hqp]
      _ = (∑ q, ∑ p, if p = q then 0 else G q p) := by
            refine Finset.sum_congr rfl ?_
            intro p hp
            refine Finset.sum_congr rfl ?_
            intro q hq
            by_cases hpq : p = q
            · subst q
              simp
            · have hqp : q ≠ p := fun h' => hpq h'.symm
              simp [hpq, hqp]
  calc
    (∑ q, ∑ p, F q p) - (∑ q, ∑ p, G q p)
        =
        ((∑ q, F q q) + (∑ q, ∑ p, if p = q then 0 else F q p)) -
          ((∑ q, G q q) + (∑ q, ∑ p, if p = q then 0 else G q p)) := by
          rw [hdecomp F, hdecomp G]
    _ = (∑ q, F q q) - (∑ q, G q q) := by
          rw [hoff]
          abel

lemma double_update_sum_cancel_diag
    {ι V A : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup A]
    (eval : (ι → V) → A)
    (slots X Y XY YX : ι → V) :
    - (∑ q, ∑ p,
        eval
          (Function.update
            (Function.update slots q (Y q))
            p
            (if p = q then XY q else X p)))
      + (∑ q, ∑ p,
        eval
          (Function.update
            (Function.update slots q (X q))
            p
            (if p = q then YX q else Y p)))
      =
    - (∑ q, eval (Function.update slots q (XY q)))
      + (∑ q, eval (Function.update slots q (YX q))) := by
  classical
  let F : ι → ι → A :=
    fun q p =>
      eval
        (Function.update
          (Function.update slots q (Y q))
          p
          (if p = q then XY q else X p))
  let G : ι → ι → A :=
    fun q p =>
      eval
        (Function.update
          (Function.update slots q (X q))
          p
          (if p = q then YX q else Y p))
  let SF : A := ∑ q, ∑ p, F q p
  let SG : A := ∑ q, ∑ p, G q p
  let DF0 : A := ∑ q, F q q
  let DG0 : A := ∑ q, G q q
  let DF : A := ∑ q, eval (Function.update slots q (XY q))
  let DG : A := ∑ q, eval (Function.update slots q (YX q))
  have hswap : ∀ q p, q ≠ p → F q p = G p q := by
    intro q p hqp
    dsimp [F, G]
    have hpq : p ≠ q := fun h' => hqp h'.symm
    rw [ite_eq_right hpq, ite_eq_right hqp]
    exact congrArg eval
      (Function.update_comm hqp (Y q) (X p) slots)
  have hdiag0 : SF - SG = DF0 - DG0 := by
    dsimp [SF, SG, DF0, DG0]
    exact double_sum_sub_eq_diag_sub_diag_of_offdiag_swap F G hswap
  have hDF : DF0 = DF := by
    dsimp [DF0, DF, F]
    refine Finset.sum_congr rfl ?_
    intro q hq
    simp
  have hDG : DG0 = DG := by
    dsimp [DG0, DG, G]
    refine Finset.sum_congr rfl ?_
    intro q hq
    simp
  have hdiag : SF - SG = DF - DG := by
    rw [hdiag0, hDF, hDG]
  change -SF + SG = -DF + DG
  calc
    -SF + SG = -(SF - SG) := by abel
    _ = -(DF - DG) := by rw [hdiag]
    _ = -DF + DG := by abel

lemma sum_update_finCons_of_cons
    {s : ℕ} {V A : Type*} [AddCommMonoid A]
    (F : (Fin (s + 1) → V) → A)
    (head dHead : V) (tail dTail : Fin s → V) :
    (∑ a : Fin (s + 1),
      F (Function.update (Fin.cons head tail : Fin (s + 1) → V) a
        ((Fin.cons dHead dTail : Fin (s + 1) → V) a))) =
      F (Fin.cons dHead tail) +
        ∑ q : Fin s, F (Fin.cons head (Function.update tail q (dTail q))) := by
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.update_cons_zero, Fin.cons_succ, ← Fin.cons_update]

lemma sum_update_finCons
    {s : ℕ} {V A : Type*} [AddCommMonoid A]
    (F : (Fin (s + 1) → V) → A)
    (head : V) (tail : Fin s → V) (d : Fin (s + 1) → V) :
    (∑ a : Fin (s + 1),
      F (Function.update (Fin.cons head tail : Fin (s + 1) → V) a
        (d a))) =
      F (Fin.cons (d 0) tail) +
        ∑ q : Fin s, F (Fin.cons head (Function.update tail q (d q.succ))) := by
  simpa only [Fin.cons_self_tail, Fin.tail] using
    sum_update_finCons_of_cons
      (F := F) (head := head) (dHead := d 0) (tail := tail)
      (dTail := Fin.tail d)

lemma sum_rotate3
    {ι κ ι' A : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [AddCommMonoid A] (F : ι → κ → ι' → A) :
    (∑ i : ι, ∑ k : κ, ∑ j : ι', F i k j) =
      ∑ j : ι', ∑ i : ι, ∑ k : κ, F i k j := by
  calc
    (∑ i : ι, ∑ k : κ, ∑ j : ι', F i k j)
        = ∑ i : ι, ∑ j : ι', ∑ k : κ, F i k j := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ j : ι', ∑ i : ι, ∑ k : κ, F i k j := by
          rw [Finset.sum_comm]

lemma sum_rotate4
    {ι κ ι' κ' A : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] [AddCommMonoid A] (F : ι → κ → ι' → κ' → A) :
    (∑ i : ι, ∑ k : κ, ∑ l : ι', ∑ m : κ', F i k l m) =
      ∑ m : κ', ∑ i : ι, ∑ k : κ, ∑ l : ι', F i k l m := by
  calc
    (∑ i : ι, ∑ k : κ, ∑ l : ι', ∑ m : κ', F i k l m)
        = ∑ i : ι, ∑ k : κ, ∑ m : κ', ∑ l : ι', F i k l m := by
          refine Finset.sum_congr rfl ?_
          intro i _
          refine Finset.sum_congr rfl ?_
          intro k _
          rw [Finset.sum_comm]
    _ = ∑ m : κ', ∑ i : ι, ∑ k : κ, ∑ l : ι', F i k l m := by
          rw [sum_rotate3]

lemma sum_rotate4_two
    {ι κ ι' κ' A : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [Fintype κ'] [AddCommMonoid A] (F : ι → κ → ι' → κ' → A) :
    (∑ i : ι, ∑ k : κ, ∑ l : ι', ∑ m : κ', F i k l m) =
      ∑ l : ι', ∑ m : κ', ∑ i : ι, ∑ k : κ, F i k l m := by
  calc
    (∑ i : ι, ∑ k : κ, ∑ l : ι', ∑ m : κ', F i k l m)
        = ∑ i : ι, ∑ l : ι', ∑ k : κ, ∑ m : κ', F i k l m := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [Finset.sum_comm]
    _ = ∑ l : ι', ∑ i : ι, ∑ k : κ, ∑ m : κ', F i k l m := by
          rw [Finset.sum_comm]
    _ = ∑ l : ι', ∑ m : κ', ∑ i : ι, ∑ k : κ, F i k l m := by
          refine Finset.sum_congr rfl ?_
          intro l _
          rw [sum_rotate3]

lemma sum_mul_right3
    {ι κ ι' R : Type*} [Fintype ι] [Fintype κ] [Fintype ι']
    [NonUnitalNonAssocSemiring R] (F : ι → κ → ι' → R) (c : ι' → R) :
    (∑ j : ι', (∑ i : ι, ∑ k : κ, F i k j) * c j) =
      ∑ i : ι, ∑ k : κ, ∑ j : ι', F i k j * c j := by
  calc
    (∑ j : ι', (∑ i : ι, ∑ k : κ, F i k j) * c j)
        = ∑ j : ι', ∑ i : ι, ∑ k : κ, F i k j * c j := by
          refine Finset.sum_congr rfl ?_
          intro j _
          simp [Finset.sum_mul]
    _ = ∑ i : ι, ∑ k : κ, ∑ j : ι', F i k j * c j := by
          rw [← sum_rotate3]

end DifferentialGeometry.Tensor.SlotAlgebra
end
-- ====== end DifferentialGeometry/Tensor/SlotAlgebra.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/RicciIdentity/OneForm/Realization.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Tensor.RicciIdentity

attribute [local instance] Fintype.ofFinite Classical.propDecidable

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.SlotAlgebra
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

abbrev Tensor0SSection (s : ℕ) :=
  Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (∞ : WithTop ℕ∞) s

abbrev OneFormSection :=
  Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (∞ : WithTop ℕ∞) 1

abbrev TwoTensorSection :=
  Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    (∞ : WithTop ℕ∞) 2

def NablaOneFormRealizesAt
    [IsManifold I 1 M] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (alpha : OneFormSection (I := I) (M := M))
    (nablaAlpha : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M) : Prop :=
  ∀ (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
      (Y : TangentSpace I x),
    nablaAlpha x (vec2 (X x) Y) =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov X alpha x (fun _ : Fin 1 => Y)

def NablaOneFormRealizes
    [IsManifold I 1 M] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (alpha : OneFormSection (I := I) (M := M))
    (nablaAlpha : TwoTensorSection (I := I) (M := M)) : Prop :=
  ∀ x : M, NablaOneFormRealizesAt (I := I) cov alpha (fun y => nablaAlpha y) x

def Nabla2OneFormRealizesAt
    [IsManifold I 1 M] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (alpha : OneFormSection (I := I) (M := M))
    (nablaAlpha : TwoTensorSection (I := I) (M := M))
    (x : M)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Prop :=
  NablaOneFormRealizes (I := I) cov alpha nablaAlpha ∧
    ∀ (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
        (Y Z : TangentSpace I x),
      nabla2Alpha (vec3 (X x) Y Z) =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          2 cov X nablaAlpha x (vec2 Y Z)

theorem nabla2OneFormRealizesAt_first
    [IsManifold I 1 M] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (alpha : OneFormSection (I := I) (M := M))
    (nablaAlpha : TwoTensorSection (I := I) (M := M))
    (x : M)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (h : Nabla2OneFormRealizesAt (I := I) cov alpha nablaAlpha x nabla2Alpha) :
    NablaOneFormRealizes (I := I) cov alpha nablaAlpha :=
  h.1

theorem nabla2OneFormRealizesAt_apply
    [IsManifold I 1 M] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (alpha : OneFormSection (I := I) (M := M))
    (nablaAlpha : TwoTensorSection (I := I) (M := M))
    (x : M)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (h : Nabla2OneFormRealizesAt (I := I) cov alpha nablaAlpha x nabla2Alpha)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (Y Z : TangentSpace I x) :
    nabla2Alpha (vec3 (X x) Y Z) =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov X nablaAlpha x (vec2 Y Z) :=
  h.2 X Y Z

theorem nabla2OneFormRealizesAt_of_totalNabla
    [IsManifold I 1 M] [IsManifold I 2 M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (alpha : OneFormSection (I := I) (M := M))
    (nablaAlpha : TwoTensorSection (I := I) (M := M))
    (nabla2AlphaSec :
      Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        (n := (∞ : WithTop ℕ∞)) 3)
    (h1 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 1 cov alpha nablaAlpha)
    (h2 : TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H)
      (I := I) (M := M) 2 cov nablaAlpha nabla2AlphaSec)
    (x : M) :
    Nabla2OneFormRealizesAt (I := I) cov alpha nablaAlpha x
      (nabla2AlphaSec x) := by
  constructor
  · intro y X Y
    have h := h1 X y (fun _ : Fin 1 => Y)
    have hslots :
        Fin.cons (X y) (fun _ : Fin 1 => Y) = vec2 (I := I) (X y) Y := by
      funext i
      fin_cases i <;> simp [vec2, DifferentialGeometry.Geometry.Curvature.vec2]
    rw [hslots] at h
    exact h
  · intro X Y Z
    have h := h2 X x (vec2 (I := I) Y Z)
    have hslots :
        Fin.cons (X x) (vec2 (I := I) Y Z) = vec3 (I := I) (X x) Y Z := by
      funext i
      fin_cases i
      · simp [Fin.cons_zero, vec3, DifferentialGeometry.Geometry.Curvature.vec3]
      · change (vec2 (I := I) Y Z) 0 = Y
        simp [vec2, DifferentialGeometry.Geometry.Curvature.vec2]
      · change (vec2 (I := I) Y Z) 1 = Z
        simp [vec2, DifferentialGeometry.Geometry.Curvature.vec2]
    rw [hslots] at h
    exact h

def Nabla2DuTrailingSymmCoord {Idx : Type*}
    (U : Idx -> Idx -> Idx -> Real) : Prop :=
  ∀ i j k : Idx, U i j k = U i k j

def OneFormRicciIdentityCoord {Idx : Type*}
    (U curvatureAction : Idx -> Idx -> Idx -> Real) : Prop :=
  ∀ i k j : Idx, U i k j - U k i j = curvatureAction i k j

def CurvatureActionTraceEqualsRicGradCoord {Idx : Type*} [Fintype Idx]
    (gInv : Idx -> Idx -> Real)
    (curvatureAction : Idx -> Idx -> Idx -> Real)
    (ricGrad : Idx -> Real) : Prop :=
  ∀ k : Idx,
    (∑ i : Idx, ∑ j : Idx, gInv i j * curvatureAction i k j) = ricGrad k

theorem oneFormRicciTraceCommCoord_of_identities {Idx : Type*} [Fintype Idx]
    (gInv : Idx -> Idx -> Real)
    (U curvatureAction : Idx -> Idx -> Idx -> Real)
    (ricGrad : Idx -> Real)
    (h_symm : Nabla2DuTrailingSymmCoord U)
    (h_comm : OneFormRicciIdentityCoord U curvatureAction)
    (h_trace : CurvatureActionTraceEqualsRicGradCoord gInv curvatureAction ricGrad) :
    ∀ k : Idx,
      (∑ i : Idx, ∑ j : Idx, gInv i j * U i j k) =
        (∑ i : Idx, ∑ j : Idx, gInv i j * U k i j) + ricGrad k := by
  intro k
  calc
    (∑ i : Idx, ∑ j : Idx, gInv i j * U i j k)
        = ∑ i : Idx, ∑ j : Idx, gInv i j * U i k j := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [h_symm i j k]
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j * (U k i j + curvatureAction i k j) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          have h : U i k j = U k i j + curvatureAction i k j := by
            calc
              U i k j = (U i k j - U k i j) + U k i j := by ring
              _ = curvatureAction i k j + U k i j := by rw [h_comm i k j]
              _ = U k i j + curvatureAction i k j := by ring
          rw [h]
    _ = (∑ i : Idx, ∑ j : Idx, gInv i j * U k i j) +
        (∑ i : Idx, ∑ j : Idx, gInv i j * curvatureAction i k j) := by
          simp_rw [mul_add]
          simp_rw [Finset.sum_add_distrib]
    _ = (∑ i : Idx, ∑ j : Idx, gInv i j * U k i j) + ricGrad k := by
          rw [h_trace k]

def OneFormThirdCovDerivCommAt
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Prop :=
  ∀ X Y Z : TangentSpace I x,
    nabla2Alpha (vec3 X Y Z) - nabla2Alpha (vec3 Y X Z) =
      -Rm13 x alpha (vec3 X Y Z)

theorem one_form_third_covDeriv_comm
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (h : OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha)
    (X Y Z : TangentSpace I x) :
    nabla2Alpha (vec3 X Y Z) - nabla2Alpha (vec3 Y X Z) =
      -Rm13 x alpha (vec3 X Y Z) :=
  h X Y Z

def swapFirstTwo0S {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x :=
  A.domDomCongr (Equiv.swap (0 : Fin 3) 1)

omit [FiniteDimensional ℝ E] in
@[simp] theorem swapFirstTwo0S_apply_vec3 {x : M}
    (A : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (X Y Z : TangentSpace I x) :
    swapFirstTwo0S (I := I) A (vec3 X Y Z) = A (vec3 Y X Z) := by
  change A (fun i => (vec3 X Y Z) ((Equiv.swap (0 : Fin 3) 1) i)) =
    A (vec3 Y X Z)
  congr 1
  funext q
  fin_cases q <;> simp [Equiv.swap_apply_def, vec3, DifferentialGeometry.Geometry.Curvature.vec3]

theorem one_form_third_comm_of_coord
    {Idx : Type*} [Finite Idx]
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (hcoord : ∀ slots : Fin 3 -> Idx,
      nabla2Alpha (fun a => basis (slots a)) -
        nabla2Alpha (fun a => basis (slots ((Equiv.swap (0 : Fin 3) 1) a))) =
          -Rm13 x alpha (fun a => basis (slots a))) :
    OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha := by
  have htensor :
      nabla2Alpha - swapFirstTwo0S (I := I) nabla2Alpha = -Rm13 x alpha := by
    apply ext0S_basis (I := I) basis
    intro slots
    change nabla2Alpha (fun a ↦ basis (slots a)) -
        nabla2Alpha (fun a ↦ basis (slots ((Equiv.swap (0 : Fin 3) 1) a))) =
      -Rm13 x alpha (fun a ↦ basis (slots a))
    exact hcoord slots
  intro X Y Z
  have h_eval := congrArg
    (fun A :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x =>
        A (vec3 X Y Z)) htensor
  change nabla2Alpha (vec3 X Y Z) -
      swapFirstTwo0S (I := I) nabla2Alpha (vec3 X Y Z) =
    -(Rm13 x alpha (vec3 X Y Z)) at h_eval
  rw [swapFirstTwo0S_apply_vec3] at h_eval
  exact h_eval

theorem one_form_third_comm_of_coord_ijk
    {Idx : Type*} [Finite Idx]
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (hcoord : ∀ i k j : Idx,
      nabla2Alpha (vec3 (basis i) (basis k) (basis j)) -
        nabla2Alpha (vec3 (basis k) (basis i) (basis j)) =
          -Rm13 x alpha (vec3 (basis i) (basis k) (basis j))) :
    OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha :=
  one_form_third_comm_of_coord (I := I) Rm13 alpha basis nabla2Alpha fun slots => by
    have h := hcoord (slots 0) (slots 1) (slots 2)
    have hslots :
        (fun a => basis (slots a)) =
          vec3 (basis (slots 0)) (basis (slots 1)) (basis (slots 2)) := by
      funext q
      fin_cases q <;> simp [vec3, DifferentialGeometry.Geometry.Curvature.vec3]
    have hswap :
        (fun a => basis (slots ((Equiv.swap (0 : Fin 3) 1) a))) =
          vec3 (basis (slots 1)) (basis (slots 0)) (basis (slots 2)) := by
      funext q
      fin_cases q <;> simp [Equiv.swap_apply_def, vec3,
        DifferentialGeometry.Geometry.Curvature.vec3]
    simpa [hslots, hswap] using h

def OneFormLastTwoSymmAt {x : M}
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Prop :=
  ∀ X Y Z : TangentSpace I x,
    nabla2Alpha (vec3 X Y Z) = nabla2Alpha (vec3 X Z Y)

omit [FiniteDimensional ℝ E] in
theorem one_form_last_two_symm {x : M}
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (h : OneFormLastTwoSymmAt (I := I) nabla2Alpha)
    (X Y Z : TangentSpace I x) :
    nabla2Alpha (vec3 X Y Z) = nabla2Alpha (vec3 X Z Y) :=
  h X Y Z

def traceNablaOneFormAt
    {Idx : Type*} [Fintype Idx]
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (Y : TangentSpace I x) : Real :=
  ∑ i : Idx, ∑ j : Idx,
    gInv i j * nabla2Alpha (vec3 Y (basis i) (basis j))

def OneFormRicciTraceCommWithVectorAt
    {Idx : Type*} [Fintype Idx]
    (Ric : Tensor02Section (I := I) (M := M))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (curvatureVector : TangentSpace I x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Prop :=
  ∀ Y : TangentSpace I x,
    roughLap1FormAt (I := I) basis gInv nabla2Alpha Y =
      traceNablaOneFormAt (I := I) basis gInv nabla2Alpha Y +
        Ric x (vec2 Y curvatureVector)

def nabla2OneFormCoord
    {Idx : Type*}
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (i j k : Idx) : Real :=
  nabla2Alpha (vec3 (basis i) (basis j) (basis k))

def curvatureActionOnOneFormCoord
    {Idx : Type*}
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (i k j : Idx) : Real :=
  -Rm13 x alpha (vec3 (basis i) (basis k) (basis j))

def ricciVectorCoord
    {Idx : Type*}
    (Ric : Tensor02Section (I := I) (M := M))
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (curvatureVector : TangentSpace I x)
    (k : Idx) : Real :=
  Ric x (vec2 (basis k) curvatureVector)

omit [FiniteDimensional ℝ E] in
theorem nabla2OneFormTrailingSymmCoord_of_tensor
    {Idx : Type*}
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (hsymm : OneFormLastTwoSymmAt (I := I) nabla2Alpha) :
    Nabla2DuTrailingSymmCoord
      (nabla2OneFormCoord (I := I) basis nabla2Alpha) := by
  intro i j k
  exact hsymm (basis i) (basis j) (basis k)

theorem oneFormRicciIdentityCoord_of_tensor
    {Idx : Type*}
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (hcomm : OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha) :
    OneFormRicciIdentityCoord
      (nabla2OneFormCoord (I := I) basis nabla2Alpha)
      (curvatureActionOnOneFormCoord (I := I) Rm13 alpha basis) := by
  intro i k j
  exact hcomm (basis i) (basis k) (basis j)

theorem oneFormRicciTraceComm_basisCoord_of_identities
    {Idx : Type*} [Fintype Idx]
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (curvatureVector : TangentSpace I x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (h_symm : Nabla2DuTrailingSymmCoord
      (nabla2OneFormCoord (I := I) basis nabla2Alpha))
    (h_comm : OneFormRicciIdentityCoord
      (nabla2OneFormCoord (I := I) basis nabla2Alpha)
      (curvatureActionOnOneFormCoord (I := I) Rm13 alpha basis))
    (h_trace : CurvatureActionTraceEqualsRicGradCoord gInv
      (curvatureActionOnOneFormCoord (I := I) Rm13 alpha basis)
      (ricciVectorCoord (I := I) Ric basis curvatureVector)) :
    ∀ k : Idx,
      (∑ i : Idx, ∑ j : Idx,
        gInv i j * nabla2OneFormCoord (I := I) basis nabla2Alpha i j k) =
        (∑ i : Idx, ∑ j : Idx,
          gInv i j * nabla2OneFormCoord (I := I) basis nabla2Alpha k i j) +
          ricciVectorCoord (I := I) Ric basis curvatureVector k :=
  oneFormRicciTraceCommCoord_of_identities gInv
    (nabla2OneFormCoord (I := I) basis nabla2Alpha)
    (curvatureActionOnOneFormCoord (I := I) Rm13 alpha basis)
    (ricciVectorCoord (I := I) Ric basis curvatureVector)
    h_symm h_comm h_trace

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem metricTraceInput_one_eq_vec3 {x : M}
    (X Y Z : TangentSpace I x) :
    metricTraceInput (I := I) X Y (fun _ : Fin 1 => Z) = vec3 X Y Z := by
  funext q
  fin_cases q
  · simp [metricTraceInput, vec3, DifferentialGeometry.Geometry.Curvature.vec3]
  · change
      Fin.cases X (fun i : Fin 2 => Fin.cases Y (fun _ : Fin 1 => Z) i)
          (Fin.succ 0) = Y
    rw [Fin.cases_succ, Fin.cases_zero]
  · change
      Fin.cases X (fun i : Fin 2 => Fin.cases Y (fun _ : Fin 1 => Z) i)
          (Fin.succ (Fin.succ 0)) = Z
    rw [Fin.cases_succ, Fin.cases_succ]

theorem oneForm_ricci_trace_comm_of_third_comm
    {Idx : Type*} [Fintype Idx]
    (Ric : Tensor02Section (I := I) (M := M))
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (curvatureVector : TangentSpace I x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (hsymm : OneFormLastTwoSymmAt (I := I) nabla2Alpha)
    (hcomm : OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha)
    (hcurv : ∀ Y : TangentSpace I x,
      -∑ i : Idx, ∑ j : Idx,
        gInv i j * Rm13 x alpha (vec3 (basis i) Y (basis j)) =
          Ric x (vec2 Y curvatureVector)) :
    OneFormRicciTraceCommWithVectorAt (I := I) Ric basis gInv curvatureVector
      nabla2Alpha := by
  intro Y
  unfold roughLap1FormAt roughLap0SAt metricTrace0S2InBasis
    traceNablaOneFormAt
  calc
    (∑ i : Idx, ∑ j : Idx,
        gInv i j *
          nabla2Alpha (metricTraceInput (I := I) (basis i) (basis j)
            (fun _ : Fin 1 => Y)))
        = ∑ i : Idx, ∑ j : Idx,
            gInv i j * nabla2Alpha (vec3 (basis i) (basis j) Y) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [metricTraceInput_one_eq_vec3]
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j * nabla2Alpha (vec3 (basis i) Y (basis j)) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hsymm (basis i) (basis j) Y]
    _ = ∑ i : Idx, ∑ j : Idx,
          gInv i j *
            (nabla2Alpha (vec3 Y (basis i) (basis j)) -
              Rm13 x alpha (vec3 (basis i) Y (basis j))) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          refine Finset.sum_congr rfl fun j _ => ?_
          congr 1
          have h := hcomm (basis i) Y (basis j)
          calc
            nabla2Alpha (vec3 (basis i) Y (basis j))
                = (nabla2Alpha (vec3 (basis i) Y (basis j)) -
                    nabla2Alpha (vec3 Y (basis i) (basis j))) +
                    nabla2Alpha (vec3 Y (basis i) (basis j)) := by ring
            _ = -Rm13 x alpha (vec3 (basis i) Y (basis j)) +
                  nabla2Alpha (vec3 Y (basis i) (basis j)) := by rw [h]
            _ = nabla2Alpha (vec3 Y (basis i) (basis j)) -
                  Rm13 x alpha (vec3 (basis i) Y (basis j)) := by ring_nf
    _ = (∑ i : Idx, ∑ j : Idx,
          gInv i j * nabla2Alpha (vec3 Y (basis i) (basis j))) +
        (-∑ i : Idx, ∑ j : Idx,
          gInv i j * Rm13 x alpha (vec3 (basis i) Y (basis j))) := by
          simp_rw [mul_sub]
          simp_rw [Finset.sum_sub_distrib]
          ring
    _ = (∑ i : Idx, ∑ j : Idx,
          gInv i j * nabla2Alpha (vec3 Y (basis i) (basis j))) +
        Ric x (vec2 Y curvatureVector) := by
          rw [hcurv Y]

def RicciIdentityOneFormAt
    (Ric : Tensor02Section (I := I) (M := M))
    {x : M}
    (roughAlpha dLapAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (curvatureVector : TangentSpace I x) : Prop :=
  ∀ Y : TangentSpace I x,
    roughAlpha (fun _ : Fin 1 => Y) =
      dLapAlpha (fun _ : Fin 1 => Y) + Ric x (vec2 Y curvatureVector)

theorem ricci_identity_one_form
    (Ric : Tensor02Section (I := I) (M := M))
    {x : M}
    (roughAlpha dLapAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (curvatureVector : TangentSpace I x)
    (h : RicciIdentityOneFormAt (I := I) Ric roughAlpha dLapAlpha curvatureVector)
    (Y : TangentSpace I x) :
    roughAlpha (fun _ : Fin 1 => Y) =
      dLapAlpha (fun _ : Fin 1 => Y) + Ric x (vec2 Y curvatureVector) :=
  h Y

theorem tensor0S_ricciIdentity_one_of_oneForm
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (h : OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha) :
    Tensor0SRicciIdentityAt (I := I) Rm13 alpha nabla2Alpha := by
  intro X Y slots
  have hslots : slots = fun _ : Fin 1 => slots 0 := by
    funext q
    fin_cases q
    rfl
  have hcomm := h X Y (slots 0)
  rw [hslots]
  rw [metricTraceInput_one_eq_vec3, metricTraceInput_one_eq_vec3]
  simp [curvatureAction0SAt, hcomm]

theorem oneFormThirdCovDerivCommAt_of_tensor0S_ricciIdentity_one
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x)
    (h : Tensor0SRicciIdentityAt (I := I) Rm13 alpha nabla2Alpha) :
    OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha := by
  intro X Y Z
  have h0 := h X Y (fun _ : Fin 1 => Z)
  simpa [Tensor0SRicciIdentityAt, curvatureAction0SAt,
    metricTraceInput_one_eq_vec3] using h0

theorem tensor0S_ricciIdentity_one
    (Rm13 : Tensor13Section (I := I) (M := M))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 3 x) :
    Tensor0SRicciIdentityAt (I := I) Rm13 alpha nabla2Alpha ↔
      OneFormThirdCovDerivCommAt (I := I) Rm13 alpha nabla2Alpha :=
  ⟨oneFormThirdCovDerivCommAt_of_tensor0S_ricciIdentity_one (I := I)
      Rm13 alpha nabla2Alpha,
    tensor0S_ricciIdentity_one_of_oneForm (I := I) Rm13 alpha nabla2Alpha⟩

end DifferentialGeometry.Tensor.RicciIdentity
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/RicciIdentity/OneForm/Realization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/Realization.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Tensor.RicciIdentity

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.SlotAlgebra
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def Nabla0SRealizesAt
    [IsManifold I 1 M] [IsManifold I 2 M]
    (s : ℕ) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (alpha : Tensor0SSection (I := I) (M := M) s)
    (nablaAlpha : (x : M) →
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 1) x)
    (x : M) : Prop :=
  ∀ (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
      (slots : Fin s → TangentSpace I x),
    nablaAlpha x (Fin.cons (X x) slots) =
      nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        s cov X alpha x slots

def Nabla0SSectionRealizes
    [IsManifold I 1 M] [IsManifold I 2 M]
    (s : ℕ) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (alpha : Tensor0SSection (I := I) (M := M) s)
    (nablaAlpha : Tensor0SSection (I := I) (M := M) (s + 1)) : Prop :=
  ∀ x : M, Nabla0SRealizesAt (I := I) s cov alpha (fun y => nablaAlpha y) x

def Nabla20SRealizesAt
    [IsManifold I 1 M] [IsManifold I 2 M]
    (s : ℕ) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (alpha : Tensor0SSection (I := I) (M := M) s)
    (nablaAlpha : Tensor0SSection (I := I) (M := M) (s + 1))
    (x : M)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x) :
    Prop :=
  Nabla0SSectionRealizes (I := I) s cov alpha nablaAlpha ∧
    ∀ (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
        (slots : Fin (s + 1) → TangentSpace I x),
      nabla2Alpha (Fin.cons (X x) slots) =
        nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          (s + 1) cov X nablaAlpha x slots

theorem Nabla0SSectionRealizes.eval_smooth_slots
    [IsManifold I 1 M] [IsManifold I 2 M]
    {s : ℕ} {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {alpha : Tensor0SSection (I := I) (M := M) s}
    {nablaAlpha : Tensor0SSection (I := I) (M := M) (s + 1)}
    (h : Nabla0SSectionRealizes (I := I) s cov alpha nablaAlpha)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (x : M) :
    nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V a x)) =
      mvfderiv (I := I) (fun p : M => alpha p (fun a : Fin s => V a p))
        x (X x) -
        ∑ a : Fin s,
          alpha x
            (Function.update (fun b : Fin s => V b x) a
              ((cov (fun p : M => V a p) x) (X x))) := by
  calc
    nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V a x))
        = nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            s cov X alpha x (fun a : Fin s => V a x) := by
          exact h x X (fun a : Fin s => V a x)
    _ = mvfderiv (I := I) (fun p : M => alpha p (fun a : Fin s => V a p))
          x (X x) -
          ∑ a : Fin s,
            alpha x
              (Function.update (fun b : Fin s => V b x) a
                ((cov (fun p : M => V a p) x) (X x))) := by
          exact nabla0SFun_eval_smooth_slots
            (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            cov X V alpha x

theorem Nabla0SSectionRealizes.eval_point_vector_smooth_slots
    [IsManifold I 1 M] [IsManifold I 2 M]
    [T2Space M]
    {s : ℕ} {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {alpha : Tensor0SSection (I := I) (M := M) s}
    {nablaAlpha : Tensor0SSection (I := I) (M := M) (s + 1)}
    (h : Nabla0SSectionRealizes (I := I) s cov alpha nablaAlpha)
    {x : M}
    (W : TangentSpace I x)
    (V : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    nablaAlpha x (Fin.cons W (fun q : Fin s => V q x)) =
      mvfderiv (I := I)
        (fun y : M => alpha y (fun q : Fin s => V q y)) x W -
      ∑ q : Fin s,
        alpha x
          (Function.update (fun r : Fin s => V r x) q
            ((cov (fun y : M => V q y) x) W)) := by
  obtain ⟨Wsec, hWsec⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x W
  have h0 := Nabla0SSectionRealizes.eval_smooth_slots
    (I := I) h Wsec V x
  simpa [hWsec] using h0

theorem Nabla0SSectionRealizes.eval_C1_slots
    [IsManifold I 1 M] [IsManifold I 2 M]
    {s : ℕ} {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {alpha : Tensor0SSection (I := I) (M := M) s}
    {nablaAlpha : Tensor0SSection (I := I) (M := M) (s + 1)}
    (h : Nabla0SSectionRealizes (I := I) s cov alpha nablaAlpha)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (V : Fin s → (x : M) → TangentSpace I x)
    (x : M)
    (hV_at : ∀ a : Fin s,
      ContMDiffAt I (I.prod 𝓘(Real, E)) (1 : WithTop ℕ∞)
        (fun y : M => (⟨y, V a y⟩ : TotalSpace E (TangentSpace I : M → Type _))) x) :
    nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V a x)) =
      mvfderiv (I := I) (fun p : M => alpha p (fun a : Fin s => V a p))
        x (X x) -
        ∑ a : Fin s,
          alpha x
            (Function.update (fun b : Fin s => V b x) a
              ((cov (V a) x) (X x))) := by
  calc
    nablaAlpha x (Fin.cons (X x) (fun a : Fin s => V a x))
        = nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            s cov X alpha x (fun a : Fin s => V a x) := by
          exact h x X (fun a : Fin s => V a x)
    _ = mvfderiv (I := I) (fun p : M => alpha p (fun a : Fin s => V a p))
          x (X x) -
          ∑ a : Fin s,
            alpha x
              (Function.update (fun b : Fin s => V b x) a
                ((cov (V a) x) (X x))) := by
          exact nabla0SFun_eval_C1_slots
            (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            cov X V alpha x hV_at

theorem Nabla20SRealizesAt.eval_smooth_slots
    [IsManifold I 1 M] [IsManifold I 2 M]
    {s : ℕ} {cov : CovariantDerivative I E (TangentSpace I : M → Type _)}
    {alpha : Tensor0SSection (I := I) (M := M) s}
    {nablaAlpha : Tensor0SSection (I := I) (M := M) (s + 1)}
    {x : M}
    {nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x}
    (h : Nabla20SRealizesAt (I := I) s cov alpha nablaAlpha x nabla2Alpha)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M → Type _))
    (V : Fin (s + 1) → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    nabla2Alpha (Fin.cons (X x) (fun a : Fin (s + 1) => V a x)) =
      mvfderiv (I := I) (fun p : M => nablaAlpha p
          (fun a : Fin (s + 1) => V a p)) x (X x) -
        ∑ a : Fin (s + 1),
          nablaAlpha x
            (Function.update (fun b : Fin (s + 1) => V b x) a
              ((cov (fun p : M => V a p) x) (X x))) := by
  calc
    nabla2Alpha (Fin.cons (X x) (fun a : Fin (s + 1) => V a x))
        = nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            (s + 1) cov X nablaAlpha x
            (fun a : Fin (s + 1) => V a x) := by
          exact h.2 X (fun a : Fin (s + 1) => V a x)
    _ = mvfderiv (I := I) (fun p : M => nablaAlpha p
            (fun a : Fin (s + 1) => V a p)) x (X x) -
          ∑ a : Fin (s + 1),
            nablaAlpha x
              (Function.update (fun b : Fin (s + 1) => V b x) a
                ((cov (fun p : M => V a p) x) (X x))) := by
          exact nabla0SFun_eval_smooth_slots
            (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
            cov X V nablaAlpha x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mvfderiv_neg_at
    {f : M → Real} {x : M} (v : TangentSpace I x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x) :
    mvfderiv (I := I) (fun y : M => -f y) x v =
      -mvfderiv (I := I) f x v := by
  let _ := hf
  have hneg := congr($(mvfderiv_neg (I := I) (g := f) (x := x)) v)
  change mvfderiv (I := I) (-f) x v = -mvfderiv (I := I) f x v
  simpa only [neg_apply] using hneg

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem mvfderiv_sub_at
    {f g : M → Real} {x : M} (v : TangentSpace I x)
    (hf : MDifferentiableAt I 𝓘(Real, Real) f x)
    (hg : MDifferentiableAt I 𝓘(Real, Real) g x) :
    mvfderiv (I := I) (fun y : M => f y - g y) x v =
      mvfderiv (I := I) f x v - mvfderiv (I := I) g x v := by
  have hsub := congr($(mvfderiv_sub
    (I := I) (g := f) (g' := g) (x := x) hf hg) v)
  change mvfderiv (I := I) (f - g) x v =
    mvfderiv (I := I) f x v - mvfderiv (I := I) g x v
  simpa only [sub_apply] using hsub

omit [FiniteDimensional ℝ E] in
lemma tensor0S_update_curvature_diag
    {s : ℕ} {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (slots : Fin s → TangentSpace I x) (q : Fin s)
    (DXY DYX DB : TangentSpace I x) :
    -alpha (Function.update slots q DXY) +
        alpha (Function.update slots q DYX) +
        alpha (Function.update slots q DB) =
      -alpha (Function.update slots q (DXY - DYX - DB)) := by
  let L : TangentSpace I x →ₗ[Real] Real :=
    { toFun := fun T => alpha (Function.update slots q T)
      map_add' := by
        intro U V
        exact alpha.map_update_add slots q U V
      map_smul' := by
        intro c U
        rw [alpha.map_update_smul]
        simp [smul_eq_mul] }
  change -L DXY + L DYX + L DB = -L (DXY - DYX - DB)
  rw [map_sub, map_sub]
  abel

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
lemma metricTraceInput_eq_finCons {s : ℕ} {x : M}
    (X Y : TangentSpace I x) (tail : Fin s → TangentSpace I x) :
    metricTraceInput (I := I) X Y tail =
      Fin.cons X (Fin.cons Y tail) := by
  rfl

omit [FiniteDimensional ℝ E] in
lemma first_slot_torsionCorrection_eq
    {s : ℕ} {x : M}
    (nablaAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 1) x)
    (A B C : TangentSpace I x) (slots : Fin s → TangentSpace I x) :
    nablaAlpha (Fin.cons C slots) - nablaAlpha (Fin.cons A slots) +
        nablaAlpha (Fin.cons B slots) =
      -torsionCorrection0SAt (I := I) nablaAlpha (A - B - C) slots := by
  let L : TangentSpace I x →ₗ[Real] Real :=
    { toFun := fun T => nablaAlpha (Fin.cons T slots)
      map_add' := by
        intro U V
        let base : Fin (s + 1) → TangentSpace I x := Fin.cons 0 slots
        simpa [base] using nablaAlpha.map_update_add base 0 U V
      map_smul' := by
        intro c U
        let base : Fin (s + 1) → TangentSpace I x := Fin.cons 0 slots
        simpa [base, smul_eq_mul] using nablaAlpha.map_update_smul base 0 c U }
  change L C - L A + L B = -L (A - B - C)
  rw [map_sub, map_sub]
  abel

end DifferentialGeometry.Tensor.RicciIdentity
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/Realization.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/Formula.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry.Tensor.RicciIdentity

open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.SlotAlgebra
open scoped Manifold ContDiff BigOperators

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem tensor0S_commutator_expansion_from_realizes
    [IsManifold I 1 M] [IsManifold I 2 M]
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    {s : ℕ}
    (alphaSec : Tensor0SSection (I := I) (M := M) s)
    (nablaAlphaSec : Tensor0SSection (I := I) (M := M) (s + 1))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 1) x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (Xsec Ysec : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (Vsec : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _))
    (hRm13 : rm13RealizesConnection (I := I) cov Rm13)
    (halpha : alphaSec x = alpha)
    (hnablaAlpha : nablaAlphaSec x = nablaAlpha)
    (hnabla2 : Nabla20SRealizesAt (I := I) s cov alphaSec nablaAlphaSec x
      nabla2Alpha) :
    let X : TangentSpace I x := Xsec x
    let Y : TangentSpace I x := Ysec x
    let slots : Fin s → TangentSpace I x := fun q => Vsec q x
    nabla2Alpha (metricTraceInput (I := I) X Y slots) -
        nabla2Alpha (metricTraceInput (I := I) Y X slots) =
      curvatureAction0SAt (I := I) Rm13 alpha X Y slots -
        torsionCorrection0SAt (I := I) nablaAlpha (cov.torsion x X Y) slots := by
  classical
  dsimp only
  let Xf : (p : M) → TangentSpace I p := fun p => Xsec p
  let Yf : (p : M) → TangentSpace I p := fun p => Ysec p
  let Vfield : Fin s → (p : M) → TangentSpace I p := fun q p => Vsec q p
  let slots : Fin s → TangentSpace I x := fun q => Vsec q x
  let WY :
      Fin (s + 1) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
    Fin.cons Ysec Vsec
  let WX :
      Fin (s + 1) → ContMDiffSection I E (∞ : WithTop ℕ∞)
        (TangentSpace I : M → Type _) :=
    Fin.cons Xsec Vsec
  have hXY :
      nabla2Alpha (Fin.cons (Xsec x) (fun a : Fin (s + 1) => WY a x)) =
        mvfderiv (I := I)
            (fun p : M => nablaAlphaSec p (fun a : Fin (s + 1) => WY a p))
            x (Xsec x) -
          ∑ a : Fin (s + 1),
            nablaAlphaSec x
              (Function.update
                (fun b : Fin (s + 1) => WY b x) a
                ((cov (fun p : M => WY a p) x) (Xsec x))) := by
    have h := Nabla20SRealizesAt.eval_smooth_slots
      (I := I) hnabla2 Xsec WY
    simpa using h
  have hYX :
      nabla2Alpha (Fin.cons (Ysec x) (fun a : Fin (s + 1) => WX a x)) =
        mvfderiv (I := I)
            (fun p : M => nablaAlphaSec p (fun a : Fin (s + 1) => WX a p))
            x (Ysec x) -
          ∑ a : Fin (s + 1),
            nablaAlphaSec x
              (Function.update
                (fun b : Fin (s + 1) => WX b x) a
                ((cov (fun p : M => WX a p) x) (Ysec x))) := by
    have h := Nabla20SRealizesAt.eval_smooth_slots
      (I := I) hnabla2 Ysec WX
    simpa using h
  have hFY (p : M) :
      nablaAlphaSec p
          (Fin.cons (Ysec p) (fun q : Fin s => Vsec q p)) =
        mvfderiv (I := I)
            (fun y : M => alphaSec y (fun q : Fin s => Vsec q y))
            p (Ysec p) -
          ∑ q : Fin s,
            alphaSec p
              (Function.update (fun r : Fin s => Vsec r p) q
                ((cov (fun y : M => Vsec q y) p) (Ysec p))) := by
    have h := Nabla0SSectionRealizes.eval_smooth_slots
      (I := I) hnabla2.1 Ysec Vsec p
    simpa using h
  have hFX (p : M) :
      nablaAlphaSec p
          (Fin.cons (Xsec p) (fun q : Fin s => Vsec q p)) =
        mvfderiv (I := I)
            (fun y : M => alphaSec y (fun q : Fin s => Vsec q y))
            p (Xsec p) -
          ∑ q : Fin s,
            alphaSec p
              (Function.update (fun r : Fin s => Vsec r p) q
                ((cov (fun y : M => Vsec q y) p) (Xsec p))) := by
    have h := Nabla0SSectionRealizes.eval_smooth_slots
      (I := I) hnabla2.1 Xsec Vsec p
    simpa using h
  let YV : Fin s → (p : M) → TangentSpace I p :=
    fun q p => (cov (fun y : M => Vsec q y) p) (Ysec p)
  let XV : Fin s → (p : M) → TangentSpace I p :=
    fun q p => (cov (fun y : M => Vsec q y) p) (Xsec p)
  have hYV_C1 (q : Fin s) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, YV q p⟩ : TotalSpace E (TangentSpace I : M → Type _))) x := by
    simpa [YV] using
      CovariantDerivative.smoothSections_cov_contMDiffAt_one
        (𝕜 := ℝ) cov hcov Ysec (Vsec q) x
  have hXV_C1 (q : Fin s) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, XV q p⟩ : TotalSpace E (TangentSpace I : M → Type _))) x := by
    simpa [XV] using
      CovariantDerivative.smoothSections_cov_contMDiffAt_one
        (𝕜 := ℝ) cov hcov Xsec (Vsec q) x
  let VYq : Fin s → Fin s → (p : M) → TangentSpace I p :=
    fun q => Function.update Vfield q (YV q)
  let VXq : Fin s → Fin s → (p : M) → TangentSpace I p :=
    fun q => Function.update Vfield q (XV q)
  have hVYq_C1 (q a : Fin s) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, VYq q a p⟩ : TotalSpace E (TangentSpace I : M → Type _))) x := by
    by_cases ha : a = q
    · subst a
      simpa [VYq, Vfield] using hYV_C1 q
    · simpa [VYq, Vfield, ha] using
        ((Vsec a).contMDiff.contMDiffAt.of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  have hVXq_C1 (q a : Fin s) :
      ContMDiffAt I (I.prod 𝓘(ℝ, E)) (1 : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, VXq q a p⟩ : TotalSpace E (TangentSpace I : M → Type _))) x := by
    by_cases ha : a = q
    · subst a
      simpa [VXq, Vfield] using hXV_C1 q
    · simpa [VXq, Vfield, ha] using
        ((Vsec a).contMDiff.contMDiffAt.of_le
          (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
  have hDX_correctionY (q : Fin s) :
      mvfderiv (I := I)
          (fun p : M => alphaSec p (fun a : Fin s => VYq q a p))
          x (Xsec x) =
        nablaAlphaSec x
            (Fin.cons (Xsec x) (fun a : Fin s => VYq q a x)) +
          ∑ a : Fin s,
            alphaSec x
              (Function.update (fun b : Fin s => VYq q b x) a
                ((cov (fun p : M => VYq q a p) x) (Xsec x))) := by
    have h := Nabla0SSectionRealizes.eval_C1_slots
      (I := I) hnabla2.1 Xsec (VYq q) x (hVYq_C1 q)
    rw [h]
    abel
  have hDY_correctionX (q : Fin s) :
      mvfderiv (I := I)
          (fun p : M => alphaSec p (fun a : Fin s => VXq q a p))
          x (Ysec x) =
        nablaAlphaSec x
            (Fin.cons (Ysec x) (fun a : Fin s => VXq q a x)) +
          ∑ a : Fin s,
            alphaSec x
              (Function.update (fun b : Fin s => VXq q b x) a
                ((cov (fun p : M => VXq q a p) x) (Ysec x))) := by
    have h := Nabla0SSectionRealizes.eval_C1_slots
      (I := I) hnabla2.1 Ysec (VXq q) x (hVXq_C1 q)
    rw [h]
    abel
  have hcurvAction :
      curvatureAction0SAt (I := I) Rm13 alpha (Xsec x) (Ysec x)
          (fun q : Fin s => Vsec q x) =
        curvatureAction0SAtSlots (I := I) alpha
          (fun q : Fin s => Vsec q x)
          (fun q : Fin s =>
            (connectionRiemannCurvatureField (I := I) cov Xf Yf
              (fun p : M => Vsec q p)) x) := by
    simpa [Xf, Yf] using
      curvatureAction0SAt_eq_slots_connectionRiemannCurvature
        (I := I) (cov := cov) (Rm13 := Rm13)
        alpha Xsec Ysec Vsec hRm13
  have hcurvActionSlots :
      curvatureAction0SAtSlots (I := I) alpha
          (fun q : Fin s => Vsec q x)
          (fun q : Fin s =>
            (connectionRiemannCurvatureField (I := I) cov Xf Yf
              (fun p : M => Vsec q p)) x) =
        -∑ q : Fin s,
          alpha
            (Function.update (fun r : Fin s => Vsec r x) q
              ((connectionRiemannCurvatureField (I := I) cov Xf Yf
                (fun p : M => Vsec q p)) x)) := by
    rfl
  have hX_mdiff : MDiffAt (T% Xf) x := by
    simpa [Xf] using
      (Xsec.contMDiff.contMDiffAt.mdifferentiableAt
        (by simp))
  have hY_mdiff : MDiffAt (T% Yf) x := by
    simpa [Yf] using
      (Ysec.contMDiff.contMDiffAt.mdifferentiableAt
        (by simp))
  have htorsion_apply :
      cov.torsion x (Xsec x) (Ysec x) =
        (cov Yf x) (Xsec x) - (cov Xf x) (Ysec x) -
          VectorField.mlieBracket I Xf Yf x := by
    simpa [Xf, Yf] using
      cov.torsion_apply hX_mdiff hY_mdiff
  have htorsionFirstSlot :
      nablaAlpha
          (Fin.cons (VectorField.mlieBracket I Xf Yf x) slots) -
          nablaAlpha
            (Fin.cons ((cov Yf x) (Xsec x)) slots) +
          nablaAlpha
            (Fin.cons ((cov Xf x) (Ysec x)) slots) =
        -torsionCorrection0SAt (I := I) nablaAlpha
          (cov.torsion x (Xsec x) (Ysec x)) slots := by
    have h := first_slot_torsionCorrection_eq
      (I := I) nablaAlpha ((cov Yf x) (Xsec x))
      ((cov Xf x) (Ysec x)) (VectorField.mlieBracket I Xf Yf x) slots
    simpa [htorsion_apply] using h
  have hExpanded :
      nabla2Alpha
          (metricTraceInput (I := I) (Xsec x) (Ysec x)
            (fun q : Fin s => Vsec q x)) -
        nabla2Alpha
          (metricTraceInput (I := I) (Ysec x) (Xsec x)
            (fun q : Fin s => Vsec q x))
        =
        (-∑ q : Fin s,
          alpha
            (Function.update (fun r : Fin s => Vsec r x) q
              ((connectionRiemannCurvatureField (I := I) cov Xf Yf
                (fun p : M => Vsec q p)) x)))
        +
        (nablaAlpha
            (Fin.cons (VectorField.mlieBracket I Xf Yf x) slots) -
          nablaAlpha
            (Fin.cons ((cov Yf x) (Xsec x)) slots) +
          nablaAlpha
            (Fin.cons ((cov Xf x) (Ysec x)) slots)) := by
    rw [metricTraceInput_eq_finCons (I := I) (Xsec x) (Ysec x)
      (fun q : Fin s => Vsec q x)]
    rw [metricTraceInput_eq_finCons (I := I) (Ysec x) (Xsec x)
      (fun q : Fin s => Vsec q x)]
    have hWYx :
        (fun a : Fin (s + 1) => WY a x) =
          Fin.cons (Ysec x) (fun q : Fin s => Vsec q x) := by
      funext a
      refine Fin.cases ?_ ?_ a
      · simp [WY]
      · intro q
        simp [WY]
    have hWXx :
        (fun a : Fin (s + 1) => WX a x) =
          Fin.cons (Xsec x) (fun q : Fin s => Vsec q x) := by
      funext a
      refine Fin.cases ?_ ?_ a
      · simp [WX]
      · intro q
        simp [WX]
    have hcorrWY :
        (∑ a : Fin (s + 1),
          nablaAlphaSec x
            (Function.update (fun b : Fin (s + 1) => WY b x) a
              ((cov (fun p : M => WY a p) x) (Xsec x)))) =
          nablaAlphaSec x
            (Fin.cons ((cov Yf x) (Xsec x))
              (fun q : Fin s => Vsec q x)) +
            ∑ q : Fin s,
              nablaAlphaSec x
                (Fin.cons (Ysec x)
                  (Function.update (fun r : Fin s => Vsec r x) q
                    (XV q x))) := by
      rw [hWYx]
      simpa [WY, Xf, Yf, XV] using
        sum_update_finCons
          (F := fun slots' : Fin (s + 1) → TangentSpace I x =>
            nablaAlphaSec x slots')
          (head := Ysec x)
          (tail := fun q : Fin s => Vsec q x)
          (d := fun a : Fin (s + 1) =>
            (cov (fun p : M =>
              ((Fin.cons Ysec Vsec :
                Fin (s + 1) → ContMDiffSection I E (∞ : WithTop ℕ∞)
                  (TangentSpace I : M → Type _)) a) p) x) (Xsec x))
    have hcorrWX :
        (∑ a : Fin (s + 1),
          nablaAlphaSec x
            (Function.update (fun b : Fin (s + 1) => WX b x) a
              ((cov (fun p : M => WX a p) x) (Ysec x)))) =
          nablaAlphaSec x
            (Fin.cons ((cov Xf x) (Ysec x))
              (fun q : Fin s => Vsec q x)) +
            ∑ q : Fin s,
              nablaAlphaSec x
                (Fin.cons (Xsec x)
                  (Function.update (fun r : Fin s => Vsec r x) q
                    (YV q x))) := by
      rw [hWXx]
      simpa [WX, Xf, Yf, YV] using
        sum_update_finCons
          (F := fun slots' : Fin (s + 1) → TangentSpace I x =>
            nablaAlphaSec x slots')
          (head := Xsec x)
          (tail := fun q : Fin s => Vsec q x)
          (d := fun a : Fin (s + 1) =>
            (cov (fun p : M =>
              ((Fin.cons Xsec Vsec :
                Fin (s + 1) → ContMDiffSection I E (∞ : WithTop ℕ∞)
                  (TangentSpace I : M → Type _)) a) p) x) (Ysec x))
    let baseScalar : M → Real :=
      fun p : M => alphaSec p (fun q : Fin s => Vsec q p)
    have hbaseSmooth :
        ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞) baseScalar x := by
      simpa [baseScalar] using
        Tensor0SBundle.tensor0SField_eval_smooth_slots_contMDiffAt
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          alphaSec Vsec x
    have hbase2 :
        ContMDiffAt I 𝓘(Real, Real) (minSmoothness Real 2) baseScalar x :=
      hbaseSmooth.of_le
        (by
          rw [minSmoothness_of_isRCLikeNormedField]
          exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hX2 :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2)
          (T% Xf) x := by
      simpa [Xf] using
        (Xsec.contMDiff.contMDiffAt.of_le
          (by
            exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
    have hY2 :
        ContMDiffAt I (I.prod 𝓘(Real, E)) (minSmoothness Real 2)
          (T% Yf) x := by
      simpa [Yf] using
        (Ysec.contMDiff.contMDiffAt.of_le
          (by
            exact WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ (⊤ : ℕ∞))))
    have hYbase_mdiff :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun p : M => mvfderiv (I := I) baseScalar p (Ysec p)) x := by
      exact
        (DifferentialGeometry.mvfderiv_apply_contMDiffAt
          (I := I) hbaseSmooth Ysec).mdifferentiableAt (by simp)
    have hXbase_mdiff :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun p : M => mvfderiv (I := I) baseScalar p (Xsec p)) x := by
      exact
        (DifferentialGeometry.mvfderiv_apply_contMDiffAt
          (I := I) hbaseSmooth Xsec).mdifferentiableAt (by simp)
    have hCY_mdiff (q : Fin s) :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun p : M => alphaSec p (fun a : Fin s => VYq q a p)) x := by
      exact
        Tensor0SBundle.tensor0SField_eval_C1_slots_mdiffAt
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          alphaSec (VYq q) x (hVYq_C1 q)
    have hCX_mdiff (q : Fin s) :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun p : M => alphaSec p (fun a : Fin s => VXq q a p)) x := by
      exact
        Tensor0SBundle.tensor0SField_eval_C1_slots_mdiffAt
          (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
          alphaSec (VXq q) x (hVXq_C1 q)
    have hCY_sum_mdiff :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun p : M =>
            ∑ q : Fin s, alphaSec p (fun a : Fin s => VYq q a p)) x :=
      by
        have hfun :
            (fun p : M =>
              ∑ q : Fin s, alphaSec p (fun a : Fin s => VYq q a p)) =
              Finset.univ.sum (fun q : Fin s => fun p : M =>
                alphaSec p (fun a : Fin s => VYq q a p)) := by
          funext p
          simp
        rw [hfun]
        exact
          mdiffAt_finset_sum (I := I) Finset.univ
            (fun q : Fin s => fun p : M =>
              alphaSec p (fun a : Fin s => VYq q a p))
            (by intro q hq; exact hCY_mdiff q)
    have hCX_sum_mdiff :
        MDifferentiableAt I 𝓘(Real, Real)
          (fun p : M =>
            ∑ q : Fin s, alphaSec p (fun a : Fin s => VXq q a p)) x :=
      by
        have hfun :
            (fun p : M =>
              ∑ q : Fin s, alphaSec p (fun a : Fin s => VXq q a p)) =
              Finset.univ.sum (fun q : Fin s => fun p : M =>
                alphaSec p (fun a : Fin s => VXq q a p)) := by
          funext p
          simp
        rw [hfun]
        exact
          mdiffAt_finset_sum (I := I) Finset.univ
            (fun q : Fin s => fun p : M =>
              alphaSec p (fun a : Fin s => VXq q a p))
            (by intro q hq; exact hCX_mdiff q)
    have hFY_fun :
        (fun p : M => nablaAlphaSec p (fun a : Fin (s + 1) => WY a p)) =
          fun p : M =>
            mvfderiv (I := I) baseScalar p (Ysec p) -
              ∑ q : Fin s, alphaSec p (fun a : Fin s => VYq q a p) := by
      funext p
      have hWYp :
          (fun a : Fin (s + 1) => WY a p) =
            Fin.cons (Ysec p) (fun q : Fin s => Vsec q p) := by
        funext a
        refine Fin.cases ?_ ?_ a
        · simp [WY]
        · intro q
          simp [WY]
      have hsum :
          (∑ q : Fin s,
            alphaSec p
              (Function.update (fun r : Fin s => Vsec r p) q
                ((cov (fun y : M => Vsec q y) p) (Ysec p)))) =
            ∑ q : Fin s, alphaSec p (fun a : Fin s => VYq q a p) := by
        refine Finset.sum_congr rfl ?_
        intro q hq
        congr 1
        funext a
        by_cases ha : a = q
        · subst a
          simp [VYq, Vfield, YV]
        · simp [VYq, Vfield, YV, ha]
      calc
        nablaAlphaSec p (fun a : Fin (s + 1) => WY a p)
            = nablaAlphaSec p
                (Fin.cons (Ysec p) (fun q : Fin s => Vsec q p)) := by
              rw [hWYp]
        _ =
            mvfderiv (I := I) baseScalar p (Ysec p) -
              ∑ q : Fin s,
                alphaSec p
                  (Function.update (fun r : Fin s => Vsec r p) q
                    ((cov (fun y : M => Vsec q y) p) (Ysec p))) := by
              simpa [baseScalar] using hFY p
        _ =
            mvfderiv (I := I) baseScalar p (Ysec p) -
              ∑ q : Fin s, alphaSec p (fun a : Fin s => VYq q a p) := by
              rw [hsum]
    have hFX_fun :
        (fun p : M => nablaAlphaSec p (fun a : Fin (s + 1) => WX a p)) =
          fun p : M =>
            mvfderiv (I := I) baseScalar p (Xsec p) -
              ∑ q : Fin s, alphaSec p (fun a : Fin s => VXq q a p) := by
      funext p
      have hWXp :
          (fun a : Fin (s + 1) => WX a p) =
            Fin.cons (Xsec p) (fun q : Fin s => Vsec q p) := by
        funext a
        refine Fin.cases ?_ ?_ a
        · simp [WX]
        · intro q
          simp [WX]
      have hsum :
          (∑ q : Fin s,
            alphaSec p
              (Function.update (fun r : Fin s => Vsec r p) q
                ((cov (fun y : M => Vsec q y) p) (Xsec p)))) =
            ∑ q : Fin s, alphaSec p (fun a : Fin s => VXq q a p) := by
        refine Finset.sum_congr rfl ?_
        intro q hq
        congr 1
        funext a
        by_cases ha : a = q
        · subst a
          simp [VXq, Vfield, XV]
        · simp [VXq, Vfield, XV, ha]
      calc
        nablaAlphaSec p (fun a : Fin (s + 1) => WX a p)
            = nablaAlphaSec p
                (Fin.cons (Xsec p) (fun q : Fin s => Vsec q p)) := by
              rw [hWXp]
        _ =
            mvfderiv (I := I) baseScalar p (Xsec p) -
              ∑ q : Fin s,
                alphaSec p
                  (Function.update (fun r : Fin s => Vsec r p) q
                    ((cov (fun y : M => Vsec q y) p) (Xsec p))) := by
              simpa [baseScalar] using hFX p
        _ =
            mvfderiv (I := I) baseScalar p (Xsec p) -
              ∑ q : Fin s, alphaSec p (fun a : Fin s => VXq q a p) := by
              rw [hsum]
    have hFY_deriv :
        mvfderiv (I := I)
            (fun p : M => nablaAlphaSec p (fun a : Fin (s + 1) => WY a p))
            x (Xsec x) =
          mvfderiv (I := I)
              (fun p : M => mvfderiv (I := I) baseScalar p (Ysec p))
              x (Xsec x) -
            ∑ q : Fin s,
              mvfderiv (I := I)
                (fun p : M => alphaSec p (fun a : Fin s => VYq q a p))
                x (Xsec x) := by
      rw [hFY_fun]
      rw [mvfderiv_sub_at (I := I) (x := x) (v := Xsec x)
        hYbase_mdiff hCY_sum_mdiff]
      have hsum :
          mvfderiv (I := I)
              (fun p : M =>
                ∑ q : Fin s, alphaSec p (fun a : Fin s => VYq q a p))
              x (Xsec x) =
            ∑ q : Fin s,
              mvfderiv (I := I)
                (fun p : M => alphaSec p (fun a : Fin s => VYq q a p))
                x (Xsec x) := by
        have hfun :
            (fun p : M =>
              ∑ q : Fin s, alphaSec p (fun a : Fin s => VYq q a p)) =
              Finset.univ.sum (fun q : Fin s => fun p : M =>
                alphaSec p (fun a : Fin s => VYq q a p)) := by
          funext p
          simp
        rw [hfun]
        exact
          mvfderiv_finset_sum_at (I := I) Finset.univ
            (fun q : Fin s => fun p : M =>
              alphaSec p (fun a : Fin s => VYq q a p))
            (x := x) (v := Xsec x)
            (by intro q hq; exact hCY_mdiff q)
      rw [hsum]
    have hFX_deriv :
        mvfderiv (I := I)
            (fun p : M => nablaAlphaSec p (fun a : Fin (s + 1) => WX a p))
            x (Ysec x) =
          mvfderiv (I := I)
              (fun p : M => mvfderiv (I := I) baseScalar p (Xsec p))
              x (Ysec x) -
            ∑ q : Fin s,
              mvfderiv (I := I)
                (fun p : M => alphaSec p (fun a : Fin s => VXq q a p))
                x (Ysec x) := by
      rw [hFX_fun]
      rw [mvfderiv_sub_at (I := I) (x := x) (v := Ysec x)
        hXbase_mdiff hCX_sum_mdiff]
      have hsum :
          mvfderiv (I := I)
              (fun p : M =>
                ∑ q : Fin s, alphaSec p (fun a : Fin s => VXq q a p))
              x (Ysec x) =
            ∑ q : Fin s,
              mvfderiv (I := I)
                (fun p : M => alphaSec p (fun a : Fin s => VXq q a p))
                x (Ysec x) := by
        have hfun :
            (fun p : M =>
              ∑ q : Fin s, alphaSec p (fun a : Fin s => VXq q a p)) =
              Finset.univ.sum (fun q : Fin s => fun p : M =>
                alphaSec p (fun a : Fin s => VXq q a p)) := by
          funext p
          simp
        rw [hfun]
        exact
          mvfderiv_finset_sum_at (I := I) Finset.univ
            (fun q : Fin s => fun p : M =>
              alphaSec p (fun a : Fin s => VXq q a p))
            (x := x) (v := Ysec x)
            (by intro q hq; exact hCX_mdiff q)
      rw [hsum]
    have : CompleteSpace E := FiniteDimensional.complete Real E
    have : IsManifold I 3 M := by
      exact IsManifold.of_le (I := I) (M := M)
        (by exact WithTop.coe_le_coe.2 (le_top : (3 : ℕ∞) ≤ (⊤ : ℕ∞)))
    have hbracket :
        mvfderiv (I := I) baseScalar x
            (VectorField.mlieBracket I Xf Yf x) =
          mvfderiv (I := I)
              (fun p : M => mvfderiv (I := I) baseScalar p (Ysec p))
              x (Xsec x) -
            mvfderiv (I := I)
              (fun p : M => mvfderiv (I := I) baseScalar p (Xsec p))
              x (Ysec x) := by
      simpa [Xf, Yf] using
        DifferentialGeometry.mvfderiv_apply_mlieBracket
          (I := I) Xf Yf baseScalar x hX2 hY2 hbase2
    have hbracket_eval :
        mvfderiv (I := I) baseScalar x
            (VectorField.mlieBracket I Xf Yf x) =
          nablaAlpha
            (Fin.cons (VectorField.mlieBracket I Xf Yf x) slots) +
            ∑ q : Fin s,
              alpha
                (Function.update slots q
                  ((cov (fun y : M => Vsec q y) x)
                    (VectorField.mlieBracket I Xf Yf x))) := by
      have h0 := Nabla0SSectionRealizes.eval_point_vector_smooth_slots
        (I := I) hnabla2.1
        (VectorField.mlieBracket I Xf Yf x) Vsec
      rw [hnablaAlpha, halpha] at h0
      linarith
    have hbaseComm :
        mvfderiv (I := I)
            (fun p : M => mvfderiv (I := I) baseScalar p (Ysec p))
            x (Xsec x) -
          mvfderiv (I := I)
            (fun p : M => mvfderiv (I := I) baseScalar p (Xsec p))
            x (Ysec x) =
          nablaAlpha
            (Fin.cons (VectorField.mlieBracket I Xf Yf x) slots) +
            ∑ q : Fin s,
              alpha
                (Function.update slots q
                  ((cov (fun y : M => Vsec q y) x)
                    (VectorField.mlieBracket I Xf Yf x))) := by
      rw [← hbracket]
      exact hbracket_eval
    have hbaseComm_left :
        mvfderiv (I := I)
            (fun p : M => mvfderiv (I := I) baseScalar p (Ysec p))
            x (Xsec x) =
          (nablaAlpha
            (Fin.cons (VectorField.mlieBracket I Xf Yf x) slots) +
            ∑ q : Fin s,
              alpha
                (Function.update slots q
                  ((cov (fun y : M => Vsec q y) x)
                    (VectorField.mlieBracket I Xf Yf x)))) +
            mvfderiv (I := I)
              (fun p : M => mvfderiv (I := I) baseScalar p (Xsec p))
              x (Ysec x) := by
      linarith
    rw [← hWYx, ← hWXx]
    rw [hXY, hYX]
    rw [hcorrWY, hcorrWX]
    rw [hFY_deriv, hFX_deriv]
    rw [hbaseComm_left]
    simp_rw [hDX_correctionY, hDY_correctionX]
    rw [hnablaAlpha, halpha]
    have hVYq_at (q : Fin s) :
        (fun a : Fin s => VYq q a x) =
          Function.update slots q (YV q x) := by
      funext a
      by_cases ha : a = q
      · subst a
        simp [VYq, Vfield, slots]
      · simp [VYq, Vfield, slots, ha]
    have hVXq_at (q : Fin s) :
        (fun a : Fin s => VXq q a x) =
          Function.update slots q (XV q x) := by
      funext a
      by_cases ha : a = q
      · subst a
        simp [VXq, Vfield, slots]
      · simp [VXq, Vfield, slots, ha]
    have hFinConsVY (q : Fin s) :
        (Fin.cons (Xsec x) (fun a : Fin s => VYq q a x) :
            Fin (s + 1) → TangentSpace I x) =
          Function.update
            (Fin.cons (Xsec x) slots : Fin (s + 1) → TangentSpace I x)
            q.succ (YV q x) := by
      rw [hVYq_at q]
      exact Fin.cons_update (α := fun _ : Fin (s + 1) => TangentSpace I x)
        (Xsec x) slots q (YV q x)
    have hFinConsVX (q : Fin s) :
        (Fin.cons (Ysec x) (fun a : Fin s => VXq q a x) :
            Fin (s + 1) → TangentSpace I x) =
          Function.update
            (Fin.cons (Ysec x) slots : Fin (s + 1) → TangentSpace I x)
            q.succ (XV q x) := by
      rw [hVXq_at q]
      exact Fin.cons_update (α := fun _ : Fin (s + 1) => TangentSpace I x)
        (Ysec x) slots q (XV q x)
    have hDoubleY :
        (∑ q : Fin s, ∑ a : Fin s,
          alpha
            (Function.update (fun b : Fin s => VYq q b x) a
              ((cov (fun p : M => VYq q a p) x) (Xsec x)))) =
        ∑ q : Fin s, ∑ a : Fin s,
          alpha
            (Function.update (Function.update slots q (YV q x)) a
              (if a = q then
                (cov (fun p : M => YV q p) x) (Xsec x)
              else
                XV a x)) := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      refine Finset.sum_congr rfl ?_
      intro a ha
      have hderiv :
          ((cov (fun p : M => VYq q a p) x) (Xsec x)) =
            (if a = q then
              (cov (fun p : M => YV q p) x) (Xsec x)
            else
              XV a x) := by
        by_cases haq : a = q
        · subst a
          simp [VYq, Vfield, YV, XV]
        · simp [VYq, Vfield, YV, XV, haq]
      rw [hVYq_at q, hderiv]
    have hDoubleX :
        (∑ q : Fin s, ∑ a : Fin s,
          alpha
            (Function.update (fun b : Fin s => VXq q b x) a
              ((cov (fun p : M => VXq q a p) x) (Ysec x)))) =
        ∑ q : Fin s, ∑ a : Fin s,
          alpha
            (Function.update (Function.update slots q (XV q x)) a
              (if a = q then
                (cov (fun p : M => XV q p) x) (Ysec x)
              else
                YV a x)) := by
      refine Finset.sum_congr rfl ?_
      intro q hq
      refine Finset.sum_congr rfl ?_
      intro a ha
      have hderiv :
          ((cov (fun p : M => VXq q a p) x) (Ysec x)) =
            (if a = q then
              (cov (fun p : M => XV q p) x) (Ysec x)
            else
              YV a x) := by
        by_cases haq : a = q
        · subst a
          simp [VXq, Vfield, YV, XV]
        · simp [VXq, Vfield, YV, XV, haq]
      rw [hVXq_at q, hderiv]
    have hDoubleCancel :
        - (∑ q : Fin s, ∑ a : Fin s,
          alpha
            (Function.update (fun b : Fin s => VYq q b x) a
              ((cov (fun p : M => VYq q a p) x) (Xsec x)))) +
          (∑ q : Fin s, ∑ a : Fin s,
            alpha
              (Function.update (fun b : Fin s => VXq q b x) a
                ((cov (fun p : M => VXq q a p) x) (Ysec x)))) =
        - (∑ q : Fin s,
          alpha
            (Function.update slots q
              ((cov (fun p : M => YV q p) x) (Xsec x)))) +
          (∑ q : Fin s,
            alpha
              (Function.update slots q
                ((cov (fun p : M => XV q p) x) (Ysec x)))) := by
      rw [hDoubleY, hDoubleX]
      exact double_update_sum_cancel_diag
        (eval := fun slots' : Fin s → TangentSpace I x => alpha slots')
        (slots := slots)
        (X := fun q : Fin s => XV q x)
        (Y := fun q : Fin s => YV q x)
        (XY := fun q : Fin s => (cov (fun p : M => YV q p) x) (Xsec x))
        (YX := fun q : Fin s => (cov (fun p : M => XV q p) x) (Ysec x))
    have hDiagCurv :
        - (∑ q : Fin s,
          alpha
            (Function.update slots q
              ((cov (fun p : M => YV q p) x) (Xsec x)))) +
          (∑ q : Fin s,
            alpha
              (Function.update slots q
                ((cov (fun p : M => XV q p) x) (Ysec x)))) +
          (∑ q : Fin s,
            alpha
              (Function.update slots q
                ((cov (fun y : M => Vsec q y) x)
                  (VectorField.mlieBracket I Xf Yf x)))) =
        -∑ q : Fin s,
          alpha
            (Function.update slots q
              ((connectionRiemannCurvatureField (I := I) cov Xf Yf
                (fun p : M => Vsec q p)) x)) := by
      let A : Fin s → Real := fun q =>
        alpha (Function.update slots q
          ((cov (fun p : M => YV q p) x) (Xsec x)))
      let B : Fin s → Real := fun q =>
        alpha (Function.update slots q
          ((cov (fun p : M => XV q p) x) (Ysec x)))
      let C : Fin s → Real := fun q =>
        alpha (Function.update slots q
          ((cov (fun y : M => Vsec q y) x)
            (VectorField.mlieBracket I Xf Yf x)))
      let D : Fin s → Real := fun q =>
        alpha (Function.update slots q
          ((connectionRiemannCurvatureField (I := I) cov Xf Yf
            (fun p : M => Vsec q p)) x))
      change - (∑ q : Fin s, A q) + (∑ q : Fin s, B q) +
          (∑ q : Fin s, C q) = -∑ q : Fin s, D q
      calc
        - (∑ q : Fin s, A q) + (∑ q : Fin s, B q) +
            (∑ q : Fin s, C q)
            = ∑ q : Fin s, (-A q + B q + C q) := by
              simp [Finset.sum_neg_distrib, Finset.sum_add_distrib]
        _ = ∑ q : Fin s, -D q := by
              refine Finset.sum_congr rfl ?_
              intro q hq
              have hdiag :=
                tensor0S_update_curvature_diag
                  (I := I) alpha slots q
                  ((cov (fun p : M => YV q p) x) (Xsec x))
                  ((cov (fun p : M => XV q p) x) (Ysec x))
                  ((cov (fun y : M => Vsec q y) x)
                    (VectorField.mlieBracket I Xf Yf x))
              calc
                -A q + B q + C q =
                    -alpha
                      (Function.update slots q
                        (((cov (fun p : M => YV q p) x) (Xsec x)) -
                          ((cov (fun p : M => XV q p) x) (Ysec x)) -
                          ((cov (fun y : M => Vsec q y) x)
                            (VectorField.mlieBracket I Xf Yf x)))) := by
                  simpa [A, B, C] using hdiag
                _ = -D q := by
                  have hvec :
                      ((cov (fun p : M => YV q p) x) (Xsec x)) -
                          ((cov (fun p : M => XV q p) x) (Ysec x)) -
                          ((cov (fun y : M => Vsec q y) x)
                            (VectorField.mlieBracket I Xf Yf x)) =
                        (connectionRiemannCurvatureField (I := I) cov Xf Yf
                          (fun p : M => Vsec q p)) x := by
                    rfl
                  dsimp [D]
                  rw [hvec]
        _ = -∑ q : Fin s, D q := by
              simp [Finset.sum_neg_distrib]
    simp_rw [hFinConsVY, hFinConsVX]
    simp_rw [Fin.cons_update]
    repeat rw [Finset.sum_add_distrib]
    linarith [hDoubleCancel, hDiagCurv]
  calc
    nabla2Alpha
        (metricTraceInput (I := I) (Xsec x) (Ysec x)
          (fun q : Fin s => Vsec q x)) -
      nabla2Alpha
        (metricTraceInput (I := I) (Ysec x) (Xsec x)
          (fun q : Fin s => Vsec q x))
        =
        (-∑ q : Fin s,
          alpha
            (Function.update (fun r : Fin s => Vsec r x) q
              ((connectionRiemannCurvatureField (I := I) cov Xf Yf
                (fun p : M => Vsec q p)) x)))
        +
        (nablaAlpha
            (Fin.cons (VectorField.mlieBracket I Xf Yf x) slots) -
          nablaAlpha
            (Fin.cons ((cov Yf x) (Xsec x)) slots) +
          nablaAlpha
            (Fin.cons ((cov Xf x) (Ysec x)) slots)) := hExpanded
    _ =
        curvatureAction0SAtSlots (I := I) alpha
          (fun q : Fin s => Vsec q x)
          (fun q : Fin s =>
            (connectionRiemannCurvatureField (I := I) cov Xf Yf
              (fun p : M => Vsec q p)) x)
        +
        (-torsionCorrection0SAt (I := I) nablaAlpha
          ((cov.torsion x) (Xsec x) (Ysec x))
          (fun q : Fin s => Vsec q x)) := by
          rw [← hcurvActionSlots]
          simpa [slots] using congrArg
            (fun z =>
              curvatureAction0SAtSlots (I := I) alpha
                (fun q : Fin s => Vsec q x)
                (fun q : Fin s =>
                  (connectionRiemannCurvatureField (I := I) cov Xf Yf
                    (fun p : M => Vsec q p)) x) + z)
            htorsionFirstSlot
    _ =
        curvatureAction0SAt (I := I) Rm13 alpha (Xsec x) (Ysec x)
          (fun q : Fin s => Vsec q x)
        +
        (-torsionCorrection0SAt (I := I) nablaAlpha
          ((cov.torsion x) (Xsec x) (Ysec x))
          (fun q : Fin s => Vsec q x)) := by
          rw [← hcurvAction]
    _ =
        curvatureAction0SAt (I := I) Rm13 alpha (Xsec x) (Ysec x)
          (fun q : Fin s => Vsec q x) -
        torsionCorrection0SAt (I := I) nablaAlpha
          ((cov.torsion x) (Xsec x) (Ysec x))
          (fun q : Fin s => Vsec q x) := by
          ring

theorem tensor0S_ricciIdentity_with_torsion
    [IsManifold I 1 M] [IsManifold I 2 M]
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    {s : ℕ}
    (alphaSec : Tensor0SSection (I := I) (M := M) s)
    (nablaAlphaSec : Tensor0SSection (I := I) (M := M) (s + 1))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 1) x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (hRm13 : rm13RealizesConnection (I := I) cov Rm13)
    (halpha : alphaSec x = alpha)
    (hnablaAlpha : nablaAlphaSec x = nablaAlpha)
    (hnabla2 : Nabla20SRealizesAt (I := I) s cov alphaSec nablaAlphaSec x
      nabla2Alpha) :
    Tensor0SRicciIdentityWithTorsionAt (I := I) Rm13 alpha nablaAlpha
      nabla2Alpha (fun X Y => cov.torsion x X Y) := by
  classical
  intro X Y slots
  obtain ⟨Xsec, hXx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x X
  obtain ⟨Ysec, hYx⟩ :=
    ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x Y
  let Vsec : Fin s → ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _) :=
    fun q =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
        (slots q)).choose
  have hVx (q : Fin s) : Vsec q x = slots q :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x
      (slots q)).choose_spec
  have hslots : (fun q : Fin s => Vsec q x) = slots := by
    funext q
    exact hVx q
  have hmain :=
    tensor0S_commutator_expansion_from_realizes
      (I := I) cov hcov Rm13 alphaSec nablaAlphaSec alpha nablaAlpha
      nabla2Alpha Xsec Ysec Vsec hRm13 halpha hnablaAlpha hnabla2
  simpa [Tensor0SRicciIdentityWithTorsionAt, hXx, hYx, hslots] using hmain

theorem tensor0S_ricciIdentity_of_torsionFree
    [IsManifold I 1 M] [IsManifold I 2 M]
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (1 : WithTop ℕ∞))
    (Rm13 : Tensor13Section (I := I) (M := M))
    {s : ℕ}
    (alphaSec : Tensor0SSection (I := I) (M := M) s)
    (nablaAlphaSec : Tensor0SSection (I := I) (M := M) (s + 1))
    {x : M}
    (alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) s x)
    (nablaAlpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 1) x)
    (nabla2Alpha :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (hRm13 : rm13RealizesConnection (I := I) cov Rm13)
    (halpha : alphaSec x = alpha)
    (hnablaAlpha : nablaAlphaSec x = nablaAlpha)
    (hnabla2 : Nabla20SRealizesAt (I := I) s cov alphaSec nablaAlphaSec x
      nabla2Alpha)
    (htor : cov.torsion x = 0) :
    Tensor0SRicciIdentityAt (I := I) Rm13 alpha nabla2Alpha := by
  intro X Y slots
  have h := tensor0S_ricciIdentity_with_torsion
    (I := I) cov hcov Rm13 alphaSec nablaAlphaSec alpha nablaAlpha
    nabla2Alpha hRm13 halpha hnablaAlpha hnabla2 X Y slots
  have hzero : cov.torsion x X Y = 0 := by
    simpa using congrArg (fun T => T X Y) htor
  have ht : nablaAlpha (Fin.cons (0 : TangentSpace I x) slots) = 0 := by
    exact nablaAlpha.map_coord_zero (0 : Fin (s + 1)) rfl
  simp [hzero, torsionCorrection0SAt, ht] at h
  simpa using h

def RicciIdentity0SAt {x : M} {s : ℕ}
    (comm curvatureAction :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x) :
    Prop :=
  comm = curvatureAction

omit [FiniteDimensional ℝ E] in
theorem ricci_identity_0s {x : M} {s : ℕ}
    (comm curvatureAction :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) (s + 2) x)
    (h : RicciIdentity0SAt (I := I) comm curvatureAction) :
    comm = curvatureAction :=
  h

end DifferentialGeometry.Tensor.RicciIdentity
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/RicciIdentity/Tensor0S/Formula.lean ======

-- ====== begin DifferentialGeometry/Geometry/Operator/Hessian/Trace/Realization.lean ======
section

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Tensor.RicciIdentity
open DifferentialGeometry.Geometry.Curvature

set_option autoImplicit false

noncomputable section

namespace DifferentialGeometry.Geometry.Operator


open Bundle DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.Coordinates
open scoped Manifold ContDiff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace Real E]
variable [FiniteDimensional Real E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners Real E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


def differential1FormFun (u : M -> Real) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  dualToCotangent (I := I) (mvfderiv (I := I) u x).toLinearMap

def duField (u : M -> Real) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  differential1FormFun (I := I) u x


def DuFieldRealizes (u : M -> Real)
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1) : Prop :=
  ∀ x : M, du x = duField (I := I) u x

private theorem duFun_contMDiff
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
      (M := M) 1
    letI := TangentBundle.contMDiffVectorBundle (I := I) (M := M)
      (n := (∞ : WithTop ℕ∞))
    ContMDiff I (I.prod 𝓘(Real, Tensor0SModel 1 Real E)) (∞ : WithTop ℕ∞)
      (fun p : M =>
        (⟨p, differential1FormFun (I := I) u p⟩ :
          TotalSpace (Tensor0SModel 1 Real E)
            (fun p : M => Tensor0SSpace (𝕜 := Real) (E := E) (H := H)
              (I := I) (M := M) 1 p))) := by
  let _ := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 1
  let _ := TangentBundle.contMDiffVectorBundle (I := I) (M := M)
    (n := (∞ : WithTop ℕ∞))
  let d := Module.finrank Real E
  let b : Module.Basis (Fin d) Real E := Module.finBasis Real E
  let F : (p : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 p :=
    fun p : M => differential1FormFun (I := I) u p
  refine (contMDiff_multilinearSection_iff_coord (TangentSpace I)
    (∞ : WithTop ℕ∞) b F).mpr ?_
  intro σ x₀
  let j : CoordinateIdx (𝕜 := Real) E := σ 0
  have hframe :
      ContMDiffAt I (I.prod 𝓘(Real, E)) (∞ : WithTop ℕ∞)
        (fun p : M =>
          (⟨p, coordinateFrameAt (I := I) x₀ j p⟩ :
            TotalSpace E (TangentSpace I : M -> Type _))) x₀ := by
    exact (coordinateFrameAt_isLocalFrame (I := I) x₀).contMDiffAt
      (coordinateFrameSet_open (I := I) x₀)
      (coordinateFrameAt_mem (I := I) x₀) j
  have hderiv :
      ContMDiffAt I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
        (fun p : M =>
          mvfderiv (I := I) u p (coordinateFrameAt (I := I) x₀ j p)) x₀ :=
    mvfderiv_apply_contMDiffAt_of_section (I := I)
      (f := u) (X := coordinateFrameAt (I := I) x₀ j)
      hu.contMDiffAt hframe
  refine hderiv.congr_of_eventuallyEq ?_
  filter_upwards
    [(coordinateFrameSet_open (I := I) x₀).mem_nhds
      (coordinateFrameAt_mem (I := I) x₀)] with p hp
  have hslot :
      (fun a : Fin 1 =>
          (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real p
            (b (σ a))) =
        fun _ : Fin 1 => coordinateFrameAt (I := I) x₀ j p := by
    funext a
    fin_cases a
    have hp_source : p ∈ (chartAt H x₀).source := by
      simpa [coordinateFrameSet, coordinateTrivializationAt] using hp
    rw [coordinateFrameAt_apply_of_mem (I := I) (x₀ := x₀) (x := p) hp j]
    convert congrArg
      (fun L : E →L[Real] TangentSpace I p => L (b j))
      (TangentBundle.symmL_trivializationAt (I := I) (𝕜 := Real) hp_source) using 1
    all_goals rfl
  rw [continuousMultilinearMap_basis_repr]
  change ((trivializationAt (Tensor0SModel 1 Real E)
      (Bundle.continuousMultilinearMap Real 1 E (TangentSpace I : M -> Type _)) x₀
      ⟨p, F p⟩).2)
      (fun a : Fin 1 => b (σ a)) =
    mvfderiv (I := I) u p (coordinateFrameAt (I := I) x₀ j p)
  change (tensor0SSpaceFiberContinuousLinearEquiv
      (I := I) (M := M) 1 p (F p)).compContinuousLinearMap
      (fun _ : Fin 1 =>
        (trivializationAt E (TangentSpace I : M -> Type _) x₀).symmL Real p)
      (fun a : Fin 1 => b (σ a)) =
    mvfderiv (I := I) u p (coordinateFrameAt (I := I) x₀ j p)
  rw [ContinuousMultilinearMap.compContinuousLinearMap_apply, hslot]
  simp [F, differential1FormFun, mvfderiv, NormedSpace.fromTangentSpace]
  rfl

noncomputable def duSec
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    OneFormSection (I := I) (M := M) := by
  letI := tensor0SBundleTopology (𝕜 := Real) (E := E) (H := H) (I := I)
    (M := M) 1
  exact ⟨fun x : M => differential1FormFun (I := I) u x,
    duFun_contMDiff (I := I) u hu⟩

@[simp]
theorem duSec_apply
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    duSec (I := I) u hu x = differential1FormFun (I := I) u x := by
  rfl


theorem duSec_realizes
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    DuFieldRealizes (I := I) u (duSec (I := I) u hu) := by
  intro x
  simp [duField]

theorem differential1FormFun_apply_eq_mvfderiv
    (u : M -> Real) (x : M) (v : TangentSpace I x) :
    differential1FormFun (I := I) u x (fun _ : Fin 1 => v) =
      mvfderiv (I := I) u x v := by
  simp [differential1FormFun, mvfderiv, NormedSpace.fromTangentSpace]

theorem dphi_apply_smooth
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _)) :
    ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞)
      (fun p : M => mvfderiv (I := I) u p (Y p)) := by
  let du : OneFormSection (I := I) (M := M) := duSec (I := I) u hu
  let Slots : Fin 1 ->
      ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun _ => Y
  have hraw :=
    TensorMultilinear.contMDiff_tensor0SField_apply (I := I) (M := M) du Slots
  have hfun :
      (fun p : M => du p (fun i : Fin 1 => Slots i p)) =
        fun p : M => mvfderiv (I := I) u p (Y p) := by
    funext p
    rw [duSec_apply]
    exact differential1FormFun_apply_eq_mvfderiv (I := I) u p (Y p)
  simpa [hfun] using hraw

theorem dphi_apply_mdiffAt
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (Y : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (x : M) :
    MDifferentiableAt I 𝓘(Real, Real)
      (fun p : M => mvfderiv (I := I) u p (Y p)) x :=
  (dphi_apply_smooth (I := I) u hu Y).contMDiffAt.mdifferentiableAt (by simp)


theorem differential1FormFun_apply_eq_inner_gradientFun
    (g : SmoothRiemannianMetric I M) (u : M -> Real)
    (x : M) (v : TangentSpace I x) :
    differential1FormFun (I := I) u x (fun _ : Fin 1 => v) =
      g.inner x (gradientFun (I := I) g u x) v := by
  rw [differential1FormFun_apply_eq_mvfderiv]
  exact (inner_gradientFun (I := I) g u x v).symm

noncomputable def nablaDuAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1) (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 x :=
  nabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 1 cov X du x

def hessianAt
    (Hess : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M) :
    Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x :=
  Hess x

def HessianRealizesNablaDuAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (Hess : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M) : Prop :=
  ∀ (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
      (Y : TangentSpace I x),
    Hess x (vec2 (X x) Y) =
      nablaDuAt (I := I) cov X du x (fun _ : Fin 1 => Y)

theorem nablaDu_eq_hessian
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (Hess : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M)
    (hHess : HessianRealizesNablaDuAt (I := I) cov du Hess x)
    (X : ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _))
    (Y : TangentSpace I x) :
    nablaDuAt (I := I) cov X du x (fun _ : Fin 1 => Y) =
      Hess x (vec2 (X x) Y) :=
  (hHess X Y).symm

theorem hess_of_nabla
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (du : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (Hess : (x : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (x : M)
    (h : NablaOneFormRealizesAt (I := I) cov du Hess x) :
    HessianRealizesNablaDuAt (I := I) cov du Hess x := by
  intro X Y
  simpa [nablaDuAt] using h X Y

noncomputable def hessianSec
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    TwoTensorSection (I := I) (M := M) :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    1 cov (duSec (I := I) u hu)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      1 cov hcov (duSec (I := I) u hu))

@[simp]
theorem hessianSec_apply
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    hessianSec (I := I) cov hcov u hu x =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov (duSec (I := I) u hu) x := by
  rfl

theorem hessianSec_nabla
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    NablaOneFormRealizes (I := I) cov (duSec (I := I) u hu)
      (hessianSec (I := I) cov hcov u hu) := by
  intro x X Y
  have hreal :=
    totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      1 cov (duSec (I := I) u hu)
      (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
        1 cov hcov (duSec (I := I) u hu))
  have h := TotalNabla0SRealizes.apply (I := I) hreal X x (fun _ : Fin 1 => Y)
  have hslots :
      Fin.cons (X x) (fun _ : Fin 1 => Y) = vec2 (I := I) (X x) Y := by
    funext a
    fin_cases a <;> rfl
  rw [← hslots]
  simpa [hessianSec, nablaDuAt] using h

theorem hess_sub_conn
    [T2Space M]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov'
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    hessianSec (I := I) cov hcov u hu x -
        hessianSec (I := I) cov' hcov' u hu x =
      -bilinearCovectorComp (I := I)
        (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x) := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply ext0S_basis (I := I) basis
  intro slots
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis (slots 0))).choose
  let Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis (slots 1))).choose
  have hX : X x = basis (slots 0) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis (slots 0))).choose_spec
  have hY : Y x = basis (slots 1) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
      x (basis (slots 1))).choose_spec
  have hslots :
      (fun a : Fin 2 => basis (slots a)) = vec2 (I := I) (X x) (Y x) := by
    funext a
    fin_cases a <;> simp [vec2, hX, hY]
  have hdiff :=
    nabla0SFun_sub_cov (I := I) cov cov' X (fun _ : Fin 1 => Y)
      (duSec (I := I) u hu) x
  simp only [component0S_apply]
  rw [hslots]
  change
    hessianSec (I := I) cov hcov u hu x (vec2 (I := I) (X x) (Y x)) -
        hessianSec (I := I) cov' hcov' u hu x (vec2 (I := I) (X x) (Y x)) =
      -Tensor0SSpace.eval
        (bilinearCovectorComp (I := I)
          (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x))
        (vec2 (I := I) (X x) (Y x))
  rw [(hessianSec_nabla (I := I) cov hcov u hu) x X (Y x),
    (hessianSec_nabla (I := I) cov' hcov' u hu) x X (Y x)]
  rw [bilinearCovectorComp_apply]
  have hupdate :
      Function.update (fun _ : Fin 1 => Y x) 0
          (((CovariantDerivative.difference cov cov' x) (Y x)) (X x)) =
        fun _ : Fin 1 =>
          ((CovariantDerivative.difference cov cov' x) (Y x)) (X x) := by
    funext a
    fin_cases a
    simp
  convert hdiff using 1
  · exact (Tensor0SSpace.sub_apply (I := I) 1 x _ _
      (fun _ : Fin 1 => Y x)).symm
  · simp [vec2, hupdate, Tensor0SSpace.eval_eq]


theorem hessianSec_realizesAt
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    HessianRealizesNablaDuAt (I := I) cov (duSec (I := I) u hu)
      (fun y : M => hessianSec (I := I) cov hcov u hu y) x :=
  hess_of_nabla (I := I) cov (duSec (I := I) u hu)
    (fun y : M => hessianSec (I := I) cov hcov u hu y) x
    ((hessianSec_nabla (I := I) cov hcov u hu) x)

theorem hessSec_inner_cov
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) cov g)
    (f : M -> Real) (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (x : M) (v w : TangentSpace I x) :
    hessianSec (I := I) cov hcov f hf x (vec2 (I := I) v w) =
      g.inner x ((cov (fun y : M => gradientFun (I := I) g f y) x) v) w := by
  let X : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v).choose
  let Y : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _) :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w).choose
  let G : (y : M) -> TangentSpace I y :=
    fun y => gradientFun (I := I) g f y
  have hX : X x = v :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x v).choose_spec
  have hY : Y x = w :=
    (ContMDiffSection.exists_eq_at
      (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞)) x w).choose_spec
  have hYm : MDiffAt (T% fun y : M => Y y) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hGm : MDiffAt (T% fun y : M => G y) x :=
    gradientFun_mdiffAt (I := I) g hf x
  have hmetric := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (X x) hGm hYm
  have hmetric_ext :
      mvfderiv (I := I) (fun y : M => g.inner y (G y) (Y y)) x (X x) =
        g.inner x (cov G x (X x)) (Y x) +
          g.inner x (G x) (cov (fun y : M => Y y) x (X x)) := by
    exact hmetric
  have hnabla_eval :
      nablaDuAt (I := I) cov X (duSec (I := I) f hf) x
          (fun _ : Fin 1 => Y x) =
        mvfderiv (I := I)
            (fun y : M => duSec (I := I) f hf y (fun _ : Fin 1 => Y y)) x
            (X x) -
          duSec (I := I) f hf x
            (fun _ : Fin 1 => (cov (fun y : M => Y y) x) (X x)) := by
    simpa [nablaDuAt] using
      nabla0SFun_one_eval_smooth_slots (I := I) cov X Y
        (duSec (I := I) f hf) x
  have hdu :
      (fun y : M => duSec (I := I) f hf y (fun _ : Fin 1 => Y y)) =
        fun y : M => g.inner y (G y) (Y y) := by
    funext y
    rw [duSec_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun (I := I) g f y (Y y)
  have hcorr :
      duSec (I := I) f hf x
          (fun _ : Fin 1 => (cov (fun y : M => Y y) x) (X x)) =
        g.inner x (G x) (cov (fun y : M => Y y) x (X x)) := by
    rw [duSec_apply]
    exact differential1FormFun_apply_eq_inner_gradientFun
      (I := I) g f x ((cov (fun y : M => Y y) x) (X x))
  calc
    hessianSec (I := I) cov hcov f hf x (vec2 (I := I) v w) =
        hessianSec (I := I) cov hcov f hf x
          (vec2 (I := I) (X x) (Y x)) := by rw [hX, hY]
    _ = nablaDuAt (I := I) cov X (duSec (I := I) f hf) x
          (fun _ : Fin 1 => Y x) :=
      (hessianSec_nabla (I := I) cov hcov f hf) x X (Y x)
    _ = mvfderiv (I := I)
          (fun y : M => duSec (I := I) f hf y (fun _ : Fin 1 => Y y)) x
          (X x) -
        duSec (I := I) f hf x
          (fun _ : Fin 1 => (cov (fun y : M => Y y) x) (X x)) := hnabla_eval
    _ = mvfderiv (I := I) (fun y : M => g.inner y (G y) (Y y)) x (X x) -
        g.inner x (G x) (cov (fun y : M => Y y) x (X x)) := by
      rw [hdu, hcorr]
    _ = g.inner x (cov G x (X x)) (Y x) := by
      rw [hmetric_ext]
      ring
    _ = g.inner x ((cov (fun y : M => gradientFun (I := I) g f y) x) v) w := by
      rw [hX, hY]

noncomputable def nablaHessSec
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u) :
    Tensor0SSection (I := I) (M := M) 3 :=
  totalNabla0S (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
    2 cov (hessianSec (I := I) cov hcov u hu)
    (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
      2 cov hcov (hessianSec (I := I) cov hcov u hu))

@[simp]
theorem nablaHess_apply
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    nablaHessSec (I := I) cov hcov u hu x =
      totalNabla0SFun (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov (hessianSec (I := I) cov hcov u hu) x := by
  rfl

theorem nablaHess_realizes
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    Nabla2OneFormRealizesAt (I := I) cov (duSec (I := I) u hu)
      (hessianSec (I := I) cov hcov u hu) x
      (nablaHessSec (I := I) cov hcov u hu x) := by
  have h1 :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov (duSec (I := I) u hu)
        (hessianSec (I := I) cov hcov u hu) := by
    simpa [hessianSec] using
      (totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        1 cov (duSec (I := I) u hu)
        (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          1 cov hcov (duSec (I := I) u hu)))
  have h2 :
      TotalNabla0SRealizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov (hessianSec (I := I) cov hcov u hu)
        (nablaHessSec (I := I) cov hcov u hu) := by
    simpa [nablaHessSec] using
      (totalNabla0S_realizes (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
        2 cov (hessianSec (I := I) cov hcov u hu)
        (totalNabla0S_regularity (E := E) (H := H) (I := I) (M := M)
          2 cov hcov (hessianSec (I := I) cov hcov u hu)))
  exact nabla2OneFormRealizesAt_of_totalNabla (I := I) cov
    (duSec (I := I) u hu) (hessianSec (I := I) cov hcov u hu)
    (nablaHessSec (I := I) cov hcov u hu) h1 h2 x

theorem freezeFirst_elim0 {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    freezeFirstTwo0S (I := I) T Fin.elim0 = T := by
  classical
  let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
      (TangentSpace I x) :=
    Module.finBasis Real (TangentSpace I x)
  apply ext0S_basis (I := I) basis
  intro slots
  have hslots :
      (fun a : Fin 2 => basis (slots a)) =
        vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
    funext a
    fin_cases a <;> rfl
  simp only [component0S_apply]
  rw [hslots, freezeFirstTwo0S_apply]
  congr 1
  funext a
  fin_cases a <;> rfl


theorem traceFirstTwo_elim0
    (g : SmoothRiemannianMetric I M) {x : M}
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    metricTraceFirstTwo0SAt (I := I) g T Fin.elim0 =
      metricTracePair0SAt (I := I) g T := by
  rw [metricTraceFirstTwo0SAt, freezeFirst_elim0]

def scalarLapTraceAt
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Real :=
  metricTracePair0SAt (I := I) g hessF

@[simp]
theorem scalarLapTraceAt_eq_pair
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    scalarLapTraceAt (I := I) g hessF =
      metricTracePair0SAt (I := I) g hessF := by
  rfl

theorem scalarLapTraceAt_eq_firstTwo
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    scalarLapTraceAt (I := I) g hessF =
      metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0 := by
  rw [scalarLapTraceAt, traceFirstTwo_elim0]

def ScalarLaplacianRealizesTraceAt
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Prop :=
  laplacian (I := I) cov g f x =
    metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0

def ScalarLaplacianRealizesTraceAtInBasis
    {Idx : Type*} [Fintype Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x) :
    Prop :=
  laplacian (I := I) cov g f x =
    metricTrace0S2InBasis (I := I) basis gInv hessF Fin.elim0

theorem scalar_laplacian_trace_of_hessian
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (htrace :
      laplacian (I := I) cov g f x =
        metricTraceFirstTwo0SAt (I := I) g hessF Fin.elim0) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF :=
  htrace


theorem scalar_laplacian_trace_of_pair
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (htrace :
      laplacian (I := I) cov g f x =
        scalarLapTraceAt (I := I) g hessF) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF := by
  unfold ScalarLaplacianRealizesTraceAt
  rw [htrace, scalarLapTraceAt_eq_firstTwo]

theorem ScalarLaplacianRealizesTraceAt.eq_trace
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M}
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (h : ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF) :
    laplacian (I := I) cov g f x =
      scalarLapTraceAt (I := I) g hessF := by
  unfold ScalarLaplacianRealizesTraceAt at h
  rw [h, traceFirstTwo_elim0]
  rfl

theorem lapTrace_of_slots
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M} {s : ℕ}
    (f : M -> Real)
    (T : Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (s + 2) x)
    (tail : Fin s -> TangentSpace I x)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (hlap : ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF)
    (hslots :
      ∀ X Y : TangentSpace I x,
        T (metricTraceInput (I := I) X Y tail) =
          hessF (vec2 (I := I) X Y)) :
    metricTraceFirstTwo0SAt (I := I) g T tail =
      laplacian (I := I) cov g f x := by
  classical
  have hfreeze : freezeFirstTwo0S (I := I) T tail = hessF := by
    let basis : Module.Basis (Fin (Module.finrank Real (TangentSpace I x))) Real
        (TangentSpace I x) :=
      Module.finBasis Real (TangentSpace I x)
    apply ext0S_basis (I := I) basis
    intro slots
    simp only [component0S_apply]
    have hslot_vec :
        (fun a : Fin 2 => basis (slots a)) =
          vec2 (I := I) (basis (slots 0)) (basis (slots 1)) := by
      funext a
      fin_cases a <;> rfl
    rw [hslot_vec, freezeFirstTwo0S_apply]
    exact hslots (basis (slots 0)) (basis (slots 1))
  have htrace :
      metricTraceFirstTwo0SAt (I := I) g T tail =
        scalarLapTraceAt (I := I) g hessF := by
    rw [metricTraceFirstTwo0SAt, hfreeze, scalarLapTraceAt]
  exact htrace.trans
    ((ScalarLaplacianRealizesTraceAt.eq_trace (I := I) cov g f hessF hlap).symm)


theorem ScalarLaplacianRealizesTraceAt.toInBasis
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (f : M -> Real)
    (hessF :
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 x)
    (h : ScalarLaplacianRealizesTraceAt (I := I) cov g f hessF) :
    ScalarLaplacianRealizesTraceAtInBasis (I := I) cov g basis gInv f hessF := by
  unfold ScalarLaplacianRealizesTraceAtInBasis
  rw [h, metricTrace0S2InBasis_eq_metricTrace (I := I) g basis gInv hinv hessF Fin.elim0]

def SmoothBasisFieldsAt
    {Idx : Type*}
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (X : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _)) : Prop :=
  ∀ i : Idx, X i x = basis i

private theorem hessian_component_eq_inner_cov_gradient
    {Idx : Type*}
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (f : M -> Real)
    (duSec : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (hessF : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (X : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis X)
    (hdu : DuFieldRealizes (I := I) f duSec)
    (hHess : HessianRealizesNablaDuAt (I := I) cov duSec hessF x)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x)
    (i j : Idx) :
    hessF x (vec2 (I := I) (basis i) (basis j)) =
      g.inner x ((cov (fun y : M => gradientFun (I := I) g f y) x) (basis i))
        (basis j) := by
  classical
  let G : (y : M) -> TangentSpace I y := fun y => gradientFun (I := I) g f y
  have hXj : MDiffAt (T% fun y : M => X j y) x :=
    (X j).contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hfun :
      (fun y : M => duSec y (fun _ : Fin 1 => X j y)) =
        fun y : M => g.inner y (G y) (X j y) := by
    funext y
    rw [hdu y]
    exact differential1FormFun_apply_eq_inner_gradientFun (I := I) g f y (X j y)
  have hmetric := DifferentialGeometry.Geometry.Connection.IsMetricCompatible.mvfderiv_inner
    (I := I) hmc (X i x) hgrad hXj
  have hmetric_ext :
      mvfderiv (I := I) (fun y : M => g.inner y (G y) (X j y)) x (X i x) =
        g.inner x (cov G x (X i x)) (X j x) +
          g.inner x (G x) (cov (fun y : M => X j y) x (X i x)) := by
    exact hmetric
  have hnabla_eval :
      nablaDuAt (I := I) cov (X i) duSec x (fun _ : Fin 1 => X j x) =
        mvfderiv (I := I) (fun y : M => duSec y (fun _ : Fin 1 => X j y)) x
            (X i x) -
          duSec x (fun _ : Fin 1 => (cov (fun y : M => X j y) x) (X i x)) := by
    simpa [nablaDuAt] using
      nabla0SFun_one_eval_smooth_slots (I := I) cov (X i) (X j) duSec x
  have hcorr :
      duSec x (fun _ : Fin 1 => (cov (fun y : M => X j y) x) (X i x)) =
        g.inner x (G x) (cov (fun y : M => X j y) x (X i x)) := by
    rw [hdu x]
    exact differential1FormFun_apply_eq_inner_gradientFun
      (I := I) g f x ((cov (fun y : M => X j y) x) (X i x))
  calc
    hessF x (vec2 (I := I) (basis i) (basis j))
        = hessF x (vec2 (I := I) (X i x) (X j x)) := by
            rw [hfields i, hfields j]
    _ = nablaDuAt (I := I) cov (X i) duSec x (fun _ : Fin 1 => X j x) := by
            exact hHess (X i) (X j x)
    _ = mvfderiv (I := I) (fun y : M => duSec y (fun _ : Fin 1 => X j y)) x
            (X i x) -
          duSec x (fun _ : Fin 1 => (cov (fun y : M => X j y) x) (X i x)) := by
            exact hnabla_eval
    _ = mvfderiv (I := I) (fun y : M => g.inner y (G y) (X j y)) x
            (X i x) -
          g.inner x (G x) (cov (fun y : M => X j y) x (X i x)) := by
            rw [hfun, hcorr]
    _ = g.inner x (cov G x (X i x)) (X j x) := by
            rw [hmetric_ext]
            ring
    _ = g.inner x ((cov (fun y : M => gradientFun (I := I) g f y) x) (basis i))
          (basis j) := by
            rw [hfields i, hfields j]

theorem scalarLaplacianRealizesTraceAt_of_nablaDu
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (f : M -> Real)
    (duSec : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (hessF : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (X : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis X)
    (hdu : DuFieldRealizes (I := I) f duSec)
    (hHess : HessianRealizesNablaDuAt (I := I) cov duSec hessF x)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f (hessF x) := by
  classical
  unfold ScalarLaplacianRealizesTraceAt
  rw [← metricTrace0S2InBasis_eq_metricTrace (I := I) g basis gInv hinv
    (hessF x) Fin.elim0]
  unfold laplacian divergence metricTrace0S2InBasis
  rw [linearMap_trace_eq_sum_inv_inner_apply (I := I) g x basis gInv hinv
    (cov (fun y : M => gradientFun (I := I) g f y) x).toLinearMap]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  have hinput :
      metricTraceInput (I := I) (basis i) (basis j) Fin.elim0 =
        vec2 (I := I) (basis i) (basis j) := by
    funext q
    fin_cases q
    · simp [metricTraceInput, vec2, DifferentialGeometry.Geometry.Curvature.vec2]
    · rfl
  rw [hinput]
  rw [hessian_component_eq_inner_cov_gradient
    (I := I) cov g hmc basis f duSec hessF X hfields hdu hHess hgrad i j]
  rfl


theorem scalarLapTraceAt_of_nablaDu
    {Idx : Type*} [Fintype Idx] [DecidableEq Idx]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M} (basis : Module.Basis Idx Real (TangentSpace I x))
    (gInv : Idx -> Idx -> Real)
    (hinv : MetricInverseInBasis (I := I) g x basis gInv)
    (f : M -> Real)
    (duSec : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (hessF : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (X : Idx -> ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M -> Type _))
    (hfields : SmoothBasisFieldsAt (I := I) basis X)
    (hdu : DuFieldRealizes (I := I) f duSec)
    (hHess : HessianRealizesNablaDuAt (I := I) cov duSec hessF x)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
    laplacian (I := I) cov g f x =
      scalarLapTraceAt (I := I) g (hessF x) :=
  ScalarLaplacianRealizesTraceAt.eq_trace (I := I) cov g f (hessF x)
    (scalarLaplacianRealizesTraceAt_of_nablaDu (I := I) cov g hmc basis gInv
      hinv f duSec hessF X hfields hdu hHess hgrad)

theorem scalarLap_canon
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M}
    (f : M -> Real)
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f)
    (hgrad : MDiffAt (T% fun y : M => gradientFun (I := I) g f y) x) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f
      (hessianSec (I := I) cov hcov f hf x) := by
  classical
  let basis :
      Module.Basis (CoordinateIdx (𝕜 := Real) E) Real (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) x
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent (I := I) g x k
        l
        (extChartAt I x x)
  let X :
      CoordinateIdx (𝕜 := Real) E ->
        ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun i =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis i)).choose
  have hfields : SmoothBasisFieldsAt (I := I) basis X := by
    intro i
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        x (basis i)).choose_spec
  exact scalarLaplacianRealizesTraceAt_of_nablaDu (I := I) cov g hmc basis gInv
    (inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g x)
    f (duSec (I := I) f hf)
    (fun y : M => hessianSec (I := I) cov hcov f hf y)
    X hfields (duSec_realizes (I := I) f hf)
    (hessianSec_realizesAt (I := I) cov hcov f hf x) hgrad

theorem scalarLap_smooth
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    {x : M}
    (f : M -> Real)
    (hf : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) f) :
    ScalarLaplacianRealizesTraceAt (I := I) cov g f
      (hessianSec (I := I) cov hcov f hf x) := by
  exact scalarLap_canon (I := I) cov hcov g hmc f hf
    (gradientFun_mdiffAt (I := I) g hf x)

theorem lap_sub_conn
    [T2Space M]
    (cov cov' : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov
      (∞ : WithTop ℕ∞))
    (hcov' : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov'
      (∞ : WithTop ℕ∞))
    (g g' : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) cov g)
    (hmc' : DifferentialGeometry.Geometry.Connection.IsMetricCompatible
      (I := I) cov' g')
    (u : M -> Real) (hu : ContMDiff I 𝓘(Real, Real) (∞ : WithTop ℕ∞) u)
    (x : M) :
    laplacian (I := I) cov g u x - laplacian (I := I) cov' g' u x =
      (scalarLapTraceAt (I := I) g
          (hessianSec (I := I) cov' hcov' u hu x) -
        scalarLapTraceAt (I := I) g'
          (hessianSec (I := I) cov' hcov' u hu x)) -
      scalarLapTraceAt (I := I) g
        (bilinearCovectorComp (I := I)
          (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x)) := by
  have hlap :
      laplacian (I := I) cov g u x =
        scalarLapTraceAt (I := I) g (hessianSec (I := I) cov hcov u hu x) :=
    (scalarLap_smooth (I := I) cov hcov g hmc (x := x) u hu).eq_trace
  have hlap' :
      laplacian (I := I) cov' g' u x =
        scalarLapTraceAt (I := I) g' (hessianSec (I := I) cov' hcov' u hu x) :=
    (scalarLap_smooth (I := I) cov' hcov' g' hmc' (x := x) u hu).eq_trace
  have hh := hess_sub_conn (I := I) cov cov' hcov hcov' u hu x
  have hHess :
      hessianSec (I := I) cov hcov u hu x =
        hessianSec (I := I) cov' hcov' u hu x -
          bilinearCovectorComp (I := I)
            (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x) := by
    calc
      hessianSec (I := I) cov hcov u hu x =
          (hessianSec (I := I) cov hcov u hu x -
            hessianSec (I := I) cov' hcov' u hu x) +
              hessianSec (I := I) cov' hcov' u hu x := by abel
      _ = -(bilinearCovectorComp (I := I)
            (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x)) +
              hessianSec (I := I) cov' hcov' u hu x := by rw [hh]
      _ = hessianSec (I := I) cov' hcov' u hu x -
          bilinearCovectorComp (I := I)
            (CovariantDerivative.difference cov cov' x) (duSec (I := I) u hu x) := by
        abel
  rw [hlap, hlap', hHess]
  simp only [scalarLapTraceAt, metricTracePair0SAt, inner0S,
    MetricFiberData.inner, map_sub]
  ring

theorem lapTrace_nablaSec
    [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M -> Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : DifferentialGeometry.Geometry.Connection.IsMetricCompatible (I := I) cov g)
    (f : M -> Real)
    (duSec : Tensor0SField (𝕜 := Real) (E := E) (H := H) (I := I) (M := M)
      (∞ : WithTop ℕ∞) 1)
    (hessF : (y : M) ->
      Tensor0SSpace (𝕜 := Real) (E := E) (H := H) (I := I) (M := M) 2 y)
    (hdu : DuFieldRealizes (I := I) f duSec)
    (hHess : ∀ y : M, HessianRealizesNablaDuAt (I := I) cov duSec hessF y)
    (hgrad : ∀ y : M, MDiffAt (T% fun z : M => gradientFun (I := I) g f z) y) :
    ∀ y : M,
      laplacian (I := I) cov g f y =
        scalarLapTraceAt (I := I) g (hessF y) := by
  intro y
  classical
  let basis :
      Module.Basis (CoordinateIdx (𝕜 := Real) E) Real (TangentSpace I y) :=
    DifferentialGeometry.Tensor.Coordinates.coordinateFrameAtToBasis (I := I) y
  let gInv : CoordinateIdx (𝕜 := Real) E -> CoordinateIdx (𝕜 := Real) E -> Real :=
    fun k l =>
      DifferentialGeometry.Tensor.Coordinates.inverseMetricFlatModelInChartComponent (I := I) g y k
        l
        (extChartAt I y y)
  let X :
      CoordinateIdx (𝕜 := Real) E ->
        ContMDiffSection I E (∞ : WithTop ℕ∞) (TangentSpace I : M -> Type _) :=
    fun i =>
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        y (basis i)).choose
  have hfields : SmoothBasisFieldsAt (I := I) basis X := by
    intro i
    dsimp [X]
    exact
      (ContMDiffSection.exists_eq_at
        (I := I) (F := E) (V := TangentSpace I) (n := (⊤ : ℕ∞))
        y (basis i)).choose_spec
  exact scalarLapTraceAt_of_nablaDu (I := I) cov g hmc basis gInv
    (inverseMetricFlatModelInChart_metricInverseInBasis_center
      (I := I) g y)
    f duSec hessF X hfields hdu (hHess y) (hgrad y)

end DifferentialGeometry.Geometry.Operator
end
end
-- ====== end DifferentialGeometry/Geometry/Operator/Hessian/Trace/Realization.lean ======
