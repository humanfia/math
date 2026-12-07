-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/GradientLaplacian/Green.lean, DifferentialGeometry/Analysis/Elliptic/WithBoundary/InteriorSmoothScalarPreH1.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Submission.DG.Geometry.Operator.WithBoundary.Laplacian
import Submission.DG.Geometry.Operator.WithBoundary.Gradient
import Submission.DG.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.Global
import Submission.DG.Analysis.Integration.DivergenceTheorem.WithBoundary.Divergence.InteriorCompactSupport
import Submission.DG.Geometry.Operator.DirectionalDerivative
import Submission.DG.Analysis.Integration.Measure.Riemannian.Properties
import Submission.DG.Geometry.Operator.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Defs
import Submission.DG.Geometry.Operator.Laplacian.Basic
import Submission.DG.Geometry.Boundary.Model.EuclideanHalfSpace
import Submission.DG.Geometry.Metric.TensorInner.Tangent.Riemannian

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/GradientLaplacian/Green.lean ======
section



noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold Topology ContDiff Matrix

open DifferentialGeometry.Geometry.Operator
namespace DifferentialGeometry
namespace Integral
namespace DivergenceTheorem
namespace WithBoundary

open DifferentialGeometry.Geometry.Operator.WithBoundary

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

open DifferentialGeometry.Integral.Measure

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

theorem integral_inner_grad_eq_neg_integral_smul_laplacian_with_boundary
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hf_int : tsupport f ⊆ I.interior M) (hh_int : tsupport h ⊆ I.interior M)
    (hh_support : HasCompactSupport h) :
    ∫ x, g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g h x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, f x * ΔGWithBoundary (I := I) g hh hh_int x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradGWithBoundarySection (I := I) g hh hh_int with hX_def
  have hX_cs : HasCompactSupport X :=
    hasCompactSupport_grad_g_with_boundary_section (I := I) g hh hh_int hh_support
  have hX_int : tsupport (X : ∀ x, TangentSpace I x) ⊆ I.interior M :=
    tsupport_grad_g_with_boundary_section_subset_interior (I := I) g hh hh_int
  have h_ibp :=
    integral_tangentSectionAction_eq_neg_integral_smul_divergence_with_boundary
      (I := I) g hf hf_int X hX_cs hX_int
  have hLHS_eq : ∀ x : M,
      tangentSectionAction (I := I) X f x =
        g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g h x) := by
    intro x
    rw [tangentSectionAction_grad_g_with_boundary_eq_inner (I := I) g X x]
    change g.inner x (gradFun (I := I) g h x) (gradFun (I := I) g f x) =
      g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g h x)
    exact g.symm x _ _
  have hRHS_eq : ∀ x : M,
      f x * divergenceGWithBoundary (I := I) g X x =
        f x * ΔGWithBoundary (I := I) g hh hh_int x := by
    intro x; rfl
  have hLHS_int : ∫ x, tangentSectionAction (I := I) X f x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g h x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hLHS_eq)
  have hRHS_int : ∫ x, f x * divergenceGWithBoundary (I := I) g X x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, f x * ΔGWithBoundary (I := I) g hh hh_int x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hRHS_eq)
  rw [← hLHS_int, h_ibp, hRHS_int]

private theorem integral_inner_grad_eq_neg_integral_smul_laplacian_with_boundary'
    [T2Space M] [SigmaCompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hf_int : tsupport f ⊆ I.interior M) (hh_int : tsupport h ⊆ I.interior M)
    (hf_support : HasCompactSupport f) :
    ∫ x, g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g h x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      -∫ x, h x * ΔGWithBoundary (I := I) g hf hf_int x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
  classical
  set X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    gradGWithBoundarySection (I := I) g hf hf_int with hX_def
  have hX_cs : HasCompactSupport X :=
    hasCompactSupport_grad_g_with_boundary_section (I := I) g hf hf_int hf_support
  have hX_int : tsupport (X : ∀ x, TangentSpace I x) ⊆ I.interior M :=
    tsupport_grad_g_with_boundary_section_subset_interior (I := I) g hf hf_int
  have h_ibp :=
    integral_tangentSectionAction_eq_neg_integral_smul_divergence_with_boundary
      (I := I) g hh hh_int X hX_cs hX_int
  have hLHS_eq : ∀ x : M,
      tangentSectionAction (I := I) X h x =
        g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g h x) := by
    intro x
    rw [tangentSectionAction_grad_g_with_boundary_eq_inner (I := I) g X x]
    rfl
  have hRHS_eq : ∀ x : M,
      h x * divergenceGWithBoundary (I := I) g X x =
        h x * ΔGWithBoundary (I := I) g hf hf_int x := by
    intro x; rfl
  have hLHS_int : ∫ x, tangentSectionAction (I := I) X h x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, g.inner x (gradFun (I := I) g f x) (gradFun (I := I) g h x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hLHS_eq)
  have hRHS_int : ∫ x, h x * divergenceGWithBoundary (I := I) g X x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
      ∫ x, h x * ΔGWithBoundary (I := I) g hf hf_int x
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) :=
    integral_congr_ae (Filter.Eventually.of_forall hRHS_eq)
  rw [← hLHS_int, h_ibp, hRHS_int]

theorem integral_smul_laplacian_sub_eq_zero_with_boundary
    [T2Space M] [SigmaCompactSpace M] [CompactSpace M]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h)
    (hf_int : tsupport f ⊆ I.interior M) (hh_int : tsupport h ⊆ I.interior M) :
    ∫ x, (f x * ΔGWithBoundary (I := I) g hh hh_int x -
            h x * ΔGWithBoundary (I := I) g hf hf_int x)
        ∂(riemannianVolumeMeasure (I := I) (M := M) g) = 0 := by
  classical
  have hf_cs : HasCompactSupport f := HasCompactSupport.of_compactSpace _
  have hh_cs : HasCompactSupport h := HasCompactSupport.of_compactSpace _
  have h1 := integral_inner_grad_eq_neg_integral_smul_laplacian_with_boundary
    (I := I) g hf hh hf_int hh_int hh_cs
  have h2 := integral_inner_grad_eq_neg_integral_smul_laplacian_with_boundary'
    (I := I) g hf hh hf_int hh_int hf_cs
  have h_eq : ∫ x, f x * ΔGWithBoundary (I := I) g hh hh_int x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
        ∫ x, h x * ΔGWithBoundary (I := I) g hf hf_int x
          ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
    have : -∫ x, f x * ΔGWithBoundary (I := I) g hh hh_int x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) =
          -∫ x, h x * ΔGWithBoundary (I := I) g hf hf_int x
            ∂(riemannianVolumeMeasure (I := I) (M := M) g) := by
      rw [← h1, h2]
    linarith
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I) (M := M) g
  have hΔh_cont : Continuous (ΔGWithBoundary (I := I) g hh hh_int) :=
    Δ_g_with_boundary_continuous (I := I) g hh hh_int
  have hΔf_cont : Continuous (ΔGWithBoundary (I := I) g hf hf_int) :=
    Δ_g_with_boundary_continuous (I := I) g hf hf_int
  have hf_cont : Continuous f := hf.continuous
  have hh_cont : Continuous h := hh.continuous
  have h_int_fΔh : Integrable (fun x : M => f x * ΔGWithBoundary (I := I) g hh hh_int x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M => f x * ΔGWithBoundary (I := I) g hh hh_int x) :=
      hf_cont.mul hΔh_cont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h_int_hΔf : Integrable (fun x : M => h x * ΔGWithBoundary (I := I) g hf hf_int x)
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
    have hcont : Continuous (fun x : M => h x * ΔGWithBoundary (I := I) g hf hf_int x) :=
      hh_cont.mul hΔf_cont
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_sub h_int_fΔh h_int_hΔf]
  rw [h_eq, sub_self]

end WithBoundary
end DivergenceTheorem
end Integral
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Integration/DivergenceTheorem/WithBoundary/GradientLaplacian/Green.lean ======

-- ====== begin DifferentialGeometry/Analysis/Elliptic/WithBoundary/InteriorSmoothScalarPreH1.lean ======
section

open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold MeasureTheory Set Filter
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Laplacian
namespace WithBoundary

variable {n : ℕ} [NeZero n]
variable {M : Type*} [TopologicalSpace M]
  [ChartedSpace (EuclideanHalfSpace n) M]
  [IsManifold (modelWithCornersEuclideanHalfSpace n) ∞ M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.DivergenceTheorem.WithBoundary
open DifferentialGeometry.Geometry.Operator.WithBoundary

private local instance : MeasurableSpace (EuclideanSpace ℝ (Fin n)) :=
  borel _
private local instance : BorelSpace (EuclideanSpace ℝ (Fin n)) := ⟨rfl⟩
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

private abbrev I_half (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) :=
  modelWithCornersEuclideanHalfSpace n

structure InteriorSmoothScalar (g : SmoothRiemannianMetric (I_half n) M) where
  toFun : M → ℝ
  smooth : ContMDiff (I_half n) 𝓘(ℝ, ℝ) ∞ toFun
  interior_support : tsupport toFun ⊆ (I_half n).interior M

namespace InteriorSmoothScalar

variable {g : SmoothRiemannianMetric (I_half n) M}

@[ext] theorem ext {f h : InteriorSmoothScalar g} (hfh : f.toFun = h.toFun) : f = h := by
  cases f; cases h; congr

instance : Zero (InteriorSmoothScalar g) where
  zero :=
    { toFun := fun _ => 0
      smooth := contMDiff_const
      interior_support := by
        simp [tsupport] }

instance : Add (InteriorSmoothScalar g) where
  add f h :=
    { toFun := f.toFun + h.toFun
      smooth := f.smooth.add h.smooth
      interior_support := by
        refine (tsupport_add (f := f.toFun) (g := h.toFun)).trans ?_
        exact Set.union_subset f.interior_support h.interior_support }

instance : Neg (InteriorSmoothScalar g) where
  neg f :=
    { toFun := -f.toFun
      smooth := f.smooth.neg
      interior_support := by
        rw [tsupport_neg]
        exact f.interior_support }

instance : Sub (InteriorSmoothScalar g) where
  sub f h :=
    { toFun := f.toFun - h.toFun
      smooth := f.smooth.sub h.smooth
      interior_support := by
        have h_eq : f.toFun - h.toFun = f.toFun + (-h.toFun) := by
          funext x; ring_nf
        rw [h_eq]
        refine (tsupport_add (f := f.toFun) (g := -h.toFun)).trans ?_
        refine Set.union_subset f.interior_support ?_
        rw [tsupport_neg]
        exact h.interior_support }

instance : SMul ℝ (InteriorSmoothScalar g) where
  smul c f :=
    { toFun := c • f.toFun
      smooth := by
        have h : (c • f.toFun) = (fun x : M => c * f.toFun x) := by
          funext x; rfl
        rw [h]
        exact contMDiff_const.mul f.smooth
      interior_support := by
        have h_support : Function.support (c • f.toFun) ⊆ Function.support f.toFun := by
          intro x hx hx_zero
          apply hx
          change c * f.toFun x = 0
          rw [hx_zero, mul_zero]
        have h_tsupp : tsupport (c • f.toFun) ⊆ tsupport f.toFun :=
          closure_mono h_support
        exact h_tsupp.trans f.interior_support }

@[simp] lemma toFun_zero : (0 : InteriorSmoothScalar g).toFun = (fun _ : M => 0) := rfl

@[simp] lemma toFun_zero_apply (x : M) : (0 : InteriorSmoothScalar g).toFun x = 0 := rfl

@[simp] lemma toFun_add (f h : InteriorSmoothScalar g) :
    (f + h).toFun = f.toFun + h.toFun := rfl

@[simp] lemma toFun_add_apply (f h : InteriorSmoothScalar g) (x : M) :
    (f + h).toFun x = f.toFun x + h.toFun x := rfl

@[simp] lemma toFun_neg (f : InteriorSmoothScalar g) :
    (-f).toFun = -f.toFun := rfl

@[simp] lemma toFun_neg_apply (f : InteriorSmoothScalar g) (x : M) :
    (-f).toFun x = -f.toFun x := rfl

@[simp] lemma toFun_sub (f h : InteriorSmoothScalar g) :
    (f - h).toFun = f.toFun - h.toFun := rfl

@[simp] lemma toFun_sub_apply (f h : InteriorSmoothScalar g) (x : M) :
    (f - h).toFun x = f.toFun x - h.toFun x := rfl

@[simp] lemma toFun_smul (c : ℝ) (f : InteriorSmoothScalar g) :
    (c • f).toFun = c • f.toFun := rfl

@[simp] lemma toFun_smul_apply (c : ℝ) (f : InteriorSmoothScalar g) (x : M) :
    (c • f).toFun x = c * f.toFun x := rfl

lemma toFun_injective :
    Function.Injective (fun f : InteriorSmoothScalar g => f.toFun) := by
  intro f h hfh
  exact ext hfh

instance : SMul ℕ (InteriorSmoothScalar g) := ⟨nsmulRec⟩
instance : SMul ℤ (InteriorSmoothScalar g) := ⟨zsmulRec⟩

@[simp] lemma toFun_nsmul (f : InteriorSmoothScalar g) (k : ℕ) :
    (k • f).toFun = k • f.toFun := by
  induction k with
  | zero =>
    change (nsmulRec 0 f).toFun = (0 : ℕ) • f.toFun
    change (0 : InteriorSmoothScalar g).toFun = (0 : ℕ) • f.toFun
    rw [toFun_zero, zero_nsmul]
    rfl
  | succ k ih =>
    change (nsmulRec (k + 1) f).toFun = (k + 1) • f.toFun
    change (nsmulRec k f + f).toFun = (k + 1) • f.toFun
    have hk : (nsmulRec k f).toFun = k • f.toFun := ih
    rw [toFun_add, hk, succ_nsmul]

@[simp] lemma toFun_zsmul (f : InteriorSmoothScalar g) (z : ℤ) :
    (z • f).toFun = z • f.toFun := by
  rcases z with k | k
  · change (k • f).toFun = (Int.ofNat k) • f.toFun
    rw [toFun_nsmul]; simp
  · change (-((k + 1) • f)).toFun = (Int.negSucc k) • f.toFun
    rw [toFun_neg, toFun_nsmul]
    show -((k + 1) • f.toFun) = Int.negSucc k • f.toFun
    rw [show (Int.negSucc k : ℤ) = -((k + 1 : ℕ) : ℤ) from rfl,
      neg_zsmul, natCast_zsmul]

instance : AddCommGroup (InteriorSmoothScalar g) :=
  toFun_injective.addCommGroup
    (fun f => f.toFun)
    toFun_zero
    toFun_add
    toFun_neg
    toFun_sub
    toFun_nsmul
    toFun_zsmul

def toFunAddHom : InteriorSmoothScalar g →+ (M → ℝ) where
  toFun := fun f => f.toFun
  map_zero' := toFun_zero
  map_add' := toFun_add

instance : Module ℝ (InteriorSmoothScalar g) :=
  toFun_injective.module ℝ toFunAddHom toFun_smul

end InteriorSmoothScalar

variable [T2Space M] [CompactSpace M]

omit [CompactSpace M] in
omit [T2Space M] in
lemma InteriorSmoothScalar.continuous_inner_grad
    {g : SmoothRiemannianMetric (I_half n) M} (f h : InteriorSmoothScalar g) :
    Continuous (fun x : M =>
      g.inner x ((gradGWithBoundarySection
            (I := I_half n) g f.smooth f.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := I_half n) g h.smooth h.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)) :=
  TangentBundle.continuous_g_inner_of_smooth_sections (I := I_half n) g
    (gradGWithBoundarySection (I := I_half n) g f.smooth f.interior_support)
    (gradGWithBoundarySection (I := I_half n) g h.smooth h.interior_support)

omit [T2Space M] [CompactSpace M] in
lemma InteriorSmoothScalar.continuous_mul
    {g : SmoothRiemannianMetric (I_half n) M} (f h : InteriorSmoothScalar g) :
    Continuous (fun x : M => f.toFun x * h.toFun x) :=
  f.smooth.continuous.mul h.smooth.continuous

lemma InteriorSmoothScalar.integrable_mul
    {g : SmoothRiemannianMetric (I_half n) M} (f h : InteriorSmoothScalar g) :
    Integrable (fun x : M => f.toFun x * h.toFun x)
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I_half n) (M := M) g
  exact (f.continuous_mul h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

lemma InteriorSmoothScalar.integrable_inner_grad
    {g : SmoothRiemannianMetric (I_half n) M} (f h : InteriorSmoothScalar g) :
    Integrable (fun x : M =>
        g.inner x ((gradGWithBoundarySection
              (I := I_half n) g f.smooth f.interior_support :
            Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (I_half n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection
              (I := I_half n) g h.smooth h.interior_support :
            Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (I_half n) : M → Type _)⟯) x))
      (riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
  have : IsFiniteMeasure (riemannianVolumeMeasure (I := I_half n) (M := M) g) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (I := I_half n) (M := M) g
  exact (f.continuous_inner_grad h).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

def interiorSmoothScalarH1Inner
    {g : SmoothRiemannianMetric (I_half n) M}
    (f h : InteriorSmoothScalar g) : ℝ :=
  (∫ x, f.toFun x * h.toFun x
      ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) +
  (∫ x, g.inner x ((gradGWithBoundarySection
            (I := I_half n) g f.smooth f.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := I_half n) g h.smooth h.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
      ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g))


lemma interiorSmoothScalarH1Inner_def
    {g : SmoothRiemannianMetric (I_half n) M} (f h : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner f h =
      (∫ x, f.toFun x * h.toFun x
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) +
      (∫ x, g.inner x ((gradGWithBoundarySection
                (I := I_half n) g f.smooth f.interior_support :
              Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (I_half n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
                (I := I_half n) g h.smooth h.interior_support :
              Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (I_half n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) := rfl


lemma interiorSmoothScalarH1Inner_symm
    {g : SmoothRiemannianMetric (I_half n) M} (f h : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner f h = interiorSmoothScalarH1Inner h f := by
  unfold interiorSmoothScalarH1Inner
  congr 1
  · refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x; exact mul_comm _ _
  · refine integral_congr_ae (Filter.Eventually.of_forall ?_)
    intro x
    exact g.symm x _ _


lemma InteriorSmoothScalar.integral_mul_self_nonneg
    {g : SmoothRiemannianMetric (I_half n) M} (f : InteriorSmoothScalar g) :
    0 ≤ ∫ x, f.toFun x * f.toFun x
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
  refine integral_nonneg ?_
  intro x
  exact mul_self_nonneg _

omit [T2Space M] [CompactSpace M] in
lemma SmoothRiemannianMetric_inner_self_nonneg
    (g : SmoothRiemannianMetric (I_half n) M) (x : M)
    (v : TangentSpace (I_half n) x) :
    0 ≤ g.inner x v v := by
  by_cases hv : v = 0
  · subst hv; simp [map_zero]
  · exact (g.pos x v hv).le


lemma InteriorSmoothScalar.integral_inner_grad_self_nonneg
    {g : SmoothRiemannianMetric (I_half n) M} (f : InteriorSmoothScalar g) :
    0 ≤ ∫ x, g.inner x ((gradGWithBoundarySection
            (I := I_half n) g f.smooth f.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection
            (I := I_half n) g f.smooth f.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g) := by
  refine integral_nonneg ?_
  intro x
  exact SmoothRiemannianMetric_inner_self_nonneg g x _


lemma interiorSmoothScalarH1Inner_nonneg
    {g : SmoothRiemannianMetric (I_half n) M} (f : InteriorSmoothScalar g) :
    0 ≤ interiorSmoothScalarH1Inner f f := by
  unfold interiorSmoothScalarH1Inner
  exact add_nonneg f.integral_mul_self_nonneg f.integral_inner_grad_self_nonneg

omit [CompactSpace M] in
omit [T2Space M] in
@[simp] lemma InteriorSmoothScalar.grad_g_with_boundary_section_apply
    {g : SmoothRiemannianMetric (I_half n) M}
    (f : InteriorSmoothScalar g) (x : M) :
    (gradGWithBoundarySection
        (I := I_half n) g f.smooth f.interior_support :
      Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (I_half n) : M → Type _)⟯) x =
      gradFun (I := I_half n) g f.toFun x := rfl

omit [CompactSpace M] in
omit [T2Space M] in
lemma InteriorSmoothScalar.grad_g_with_boundary_section_add_apply
    {g : SmoothRiemannianMetric (I_half n) M}
    (f₁ f₂ : InteriorSmoothScalar g) (x : M) :
    (gradGWithBoundarySection
        (I := I_half n) g (f₁ + f₂).smooth (f₁ + f₂).interior_support :
      Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (I_half n) : M → Type _)⟯) x =
      ((gradGWithBoundarySection
            (I := I_half n) g f₁.smooth f₁.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x) +
      ((gradGWithBoundarySection
            (I := I_half n) g f₂.smooth f₂.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x) := by
  rw [InteriorSmoothScalar.grad_g_with_boundary_section_apply,
    InteriorSmoothScalar.grad_g_with_boundary_section_apply,
    InteriorSmoothScalar.grad_g_with_boundary_section_apply]
  have hfun : (f₁ + f₂).toFun = f₁.toFun + f₂.toFun := rfl
  rw [hfun]
  exact gradFun_add (I := I_half n) g
    (f₁.smooth.mdifferentiable (by simp) x)
    (f₂.smooth.mdifferentiable (by simp) x)

lemma interiorSmoothScalar_integral_mul_add_left
    {g : SmoothRiemannianMetric (I_half n) M}
    (f₁ f₂ h : InteriorSmoothScalar g) :
    (∫ x, (f₁ + f₂).toFun x * h.toFun x
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) =
      (∫ x, f₁.toFun x * h.toFun x
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) +
      (∫ x, f₂.toFun x * h.toFun x
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) := by
  have hpt : ∀ x : M, (f₁ + f₂).toFun x * h.toFun x =
      f₁.toFun x * h.toFun x + f₂.toFun x * h.toFun x := by
    intro x
    rw [InteriorSmoothScalar.toFun_add_apply]
    ring
  rw [show (fun x : M => (f₁ + f₂).toFun x * h.toFun x) =
      (fun x : M => f₁.toFun x * h.toFun x + f₂.toFun x * h.toFun x) from
      funext hpt]
  exact integral_add (f₁.integrable_mul h) (f₂.integrable_mul h)

lemma interiorSmoothScalar_integral_inner_grad_add_left
    {g : SmoothRiemannianMetric (I_half n) M}
    (f₁ f₂ h : InteriorSmoothScalar g) :
    (∫ x, g.inner x ((gradGWithBoundarySection
              (I := I_half n) g (f₁ + f₂).smooth (f₁ + f₂).interior_support :
            Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (I_half n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection
              (I := I_half n) g h.smooth h.interior_support :
            Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (I_half n) : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) =
      (∫ x, g.inner x ((gradGWithBoundarySection
                (I := I_half n) g f₁.smooth f₁.interior_support :
              Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (I_half n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
                (I := I_half n) g h.smooth h.interior_support :
              Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (I_half n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) +
      (∫ x, g.inner x ((gradGWithBoundarySection
                (I := I_half n) g f₂.smooth f₂.interior_support :
              Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (I_half n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
                (I := I_half n) g h.smooth h.interior_support :
              Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (I_half n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) := by
  have hpt : ∀ x : M, g.inner x
      ((gradGWithBoundarySection
          (I := I_half n) g (f₁ + f₂).smooth (f₁ + f₂).interior_support :
        Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (I_half n) : M → Type _)⟯) x)
      ((gradGWithBoundarySection
          (I := I_half n) g h.smooth h.interior_support :
        Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (I_half n) : M → Type _)⟯) x) =
      g.inner x
        ((gradGWithBoundarySection
            (I := I_half n) g f₁.smooth f₁.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := I_half n) g h.smooth h.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x) +
      g.inner x
        ((gradGWithBoundarySection
            (I := I_half n) g f₂.smooth f₂.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := I_half n) g h.smooth h.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x) := by
    intro x
    rw [InteriorSmoothScalar.grad_g_with_boundary_section_add_apply f₁ f₂ x]
    rw [map_add, add_apply]
  rw [show (fun x : M => g.inner x
      ((gradGWithBoundarySection
          (I := I_half n) g (f₁ + f₂).smooth (f₁ + f₂).interior_support :
        Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (I_half n) : M → Type _)⟯) x)
      ((gradGWithBoundarySection
          (I := I_half n) g h.smooth h.interior_support :
        Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (I_half n) : M → Type _)⟯) x)) =
      (fun x : M => g.inner x
        ((gradGWithBoundarySection
            (I := I_half n) g f₁.smooth f₁.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := I_half n) g h.smooth h.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x) +
      g.inner x
        ((gradGWithBoundarySection
            (I := I_half n) g f₂.smooth f₂.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := I_half n) g h.smooth h.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)) from funext hpt]
  exact integral_add (f₁.integrable_inner_grad h) (f₂.integrable_inner_grad h)

lemma interiorSmoothScalarH1Inner_add_left
    {g : SmoothRiemannianMetric (I_half n) M}
    (f₁ f₂ h : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner (f₁ + f₂) h =
      interiorSmoothScalarH1Inner f₁ h + interiorSmoothScalarH1Inner f₂ h := by
  unfold interiorSmoothScalarH1Inner
  rw [interiorSmoothScalar_integral_mul_add_left,
    interiorSmoothScalar_integral_inner_grad_add_left]
  ring

omit [CompactSpace M] in
omit [T2Space M] in
lemma InteriorSmoothScalar.grad_g_with_boundary_section_smul_apply
    {g : SmoothRiemannianMetric (I_half n) M}
    (c : ℝ) (f : InteriorSmoothScalar g) (x : M) :
    (gradGWithBoundarySection
        (I := I_half n) g (c • f).smooth (c • f).interior_support :
      Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (I_half n) : M → Type _)⟯) x =
      c • ((gradGWithBoundarySection
        (I := I_half n) g f.smooth f.interior_support :
      Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
        (TangentSpace (I_half n) : M → Type _)⟯) x) := by
  rw [InteriorSmoothScalar.grad_g_with_boundary_section_apply,
    InteriorSmoothScalar.grad_g_with_boundary_section_apply]
  apply metricFlatLinear_injective (I := I_half n) g x
  ext v
  change g.inner x (gradFun (I := I_half n) g (c • f.toFun) x) v =
    g.inner x (c • gradFun (I := I_half n) g f.toFun x) v
  rw [inner_gradFun (I := I_half n) g (c • f.toFun) x v]
  rw [show g.inner x (c • gradFun (I := I_half n) g f.toFun x) v =
      c * g.inner x (gradFun (I := I_half n) g f.toFun x) v from ?_]
  swap
  · rw [map_smul, smul_apply, smul_eq_mul]
  rw [inner_gradFun (I := I_half n) g f.toFun x v]
  set d_f : TangentSpace (I_half n) x →L[ℝ] ℝ := mfderiv (I_half n) 𝓘(ℝ, ℝ) f.toFun x
    with hd_f_def
  have hHaf : HasMFDerivAt (I_half n) 𝓘(ℝ, ℝ) f.toFun x d_f := by
    rw [hd_f_def]
    exact (f.smooth.mdifferentiable (by simp) x).hasMFDerivAt
  have hHa_smul : HasMFDerivAt (I_half n) 𝓘(ℝ, ℝ) (c • f.toFun) x (c • d_f) :=
    hHaf.const_smul c
  have hd_smul : mfderiv (I_half n) 𝓘(ℝ, ℝ) (c • f.toFun) x = c • d_f :=
    hHa_smul.mfderiv
  rw [hd_smul]
  change (c • d_f) v = c * d_f v
  rw [smul_apply, smul_eq_mul]


lemma interiorSmoothScalar_integral_mul_smul_left
    {g : SmoothRiemannianMetric (I_half n) M}
    (c : ℝ) (f h : InteriorSmoothScalar g) :
    (∫ x, (c • f).toFun x * h.toFun x
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) =
      c * (∫ x, f.toFun x * h.toFun x
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) := by
  have hpt : (fun x : M => (c • f).toFun x * h.toFun x) =
      (fun x : M => c * (f.toFun x * h.toFun x)) := by
    funext x; rw [InteriorSmoothScalar.toFun_smul_apply]; ring
  rw [hpt]
  rw [integral_const_mul]


lemma interiorSmoothScalar_integral_inner_grad_smul_left
    {g : SmoothRiemannianMetric (I_half n) M}
    (c : ℝ) (f h : InteriorSmoothScalar g) :
    (∫ x, g.inner x ((gradGWithBoundarySection
              (I := I_half n) g (c • f).smooth (c • f).interior_support :
            Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (I_half n) : M → Type _)⟯) x)
          ((gradGWithBoundarySection
              (I := I_half n) g h.smooth h.interior_support :
            Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
              (TangentSpace (I_half n) : M → Type _)⟯) x)
        ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) =
      c * (∫ x, g.inner x ((gradGWithBoundarySection
                (I := I_half n) g f.smooth f.interior_support :
              Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (I_half n) : M → Type _)⟯) x)
            ((gradGWithBoundarySection
                (I := I_half n) g h.smooth h.interior_support :
              Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
                (TangentSpace (I_half n) : M → Type _)⟯) x)
          ∂(riemannianVolumeMeasure (I := I_half n) (M := M) g)) := by
  have hpt : (fun x : M => g.inner x
      ((gradGWithBoundarySection
          (I := I_half n) g (c • f).smooth (c • f).interior_support :
        Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (I_half n) : M → Type _)⟯) x)
      ((gradGWithBoundarySection
          (I := I_half n) g h.smooth h.interior_support :
        Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
          (TangentSpace (I_half n) : M → Type _)⟯) x)) =
      (fun x : M => c * g.inner x
        ((gradGWithBoundarySection
            (I := I_half n) g f.smooth f.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)
        ((gradGWithBoundarySection
            (I := I_half n) g h.smooth h.interior_support :
          Cₛ^∞⟮I_half n; EuclideanSpace ℝ (Fin n),
            (TangentSpace (I_half n) : M → Type _)⟯) x)) := by
    funext x
    rw [InteriorSmoothScalar.grad_g_with_boundary_section_smul_apply c f x]
    rw [map_smul, smul_apply, smul_eq_mul]
  rw [hpt, integral_const_mul]


lemma interiorSmoothScalarH1Inner_smul_left
    {g : SmoothRiemannianMetric (I_half n) M}
    (c : ℝ) (f h : InteriorSmoothScalar g) :
    interiorSmoothScalarH1Inner (c • f) h =
      c * interiorSmoothScalarH1Inner f h := by
  unfold interiorSmoothScalarH1Inner
  rw [interiorSmoothScalar_integral_mul_smul_left,
    interiorSmoothScalar_integral_inner_grad_smul_left]
  ring

noncomputable instance instPreInnerProductSpaceCoreInteriorSmoothScalar
    {g : SmoothRiemannianMetric (I_half n) M} :
    PreInnerProductSpace.Core ℝ (InteriorSmoothScalar g) where
  inner f h := interiorSmoothScalarH1Inner f h
  conj_inner_symm f h := by
    change (interiorSmoothScalarH1Inner h f : ℝ) =
      interiorSmoothScalarH1Inner f h
    exact interiorSmoothScalarH1Inner_symm h f
  re_inner_nonneg f := by
    change (0 : ℝ) ≤ interiorSmoothScalarH1Inner f f
    exact interiorSmoothScalarH1Inner_nonneg f
  add_left f₁ f₂ h := by
    change interiorSmoothScalarH1Inner (f₁ + f₂) h =
      interiorSmoothScalarH1Inner f₁ h + interiorSmoothScalarH1Inner f₂ h
    exact interiorSmoothScalarH1Inner_add_left f₁ f₂ h
  smul_left f h c := by
    change interiorSmoothScalarH1Inner (c • f) h =
      c * interiorSmoothScalarH1Inner f h
    exact interiorSmoothScalarH1Inner_smul_left c f h

noncomputable instance instSeminormedAddCommGroupInteriorSmoothScalar
    {g : SmoothRiemannianMetric (I_half n) M} :
    SeminormedAddCommGroup (InteriorSmoothScalar g) :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (𝕜 := ℝ)

noncomputable instance instInnerProductSpaceInteriorSmoothScalar
    {g : SmoothRiemannianMetric (I_half n) M} :
    InnerProductSpace ℝ (InteriorSmoothScalar g) :=
  InnerProductSpace.ofCore _

@[simp] lemma InteriorSmoothScalar.inner_def
    {g : SmoothRiemannianMetric (I_half n) M} (f h : InteriorSmoothScalar g) :
    @inner ℝ _ _ f h = interiorSmoothScalarH1Inner f h := rfl

end WithBoundary
end Laplacian
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Elliptic/WithBoundary/InteriorSmoothScalarPreH1.lean ======
