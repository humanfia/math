-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Connection/ChartFrame/OrthonormalBasis.lean, DifferentialGeometry/Geometry/Connection/Laplacian/ConnectionLaplacian.lean, DifferentialGeometry/Geometry/Connection/ChartBridge/Scalar/Laplacian.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import Submission.DG.Geometry.Operator.Hessian.TraceFormula
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Hessian
import Submission.DG.Geometry.Operator.Laplacian.Rough

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartFrame/OrthonormalBasis.lean ======
section


noncomputable section

open Bundle Manifold
open scoped Manifold ContDiff

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem exists_basis_eq_smoothOrthoFrame
    (g : SmoothRiemannianMetric I M) (x : M) :
    ∃ basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x),
      ∀ i, basis i = smoothOrthoFrame (I := I) g x i x := by
  classical
  have horth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner x
          (smoothOrthoFrame (I := I) g x i x)
          (smoothOrthoFrame (I := I) g x j x) =
        if i = j then (1 : ℝ) else 0 := by
    intro i j
    let : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
    exact smoothOrthoFrame_orthonormal_at_center (I := I) g x i j
  have hli : LinearIndependent ℝ
      (fun i : Fin (Module.finrank ℝ E) =>
        smoothOrthoFrame (I := I) g x i x) := by
    rw [linearIndependent_iff']
    intro s c hsum k hk
    have hzero :
        g.inner x (smoothOrthoFrame (I := I) g x k x)
          (∑ j ∈ s, c j • smoothOrthoFrame (I := I) g x j x) = 0 := by
      rw [hsum]
      simp
    rw [map_sum] at hzero
    have hpull : ∀ j ∈ s,
        g.inner x (smoothOrthoFrame (I := I) g x k x)
            (c j • smoothOrthoFrame (I := I) g x j x) =
          c j * (if k = j then (1 : ℝ) else 0) := by
      intro j _
      rw [(g.inner x (smoothOrthoFrame (I := I) g x k x)).map_smul,
        smul_eq_mul, horth k j]
    rw [Finset.sum_congr rfl hpull] at hzero
    rw [Finset.sum_eq_single_of_mem k hk] at hzero
    · simpa using hzero
    · intro j _ hjk
      rw [ite_eq_right (fun h => hjk h.symm), mul_zero]
  have hcard : Fintype.card (Fin (Module.finrank ℝ E)) =
      Module.finrank ℝ (TangentSpace I x) := by
    rw [Fintype.card_fin]
    rfl
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    basisOfLinearIndependentOfCardEqFinrank' _ hli hcard
  refine ⟨basis, fun i => ?_⟩
  change (basisOfLinearIndependentOfCardEqFinrank' _ hli hcard :
      Fin (Module.finrank ℝ E) → TangentSpace I x) i =
    smoothOrthoFrame (I := I) g x i x
  rw [coe_basisOfLinearIndependentOfCardEqFinrank']

def smoothOrthoFrameBasis (g : SmoothRiemannianMetric I M) (x : M) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  (exists_basis_eq_smoothOrthoFrame g x).choose

@[simp] theorem smoothOrthoFrameBasis_apply (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    smoothOrthoFrameBasis g x i = smoothOrthoFrame g x i x :=
  (exists_basis_eq_smoothOrthoFrame g x).choose_spec i

end DifferentialGeometry.Geometry.Connection
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartFrame/OrthonormalBasis.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/Laplacian/ConnectionLaplacian.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator


noncomputable section

open Bundle Manifold Set FiberBundle NormedSpace Filter
open scoped Manifold Topology ContDiff


namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem

def connLaplacianFunction [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) : M → ℝ :=
  ΔG (I := I) g ⟨_, hf⟩

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
@[simp] lemma connLaplacian_function_def [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    connLaplacianFunction (I := I) g hf x = ΔG (I := I) g ⟨_, hf⟩ x := rfl

def connLaplacianVector
    (g : SmoothRiemannianMetric I M)
    (V : Π b : M, TangentSpace I b) (x : M) : TangentSpace I x :=
  localConnLapVector (LeviCivita (I := I) g) (smoothOrthoFrame (I := I) g x) V x

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp] lemma connLaplacian_vector_def
    (g : SmoothRiemannianMetric I M)
    (V : Π b : M, TangentSpace I b) (x : M) :
    connLaplacianVector (I := I) g V x =
      localConnLapVector (LeviCivita (I := I) g) (smoothOrthoFrame (I := I) g x)
        V x := rfl

def connLaplacianOneForm
    (g : SmoothRiemannianMetric I M)
    (θ : Π b : M, TangentSpace I b →L[ℝ] ℝ) (x : M) :
    TangentSpace I x →L[ℝ] ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    ((cotangentCov (LeviCivita (I := I) g)).toFun
      (fun b : M => (cotangentCov (LeviCivita (I := I) g)).toFun θ b
        (smoothOrthoFrame (I := I) g x i b)) x
        (smoothOrthoFrame (I := I) g x i x) -
      (cotangentCov (LeviCivita (I := I) g)).toFun θ x
        ((LeviCivita (I := I) g).toFun
          (smoothOrthoFrame (I := I) g x i) x
          (smoothOrthoFrame (I := I) g x i x)))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp] lemma connLaplacian_oneForm_def
    (g : SmoothRiemannianMetric I M)
    (θ : Π b : M, TangentSpace I b →L[ℝ] ℝ) (x : M) :
    connLaplacianOneForm (I := I) g θ x =
      ∑ i : Fin (Module.finrank ℝ E),
        ((cotangentCov (LeviCivita (I := I) g)).toFun
          (fun b : M => (cotangentCov (LeviCivita (I := I) g)).toFun θ b
            (smoothOrthoFrame (I := I) g x i b)) x
            (smoothOrthoFrame (I := I) g x i x) -
          (cotangentCov (LeviCivita (I := I) g)).toFun θ x
            ((LeviCivita (I := I) g).toFun
              (smoothOrthoFrame (I := I) g x i) x
              (smoothOrthoFrame (I := I) g x i x))) := rfl

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem connLaplacian_function_eq_laplaceBeltrami [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    connLaplacianFunction (I := I) g hf = ΔG (I := I) g ⟨_, hf⟩ := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connLaplacian_function_eq_chartHessTrace [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    connLaplacianFunction (I := I) g hf x = chartHessTrace (I := I) g f x := by
  rw [connLaplacian_function_def]
  exact (chartHessTrace_eq_laplacian_pointwise_of_boundaryless
    (I := I) g hf x).symm

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem connLaplacian_function_contMDiff [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) :
    ContMDiff I 𝓘(ℝ, ℝ) ∞ (connLaplacianFunction (I := I) g hf) :=
  Δ_g_contMDiff (I := I) g ⟨_, hf⟩

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
omit [T2Space M] in
theorem connLaplacian_function_add [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f h : M → ℝ}
    (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (hh : ContMDiff I 𝓘(ℝ, ℝ) ∞ h) (x : M) :
    connLaplacianFunction (I := I) g (hf.add hh) x =
      connLaplacianFunction (I := I) g hf x +
        connLaplacianFunction (I := I) g hh x := by
  rw [connLaplacian_function_def, connLaplacian_function_def,
      connLaplacian_function_def]
  exact Δ_g_add (I := I) g ⟨_, hf⟩ ⟨_, hh⟩ x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [BoundarylessManifold I M] in
omit [T2Space M] in
theorem connLaplacian_function_const [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (c : ℝ) (x : M) :
    connLaplacianFunction (I := I) g
      (contMDiff_const : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun _ : M => c)) x = 0 := by
  rw [connLaplacian_function_def]
  exact Δ_g_const (I := I) g c x

omit [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] in
theorem connLaplacian_grad_inner (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {w : Π b : M, TangentSpace I b} (x : M) :
    g.inner x (connLaplacianVector (I := I) g
                  (fun b => gradFun (I := I) g f b) x) (w x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (g.inner x ((LeviCivita (I := I) g).toFun
                    (covApply (LeviCivita (I := I) g)
                      (smoothOrthoFrame (I := I) g x i)
                      (fun b => gradFun (I := I) g f b)) x
                      (smoothOrthoFrame (I := I) g x i x)) (w x) -
          g.inner x ((LeviCivita (I := I) g).toFun
                      (fun b => gradFun (I := I) g f b) x
                      ((LeviCivita (I := I) g).toFun
                        (smoothOrthoFrame (I := I) g x i) x
                        (smoothOrthoFrame (I := I) g x i x))) (w x)) := by
  rw [connLaplacian_vector_def]
  exact localConnLap_vector_grad_inner_eq_hessian_diff (I := I) g
    (smoothOrthoFrame (I := I) g x) x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connLaplacian_grad_eq_grad_laplacian_plus_ricciSharp_of_inner
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hInner : ∀ w : TangentSpace I x,
      g.inner x (connLaplacianVector (I := I) g
                  (fun b => gradFun (I := I) g f b) x) w =
        g.inner x (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) w +
          g.inner x (ricciSharp (I := I) g x (gradFun (I := I) g f x)) w) :
    connLaplacianVector (I := I) g
        (fun b => gradFun (I := I) g f b) x =
      gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x +
        ricciSharp (I := I) g x (gradFun (I := I) g f x) := by
  unfold connLaplacianVector
  exact heart_of_bochner_smoothOrthoFrame (I := I) g hf x hInner

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connLaplacian_grad_eq_grad_laplacian_plus_ricciSharp_of_inner_form
    [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (hInner : ∀ w : TangentSpace I x,
      g.inner x (connLaplacianVector (I := I) g
                  (fun b => gradFun (I := I) g f b) x) w =
        g.inner x (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) w +
          g.inner x (ricciSharp (I := I) g x (gradFun (I := I) g f x)) w) :
    connLaplacianVector (I := I) g
        (fun b => gradFun (I := I) g f b) x =
      gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x +
        ricciSharp (I := I) g x (gradFun (I := I) g f x) :=
  connLaplacian_grad_eq_grad_laplacian_plus_ricciSharp_of_inner
    (I := I) g hf x hInner

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connLaplacian_grad_iff_inner_form [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    connLaplacianVector (I := I) g
        (fun b => gradFun (I := I) g f b) x =
      gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x +
        ricciSharp (I := I) g x (gradFun (I := I) g f x) ↔
      ∀ w : TangentSpace I x,
        g.inner x (connLaplacianVector (I := I) g
                    (fun b => gradFun (I := I) g f b) x) w =
          g.inner x (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) w +
            g.inner x (ricciSharp (I := I) g x (gradFun (I := I) g f x)) w := by
  classical
  refine ⟨fun h w => ?_, fun h => ?_⟩
  · rw [h]
    rw [show g.inner x (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x +
          ricciSharp (I := I) g x (gradFun (I := I) g f x)) w =
        g.inner x (gradFun (I := I) g (ΔG (I := I) g ⟨_, hf⟩) x) w +
          g.inner x (ricciSharp (I := I) g x (gradFun (I := I) g f x)) w from
      by rw [map_add, add_apply]]
  · exact connLaplacian_grad_eq_grad_laplacian_plus_ricciSharp_of_inner
      (I := I) g hf x h

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem connLaplacian_grad_inner_hessian (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {w : Π b : M, TangentSpace I b} (x : M) :
    g.inner x (connLaplacianVector (I := I) g
                  (fun b => gradFun (I := I) g f b) x) (w x) =
      ∑ i : Fin (Module.finrank ℝ E),
        (g.inner x ((LeviCivita (I := I) g).toFun
                    (covApply (LeviCivita (I := I) g)
                      (smoothOrthoFrame (I := I) g x i)
                      (fun b => gradFun (I := I) g f b)) x
                      (smoothOrthoFrame (I := I) g x i x)) (w x) -
          g.inner x ((LeviCivita (I := I) g).toFun
                      (fun b => gradFun (I := I) g f b) x
                      ((LeviCivita (I := I) g).toFun
                        (smoothOrthoFrame (I := I) g x i) x
                        (smoothOrthoFrame (I := I) g x i x))) (w x)) :=
  connLaplacian_grad_inner (I := I) g x

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connLaplacian_grad_hessian_symm [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {X Y : Π b : M, TangentSpace I b} {x : M}
    (hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X))
    (hY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y)) :
    g.inner x ((LeviCivita (I := I) g).toFun
                  (fun b => gradFun (I := I) g f b) x (X x)) (Y x) =
      g.inner x ((LeviCivita (I := I) g).toFun
                  (fun b => gradFun (I := I) g f b) x (Y x)) (X x) :=
  inner_cov_gradFun_symm (I := I) g hf hX hY

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connLaplacian_grad_curvature_term [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {B w : Π b : M, TangentSpace I b} {x : M}
    (hB : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% B))
    (hw : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% w)) :
    g.inner x (riemannSec (LeviCivita (I := I) g) B w
                (fun b => gradFun (I := I) g f b) x) (B x) =
      - g.inner x (gradFun (I := I) g f x)
          (riemannSec (LeviCivita (I := I) g) B w B x) :=
  inner_riemannSec_gradFun_skew_symm (I := I) g hf hB hw

omit [SigmaCompactSpace M] [T2Space M] [BoundarylessManifold I M] in
theorem smoothOrthoFrame_orthonormal_center
    (g : SmoothRiemannianMetric I M) (x : M)
    (i j : Fin (Module.finrank ℝ E)) :
    g.inner x
        (smoothOrthoFrame (I := I) g x i x)
        (smoothOrthoFrame (I := I) g x j x) =
      if i = j then 1 else 0 :=
  smoothOrthoFrame_orthonormal_at_center (I := I) g x i j

omit [SigmaCompactSpace M] [BoundarylessManifold I M] in
theorem smoothOrthoFrame_isSmooth
    (g : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (T% (smoothOrthoFrame (I := I) g x i)) :=
  smoothOrthoFrame_smooth (I := I) g x i

def frobeniusSqGradVector
    (g : SmoothRiemannianMetric I M)
    (V : Π b : M, TangentSpace I b) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    g.inner x
      ((LeviCivita (I := I) g).toFun V x
        (smoothOrthoFrame (I := I) g x i x))
      ((LeviCivita (I := I) g).toFun V x
        (smoothOrthoFrame (I := I) g x i x))

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
@[simp] lemma frobeniusSq_grad_vector_def
    (g : SmoothRiemannianMetric I M)
    (V : Π b : M, TangentSpace I b) (x : M) :
    frobeniusSqGradVector (I := I) g V x =
      ∑ i : Fin (Module.finrank ℝ E),
        g.inner x
          ((LeviCivita (I := I) g).toFun V x
            (smoothOrthoFrame (I := I) g x i x))
          ((LeviCivita (I := I) g).toFun V x
            (smoothOrthoFrame (I := I) g x i x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] [T2Space M] in
lemma frobeniusSq_grad_vector_nonneg
    (g : SmoothRiemannianMetric I M)
    (V : Π b : M, TangentSpace I b) (x : M) :
    0 ≤ frobeniusSqGradVector (I := I) g V x := by
  unfold frobeniusSqGradVector
  refine Finset.sum_nonneg ?_
  intro i _
  set v : TangentSpace I x :=
    (LeviCivita (I := I) g).toFun V x
      (smoothOrthoFrame (I := I) g x i x) with hv_def
  by_cases hv : v = 0
  · simp [hv]
  · exact le_of_lt (g.pos x v hv)

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M] in
theorem frobeniusSqGradVector_eq_zero_iff
    (g : SmoothRiemannianMetric I M)
    (V : Π b : M, TangentSpace I b) (x : M) :
    frobeniusSqGradVector (I := I) g V x = 0 ↔ (LeviCivita (I := I) g).toFun V x = 0 := by
  classical
  constructor
  · intro hzero
    let L := (LeviCivita (I := I) g).toFun V x
    let b := smoothOrthoFrameBasis g x
    have hsum : ∑ i : Fin (Module.finrank ℝ E), g.inner x (L (b i)) (L (b i)) = 0 := by
      simpa only [b, smoothOrthoFrameBasis_apply, L, frobeniusSqGradVector] using hzero
    have hnonneg (i : Fin (Module.finrank ℝ E)) : 0 ≤ g.inner x (L (b i)) (L (b i)) := by
      by_cases hi : L (b i) = 0
      · simp [hi]
      · exact (g.pos x (L (b i)) hi).le
    have hbzero (i : Fin (Module.finrank ℝ E)) : L (b i) = 0 := by
      have hi : g.inner x (L (b i)) (L (b i)) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hnonneg j)).mp hsum i (Finset.mem_univ i)
      by_contra hne
      exact (g.pos x (L (b i)) hne).ne' hi
    change L = 0
    ext v
    rw [← b.sum_repr v, map_sum]
    simp only [map_smul, hbzero, smul_zero, Finset.sum_const_zero, zero_apply]
  · intro hzero
    simp only [frobeniusSqGradVector, hzero, zero_apply,
      map_zero, Finset.sum_const_zero]

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem connLaplacian_inner_self_of_trace [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {V : Π b : M, TangentSpace I b}
    (hgVV : ContMDiff I 𝓘(ℝ, ℝ) ∞ (fun b : M => g.inner b (V b) (V b)))
    (x : M)
    (hLeibniz :
      ΔG (I := I) g ⟨_, hgVV⟩ x =
        2 * g.inner x (connLaplacianVector (I := I) g V x) (V x) +
          2 * frobeniusSqGradVector (I := I) g V x) :
    connLaplacianFunction (I := I) g hgVV x =
      2 * g.inner x (connLaplacianVector (I := I) g V x) (V x) +
        2 * frobeniusSqGradVector (I := I) g V x := by
  rw [connLaplacian_function_def]
  exact hLeibniz

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma mvfderiv_inner_self
    (g : SmoothRiemannianMetric I M)
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V)) (x : M)
    (X : TangentSpace I x) :
    mvfderiv (I := I) (fun b => g.inner b (V b) (V b)) x X =
      2 * g.inner x ((LeviCivita (I := I) g).toFun V x X) (V x) := by
  classical
  have hV_at : MDiffAt (T% V) x := (hV x).mdifferentiableAt (by simp)
  have hmc :=
    (LeviCivita_isMetricCompatible (I := I) g).apply hV_at hV_at X
  have hext_eq : mvfderiv (I := I) (fun b => g.inner b (V b) (V b)) x X =
      (mfderiv I 𝓘(ℝ) (fun b : M => g.inner b (V b) (V b)) x) X := rfl
  rw [hext_eq, hmc]
  rw [g.symm x (V x) ((LeviCivita (I := I) g).toFun V x X)]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma mvfderiv_inner_self_eq_globally (g : SmoothRiemannianMetric I M)
    {V : Π b : M, TangentSpace I b}
    (hV : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% V))
    (X : Π b : M, TangentSpace I b) :
    (fun b : M => mvfderiv (I := I) (fun b' => g.inner b' (V b') (V b')) b
        (X b)) =
      (fun b : M => 2 * g.inner b
        ((LeviCivita (I := I) g).toFun V b (X b)) (V b)) := by
  funext b
  exact mvfderiv_inner_self (I := I) g hV b (X b)

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/Laplacian/ConnectionLaplacian.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ChartBridge/Scalar/Laplacian.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Manifold Set FiberBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry
namespace Geometry
namespace Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [Module.Finite ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [SigmaCompactSpace M] [T2Space M]

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.Tensor0SBundle

noncomputable def hessTensorAt
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    Tensor0SSpace (E := E) (H := H) (I := I) (M := M) 2 x := by
  let _ : T2Space (TangentSpace I x) := inferInstanceAs (T2Space E)
  exact
    (((continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ).symm.toContinuousLinearMap).comp
      (hessFun (I := I) g f x).toContinuousBilinearMap).uncurryLeft

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] [T2Space M] in
@[simp]
theorem hessTensorAt_apply
    (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (v w : TangentSpace I x) :
    hessTensorAt (I := I) g f x (vec2 (I := I) v w) =
      hessFun (I := I) g f x v w := by
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem lap_eq_hess_on [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {U : Set M} {x : M}
    (hU : IsOpen U)
    (hf : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ f U)
    (hx : x ∈ U) :
    laplacian (I := I) (LeviCivita (I := I) g) g f x =
      metricTracePair0SAt (I := I) g (hessTensorAt (I := I) g f x) := by
  classical
  let basis :
      Module.Basis (CoordinateIdx (𝕜 := ℝ) E) ℝ (TangentSpace I x) :=
    coordinateFrameAtToBasis (I := I) x
  let gInv : CoordinateIdx (𝕜 := ℝ) E → CoordinateIdx (𝕜 := ℝ) E → ℝ :=
    fun i j =>
      inverseMetricFlatModelInChartComponent (I := I) g x i j
        (extChartAt I x x)
  have hinv : MetricInverseInBasis (I := I) g x basis gInv :=
    inverseMetricFlatModelInChart_metricInverseInBasis_center (I := I) g x
  unfold laplacian divergence
  rw [linearMap_trace_eq_sum_inv_inner_apply
    (I := I) g x basis gInv hinv
    ((LeviCivita (I := I) g).toFun
      (fun y => gradientFun (I := I) g f y) x).toLinearMap]
  rw [metricTracePair0SAt_eq_sum_basis
    (I := I) g basis gInv hinv (hessTensorAt (I := I) g f x)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hessTensorAt_apply]
  rw [hessFun_eq_cov_local (I := I) g hU hf hx]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem laplacian_eq_chart_hessian_trace [I.Boundaryless]
    (g : SmoothRiemannianMetric I M) (α : M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f)
    {x : M} (hx : x ∈ (chartAt H α).source) :
    laplacian (I := I) (LeviCivita (I := I) g) g f x =
      ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g α x i j *
          chartHessianTensor (I := I) g α f i j x := by
  classical
  have hbase : x ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
    rwa [trivializationAt_baseSet_eq_chartAt_source]
  let basis : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    chartBasisFamily (I := I) α hbase
  let gInv : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun i j => chartInvGramMatrix (I := I) g α x i j
  have hinv : MetricInverseInBasis (I := I) g x basis gInv := by
    intro i j
    constructor
    · have hmatrix := congrArg (fun A => A i j)
        (chartInvGramMatrix_mul_chartGramMatrix (I := I) g α hbase)
      simpa [Matrix.mul_apply, Matrix.one_apply, basis, gInv,
        chartBasisFamily_apply] using hmatrix
    · have hmatrix := congrArg (fun A => A i j)
        (chartGramMatrix_mul_chartInvGramMatrix (I := I) g α hbase)
      simpa [Matrix.mul_apply, Matrix.one_apply, basis, gInv,
        chartBasisFamily_apply] using hmatrix
  rw [lap_eq_hess_on (I := I) g isOpen_univ hf.contMDiffOn (Set.mem_univ x)]
  rw [metricTracePair0SAt_eq_sum_basis
    (I := I) g basis gInv hinv (hessTensorAt (I := I) g f x)]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [hessTensorAt_apply]
  rw [hessFun_eq_cov_local (I := I) g isOpen_univ hf.contMDiffOn
    (Set.mem_univ x)]
  rw [abstractHessian_eq_inner_cov_gradFun_extend (I := I) g hf]
  dsimp only [gInv, basis]
  rw [chartBasisFamily_apply, chartBasisFamily_apply]
  rw [chartAlphaMatrixIdentity_holds (I := I) g α hf hx i j]

omit [NeZero (Module.finrank ℝ E)] [T2Space M] [SigmaCompactSpace M] in
theorem connLaplacian_function_eq_chartLaplacian [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    connLaplacianFunction (I := I) g hf x = ΔG (I := I) g ⟨_, hf⟩ x := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem traceFun_abstractHessian_eq_laplacian [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (h_orth : ∀ i j : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g x x i j = if i = j then (1 : ℝ) else 0) :
    traceFun (I := I) (M := M) (abstractHessianBilin (I := I) g f) x =
      ΔG (I := I) g ⟨_, hf⟩ x := by
  classical
  have hM : chartHessianMatrixIdentity (I := I) g f x :=
    chartHessianMatrixIdentity_holds (I := I) g hf x
  have h1 : traceFun (I := I) (M := M) (hessFun (I := I) g f) x =
      traceFun (I := I) (M := M) (abstractHessianBilin (I := I) g f) x :=
    traceFun_hessFun_eq_traceFun_abstractHessianBilin_of_matrix_identity
      (I := I) g f x hM
  have h2 : traceFun (I := I) (M := M) (hessFun (I := I) g f) x =
      chartHessTrace (I := I) g f x :=
    traceFun_hessFun_eq_chartHessTrace_of_orthonormal (I := I) g f x h_orth
  have h3 : chartHessTrace (I := I) g f x = ΔG (I := I) g ⟨_, hf⟩ x :=
    chartHessTrace_eq_laplacian_pointwise_of_boundaryless (I := I) g hf x
  rw [← h1, h2, h3]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem traceFun_abstractHessian_eq_connLaplacian [I.Boundaryless]
    (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} (hf : ContMDiff I 𝓘(ℝ, ℝ) ∞ f) (x : M)
    (h_orth : ∀ i j : Fin (Module.finrank ℝ E),
      chartInvGramMatrix (I := I) g x x i j = if i = j then (1 : ℝ) else 0) :
    traceFun (I := I) (M := M) (abstractHessianBilin (I := I) g f) x =
      connLaplacianFunction (I := I) g hf x := by
  rw [connLaplacian_function_eq_chartLaplacian (I := I) g hf x]
  exact traceFun_abstractHessian_eq_laplacian (I := I) g hf x h_orth

end Connection
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ChartBridge/Scalar/Laplacian.lean ======
