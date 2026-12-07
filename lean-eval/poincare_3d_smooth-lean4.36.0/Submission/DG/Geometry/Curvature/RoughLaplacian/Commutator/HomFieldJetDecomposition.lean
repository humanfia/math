-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/TensorSlotSwapSmoothness.lean, DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/MetricDoubleTrace.lean, DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/HomFieldJetDecomposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.RoughLaplacian.Commutator.TensorSlotSwap
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.HomTensor.SectionCalculus
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.HomTensor.LocalValues

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/TensorSlotSwapSmoothness.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.TensorMultilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [T2Space M] in
private theorem tangentBilinFlip_curry_apply_apply_contMDiff (r t : ℕ) :
    letI : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedAddCommGroup r (t + 2)
    letI : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedSpace r (t + 2)
    letI := tensorRSBundleTopology (I := I) (M := M) r (t + 2)
    letI := tensorRSBundleFiber (I := I) (M := M) r (t + 2)
    letI := tensorRSBundle_vector (I := I) (M := M) r (t + 2)
    letI := tensorRSBundle_smooth (I := I) (M := M) ∞ r (t + 2)
    ∀ (Z : Cₛ^∞⟮I; TensorRSModel r (t + 2) ℝ E,
        (fun z : M => TensorRSSpace r (t + 2) I z)⟯)
      (Yv Yu : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r t I z) x
        (tangentBilinFlip (I := I) (M := M)
          (curryLastTwoTensorSlots (I := I) (M := M) r t x (Z x)) (Yv x) (Yu x))) := by
  let : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (t + 2)
  let : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedSpace r (t + 2)
  let : TopologicalSpace (TotalSpace (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y)) :=
    tensorRSBundleTopology r (t + 2)
  let : FiberBundle (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundleFiber r (t + 2)
  let : VectorBundle ℝ (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundle_vector r (t + 2)
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) I := tensorRSBundle_smooth ∞ r (t + 2)
  intro Z Yv Yu
  have hA :=
    (covGradBundleEquiv_symm_contMDiff_totalSpace (I := I) (M := M) r (t + 1)).comp Z.contMDiff
  have h1 := ContMDiff.clm_bundle_apply (b := id) hA Yu.contMDiff
  have h2 :=
    (covGradBundleEquiv_symm_contMDiff_totalSpace (I := I) (M := M) r t).comp h1
  have h3 := ContMDiff.clm_bundle_apply (b := id) h2 Yv.contMDiff
  refine h3.congr ?_
  intro x
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem tangentBilinFlip_curry_apply_contMDiff (r t : ℕ)
    :
    letI : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedAddCommGroup r (t + 2)
    letI : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedSpace r (t + 2)
    letI : TopologicalSpace (TotalSpace (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y)) :=
      tensorRSBundleTopology r (t + 2)
    letI : FiberBundle (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) :=
      tensorRSBundleFiber r (t + 2)
    letI : VectorBundle ℝ (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) :=
      tensorRSBundle_vector r (t + 2)
    letI : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) I := tensorRSBundle_smooth ∞ r (t + 2)
    ∀ (Z : Cₛ^∞⟮I; TensorRSModel r (t + 2) ℝ E,
        (fun z : M => TensorRSSpace r (t + 2) I z)⟯)
      (Yv : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TensorRSSpace r t I z) x
        (tangentBilinFlip (I := I) (M := M)
          (curryLastTwoTensorSlots (I := I) (M := M) r t x (Z x)) (Yv x))) := by
  let : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (t + 2)
  let : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedSpace r (t + 2)
  let : TopologicalSpace (TotalSpace (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y)) :=
    tensorRSBundleTopology r (t + 2)
  let : FiberBundle (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundleFiber r (t + 2)
  let : VectorBundle ℝ (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundle_vector r (t + 2)
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) I := tensorRSBundle_smooth ∞ r (t + 2)
  intro Z Yv
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₁ := TangentSpace I) (V₂ := fun z : M => TensorRSSpace r t I z)
    (φ := fun x => tangentBilinFlip (I := I) (M := M)
      (curryLastTwoTensorSlots (I := I) (M := M) r t x (Z x)) (Yv x))
  intro Yu
  exact tangentBilinFlip_curry_apply_apply_contMDiff (I := I) (M := M) r t Z Yv Yu

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem swapTwoCurryFib_apply_contMDiff (r t : ℕ) :
    letI : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedAddCommGroup r (t + 2)
    letI : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedSpace r (t + 2)
    letI : TopologicalSpace (TotalSpace (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y)) :=
      tensorRSBundleTopology r (t + 2)
    letI : FiberBundle (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) :=
      tensorRSBundleFiber r (t + 2)
    letI : VectorBundle ℝ (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) :=
      tensorRSBundle_vector r (t + 2)
    letI : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) I := tensorRSBundle_smooth ∞ r (t + 2)
    ∀ (Z : Cₛ^∞⟮I; TensorRSModel r (t + 2) ℝ E,
        (fun x : M => TensorRSSpace r (t + 2) I x)⟯)
      (Yv : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (t + 1) ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 1) I z) x
        (swapTwoCurryFib (I := I) (M := M) r t x (Z x) (Yv x))) := by
  let : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (t + 2)
  let : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedSpace r (t + 2)
  let : TopologicalSpace (TotalSpace (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y)) :=
    tensorRSBundleTopology r (t + 2)
  let : FiberBundle (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundleFiber r (t + 2)
  let : VectorBundle ℝ (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundle_vector r (t + 2)
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) I := tensorRSBundle_smooth ∞ r (t + 2)
  intro Z Yv
  have hflip := tangentBilinFlip_curry_apply_contMDiff (I := I) (M := M) r t Z Yv
  let : NormedAddCommGroup (TensorRSModel r (t + 1) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (t + 1)
  let : NormedSpace ℝ (TensorRSModel r (t + 1) ℝ E) :=
    tensorRSModelNormedSpace r (t + 1)
  let := tensorRSBundleTopology (I := I) (M := M) r (t + 1)
  let := tensorRSBundleFiber (I := I) (M := M) r (t + 1)
  let := tensorRSBundle_vector (I := I) (M := M) r (t + 1)
  let := tensorRSBundle_smooth (I := I) (M := M) ∞ r (t + 1)
  have hcomp : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 1) ℝ E)) ∞
      ((covGradBundleSmoothEquiv (I := I) (M := M) r t).toDiffeomorph ∘
        (fun x : M => (⟨x, tangentBilinFlip (I := I) (M := M)
          (curryLastTwoTensorSlots (I := I) (M := M) r t x (Z x)) (Yv x)⟩ :
          TotalSpace (E →L[ℝ] TensorRSModel r t ℝ E)
            fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r t I y))) :=
    (covGradBundleSmoothEquiv (I := I) (M := M) r t).toDiffeomorph.contMDiff.comp hflip
  refine hcomp.congr ?_
  intro x
  rw [Function.comp_apply,
    covGradBundleSmoothEquiv_toDiffeomorph_apply (I := I) (M := M) r t x
      (tangentBilinFlip (I := I) (M := M)
          (curryLastTwoTensorSlots (I := I) (M := M) r t x (Z x)) (Yv x)),
    swapTwoCurryFib_apply (I := I) (M := M) r t x (Z x) (Yv x)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private theorem swapTwoCurryFib_contMDiff (r t : ℕ) :
    letI : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedAddCommGroup r (t + 2)
    letI : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedSpace r (t + 2)
    letI : TopologicalSpace (TotalSpace (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y)) :=
      tensorRSBundleTopology r (t + 2)
    letI : FiberBundle (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) :=
      tensorRSBundleFiber r (t + 2)
    letI : VectorBundle ℝ (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) :=
      tensorRSBundle_vector r (t + 2)
    letI : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (t + 2) ℝ E)
        (fun y : M => TensorRSSpace r (t + 2) I y) I := tensorRSBundle_smooth ∞ r (t + 2)
    ∀ Z : Cₛ^∞⟮I; TensorRSModel r (t + 2) ℝ E,
      (fun x : M => TensorRSSpace r (t + 2) I x)⟯,
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r (t + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] TensorRSModel r (t + 1) ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TensorRSSpace r (t + 1) I z) x
        (swapTwoCurryFib (I := I) (M := M) r t x (Z x))) := by
  let : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (t + 2)
  let : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedSpace r (t + 2)
  let : TopologicalSpace (TotalSpace (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y)) :=
    tensorRSBundleTopology r (t + 2)
  let : FiberBundle (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundleFiber r (t + 2)
  let : VectorBundle ℝ (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundle_vector r (t + 2)
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) I := tensorRSBundle_smooth ∞ r (t + 2)
  intro Z
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₁ := TangentSpace I) (V₂ := fun z : M => TensorRSSpace r (t + 1) I z)
    (φ := fun x => swapTwoCurryFib (I := I) (M := M) r t x (Z x))
  intro Yv
  exact swapTwoCurryFib_apply_contMDiff (I := I) (M := M) r t Z Yv

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [T2Space M] in
private lemma swapTwoFib_fromCurry (r t : ℕ) (x : M)
    (T : TensorRSSpace r (t + 2) I x) :
    covGradBundleEquiv (I := I) (M := M) r (t + 1) x
        (swapTwoCurryFib (I := I) (M := M) r t x T) =
      swapTwoFib (I := I) (M := M) r t x T :=
  (swapTwoFib_apply (I := I) (M := M) r t x T).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem swapTwoFib_apply_contMDiff (r t : ℕ) :
    letI : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedAddCommGroup r (t + 2)
    letI : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
      tensorRSModelNormedSpace r (t + 2)
    letI := tensorRSBundleTopology (I := I) (M := M) r (t + 2)
    letI := tensorRSBundleFiber (I := I) (M := M) r (t + 2)
    letI := tensorRSBundle_vector (I := I) (M := M) r (t + 2)
    letI := tensorRSBundle_smooth (I := I) (M := M) ∞ r (t + 2)
    ∀ Z : Cₛ^∞⟮I; TensorRSModel r (t + 2) ℝ E,
      (fun x : M => TensorRSSpace r (t + 2) I x)⟯,
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z) x
        (swapTwoFib (I := I) (M := M) r t x (Z x))) := by
  let : NormedAddCommGroup (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (t + 2)
  let : NormedSpace ℝ (TensorRSModel r (t + 2) ℝ E) :=
    tensorRSModelNormedSpace r (t + 2)
  let : TopologicalSpace (TotalSpace (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y)) :=
    tensorRSBundleTopology r (t + 2)
  let : FiberBundle (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundleFiber r (t + 2)
  let : VectorBundle ℝ (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) :=
    tensorRSBundle_vector r (t + 2)
  let : ContMDiffVectorBundle (∞ : WithTop ℕ∞) (TensorRSModel r (t + 2) ℝ E)
      (fun y : M => TensorRSSpace r (t + 2) I y) I := tensorRSBundle_smooth ∞ r (t + 2)
  intro Z
  have hΨ := swapTwoCurryFib_contMDiff (I := I) (M := M) r t Z
  let : NormedAddCommGroup (TensorRSModel r (t + 1) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (t + 1)
  let : NormedSpace ℝ (TensorRSModel r (t + 1) ℝ E) :=
    tensorRSModelNormedSpace r (t + 1)
  let := tensorRSBundleTopology (I := I) (M := M) r (t + 1)
  let := tensorRSBundleFiber (I := I) (M := M) r (t + 1)
  let := tensorRSBundle_vector (I := I) (M := M) r (t + 1)
  let := tensorRSBundle_smooth (I := I) (M := M) ∞ r (t + 1)
  have hcomp : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E)) ∞
      ((covGradBundleSmoothEquiv (I := I) (M := M) r (t + 1)).toDiffeomorph ∘
        (fun x : M => (⟨x,
          swapTwoCurryFib (I := I) (M := M) r t x (Z x)⟩ :
          TotalSpace (E →L[ℝ] TensorRSModel r (t + 1) ℝ E)
            fun y : M => TangentSpace I y →L[ℝ] TensorRSSpace r (t + 1) I y))) :=
    (covGradBundleSmoothEquiv (I := I) (M := M) r (t + 1)).toDiffeomorph.contMDiff.comp hΨ
  refine hcomp.congr ?_
  intro x
  rw [Function.comp_apply,
    covGradBundleSmoothEquiv_toDiffeomorph_apply (I := I) (M := M) r (t + 1) x _]
  exact congrArg (TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E) x)
    (swapTwoFib_fromCurry (I := I) (M := M) r t x (Z x))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem swapTwoFib_contMDiff (r t : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r (t + 2) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r (t + 2) ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r (t + 2) I z) x
        (swapTwoFib (I := I) (M := M) r t x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₁ := fun z : M => TensorRSSpace r (t + 2) I z)
    (V₂ := fun z : M => TensorRSSpace r (t + 2) I z)
    (φ := fun x => swapTwoFib (I := I) (M := M) r t x)
  intro Z
  exact swapTwoFib_apply_contMDiff (I := I) (M := M) r t Z

noncomputable def swapTwoSec (r t : ℕ) :
    HomTensorRSField (E := E) (M := M) r (t + 2) (t + 2) I where
  toFun := fun x : M => swapTwoFib (I := I) (M := M) r t x
  contMDiff_toFun := swapTwoFib_contMDiff (I := I) (M := M) r t

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma swapTwoSec_apply (r t : ℕ) (x : M) :
    (show TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r (t + 2) I x from
      swapTwoSec (I := I) (M := M) (E := E) r t x) = swapTwoFib (I := I) (M := M) r t x := rfl

end Curvature
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/TensorSlotSwapSmoothness.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/MetricDoubleTrace.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.TensorMultilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def metricDoubleTraceFib (g : SmoothRiemannianMetric I M) (r t : ℕ) (x : M) :
    TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r t I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace r (t + 2) I x) :=
    tensorRSSpaceFiniteDimensional (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r (t + 2) I x) := tensorRSSpaceT2 (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r t I x) := tensorRSSpaceT2 (I := I) (M := M)
  LinearMap.toContinuousLinearMap
    { toFun := fun V =>
        ∑ i : Fin (Module.finrank ℝ E),
          curryLastTwoTensorSlots (I := I) (M := M) r t x V
            (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x)
      map_add' := fun V V' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [twoSlotPeel_add, add_apply, add_apply]
      map_smul' := fun c V => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [twoSlotPeel_smul, smul_apply, smul_apply] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
lemma metricDoubleTraceFib_apply (g : SmoothRiemannianMetric I M) (r t : ℕ) (x : M)
    (V : TensorRSSpace r (t + 2) I x) :
    metricDoubleTraceFib (I := I) (M := M) g r t x V =
      ∑ i : Fin (Module.finrank ℝ E),
        curryLastTwoTensorSlots (I := I) (M := M) r t x V
          (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x) := by
  have : FiniteDimensional ℝ (TensorRSSpace r (t + 2) I x) :=
    tensorRSSpaceFiniteDimensional (I := I) (M := M)
  have : T2Space (TensorRSSpace r (t + 2) I x) := tensorRSSpaceT2 (I := I) (M := M)
  have : T2Space (TensorRSSpace r t I x) := tensorRSSpaceT2 (I := I) (M := M)
  rw [metricDoubleTraceFib, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]

private noncomputable def metricDoubleTraceFibFixedFrame (r t : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M) :
    TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r t I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace r (t + 2) I x) :=
    tensorRSSpaceFiniteDimensional (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r (t + 2) I x) := tensorRSSpaceT2 (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r t I x) := tensorRSSpaceT2 (I := I) (M := M)
  LinearMap.toContinuousLinearMap
    { toFun := fun V =>
        ∑ i : Fin (Module.finrank ℝ E),
          curryLastTwoTensorSlots (I := I) (M := M) r t x V (B i x) (B i x)
      map_add' := fun V V' => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [twoSlotPeel_add, add_apply, add_apply]
      map_smul' := fun c V => by
        rw [RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [twoSlotPeel_smul, smul_apply, smul_apply] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma metricDoubleTraceFibFixedFrame_apply (r t : ℕ)
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M)
    (V : TensorRSSpace r (t + 2) I x) :
    metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B x V =
      ∑ i : Fin (Module.finrank ℝ E),
        curryLastTwoTensorSlots (I := I) (M := M) r t x V (B i x) (B i x) := by
  have : FiniteDimensional ℝ (TensorRSSpace r (t + 2) I x) :=
    tensorRSSpaceFiniteDimensional (I := I) (M := M)
  have : T2Space (TensorRSSpace r (t + 2) I x) := tensorRSSpaceT2 (I := I) (M := M)
  have : T2Space (TensorRSSpace r t I x) := tensorRSSpaceT2 (I := I) (M := M)
  rw [metricDoubleTraceFibFixedFrame, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk,
    AddHom.coe_mk]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma metricDoubleTraceFib_eq_fixedFrame_moving (g : SmoothRiemannianMetric I M) (r t : ℕ)
    (x : M) :
    metricDoubleTraceFib (I := I) (M := M) g r t x =
      metricDoubleTraceFibFixedFrame (I := I) (M := M) r t (smoothOrthoFrame (I := I) g x) x := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    in
private theorem metricDoubleTraceFibFixedFrame_contMDiff (r t : ℕ)
    {B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b}
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
        (metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₁ := fun z : M => TensorRSSpace r (t + 2) I z)
    (V₂ := fun z : M => TensorRSSpace r t I z)
    (φ := fun x => metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B x)
  intro Z
  have hsum : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r t I z) x
        (∑ i : Fin (Module.finrank ℝ E),
          curryLastTwoTensorSlots (I := I) (M := M) r t x (Z x) (B i x) (B i x))) := by
    refine ContMDiff.sum_section (s := Finset.univ) (fun i _ => ?_)
    have hA :=
      (covGradBundleEquiv_symm_contMDiff_totalSpace (I := I) (M := M) r (t + 1)).comp Z.contMDiff
    have h1 :=
      ContMDiff.clm_bundle_apply (b := id) hA (hB i)
    have h2 :=
      (covGradBundleEquiv_symm_contMDiff_totalSpace (I := I) (M := M) r t).comp h1
    have h3 :=
      ContMDiff.clm_bundle_apply (b := id) h2 (hB i)
    refine h3.congr ?_
    intro x
    rfl
  refine hsum.congr ?_
  intro x
  exact congrArg (TotalSpace.mk' (TensorRSModel r t ℝ E)
    (E := fun z : M => TensorRSSpace r t I z) x)
    (metricDoubleTraceFibFixedFrame_apply (I := I) (M := M) r t B x (Z x)).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private theorem metricDoubleTraceFibFixedFrame_frame_independent (g : SmoothRiemannianMetric I M)
    (r t : ℕ)
    {B C : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b} (y : M)
    (hB_orth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner y (B i y) (B j y) = if i = j then (1 : ℝ) else 0)
    (hC_orth : ∀ i j : Fin (Module.finrank ℝ E),
      g.inner y (C i y) (C j y) = if i = j then (1 : ℝ) else 0) :
    metricDoubleTraceFibFixedFrame (I := I) (M := M) r t B y =
      metricDoubleTraceFibFixedFrame (I := I) (M := M) r t C y := by
  classical
  refine ContinuousLinearMap.ext (fun V => ?_)
  apply tensorRS_eq_of_eval_eq (I := I) (M := M)
  intro D m
  have hexpand : ∀ F : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b,
      Tensor0SSpace.eval
          ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from
            metricDoubleTraceFibFixedFrame (I := I) (M := M) r t F y V) D) m =
        ∑ i : Fin (Module.finrank ℝ E),
          Tensor0SSpace.eval
            ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from
              curryLastTwoTensorSlots (I := I) (M := M) r t y V (F i y) (F i y)) D) m := by
    intro F
    rw [show (show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from
          metricDoubleTraceFibFixedFrame (I := I) (M := M) r t F y V) =
        ∑ i : Fin (Module.finrank ℝ E),
          (show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from
            curryLastTwoTensorSlots (I := I) (M := M) r t y V (F i y) (F i y)) from
      metricDoubleTraceFibFixedFrame_apply (I := I) (M := M) r t F y V]
    rw [sum_apply, Tensor0SSpace.eval_sum]
  rw [hexpand B, hexpand C]
  have : T2Space (TangentSpace I y) := tangentSpaceT2 (I := I) (M := M)
  have : FiniteDimensional ℝ (TangentSpace I y) :=
    tangentSpaceFiniteDimensional (I := I) (M := M)
  set Hb : TangentSpace I y →L[ℝ] TangentSpace I y →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap
      { toFun := fun u =>
          LinearMap.toContinuousLinearMap
            { toFun := fun w => Tensor0SSpace.eval
                ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from
                  curryLastTwoTensorSlots (I := I) (M := M) r t y V u w) D) m
              map_add' := fun w w' => by
                rw [map_add (curryLastTwoTensorSlots (I := I) (M := M) r t y V u),
                  add_apply,
                  Tensor0SSpace.eval_add]
              map_smul' := fun c w => by
                rw [map_smul (curryLastTwoTensorSlots (I := I) (M := M) r t y V u),
                  smul_apply, Tensor0SSpace.eval_smul]; rfl }
        map_add' := fun u u' => by
          refine ContinuousLinearMap.ext (fun w => ?_)
          change Tensor0SSpace.eval
              ((curryLastTwoTensorSlots (I := I) (M := M) r t y V (u + u') w) D) m =
            Tensor0SSpace.eval ((curryLastTwoTensorSlots (I := I) (M := M) r t y V u w) D) m +
              Tensor0SSpace.eval ((curryLastTwoTensorSlots (I := I) (M := M) r t y V u' w) D) m
          rw [map_add (curryLastTwoTensorSlots (I := I) (M := M) r t y V),
            add_apply,
            add_apply, Tensor0SSpace.eval_add]
        map_smul' := fun c u => by
          refine ContinuousLinearMap.ext (fun w => ?_)
          change Tensor0SSpace.eval
              ((curryLastTwoTensorSlots (I := I) (M := M) r t y V (c • u) w) D) m =
            c • Tensor0SSpace.eval ((curryLastTwoTensorSlots (I := I) (M := M) r t y V u w) D) m
          rw [map_smul (curryLastTwoTensorSlots (I := I) (M := M) r t y V),
            smul_apply,
            smul_apply, Tensor0SSpace.eval_smul] }
    with hHb_def
  have hHb_apply : ∀ u w : TangentSpace I y,
      Hb u w = Tensor0SSpace.eval
        ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from
          curryLastTwoTensorSlots (I := I) (M := M) r t y V u w) D) m := by
    intro u w
    rw [hHb_def, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from
            curryLastTwoTensorSlots (I := I) (M := M) r t y V (B i y) (B i y)) D) m) =
      ∑ i : Fin (Module.finrank ℝ E), Hb (B i y) (B i y) from
    Finset.sum_congr rfl (fun i _ => (hHb_apply (B i y) (B i y)).symm)]
  rw [show (∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I y →L[ℝ] Tensor0SSpace t I y from
            curryLastTwoTensorSlots (I := I) (M := M) r t y V (C i y) (C i y)) D) m) =
      ∑ i : Fin (Module.finrank ℝ E), Hb (C i y) (C i y) from
    Finset.sum_congr rfl (fun i _ => (hHb_apply (C i y) (C i y)).symm)]
  rw [orthonormal_basis_bilin_trace (I := I) (M := M) g (x := y) Hb (fun i => B i y) hB_orth,
    orthonormal_basis_bilin_trace (I := I) (M := M) g (x := y) Hb (fun i => C i y) hC_orth]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    in
private lemma metricDoubleTraceFib_eq_fixedFrame_smoothOrthoFrame_on_neighborhood
    (g : SmoothRiemannianMetric I M) (r t : ℕ) (x₀ : M)
    {y : M} (hy : y ∈ smoothOrthoFrameNeighborhood (I := I) (M := M) x₀) :
    metricDoubleTraceFib (I := I) (M := M) g r t y =
      metricDoubleTraceFibFixedFrame (I := I) (M := M) r t (smoothOrthoFrame (I := I) g x₀) y := by
  rw [metricDoubleTraceFib_eq_fixedFrame_moving]
  exact metricDoubleTraceFibFixedFrame_frame_independent (I := I) (M := M) g r t y
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g y i j)
    (fun i j => smoothOrthoFrame_orthonormal (I := I) g x₀ hy i j)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] in
private lemma metricDoubleTraceFib_eventuallyEq_fixedFrame
    (g : SmoothRiemannianMetric I M) (r t : ℕ) (x₀ : M) :
    (fun x : M => TotalSpace.mk'
        (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
        (metricDoubleTraceFib (I := I) (M := M) g r t x)) =ᶠ[𝓝 x₀]
      (fun x : M => TotalSpace.mk'
        (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
        (metricDoubleTraceFibFixedFrame (I := I) (M := M) r t
          (smoothOrthoFrame (I := I) g x₀) x)) := by
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x₀] with y hy
  exact congrArg (TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
    (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) y)
    (metricDoubleTraceFib_eq_fixedFrame_smoothOrthoFrame_on_neighborhood (I := I) (M := M) g r t x₀ hy)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
  private theorem metricDoubleTraceFib_contMDiffAt
    (g : SmoothRiemannianMetric I M) (r t : ℕ) (x₀ : M) :
    ContMDiffAt I
      (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk'
        (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
      (metricDoubleTraceFib (I := I) (M := M) g r t x)) x₀ := by
  have h_fixed_at :=
    metricDoubleTraceFibFixedFrame_contMDiff (I := I) (M := M) r t
      (fun i => smoothOrthoFrame_smooth (I := I) g x₀ i) x₀
  exact h_fixed_at.congr_of_eventuallyEq
    (metricDoubleTraceFib_eventuallyEq_fixedFrame (I := I) (M := M) g r t x₀)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
private theorem metricDoubleTraceFib_contMDiff (g : SmoothRiemannianMetric I M) (r t : ℕ) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (t + 2) ℝ E →L[ℝ] TensorRSModel r t ℝ E)
        (E := fun z : M => TensorRSSpace r (t + 2) I z →L[ℝ] TensorRSSpace r t I z) x
        (metricDoubleTraceFib (I := I) (M := M) g r t x)) :=
  fun x₀ => metricDoubleTraceFib_contMDiffAt (I := I) (M := M) g r t x₀

noncomputable def metricDoubleTraceField (g : SmoothRiemannianMetric I M) (r : ℕ) :
    (t : ℕ) → HomTensorRSField (E := E) (M := M) r (t + 2) t I :=
  fun t =>
    { toFun := fun x : M => metricDoubleTraceFib (I := I) (M := M) g r t x
      contMDiff_toFun := metricDoubleTraceFib_contMDiff (I := I) (M := M) g r t }

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
lemma metricDoubleTraceField_apply (g : SmoothRiemannianMetric I M) (r t : ℕ) (x : M) :
    (show TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r t I x from
        metricDoubleTraceField (I := I) (M := M) (E := E) g r t x) =
      metricDoubleTraceFib (I := I) (M := M) g r t x := rfl

theorem roughLap_eq_metricDoubleTrace (g : SmoothRiemannianMetric I M) (r t : ℕ)
    (W : SmoothCcTensor g r t) :
    rawTensorConnLapSmooth (I := I) g r t W =
      homTensorRSFieldApply (I := I) (M := M) g r (t + 2) t
        (metricDoubleTraceField (I := I) (M := M) (E := E) g r t)
        (iteratedCovGrad g r t 2 W) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [rawTensorConnLapSmooth_toSection_apply, homTensorRSFieldApply_toSection, metricDoubleTraceField_apply,
    metricDoubleTraceFib_apply]
  rw [rawTensorConnLap_eq_frame_trace_secondCovDeriv (I := I) g r t (fun z : M => W.toSection z) x]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  apply tensorRS_eq_of_eval_eq (I := I) (M := M)
  intro D m
  rw [twoSlotPeel_eval (I := I) (M := M) r t x ((iteratedCovGrad g r t 2 W).toSection x)
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x) D m]
  rw [show (iteratedCovGrad g r t 2 W).toSection x =
      (covGrad (I := I) (M := M) g r (t + 1)
        (covGrad (I := I) (M := M) g r t W)).toSection x from rfl]
  exact (secondCovGrad_eval_eq_tensorSecondCovDeriv (I := I) g r t W
    (smoothOrthoFrame_smooth (I := I) g x i) (smoothOrthoFrame_smooth (I := I) g x i) x D m).symm

end Curvature
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/MetricDoubleTrace.lean ======

-- ====== begin DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/HomFieldJetDecomposition.lean ======
section

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.TensorMultilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciDefect_eval (g : SmoothRiemannianMetric I M) (r t : ℕ)
    (W : SmoothCcTensor g r t) (x : M) (D : Tensor0SSpace r I x)
    (v0 v1 : TangentSpace I x) (m : Fin t → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (t + 2) I x from
          (iteratedCovGrad g r t 2 W -
            homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r t)
              (iteratedCovGrad g r t 2 W)).toSection x) D)
        (Fin.cons v0 (Fin.cons v1 m)) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace t I x from
          riemannOp (tensorCov (I := I) g r t) x v0 v1 (W.toSection x)) D) m := by
  classical
  set X : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x v0 with hX_def
  set Y : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x v1 with hY_def
  have hXx : X x = v0 := smoothExtensionTangent_eq (I := I) x v0
  have hYx : Y x = v1 := smoothExtensionTangent_eq (I := I) x v1
  have hXsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X) := smoothExtensionTangent_contMDiff x v0
  have hYsm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Y) := smoothExtensionTangent_contMDiff x v1
  have hfib : (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (t + 2) I x from
        (iteratedCovGrad g r t 2 W -
          homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r t)
            (iteratedCovGrad g r t 2 W)).toSection x) =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (t + 2) I x from
        (iteratedCovGrad g r t 2 W).toSection x) -
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (t + 2) I x from
        (homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
          (swapTwoSec (I := I) (M := M) (E := E) r t)
          (iteratedCovGrad g r t 2 W)).toSection x) := by
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [hfib, sub_apply, Tensor0SSpace.eval_sub]
  rw [homTensorRSFieldApply_toSection, swapTwoSec_apply,
    swapTwoFib_eval (I := I) (M := M) r t x ((iteratedCovGrad g r t 2 W).toSection x) v0 v1 D m]
  rw [show (iteratedCovGrad g r t 2 W).toSection x =
      (covGrad (I := I) (M := M) g r (t + 1)
        (covGrad (I := I) (M := M) g r t W)).toSection x from rfl]
  rw [show v0 = X x from hXx.symm, show v1 = Y x from hYx.symm]
  rw [secondCovGrad_eval_eq_tensorSecondCovDeriv (I := I) g r t W hXsm hYsm x D m,
    secondCovGrad_eval_eq_tensorSecondCovDeriv (I := I) g r t W hYsm hXsm x D m]
  rw [← Tensor0SSpace.eval_sub, ← sub_apply]
  rw [show (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace t I x from
        tensorSecondCovDeriv (I := I) g r t X Y (fun y : M => W.toSection y) x) -
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace t I x from
        tensorSecondCovDeriv (I := I) g r t Y X (fun y : M => W.toSection y) x) =
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace t I x from
        riemannOp (tensorCov (I := I) g r t) x (X x) (Y x) (W.toSection x)) from
    tensorSecondCovDeriv_antisymm_eq_riemannOp (I := I) g r t hXsm hYsm
      W.toSection.contMDiff]

omit [NeZero (Module.finrank ℝ E)] in
private theorem ricciDefect_value_local (g : SmoothRiemannianMetric I M) (r t : ℕ)
    (W₁ W₂ : SmoothCcTensor g r t) (x : M)
    (hW : W₁.toSection x = W₂.toSection x) :
    (iteratedCovGrad g r t 2 W₁ -
        homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
          (swapTwoSec (I := I) (M := M) (E := E) r t) (iteratedCovGrad g r t 2 W₁)).toSection x =
      (iteratedCovGrad g r t 2 W₂ -
        homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
          (swapTwoSec (I := I) (M := M) (E := E) r t) (iteratedCovGrad g r t 2 W₂)).toSection
            x := by
  classical
  apply tensorRS_eq_of_eval_eq (I := I) (M := M)
  intro D v
  rw [show v = Fin.cons (v 0) (Fin.cons (Matrix.vecTail v 0) (Matrix.vecTail (Matrix.vecTail v)))
      from by
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Fin.cons_zero]
    · refine Fin.cases ?_ (fun k => ?_) j
      · simp [Matrix.vecTail, Function.comp]
      · simp [Fin.cons_succ, Matrix.vecTail, Function.comp]]
  rw [ricciDefect_eval (I := I) (M := M) g r t W₁ x D (v 0) (Matrix.vecTail v 0)
      (Matrix.vecTail (Matrix.vecTail v)),
    ricciDefect_eval (I := I) (M := M) g r t W₂ x D (v 0) (Matrix.vecTail v 0)
      (Matrix.vecTail (Matrix.vecTail v))]
  rw [hW]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma ricciDefect_toSection_add (g : SmoothRiemannianMetric I M) (r t : ℕ)
    (W₁ W₂ : SmoothCcTensor g r t) (x : M) :
    (iteratedCovGrad g r t 2 (W₁ + W₂) -
        homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
          (swapTwoSec (I := I) (M := M) (E := E) r t)
          (iteratedCovGrad g r t 2 (W₁ + W₂))).toSection x =
      (iteratedCovGrad g r t 2 W₁ -
          homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r t) (iteratedCovGrad g r t 2 W₁)).toSection x +
        (iteratedCovGrad g r t 2 W₂ -
          homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r t)
            (iteratedCovGrad g r t 2 W₂)).toSection x := by
  simp only [iteratedCovGrad_add]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection]
  rw [show ((iteratedCovGrad g r t 2 W₁ + iteratedCovGrad g r t 2 W₂).toSection x
        : TensorRSSpace r (t + 2) I x) =
      (iteratedCovGrad g r t 2 W₁).toSection x + (iteratedCovGrad g r t 2 W₂).toSection x from by
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]]
  rw [map_add (show TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r (t + 2) I x from
    swapTwoSec (I := I) (M := M) (E := E) r t x)]
  abel

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma ricciDefect_toSection_smul (g : SmoothRiemannianMetric I M) (r t : ℕ)
    (k : ℝ) (W : SmoothCcTensor g r t) (x : M) :
    (iteratedCovGrad g r t 2 (k • W) -
        homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
          (swapTwoSec (I := I) (M := M) (E := E) r t)
          (iteratedCovGrad g r t 2 (k • W))).toSection x =
      k • (iteratedCovGrad g r t 2 W -
          homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r t)
            (iteratedCovGrad g r t 2 W)).toSection x := by
  have hsmul2 : iteratedCovGrad g r t 2 (k • W) = k • iteratedCovGrad g r t 2 W := by
    change covGrad (I := I) (M := M) g r (t + 1) (covGrad (I := I) (M := M) g r t (k • W)) =
      k • covGrad (I := I) (M := M) g r (t + 1) (covGrad (I := I) (M := M) g r t W)
    rw [covGrad_smul, covGrad_smul]
  rw [hsmul2]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection]
  rw [show ((k • iteratedCovGrad g r t 2 W).toSection x : TensorRSSpace r (t + 2) I x) =
      k • (iteratedCovGrad g r t 2 W).toSection x from by
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]]
  rw [map_smul (show TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r (t + 2) I x from
    swapTwoSec (I := I) (M := M) (E := E) r t x)]
  rw [smul_sub]

omit [NeZero (Module.finrank ℝ E)] in
private theorem exists_ricciDefect_homField (g : SmoothRiemannianMetric I M) (r t : ℕ) :
    ∃ RActF : HomTensorRSField (E := E) (M := M) r t (t + 2) I,
      ∀ W : SmoothCcTensor g r t,
        iteratedCovGrad g r t 2 W -
            homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r t) (iteratedCovGrad g r t 2 W) =
          homTensorRSFieldApply (I := I) (M := M) g r t (t + 2) RActF W :=
  exists_value_local_homTensorRSFieldApply (I := I) (M := M) g r t (t + 2)
    (fun W => iteratedCovGrad g r t 2 W -
      homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2)
        (swapTwoSec (I := I) (M := M) (E := E) r t) (iteratedCovGrad g r t 2 W))
    (fun W₁ W₂ x => ricciDefect_toSection_add (I := I) (M := M) g r t W₁ W₂ x)
    (fun k W x => ricciDefect_toSection_smul (I := I) (M := M) g r t k W x)
    (fun W₁ W₂ x hW => ricciDefect_value_local (I := I) (M := M) g r t W₁ W₂ x hW)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma slotExtTrace_eval (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (V : TensorRSSpace r (s + 1 + 2) I x) (D : Tensor0SSpace r I x)
    (v0 : TangentSpace I x) (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          slotInsertHomTensorRSFib (I := I) (M := M) r (s + 2) s x
            (metricDoubleTraceFib (I := I) (M := M) g r s x) V) D) (Fin.cons v0 m) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1 + 2) I x from V) D)
          (Fin.cons v0 (Fin.cons (smoothOrthoFrame (I := I) g x i x)
            (Fin.cons (smoothOrthoFrame (I := I) g x i x) m))) := by
  classical
  rw [slotInsertHomTensorRSFib_apply_eval (I := I) (M := M) r (s + 2) s x
    (metricDoubleTraceFib (I := I) (M := M) g r s x) V D v0 m]
  rw [show (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
        metricDoubleTraceFib (I := I) (M := M) g r s x
          ((covGradBundleEquiv (I := I) (M := M) r (s + 2) x).symm V v0)) =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
          curryLastTwoTensorSlots (I := I) (M := M) r s x
            ((covGradBundleEquiv (I := I) (M := M) r (s + 2) x).symm V v0)
            (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x)) from
    metricDoubleTraceFib_apply (I := I) (M := M) g r s x
      ((covGradBundleEquiv (I := I) (M := M) r (s + 2) x).symm V v0)]
  rw [sum_apply, Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [twoSlotPeel_eval (I := I) (M := M) r s x
    ((covGradBundleEquiv (I := I) (M := M) r (s + 2) x).symm V v0)
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x) D m]
  exact covGradBundleEquiv_symm_apply_eval (I := I) (M := M) r (s + 2) x V v0 D
    (Fin.cons (smoothOrthoFrame (I := I) g x i x)
      (Fin.cons (smoothOrthoFrame (I := I) g x i x) m))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma traceConj_eval (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (V : TensorRSSpace r (s + 1 + 2) I x) (D : Tensor0SSpace r I x)
    (v0 : TangentSpace I x) (m : Fin s → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          metricDoubleTraceFib (I := I) (M := M) g r (s + 1) x
            (slotInsertHomTensorRSFib (I := I) (M := M) r (s + 2) (s + 2) x
              (swapTwoFib (I := I) (M := M) r s x)
              (swapTwoFib (I := I) (M := M) r (s + 1) x V))) D) (Fin.cons v0 m) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
          ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1 + 2) I x from V) D)
          (Fin.cons v0 (Fin.cons (smoothOrthoFrame (I := I) g x i x)
            (Fin.cons (smoothOrthoFrame (I := I) g x i x) m))) := by
  classical
  set W : TensorRSSpace r (s + 1 + 2) I x :=
    slotInsertHomTensorRSFib (I := I) (M := M) r (s + 2) (s + 2) x
      (swapTwoFib (I := I) (M := M) r s x) (swapTwoFib (I := I) (M := M) r (s + 1) x V) with hW_def
  rw [show (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
        metricDoubleTraceFib (I := I) (M := M) g r (s + 1) x W) =
      ∑ i : Fin (Module.finrank ℝ E),
        (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (s + 1) I x from
          curryLastTwoTensorSlots (I := I) (M := M) r (s + 1) x W
            (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x)) from
    metricDoubleTraceFib_apply (I := I) (M := M) g r (s + 1) x W]
  rw [sum_apply, Tensor0SSpace.eval_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [twoSlotPeel_eval (I := I) (M := M) r (s + 1) x W
    (smoothOrthoFrame (I := I) g x i x) (smoothOrthoFrame (I := I) g x i x) D
    (Fin.cons v0 m)]
  rw [hW_def]
  rw [slotInsertHomTensorRSFib_apply_eval (I := I) (M := M) r (s + 2) (s + 2) x
    (swapTwoFib (I := I) (M := M) r s x) (swapTwoFib (I := I) (M := M) r (s + 1) x V) D
    (smoothOrthoFrame (I := I) g x i x)
    (Fin.cons (smoothOrthoFrame (I := I) g x i x) (Fin.cons v0 m))]
  rw [swapTwoFib_eval (I := I) (M := M) r s x
    ((covGradBundleEquiv (I := I) (M := M) r (s + 2) x).symm
      (swapTwoFib (I := I) (M := M) r (s + 1) x V) (smoothOrthoFrame (I := I) g x i x))
    (smoothOrthoFrame (I := I) g x i x) v0 D m]
  rw [covGradBundleEquiv_symm_apply_eval (I := I) (M := M) r (s + 2) x
    (swapTwoFib (I := I) (M := M) r (s + 1) x V) (smoothOrthoFrame (I := I) g x i x) D
    (Fin.cons v0 (Fin.cons (smoothOrthoFrame (I := I) g x i x) m))]
  rw [swapTwoFib_eval (I := I) (M := M) r (s + 1) x V
    (smoothOrthoFrame (I := I) g x i x) v0
    D (Fin.cons (smoothOrthoFrame (I := I) g x i x) m)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] in
private lemma slotExtTrace_eq_traceConj (g : SmoothRiemannianMetric I M) (r s : ℕ) (x : M)
    (V : TensorRSSpace r (s + 1 + 2) I x) :
    (show TensorRSSpace r (s + 1 + 2) I x →L[ℝ] TensorRSSpace r (s + 1) I x from
        slotInsertHomTensorRSFib (I := I) (M := M) r (s + 2) s x
          (metricDoubleTraceFib (I := I) (M := M) g r s x)) V =
      metricDoubleTraceFib (I := I) (M := M) g r (s + 1) x
        (slotInsertHomTensorRSFib (I := I) (M := M) r (s + 2) (s + 2) x
          (swapTwoFib (I := I) (M := M) r s x)
          (swapTwoFib (I := I) (M := M) r (s + 1) x V)) := by
  classical
  apply tensorRS_eq_of_eval_eq (I := I) (M := M)
  intro D v
  rw [show v = Fin.cons (v 0) (Matrix.vecTail v) from by
    funext j; refine Fin.cases ?_ (fun k => ?_) j
    · simp [Fin.cons_zero]
    · simp [Fin.cons_succ, Matrix.vecTail, Function.comp]]
  rw [slotExtTrace_eval (I := I) (M := M) g r s x V D (v 0) (Matrix.vecTail v),
    traceConj_eval (I := I) (M := M) g r s x V D (v 0) (Matrix.vecTail v)]

omit [I.Boundaryless] [BoundarylessManifold I M] in
private theorem homTensorRSFieldApply_slotExtTrace_eq (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (V : SmoothCcTensor g r (s + 1 + 2)) :
    homTensorRSFieldApply (I := I) (M := M) g r (s + 2 + 1) (s + 1)
        (slotInsertHomTensorRSField (I := I) r (s + 2) s
          (metricDoubleTraceField (I := I) (M := M) (E := E) g r s)) V =
      homTensorRSFieldApply (I := I) (M := M) g r (s + 1 + 2) (s + 1)
        (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1))
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 1 + 2) (s + 1 + 2)
          (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r s))
          (homTensorRSFieldApply (I := I) (M := M) g r (s + 1 + 2) (s + 1 + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r (s + 1)) V)) := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection]
  simp only [slotInsertHomTensorRSField_apply, metricDoubleTraceField_apply, swapTwoSec_apply]
  exact slotExtTrace_eq_traceConj (I := I) (M := M) g r s x (V.toSection x)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    in
private theorem exists_homTensorRSFieldApply_comp (g : SmoothRiemannianMetric I M) (r a b c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) r b c I)
    (Q' : HomTensorRSField (E := E) (M := M) r a b I) :
    ∃ QQ' : HomTensorRSField (E := E) (M := M) r a c I,
      ∀ W : SmoothCcTensor g r a,
        homTensorRSFieldApply (I := I) (M := M) g r b c Q
          (homTensorRSFieldApply (I := I) (M := M) g r a b Q' W) =
          homTensorRSFieldApply (I := I) (M := M) g r a c QQ' W :=
  exists_value_local_homTensorRSFieldApply (I := I) (M := M) g r a c
    (fun W => homTensorRSFieldApply (I := I) (M := M) g r b c Q
      (homTensorRSFieldApply (I := I) (M := M) g r a b Q' W))
    (fun W₁ W₂ x => by
      simp only [homTensorRSFieldApply_toSection]
      rw [show ((W₁ + W₂).toSection x : TensorRSSpace r a I x) =
          W₁.toSection x + W₂.toSection x from by
        rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply]]
      rw [map_add (show TensorRSSpace r a I x →L[ℝ] TensorRSSpace r b I x from Q' x),
        map_add (show TensorRSSpace r b I x →L[ℝ] TensorRSSpace r c I x from Q x)])
    (fun k W x => by
      simp only [homTensorRSFieldApply_toSection]
      rw [show ((k • W).toSection x : TensorRSSpace r a I x) = k • W.toSection x from by
        rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]]
      rw [map_smul (show TensorRSSpace r a I x →L[ℝ] TensorRSSpace r b I x from Q' x),
        map_smul (show TensorRSSpace r b I x →L[ℝ] TensorRSSpace r c I x from Q x)])
    (fun W₁ W₂ x hW => by
      simp only [homTensorRSFieldApply_toSection]
      rw [hW])

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    in
private theorem homTensorRSFieldApply_sub_right (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) r a c I) (W₁ W₂ : SmoothCcTensor g r a) :
    homTensorRSFieldApply (I := I) (M := M) g r a c Q (W₁ - W₂) =
      homTensorRSFieldApply (I := I) (M := M) g r a c Q W₁ - homTensorRSFieldApply (I := I) (M := M)
        g r a c Q W₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]
  rw [homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection, homTensorRSFieldApply_toSection]
  rw [show ((W₁ - W₂).toSection x : TensorRSSpace r a I x) = W₁.toSection x - W₂.toSection x from by
    rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply]]
  rw [map_sub (show TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x from Q x)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    in
private theorem homTensorRSFieldApply_add_right (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (Q : HomTensorRSField (E := E) (M := M) r a c I) (W₁ W₂ : SmoothCcTensor g r a) :
    homTensorRSFieldApply (I := I) (M := M) g r a c Q (W₁ + W₂) =
      homTensorRSFieldApply (I := I) (M := M) g r a c Q W₁ + homTensorRSFieldApply (I := I) (M := M)
        g r a c Q W₂ :=
  homTensorRSApply_add_right (I := I) (M := M) g r a c (fun y : M => Q y) Q.contMDiff W₁ W₂

omit [NeZero (Module.finrank ℝ E)] in
private theorem headDifferenceDrop_bracket (g : SmoothRiemannianMetric I M) (r s : ℕ)
    (RA_s : HomTensorRSField (E := E) (M := M) r s (s + 2) I)
    (RA_s1 : HomTensorRSField (E := E) (M := M) r (s + 1) (s + 3) I)
    (hRA_s : ∀ W : SmoothCcTensor g r s,
      iteratedCovGrad g r s 2 W -
          homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r s) (iteratedCovGrad g r s 2 W) =
        homTensorRSFieldApply (I := I) (M := M) g r s (s + 2) RA_s W)
    (hRA_s1 : ∀ W : SmoothCcTensor g r (s + 1),
      iteratedCovGrad g r (s + 1) 2 W -
          homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
            (swapTwoSec (I := I) (M := M) (E := E) r (s + 1)) (iteratedCovGrad g r (s + 1) 2 W) =
        homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 3) RA_s1 W)
    (S : SmoothCcTensor g r s) :
    covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S) -
        homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
          (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r s))
          (homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
            (swapTwoSec (I := I) (M := M) (E := E) r (s + 1))
            (covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S))) =
      (homTensorRSFieldApply (I := I) (M := M) g r s (s + 3)
            (homTensorRSCovGradSec (I := I) g r s (s + 2) RA_s) S +
          homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 3)
            (slotInsertHomTensorRSField (I := I) r s (s + 2) RA_s)
            (covGrad (I := I) (M := M) g r s S) +
          homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 3)
            (homTensorRSCovGradSec (I := I) g r (s + 2) (s + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r s))
            (iteratedCovGrad g r s 2 S)) +
        homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
          (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r s))
          (homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 3) RA_s1
            (covGrad (I := I) (M := M) g r s S)) := by
  have hT3 : iteratedCovGrad g r (s + 1) 2 (covGrad (I := I) (M := M) g r s S) =
      covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S) := rfl
  have hR1 := hRA_s1 (covGrad (I := I) (M := M) g r s S)
  rw [hT3] at hR1
  have hcg1 := covGrad_homTensorRSFieldApply_eq (I := I) (M := M) g r (s + 2) (s + 2)
    (swapTwoSec (I := I) (M := M) (E := E) r s) (iteratedCovGrad g r s 2 S)
  have hR0 := hRA_s S
  have hcg2 := covGrad_homTensorRSFieldApply_eq (I := I) (M := M) g r s (s + 2) RA_s S
  have hsplit : ∀ A C : SmoothCcTensor g r (s + 3),
      A - homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
            (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r s)) A =
        C →
      A - homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
            (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r s))
            (homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
              (swapTwoSec (I := I) (M := M) (E := E) r (s + 1)) A) =
        C + homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
              (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
                (swapTwoSec (I := I) (M := M) (E := E) r s))
              (A - homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
                (swapTwoSec (I := I) (M := M) (E := E) r (s + 1)) A) := by
    intro A C hC
    rw [homTensorRSFieldApply_sub_right, ← hC]
    abel
  have hT3sub : covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S) -
      homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
        (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
          (swapTwoSec (I := I) (M := M) (E := E) r s))
        (covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S)) =
      homTensorRSFieldApply (I := I) (M := M) g r s (s + 3)
          (homTensorRSCovGradSec (I := I) g r s (s + 2) RA_s) S +
        homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 3)
          (slotInsertHomTensorRSField (I := I) r s (s + 2) RA_s)
          (covGrad (I := I) (M := M) g r s S) +
        homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 3)
          (homTensorRSCovGradSec (I := I) g r (s + 2) (s + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r s))
          (iteratedCovGrad g r s 2 S) := by
    have hσ₂₃T3 : homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
          (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
            (swapTwoSec (I := I) (M := M) (E := E) r s))
          (covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S)) =
        covGrad (I := I) (M := M) g r (s + 2)
            (homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r s) (iteratedCovGrad g r s 2 S)) -
          homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 3)
            (homTensorRSCovGradSec (I := I) g r (s + 2) (s + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r s)) (iteratedCovGrad g r s 2 S) := by
      rw [hcg1]; abel
    rw [hσ₂₃T3]
    rw [show covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S) -
          (covGrad (I := I) (M := M) g r (s + 2)
            (homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r s) (iteratedCovGrad g r s 2 S)) -
            homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 3)
              (homTensorRSCovGradSec (I := I) g r (s + 2) (s + 2)
                (swapTwoSec (I := I) (M := M) (E := E) r s)) (iteratedCovGrad g r s 2 S)) =
        covGrad (I := I) (M := M) g r (s + 2)
            (iteratedCovGrad g r s 2 S -
              homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 2)
                (swapTwoSec (I := I) (M := M) (E := E) r s) (iteratedCovGrad g r s 2 S)) +
          homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 3)
            (homTensorRSCovGradSec (I := I) g r (s + 2) (s + 2)
              (swapTwoSec (I := I) (M := M) (E := E) r s)) (iteratedCovGrad g r s 2 S) from by
      rw [covGrad_sub]; abel]
    rw [hR0, hcg2]
  rw [hsplit (covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S)) _ hT3sub]
  rw [hR1]

private theorem map_sub_of_four_term_decomposition
    {A B : Type*} [AddCommGroup A] [AddCommGroup B]
    (F : A → B) (hsub : ∀ x y, F (x - y) = F x - F y)
    (hadd : ∀ x y, F (x + y) = F x + F y)
    {x y a b c d : A} {a' b' c' d' p : B}
    (hxy : x - y = a + b + c + d)
    (ha : F a = a') (hb : F b = b') (hc : F c = c') (hd : F d = d')
    (hp : p = b' + d') : F x - F y = a' + p + c' := by
  rw [← hsub, hxy, hadd, hadd, hadd, ha, hb, hc, hd, hp]
  abel

private theorem exists_headDifferenceDrop_metricDoubleTrace (g : SmoothRiemannianMetric I M)
    (r s : ℕ) :
    ∃ (P₀ : HomTensorRSField (E := E) (M := M) r s (s + 1) I)
      (P₁ : HomTensorRSField (E := E) (M := M) r (s + 1) (s + 1) I)
      (P₂ : HomTensorRSField (E := E) (M := M) r (s + 2) (s + 1) I),
      ∀ S : SmoothCcTensor g r s,
        homTensorRSFieldApply (I := I) (M := M) g r (s + 1 + 2) (s + 1)
            (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1))
            (iteratedCovGrad g r (s + 1) 2 (covGrad (I := I) (M := M) g r s S)) -
          homTensorRSFieldApply (I := I) (M := M) g r (s + 2 + 1) (s + 1)
            (slotInsertHomTensorRSField (I := I) r (s + 2) s
              (metricDoubleTraceField (I := I) (M := M) (E := E) g r s))
            (covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S)) =
        homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) P₀ S +
          homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) P₁
            (covGrad (I := I) (M := M) g r s S) +
          homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) P₂
            (iteratedCovGrad g r s 2 S) := by
  classical
  obtain ⟨RA_s, hRA_s⟩ := exists_ricciDefect_homField (I := I) (M := M) (E := E) g r s
  obtain ⟨RA_s1, hRA_s1⟩ := exists_ricciDefect_homField (I := I) (M := M) (E := E) g r (s + 1)
  obtain ⟨P₀, hP₀⟩ := exists_homTensorRSFieldApply_comp (I := I) (M := M) g r s (s + 3) (s + 1)
    (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1))
    (homTensorRSCovGradSec (I := I) g r s (s + 2) RA_s)
  obtain ⟨P₂, hP₂⟩ := exists_homTensorRSFieldApply_comp (I := I) (M := M) g r (s + 2) (s + 3) (s + 1)
    (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1))
    (homTensorRSCovGradSec (I := I) g r (s + 2) (s + 2)
      (swapTwoSec (I := I) (M := M) (E := E) r s))
  obtain ⟨PA, hPA⟩ := exists_homTensorRSFieldApply_comp (I := I) (M := M) g r (s + 1) (s + 3) (s + 1)
    (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1))
    (slotInsertHomTensorRSField (I := I) r s (s + 2) RA_s)
  obtain ⟨Tσ₂₃, hTσ₂₃⟩ := exists_homTensorRSFieldApply_comp (I := I) (M := M) g r (s + 3) (s + 3) (s + 1)
    (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1))
    (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
      (swapTwoSec (I := I) (M := M) (E := E) r s))
  obtain ⟨PB, hPB⟩ := exists_homTensorRSFieldApply_comp (I := I) (M := M) g r (s + 1) (s + 3) (s + 1)
    Tσ₂₃ RA_s1
  refine ⟨P₀, PA + PB, P₂, fun S => ?_⟩
  rw [show iteratedCovGrad g r (s + 1) 2 (covGrad (I := I) (M := M) g r s S) =
      covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S) from rfl]
  rw [homTensorRSFieldApply_slotExtTrace_eq (I := I) (M := M) (E := E) g r s
    (covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S))]
  have hbracket := headDifferenceDrop_bracket (I := I) (M := M) (E := E) g r s
    RA_s RA_s1 hRA_s hRA_s1 S
  exact map_sub_of_four_term_decomposition
    (A := SmoothCcTensor g r (s + 3)) (B := SmoothCcTensor g r (s + 1))
    (x := covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S))
    (y := homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
      (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
        (swapTwoSec (I := I) (M := M) (E := E) r s))
      (homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
        (swapTwoSec (I := I) (M := M) (E := E) r (s + 1))
        (covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S))))
    (a := homTensorRSFieldApply (I := I) (M := M) g r s (s + 3)
      (homTensorRSCovGradSec (I := I) g r s (s + 2) RA_s) S)
    (b := homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 3)
      (slotInsertHomTensorRSField (I := I) r s (s + 2) RA_s)
      (covGrad (I := I) (M := M) g r s S))
    (c := homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 3)
      (homTensorRSCovGradSec (I := I) g r (s + 2) (s + 2)
        (swapTwoSec (I := I) (M := M) (E := E) r s)) (iteratedCovGrad g r s 2 S))
    (d := homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 3)
      (slotInsertHomTensorRSField (I := I) r (s + 2) (s + 2)
        (swapTwoSec (I := I) (M := M) (E := E) r s))
      (homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 3) RA_s1
        (covGrad (I := I) (M := M) g r s S)))
    (a' := homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) P₀ S)
    (b' := homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) PA
      (covGrad (I := I) (M := M) g r s S))
    (c' := homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) P₂
      (iteratedCovGrad g r s 2 S))
    (d' := homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) PB
      (covGrad (I := I) (M := M) g r s S))
    (p := homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) (PA + PB)
      (covGrad (I := I) (M := M) g r s S))
    (homTensorRSFieldApply (I := I) (M := M) g r (s + 3) (s + 1)
      (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1)))
    (homTensorRSFieldApply_sub_right (I := I) (M := M) g r (s + 3) (s + 1)
      (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1)))
    (homTensorRSFieldApply_add_right (I := I) (M := M) g r (s + 3) (s + 1)
      (metricDoubleTraceField (I := I) (M := M) (E := E) g r (s + 1)))
    hbracket
    (hP₀ S) (hPA (covGrad (I := I) (M := M) g r s S))
    (hP₂ (iteratedCovGrad g r s 2 S))
    ((hTσ₂₃ (homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 3) RA_s1
      (covGrad (I := I) (M := M) g r s S))).trans
      (hPB (covGrad (I := I) (M := M) g r s S)))
    (homTensorRSFieldApply_add_left (I := I) (M := M) g r (s + 1) (s + 1) PA PB
      (covGrad (I := I) (M := M) g r s S))

private theorem exists_roughLapCommutatorTrace_homField
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ (Tr : (t : ℕ) → HomTensorRSField (E := E) (M := M) r (t + 2) t I)
      (P₀ : HomTensorRSField (E := E) (M := M) r s (s + 1) I)
      (P₁ : HomTensorRSField (E := E) (M := M) r (s + 1) (s + 1) I)
      (P₂ : HomTensorRSField (E := E) (M := M) r (s + 2) (s + 1) I),
      (∀ (t : ℕ) (W : SmoothCcTensor g r t),
          rawTensorConnLapSmooth (I := I) g r t W =
            homTensorRSFieldApply (I := I) (M := M) g r (t + 2) t (Tr t)
              (iteratedCovGrad g r t 2 W)) ∧
        ∀ S : SmoothCcTensor g r s,
          homTensorRSFieldApply (I := I) (M := M) g r (s + 1 + 2) (s + 1) (Tr (s + 1))
              (iteratedCovGrad g r (s + 1) 2 (covGrad (I := I) (M := M) g r s S)) -
            homTensorRSFieldApply (I := I) (M := M) g r (s + 2 + 1) (s + 1)
              (slotInsertHomTensorRSField (I := I) r (s + 2) s (Tr s))
              (covGrad (I := I) (M := M) g r (s + 2) (iteratedCovGrad g r s 2 S)) =
          homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) P₀ S +
            homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) P₁
              (covGrad (I := I) (M := M) g r s S) +
            homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) P₂
              (iteratedCovGrad g r s 2 S) := by
  obtain ⟨P₀, P₁, P₂, hdrop⟩ :=
    exists_headDifferenceDrop_metricDoubleTrace (I := I) (M := M) (E := E) g r s
  refine ⟨metricDoubleTraceField (I := I) (M := M) (E := E) g r, P₀, P₁, P₂, ?_, hdrop⟩
  intro t W
  exact roughLap_eq_metricDoubleTrace (I := I) (M := M) (E := E) g r t W

theorem exists_pointwiseTensorCurvRS_homField_jetDecomposition
    (g : SmoothRiemannianMetric I M) (r s : ℕ) :
    ∃ (Q₀ : HomTensorRSField (E := E) (M := M) r s (s + 1) I)
      (Q₁ : HomTensorRSField (E := E) (M := M) r (s + 1) (s + 1) I)
      (Q₂ : HomTensorRSField (E := E) (M := M) r (s + 2) (s + 1) I),
      ∀ S : SmoothCcTensor g r s,
        pointwiseTensorCurvRS (I := I) (M := M) g r s S =
          homTensorRSFieldApply (I := I) (M := M) g r s (s + 1) Q₀ S +
            homTensorRSFieldApply (I := I) (M := M) g r (s + 1) (s + 1) Q₁
              (covGrad (I := I) (M := M) g r s S) +
            homTensorRSFieldApply (I := I) (M := M) g r (s + 2) (s + 1) Q₂
              (iteratedCovGrad g r s 2 S) := by
  obtain ⟨Tr, P₀, P₁, P₂, hfac, hhead⟩ :=
    exists_roughLapCommutatorTrace_homField (I := I) (M := M) (E := E) g r s
  refine ⟨P₀, P₁,
    P₂ - homTensorRSCovGradSec (I := I) g r (s + 2) s (Tr s), fun S => ?_⟩
  have hdef : pointwiseTensorCurvRS (I := I) (M := M) g r s S =
      rawTensorConnLapSmooth (I := I) g r (s + 1) (covGrad (I := I) (M := M) g r s S) -
        covGrad (I := I) (M := M) g r s (rawTensorConnLapSmooth (I := I) g r s S) := rfl
  rw [hdef]
  rw [hfac (s + 1) (covGrad (I := I) (M := M) g r s S)]
  rw [show covGrad (I := I) (M := M) g r s (rawTensorConnLapSmooth (I := I) g r s S) =
      covGrad (I := I) (M := M) g r s
        (homTensorRSFieldApply (I := I) (M := M) g r (s + 2) s (Tr s)
          (iteratedCovGrad g r s 2 S)) from
    congrArg (covGrad (I := I) (M := M) g r s) (hfac s S)]
  rw [covGrad_homTensorRSFieldApply_eq (I := I) (M := M) g r (s + 2) s (Tr s) (iteratedCovGrad g r s 2 S)]
  rw [homTensorRSFieldApply_sub_left (I := I) (M := M) g r (s + 2) (s + 1) P₂
    (homTensorRSCovGradSec (I := I) g r (s + 2) s (Tr s)) (iteratedCovGrad g r s 2 S)]
  rw [sub_add_eq_sub_sub, sub_right_comm, hhead S]
  abel

omit [NeZero (Module.finrank ℝ E)] in
theorem exists_secondCovGrad_swap_ricciDefect_homField (g : SmoothRiemannianMetric I M)
    (r t : ℕ) :
    ∃ (F : HomTensorRSField (E := E) (M := M) r (t + 2) (t + 2) I)
      (R : HomTensorRSField (E := E) (M := M) r t (t + 2) I),
      (∀ (x : M) (T : TensorRSSpace r (t + 2) I x) (D : Tensor0SSpace r I x)
        (a b : TangentSpace I x) (m : Fin t → TangentSpace I x),
        Tensor0SSpace.toModel
            ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (t + 2) I x from
              (show TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r (t + 2) I x from F x) T) D)
            (Fin.cons a (Fin.cons b m)) =
          Tensor0SSpace.toModel
            ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (t + 2) I x from T) D)
            (Fin.cons b (Fin.cons a m))) ∧
      ∀ W : SmoothCcTensor g r t,
        iteratedCovGrad g r t 2 W =
          homTensorRSFieldApply (I := I) (M := M) g r (t + 2) (t + 2) F (iteratedCovGrad g r t 2 W)
            +
            homTensorRSFieldApply (I := I) (M := M) g r t (t + 2) R W := by
  classical
  obtain ⟨R, hR⟩ := exists_ricciDefect_homField (I := I) (M := M) g r t
  refine ⟨swapTwoSec (I := I) (M := M) (E := E) r t, R, ?_, fun W => ?_⟩
  · intro x T D a b m
    rw [show (show TensorRSSpace r (t + 2) I x →L[ℝ] TensorRSSpace r (t + 2) I x from
        swapTwoSec (I := I) (M := M) (E := E) r t x) = swapTwoFib (I := I) (M := M) r t x from
      swapTwoSec_apply (I := I) (M := M) (E := E) r t x]
    exact swapTwoFib_eval (I := I) (M := M) r t x T a b D m
  · have h := hR W
    exact sub_eq_iff_eq_add'.mp h

end Curvature
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RoughLaplacian/Commutator/HomFieldJetDecomposition.lean ======
