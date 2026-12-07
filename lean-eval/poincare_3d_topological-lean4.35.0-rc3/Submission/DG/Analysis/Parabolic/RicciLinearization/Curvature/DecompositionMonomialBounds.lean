-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Calculus/SecondGradient.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Curvature/DecompositionMonomialBounds.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.TensorRS
import Submission.DG.Geometry.Connection.TensorNabla.Tensor0S.PartialEvaluation
import Submission.DG.Geometry.Connection.Realization.SmoothSections
import Submission.DG.Geometry.Connection.ChartFrame.RicciIdentitySmoothFrame
import Submission.DG.Geometry.Curvature.Bochner.OrthonormalFrameTrace
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Positivity.PositiveDefinitePerturbation
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.CovariantTwoTensor.FrameExpansion
import Submission.DG.Geometry.Curvature.CurvatureOperator.Bounds.Tensor.FiberNorm
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurck.Remainder.Defs
import Submission.DG.Geometry.Metric.PointwiseInner.Bounds
import Submission.DG.Geometry.Metric.TensorInner.FiberNorm.Norm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Calculus/SecondGradient.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators


namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.TensorMultilinear

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

def tensorLeadingSlotEvalCLM (s : ℕ) (x : M) (p : TangentSpace I x) :
    Tensor0SSpace (s + 1) I x →L[ℝ] Tensor0SSpace s I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace (s + 1) I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun G => (tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) s x) G p
      map_add' := fun G G' => by
        rw [map_add]
        rfl
      map_smul' := fun c G => by
        rw [map_smul]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
@[simp] lemma tensorLeadingSlotEvalCLM_apply (s : ℕ) (x : M) (p : TangentSpace I x)
    (G : Tensor0SSpace (s + 1) I x) :
    tensorLeadingSlotEvalCLM (I := I) (M := M) s x p G =
      (tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) s x) G p := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma tensorLeadingSlotEvalCLM_toModel (s : ℕ) (x : M) (p : TangentSpace I x)
    (G : Tensor0SSpace (s + 1) I x) (v : Fin s → E) :
    Tensor0SSpace.toModel (tensorLeadingSlotEvalCLM (I := I) (M := M) s x p G) v =
      Tensor0SSpace.toModel G
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x p) v) :=
  TensorMultilinear.tensor0S_curry_toModel_apply_tangent
    (I := I) (M := M) (T := G) (v0 := p) (vs := v)

def tensorLeadingPairSlotEvalCLM (s : ℕ) (x : M) (p q : TangentSpace I x) :
    Tensor0SSpace (s + 2) I x →L[ℝ] Tensor0SSpace s I x :=
  (tensorLeadingSlotEvalCLM (I := I) (M := M) s x q).comp
    (tensorLeadingSlotEvalCLM (I := I) (M := M) (s + 1) x p)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma tensorLeadingPairSlotEvalCLM_toModel (s : ℕ) (x : M) (p q : TangentSpace I x)
    (G : Tensor0SSpace (s + 2) I x) (v : Fin s → E) :
    Tensor0SSpace.toModel (tensorLeadingPairSlotEvalCLM (I := I) (M := M) s x p q G) v =
      Tensor0SSpace.toModel G
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x q) v)) := by
  rw [tensorLeadingPairSlotEvalCLM, ContinuousLinearMap.comp_apply, tensorLeadingSlotEvalCLM_toModel,
    tensorLeadingSlotEvalCLM_toModel]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma ofModel4_add {x : M}
    (f g : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x) (f + g) : Tensor0SSpace 4 I x) =
      Tensor0SSpace.ofModel f + Tensor0SSpace.ofModel g :=
  map_add (tensor0SSpaceContinuousLinearEquiv 4 x).symm f g

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma ofModel4_smul {x : M} (c : ℝ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x) (c • f) : Tensor0SSpace 4 I x) =
      c • Tensor0SSpace.ofModel f :=
  map_smul (tensor0SSpaceContinuousLinearEquiv 4 x).symm c f

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
private lemma domDomCongr4_add (σ : Equiv.Perm (Fin 4))
    (f g : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    ContinuousMultilinearMap.domDomCongr σ (f + g) =
      ContinuousMultilinearMap.domDomCongr σ f +
        ContinuousMultilinearMap.domDomCongr σ g := by
  ext m
  simp [ContinuousMultilinearMap.domDomCongr_apply]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompleteSpace E] in
private lemma domDomCongr4_smul (σ : Equiv.Perm (Fin 4)) (c : ℝ)
    (f : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) :
    ContinuousMultilinearMap.domDomCongr σ (c • f) =
      c • ContinuousMultilinearMap.domDomCongr σ f := by
  ext m
  simp [ContinuousMultilinearMap.domDomCongr_apply]

def tensorRank4PermuteCLM (x : M) (σ : Equiv.Perm (Fin 4)) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 4 I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace 4 I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun G => Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr σ (Tensor0SSpace.toModel (𝕜 := ℝ) G))
      map_add' := fun G₁ G₂ => by
        rw [Tensor0SSpace.toModel_add, domDomCongr4_add, ofModel4_add]
      map_smul' := fun c G => by
        rw [Tensor0SSpace.toModel_smul, domDomCongr4_smul, ofModel4_smul]
        rfl }

abbrev slotPerm4Fib (x : M) (σ : Equiv.Perm (Fin 4)) :=
  tensorRank4PermuteCLM (I := I) (M := M) x σ

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
@[simp] lemma slotPerm4Fib_apply (x : M) (σ : Equiv.Perm (Fin 4)) (G : Tensor0SSpace 4 I x) :
    tensorRank4PermuteCLM (I := I) (M := M) x σ G =
      Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr σ (Tensor0SSpace.toModel (𝕜 := ℝ) G)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma slotPerm4Fib_toModel (x : M) (σ : Equiv.Perm (Fin 4)) (G : Tensor0SSpace 4 I x) :
    Tensor0SSpace.toModel (tensorRank4PermuteCLM (I := I) (M := M) x σ G) =
      ContinuousMultilinearMap.domDomCongr σ (Tensor0SSpace.toModel (𝕜 := ℝ) G) := by
  rw [slotPerm4Fib_apply, Tensor0SSpace.toModel_ofModel]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem slotPerm4Fib_apply_section_contMDiff (σ : Equiv.Perm (Fin 4))
    (Y : Cₛ^∞⟮I; Tensor0SModel 4 ℝ E, fun x : M => Tensor0SSpace 4 I x⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) x
        (tensorRank4PermuteCLM (I := I) (M := M) x σ (Y x))) := by
  classical
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  have heq : (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
      (E := fun z : M => Tensor0SSpace 4 I z) x
      (tensorRank4PermuteCLM (I := I) (M := M) x σ (Y x))) =
      (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) x
        ((Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
            (ContinuousMultilinearMap.domDomCongr σ
              (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x))) : Tensor0SSpace 4 I x))) := by
    funext x; rfl
  rw [heq]
  have hYfield : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SSpace 4 I z) x
        (Tensor0SSpace.ofModel (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x)))) := by
    simpa only [Tensor0SSpace.ofModel_toModel] using Y.contMDiff
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr σ
          (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x))) :
          Tensor0SSpace 4 I x))).mpr ?_
  have hY := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (Tensor0SSpace.ofModel (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x)) :
      Tensor0SSpace 4 I x))).mp hYfield
  intro τ x₀
  refine (hY (fun j => τ (σ j)) x₀).congr_of_eventuallyEq ?_
  filter_upwards [Filter.univ_mem] with x _
  rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
  change (ContinuousMultilinearMap.domDomCongr σ
      (Tensor0SSpace.toModel (𝕜 := ℝ) (Y x)))
      (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
          ((Module.finBasis ℝ E) (τ j)))) = _
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rfl

def curvatureActionMonomialCLM (x : M) (tw : ℝ) (σ : Equiv.Perm (Fin 4))
    (p q : TangentSpace I x) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
  tw • ((tensorLeadingPairSlotEvalCLM (I := I) (M := M) 2 x p q).comp
    (tensorRank4PermuteCLM (I := I) (M := M) x σ))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma curvatureDecompositionMonomialFib_apply (x : M) (tw : ℝ) (σ : Equiv.Perm (Fin 4))
    (p q : TangentSpace I x) (G : Tensor0SSpace 4 I x) :
    curvatureActionMonomialCLM (I := I) (M := M) x tw σ p q G =
      tw • (tensorLeadingPairSlotEvalCLM (I := I) (M := M) 2 x p q)
        (tensorRank4PermuteCLM (I := I) (M := M) x σ G) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma curvatureDecompositionMonomialFib_toModel (x : M) (tw : ℝ) (σ : Equiv.Perm (Fin 4))
    (p q : TangentSpace I x) (G : Tensor0SSpace 4 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel (curvatureActionMonomialCLM (I := I) (M := M) x tw σ p q G) v =
      tw * Tensor0SSpace.toModel G
        (fun i => (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x q) v) : Fin 4 → E)
            (σ i)) := by
  rw [curvatureDecompositionMonomialFib_apply, Tensor0SSpace.toModel_smul,
    smul_apply, smul_eq_mul, tensorLeadingPairSlotEvalCLM_toModel,
    slotPerm4Fib_toModel, ContinuousMultilinearMap.domDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
@[simp] lemma curvatureDecompositionMonomialFib_zero_weight (x : M) (σ : Equiv.Perm (Fin 4))
    (p q : TangentSpace I x) :
    curvatureActionMonomialCLM (I := I) (M := M) x 0 σ p q = 0 := by
  rw [curvatureActionMonomialCLM, zero_smul]

def curvatureActionKernelCLM (x : M) (tw : ℝ)
    (σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin 4)) (p q : TangentSpace I x) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
  (1 / 2 : ℝ) •
    (curvatureActionMonomialCLM (I := I) (M := M) x tw σ₁ p q
      + curvatureActionMonomialCLM (I := I) (M := M) x tw σ₂ p q
      - curvatureActionMonomialCLM (I := I) (M := M) x tw σ₃ p q
      - curvatureActionMonomialCLM (I := I) (M := M) x tw σ₄ p q)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
@[simp] lemma curvatureDecompositionKernelFib_zero_weight (x : M)
    (σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin 4)) (p q : TangentSpace I x) :
    curvatureActionKernelCLM (I := I) (M := M) x 0 σ₁ σ₂ σ₃ σ₄ p q = 0 := by
  rw [curvatureActionKernelCLM, curvatureDecompositionMonomialFib_zero_weight,
    curvatureDecompositionMonomialFib_zero_weight, curvatureDecompositionMonomialFib_zero_weight,
    curvatureDecompositionMonomialFib_zero_weight]
  simp

section FrameSum

private def innerPairBilin (x : M) (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X : TangentSpace I x) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun Y => (K X Y) • (L X)
      map_add' := fun Y Y' => by rw [map_add, add_smul]
      map_smul' := fun c Y => by rw [map_smul, smul_eq_mul, RingHom.id_apply, mul_smul] }

omit [NeZero (Module.finrank ℝ E)] [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma innerPairBilin_apply (x : M)
    (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (X Y Y' : TangentSpace I x) :
    innerPairBilin (I := I) x K L X Y Y' = K X Y * L X Y' := by
  rw [innerPairBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    smul_apply, smul_eq_mul]

private def outerPairBilin (g : SmoothRiemannianMetric I M) (x : M)
    (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) :
    TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun X => ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        (chartInvGramMatrix (I := I) g x x k l *
          K X (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)) •
          (ContinuousLinearMap.flip L (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l))
      map_add' := fun X X' => by
        ext Y'
        simp only [add_apply, FunLike.coe_sum,
          FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.flip_apply, map_add, smul_eq_mul]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        let A : ℝ := chartInvGramMatrix (I := I) g x x k l
        let P : ℝ := K X (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
        let P' : ℝ := K X' (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
        let Q : ℝ := L Y' (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l)
        change A * (P + P') * Q = A * P * Q + A * P' * Q
        ring
      map_smul' := fun c X => by
        ext Y'
        simp only [smul_apply, FunLike.coe_sum,
          FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
          ContinuousLinearMap.flip_apply, map_smul, smul_eq_mul, RingHom.id_apply]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun l _ => ?_)
        let A : ℝ := chartInvGramMatrix (I := I) g x x k l
        let P : ℝ := K X (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
        let Q : ℝ := L Y' (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l)
        change A * (c * P) * Q = c * (A * P * Q)
        ring }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma outerPairBilin_apply (g : SmoothRiemannianMetric I M) (x : M)
    (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ) (X X' : TangentSpace I x) :
    outerPairBilin (I := I) g x K L X X' =
      ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
        chartInvGramMatrix (I := I) g x x k l *
          (K X (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k) *
            L X' (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l)) := by
  rw [outerPairBilin, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  simp only [sum_apply, smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  refine Finset.sum_congr rfl (fun l _ => ?_)
  let A : ℝ := chartInvGramMatrix (I := I) g x x k l
  let P : ℝ := K X (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k)
  let Q : ℝ := L X' (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l)
  change A * P * Q = A * (P * Q)
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private theorem double_frame_bilin_trace_eq_fixed
    (g : SmoothRiemannianMetric I M) (x : M)
    (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (B : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0) :
    ∑ a, ∑ b, K (B a) (B b) * L (B a) (B b) =
      ∑ m, ∑ n, chartInvGramMatrix (I := I) g x x m n *
        (∑ k, ∑ l, chartInvGramMatrix (I := I) g x x k l *
          (K (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x m)
              (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x k) *
            L (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x n)
              (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x l))) := by
  classical
  have hinner : ∀ a, ∑ b, K (B a) (B b) * L (B a) (B b) =
      outerPairBilin (I := I) g x K L (B a) (B a) := by
    intro a
    rw [outerPairBilin_apply]
    have h := orthonormal_basis_bilin_trace (I := I) (M := M) g (x := x)
      (innerPairBilin (I := I) x K L (B a)) B hB
    simp only [innerPairBilin_apply] at h
    rw [h]
  rw [Finset.sum_congr rfl (fun a _ => hinner a)]
  have hout := orthonormal_basis_bilin_trace (I := I) (M := M) g (x := x)
    (outerPairBilin (I := I) g x K L) B hB
  rw [hout]
  refine Finset.sum_congr rfl (fun m _ => ?_)
  refine Finset.sum_congr rfl (fun n _ => ?_)
  rw [outerPairBilin_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private theorem double_frame_bilin_trace_indep
    (g : SmoothRiemannianMetric I M) (x : M)
    (K L : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
    (B C : Fin (Module.finrank ℝ E) → TangentSpace I x)
    (hB : ∀ i j, g.inner x (B i) (B j) = if i = j then (1 : ℝ) else 0)
    (hC : ∀ i j, g.inner x (C i) (C j) = if i = j then (1 : ℝ) else 0) :
    ∑ a, ∑ b, K (B a) (B b) * L (B a) (B b) =
      ∑ a, ∑ b, K (C a) (C b) * L (C a) (C b) := by
  rw [double_frame_bilin_trace_eq_fixed (I := I) g x K L B hB,
    double_frame_bilin_trace_eq_fixed (I := I) g x K L C hC]

private def toModelEvalCLM (s : ℕ) (x : M) (v : Fin s → E) :
    Tensor0SSpace s I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace s I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun D => Tensor0SSpace.toModel (𝕜 := ℝ) D v
      map_add' := fun D₁ D₂ => by
        rw [Tensor0SSpace.toModel_add, add_apply]
      map_smul' := fun c D => by
        rw [Tensor0SSpace.toModel_smul]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma toModelEvalCLM_apply (s : ℕ) (x : M) (v : Fin s → E)
    (D : Tensor0SSpace s I x) :
    toModelEvalCLM (I := I) (M := M) s x v D = Tensor0SSpace.toModel (𝕜 := ℝ) D v := rfl

private def pairEvaluationScalarCLM (s : ℕ) (x : M) (G : Tensor0SSpace (s + 2) I x)
    (v : Fin s → E) : TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ :=
  haveI : FiniteDimensional ℝ (TangentSpace I x) := inferInstanceAs (FiniteDimensional ℝ E)
  LinearMap.toContinuousLinearMap
    { toFun := fun p => (toModelEvalCLM (I := I) (M := M) s x v).comp
        (tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) s x
          ((tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) (s + 1) x G) p))
      map_add' := fun p p' => by
        rw [map_add, map_add, ContinuousLinearMap.comp_add]
      map_smul' := fun c p => by
        rw [map_smul, map_smul, RingHom.id_apply]
        ext q
        simp only [ContinuousLinearMap.comp_apply, smul_apply,
          map_smul] }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
private lemma pairEvaluationScalarCLM_apply (s : ℕ) (x : M) (G : Tensor0SSpace (s + 2) I x)
    (v : Fin s → E) (p q : TangentSpace I x) :
    pairEvaluationScalarCLM (I := I) (M := M) s x G v p q =
      Tensor0SSpace.toModel (𝕜 := ℝ) G
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x q) v)) := by
  rw [pairEvaluationScalarCLM, LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk,
    ContinuousLinearMap.comp_apply, toModelEvalCLM_apply,
    TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := (tensor0SCurry (𝕜 := ℝ) (I := I) (M := M) (s + 1) x G) p)
      (v0 := q) (vs := v),
    TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := G) (v0 := p)
      (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x q) v)]

def curvatureActionMonomialFrameTrace (W : Π b : M, Tensor0SSpace 2 I b)
    (σ : Equiv.Perm (Fin 4))
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
  ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
    curvatureActionMonomialCLM (I := I) (M := M) x
      (Tensor0SSpace.eval (W x) ![B a x, B b x]) σ (B a x) (B b x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem curvatureDecompositionMonomialFibFixedFrame_toModel (W : Π b : M, Tensor0SSpace 2 I b)
    (σ : Equiv.Perm (Fin 4))
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M)
    (G : Tensor0SSpace 4 I x) (v : Fin 2 → E) :
    Tensor0SSpace.toModel
        (curvatureActionMonomialFrameTrace (I := I) (M := M) W σ B x G) v =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval (W x) ![B a x, B b x] *
          Tensor0SSpace.toModel (𝕜 := ℝ) G
            (fun i => (Fin.cons
              (tangentSpaceModelContinuousLinearEquiv (I := I) x (B a x))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (B b x)) v) :
                Fin 4 → E) (σ i)) := by
  classical
  rw [curvatureActionMonomialFrameTrace, sum_apply,
    ← Tensor0SSpace.toModelL_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_apply, Tensor0SSpace.toModelL_apply,
    ← Tensor0SSpace.toModelL_apply, map_sum, sum_apply]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  rw [Tensor0SSpace.toModelL_apply, curvatureDecompositionMonomialFib_toModel]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem curvatureDecompositionMonomialFibFixedFrame_eval (W : Π b : M, Tensor0SSpace 2 I b)
    (σ : Equiv.Perm (Fin 4))
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M)
    (G : Tensor0SSpace 4 I x) (v : Fin 2 → TangentSpace I x) :
    Tensor0SSpace.eval
        (curvatureActionMonomialFrameTrace (I := I) (M := M) W σ B x G) v =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval (W x) ![B a x, B b x] *
          Tensor0SSpace.eval G
            (fun i => (Fin.cons (B a x) (Fin.cons (B b x) v) :
              Fin 4 → TangentSpace I x) (σ i)) := by
  rw [← Tensor0SSpace.toModel_apply_tangent]
  rw [curvatureDecompositionMonomialFibFixedFrame_toModel]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [← Tensor0SSpace.toModel_apply_tangent (T := G)
    (v := fun i => (Fin.cons (B a x) (Fin.cons (B b x) v) :
      Fin 4 → TangentSpace I x) (σ i))]
  congr 2

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem curvatureDecompositionMonomialFibFixedFrame_apply_section_contMDiff
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σ : Equiv.Perm (Fin 4))
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b)
    (hB : ∀ i, ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% (B i)))
    (Y : Cₛ^∞⟮I; Tensor0SModel 4 ℝ E, fun x : M => Tensor0SSpace 4 I x⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (curvatureActionMonomialFrameTrace (I := I) (M := M) W σ B x (Y x))) := by
  classical
  let _ := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 4
  set Yσ : Cₛ^∞⟮I; Tensor0SModel 4 ℝ E, fun z : M => Tensor0SSpace 4 I z⟯ :=
    { toFun := fun x : M => tensorRank4PermuteCLM (I := I) (M := M) x σ (Y x)
      contMDiff_toFun := slotPerm4Fib_apply_section_contMDiff (I := I) (M := M) σ Y }
    with hYσ_def
  have hsummand : ∀ a b : Fin (Module.finrank ℝ E),
      ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) x
          (curvatureActionMonomialCLM (I := I) (M := M) x
            (Tensor0SSpace.toModel (𝕜 := ℝ) (W x) ![(B a x : E), (B b x : E)]) σ
            (B a x) (B b x) (Y x))) := by
    intro a b
    have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
        (fun x : M => Tensor0SSpace.toModel (𝕜 := ℝ) (W x) ![(B a x : E), (B b x : E)]) := by
      have h := TensorMultilinear.contMDiff_section_apply (n := 2)
        (fun b => W b) hW
        (![fun z => B a z, fun z => B b z])
        (by
          intro i
          fin_cases i
          · exact hB a
          · exact hB b)
      refine h.congr ?_
      intro x
      congr 1
      funext i
      fin_cases i <;> rfl
    have hfeed1 : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 3 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 3 ℝ E)
          (E := fun z : M => Tensor0SSpace 3 I z) x
          (Tensor0SPartialEval.tensor0SPartialEval I M (s := 3)
            (fun z => Yσ z) (fun z => B a z) x)) :=
      Tensor0SPartialEval.contMDiff_tensor0SPartialEval I M (s := 3)
        (fun z => Yσ z) Yσ.contMDiff (fun z => B a z) (hB a)
    set Z3 : Cₛ^∞⟮I; Tensor0SModel 3 ℝ E, fun z : M => Tensor0SSpace 3 I z⟯ :=
      { toFun := fun x : M => Tensor0SPartialEval.tensor0SPartialEval I M (s := 3)
          (fun z => Yσ z) (fun z => B a z) x
        contMDiff_toFun := hfeed1 }
      with hZ3_def
    have hfeed2 : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SSpace 2 I z) x
          (Tensor0SPartialEval.tensor0SPartialEval I M (s := 2)
            (fun z => Z3 z) (fun z => B b z) x)) :=
      Tensor0SPartialEval.contMDiff_tensor0SPartialEval I M (s := 2)
        (fun z => Z3 z) Z3.contMDiff (fun z => B b z) (hB b)
    have hsmul := ContMDiff.smul_section
      (f := fun x : M => Tensor0SSpace.toModel (𝕜 := ℝ) (W x) ![(B a x : E), (B b x : E)])
      (s := fun x : M => Tensor0SPartialEval.tensor0SPartialEval I M (s := 2)
        (fun z => Z3 z) (fun z => B b z) x)
      hscalar hfeed2
    refine hsmul.congr ?_
    intro x
    rfl
  set S : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯ :=
    fun a b =>
      { toFun := fun x : M => curvatureActionMonomialCLM (I := I) (M := M) x
          (Tensor0SSpace.toModel (𝕜 := ℝ) (W x) ![(B a x : E), (B b x : E)]) σ
          (B a x) (B b x) (Y x)
        contMDiff_toFun := hsummand a b } with hS_def
  set Stot : Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯ :=
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), S a b with hStot_def
  have hStot := Stot.contMDiff
  refine hStot.congr ?_
  intro x
  refine congrArg (TotalSpace.mk' (Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SSpace 2 I z) x) ?_
  rw [curvatureActionMonomialFrameTrace, hStot_def]
  have hcoeOuter : ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), S a b :
      Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯) :
        Π z : M, Tensor0SSpace 2 I z) =
      ∑ a : Fin (Module.finrank ℝ E),
        ((∑ b : Fin (Module.finrank ℝ E), S a b :
          Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯) :
          Π z : M, Tensor0SSpace 2 I z) :=
    map_sum (ContMDiffSection.coeAddHom I (Tensor0SModel 2 ℝ E) ∞
      (fun z : M => Tensor0SSpace 2 I z))
      (fun a => ∑ b : Fin (Module.finrank ℝ E), S a b) Finset.univ
  have hcoeInner : ∀ a : Fin (Module.finrank ℝ E),
      ((∑ b : Fin (Module.finrank ℝ E), S a b :
        Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯) :
        Π z : M, Tensor0SSpace 2 I z) =
      ∑ b : Fin (Module.finrank ℝ E), ((S a b : Π z : M, Tensor0SSpace 2 I z)) := fun a =>
    map_sum (ContMDiffSection.coeAddHom I (Tensor0SModel 2 ℝ E) ∞
      (fun z : M => Tensor0SSpace 2 I z)) (fun b => S a b) Finset.univ
  have hsum : ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), S a b :
      Cₛ^∞⟮I; Tensor0SModel 2 ℝ E, fun z : M => Tensor0SSpace 2 I z⟯) :
        Π z : M, Tensor0SSpace 2 I z) x =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (S a b : Π z : M, Tensor0SSpace 2 I z) x := by
    rw [hcoeOuter, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [hcoeInner a, Finset.sum_apply]
  rw [hsum, sum_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [sum_apply]
  rfl

def curvatureActionMonomialTrace (g₁ : SmoothRiemannianMetric I M)
    (W : Π b : M, Tensor0SSpace 2 I b) (σ : Equiv.Perm (Fin 4)) (x : M) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
  curvatureActionMonomialFrameTrace (I := I) (M := M) W σ
    (smoothOrthoFrame (I := I) g₁ x) x

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem curvatureDecompositionMonomialBiContrFib_eq_fixedFrame_on_neighborhood
    (g₁ : SmoothRiemannianMetric I M) (W : Π b : M, Tensor0SSpace 2 I b)
    (σ : Equiv.Perm (Fin 4)) (x₀ : M) {y : M}
    (hy : y ∈ smoothOrthoFrameNeighborhood (I := I) (M := M) x₀) :
    curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ y =
      curvatureActionMonomialFrameTrace (I := I) (M := M) W σ
        (smoothOrthoFrame (I := I) g₁ x₀) y := by
  classical
  apply ContinuousLinearMap.ext
  intro G
  apply Tensor0SSpace.toModel_injective
  apply ContinuousMultilinearMap.ext
  intro v
  rw [curvatureActionMonomialTrace, curvatureDecompositionMonomialFibFixedFrame_toModel,
    curvatureDecompositionMonomialFibFixedFrame_toModel]
  have hrewrite : ∀ (Bf : Fin (Module.finrank ℝ E) → TangentSpace I y),
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval (W y) ![Bf a, Bf b] *
          Tensor0SSpace.toModel (𝕜 := ℝ) G
            (fun i => (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) y (Bf a))
              (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) y (Bf b)) v) :
                Fin 4 → E) (σ i)) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        pairEvaluationScalarCLM (I := I) (M := M) 0 y (W y) ![] (Bf a) (Bf b) *
          pairEvaluationScalarCLM (I := I) (M := M) 2 y
            (tensorRank4PermuteCLM (I := I) (M := M) y σ G) v (Bf a) (Bf b) := by
    intro Bf
    refine Finset.sum_congr rfl (fun a _ => ?_)
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [pairEvaluationScalarCLM_apply, pairEvaluationScalarCLM_apply, slotPerm4Fib_toModel,
      ContinuousMultilinearMap.domDomCongr_apply]
    rfl
  rw [hrewrite (fun a => smoothOrthoFrame (I := I) g₁ y a y),
    hrewrite (fun a => smoothOrthoFrame (I := I) g₁ x₀ a y)]
  exact double_frame_bilin_trace_indep (I := I) g₁ y
    (pairEvaluationScalarCLM (I := I) (M := M) 0 y (W y) ![])
    (pairEvaluationScalarCLM (I := I) (M := M) 2 y (tensorRank4PermuteCLM (I := I) (M := M) y σ G) v)
    (fun a => smoothOrthoFrame (I := I) g₁ y a y)
    (fun a => smoothOrthoFrame (I := I) g₁ x₀ a y)
    (fun i j => smoothOrthoFrame_orthonormal_at_center (I := I) g₁ y i j)
    (fun i j => smoothOrthoFrame_orthonormal (I := I) g₁ x₀ hy i j)

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M]
    [CompleteSpace E] in
theorem curvatureDecompositionMonomialBiContrFib_contMDiff (g₁ : SmoothRiemannianMetric I M)
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σ : Equiv.Perm (Fin 4)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 4 2 ℝ E)
        (E := fun z : M => TensorRSSpace 4 2 I z) x
        (TensorRSSpace.ofCLM (curvatureActionMonomialTrace (I := I) (M := M)
          g₁ W σ x))) := by
  classical
  intro x₀
  have h_fixed : ContMDiffAt I (I.prod 𝓘(ℝ, TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 4 2 ℝ E)
        (E := fun z : M => TensorRSSpace 4 2 I z) x
        (TensorRSSpace.ofCLM (curvatureActionMonomialFrameTrace (I := I) (M := M) W σ
          (smoothOrthoFrame (I := I) g₁ x₀) x))) x₀ := by
    have h_glob : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 4 2 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (TensorRSModel 4 2 ℝ E)
          (E := fun z : M => TensorRSSpace 4 2 I z) x
          (TensorRSSpace.ofCLM (curvatureActionMonomialFrameTrace (I := I) (M := M) W σ
            (smoothOrthoFrame (I := I) g₁ x₀) x))) := by
      apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
        (F₁ := Tensor0SModel 4 ℝ E) (V₁ := fun z : M => Tensor0SSpace 4 I z)
        (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun z : M => Tensor0SSpace 2 I z)
        (φ := fun x : M => curvatureActionMonomialFrameTrace (I := I) (M := M) W σ
          (smoothOrthoFrame (I := I) g₁ x₀) x)
      intro Y
      exact curvatureDecompositionMonomialFibFixedFrame_apply_section_contMDiff (I := I) (M := M)
        W hW σ (smoothOrthoFrame (I := I) g₁ x₀)
        (fun i => smoothOrthoFrame_smooth (I := I) g₁ x₀ i) Y
    exact h_glob x₀
  refine h_fixed.congr_of_eventuallyEq ?_
  filter_upwards [smoothOrthoFrameNeighborhood_mem_nhds (I := I) (M := M) x₀] with y hy
  exact congrArg (TotalSpace.mk' (TensorRSModel 4 2 ℝ E)
    (E := fun z : M => TensorRSSpace 4 2 I z) y)
    (congrArg TensorRSSpace.ofCLM
      (curvatureDecompositionMonomialBiContrFib_eq_fixedFrame_on_neighborhood (I := I) (M := M)
        g₁ W σ x₀ hy))

def curvatureActionMonomialCoeffField (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σ : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
      contMDiff_toFun := curvatureDecompositionMonomialBiContrFib_contMDiff (I := I) (M := M)
        g₁ W hW σ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
@[simp] theorem curvatureDecompositionMonomialCoeffField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    (curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁ W hW σ).toSection x =
      (show TensorRSSpace 4 2 I x from
        TensorRSSpace.ofCLM (curvatureActionMonomialTrace (I := I) (M := M)
          g₁ W σ x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [CompleteSpace E] in
lemma curvatureDecompositionMonomialBiContrFib_zero_weight (g₁ : SmoothRiemannianMetric I M)
    (W : Π b : M, Tensor0SSpace 2 I b) (σ : Equiv.Perm (Fin 4)) {x : M}
    (hx : W x = 0) :
    curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x = 0 := by
  classical
  rw [curvatureActionMonomialTrace, curvatureActionMonomialFrameTrace]
  refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
  rw [hx]
  rw [Tensor0SSpace.eval_zero]
  exact curvatureDecompositionMonomialFib_zero_weight (I := I) (M := M) x σ _ _

def curvatureActionKernelCoeffField (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 4 2 :=
  (1 / 2 : ℝ) •
    (curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁ W hW σ₁
      + curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁ W hW σ₂
      - curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁ W hW σ₃
      - curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁ W hW σ₄)

omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] [CompleteSpace E] in
theorem curvatureDecompositionKernelCoeffField_toSection_eq_kernelFib_sum
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin 4)) (x : M) :
    (show Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x from
        (curvatureActionKernelCoeffField (I := I) (M := M)
          g₀ g₁ W hW σ₁ σ₂ σ₃ σ₄).toSection x) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        curvatureActionKernelCLM (I := I) (M := M) x
          (Tensor0SSpace.toModel (𝕜 := ℝ) (W x)
            ![(smoothOrthoFrame (I := I) g₁ x a x : E),
              (smoothOrthoFrame (I := I) g₁ x b x : E)])
          σ₁ σ₂ σ₃ σ₄
          (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x) := by
  classical
  rw [curvatureActionKernelCoeffField, SmoothCcTensor.toSection_smul,
    SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_sub, SmoothCcTensor.toSection_add,
    ContMDiffSection.coe_smul, Pi.smul_apply, ContMDiffSection.coe_sub, Pi.sub_apply,
    ContMDiffSection.coe_sub, Pi.sub_apply, ContMDiffSection.coe_add, Pi.add_apply]
  set F : Equiv.Perm (Fin 4) → Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) →
      (Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x) :=
    fun σ a b => curvatureActionMonomialCLM (I := I) (M := M) x
      (Tensor0SSpace.toModel (𝕜 := ℝ) (W x)
        ![(smoothOrthoFrame (I := I) g₁ x a x : E),
          (smoothOrthoFrame (I := I) g₁ x b x : E)]) σ
      (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x) with hF_def
  have hfib : ∀ σ : Equiv.Perm (Fin 4),
      ((curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁ W hW σ).toSection x :
        TensorRSSpace 4 2 I x) =
      TensorRSSpace.ofCLM (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        F σ a b) := fun σ => rfl
  rw [hfib σ₁, hfib σ₂, hfib σ₃, hfib σ₄]
  change (1 / 2 : ℝ) •
      ((∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), F σ₁ a b)
        + (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), F σ₂ a b)
        - (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), F σ₃ a b)
        - (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), F σ₄ a b)) =
    ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      curvatureActionKernelCLM (I := I) (M := M) x
        (Tensor0SSpace.toModel (𝕜 := ℝ) (W x)
          ![(smoothOrthoFrame (I := I) g₁ x a x : E),
            (smoothOrthoFrame (I := I) g₁ x b x : E)])
        σ₁ σ₂ σ₃ σ₄
        (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)
  have hker : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      curvatureActionKernelCLM (I := I) (M := M) x
        (Tensor0SSpace.toModel (𝕜 := ℝ) (W x)
          ![(smoothOrthoFrame (I := I) g₁ x a x : E),
            (smoothOrthoFrame (I := I) g₁ x b x : E)])
        σ₁ σ₂ σ₃ σ₄
        (smoothOrthoFrame (I := I) g₁ x a x) (smoothOrthoFrame (I := I) g₁ x b x)) =
      ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (1 / 2 : ℝ) • (F σ₁ a b + F σ₂ a b - F σ₃ a b - F σ₄ a b) :=
    Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => rfl))
  have hsplit : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      (1 / 2 : ℝ) • (F σ₁ a b + F σ₂ a b - F σ₃ a b - F σ₄ a b)) =
      (1 / 2 : ℝ) • ∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        (F σ₁ a b + F σ₂ a b - F σ₃ a b - F σ₄ a b) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.smul_sum]
  have hdist : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
      (F σ₁ a b + F σ₂ a b - F σ₃ a b - F σ₄ a b)) =
      (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), F σ₁ a b)
        + (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), F σ₂ a b)
        - (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), F σ₃ a b)
        - (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E), F σ₄ a b) := by
    have hinner : ∀ a : Fin (Module.finrank ℝ E),
        (∑ b : Fin (Module.finrank ℝ E),
          (F σ₁ a b + F σ₂ a b - F σ₃ a b - F σ₄ a b)) =
        (∑ b : Fin (Module.finrank ℝ E), F σ₁ a b)
          + (∑ b : Fin (Module.finrank ℝ E), F σ₂ a b)
          - (∑ b : Fin (Module.finrank ℝ E), F σ₃ a b)
          - (∑ b : Fin (Module.finrank ℝ E), F σ₄ a b) := by
      intro a
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl (fun a _ => hinner a), Finset.sum_sub_distrib,
      Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hker, hsplit, hdist]

abbrev curvatureDecompositionMonomialFib (x : M) (tw : ℝ) (σ : Equiv.Perm (Fin 4))
    (p q : TangentSpace I x) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
  curvatureActionMonomialCLM (I := I) (M := M) x tw σ p q

abbrev curvatureDecompositionKernelFib (x : M) (tw : ℝ)
    (σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin 4)) (p q : TangentSpace I x) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
  curvatureActionKernelCLM (I := I) (M := M) x tw σ₁ σ₂ σ₃ σ₄ p q

abbrev curvatureDecompositionMonomialFibFixedFrame
    (W : Π b : M, Tensor0SSpace 2 I b) (σ : Equiv.Perm (Fin 4))
    (B : Fin (Module.finrank ℝ E) → Π b : M, TangentSpace I b) (x : M) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
  curvatureActionMonomialFrameTrace (I := I) (M := M) W σ B x

abbrev curvatureDecompositionMonomialBiContrFib (g₁ : SmoothRiemannianMetric I M)
    (W : Π b : M, Tensor0SSpace 2 I b) (σ : Equiv.Perm (Fin 4)) (x : M) :
    Tensor0SSpace 4 I x →L[ℝ] Tensor0SSpace 2 I x :=
  curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x

abbrev curvatureDecompositionMonomialCoeffField (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σ : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 4 2 :=
  curvatureActionMonomialCoeffField (I := I) (M := M) g₀ g₁ W hW σ

abbrev curvatureDecompositionKernelCoeffField (g₀ g₁ : SmoothRiemannianMetric I M)
    (W : Π b : M, Tensor0SSpace 2 I b)
    (hW : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) b (W b)))
    (σ₁ σ₂ σ₃ σ₄ : Equiv.Perm (Fin 4)) : SmoothCcTensor g₀ 4 2 :=
  curvatureActionKernelCoeffField (I := I) (M := M) g₀ g₁ W hW σ₁ σ₂ σ₃ σ₄

end FrameSum

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Calculus/SecondGradient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Curvature/DecompositionMonomialBounds.lean ======
section


open DifferentialGeometry.TensorMetric (coframeS coframeS_apply fiberNormSqComponent
  fiberNormSqSummand fiberNormSqSummand_eq_component_sq riemannianFiberNormSq)

open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory
open scoped Manifold Topology ContDiff BigOperators

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Analysis.Laplacian
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private lemma sum_fun_fin_four_eval_zero_one {n : ℕ} (F : Fin n → Fin n → ℝ) :
    ∑ K : Fin 4 → Fin n, F (K 0) (K 1) =
      ((n : ℝ) ^ 2) * ∑ k : Fin n, ∑ l : Fin n, F k l := by
  classical
  have h1 : ∑ p : Fin n × (Fin 3 → Fin n), F p.1 (p.2 0) =
      ∑ K : Fin 4 → Fin n, F (K 0) (K 1) :=
    Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 4 => Fin n))
      (fun p => F p.1 (p.2 0)) (fun K => F (K 0) (K 1)) (fun p => rfl)
  rw [← h1, Fintype.sum_prod_type]
  have h2 : ∀ k : Fin n, ∑ f : Fin 3 → Fin n, F k (f 0) =
      ((n : ℝ) ^ 2) * ∑ l : Fin n, F k l := by
    intro k
    have h3 : ∑ q : Fin n × (Fin 2 → Fin n), F k q.1 =
        ∑ f : Fin 3 → Fin n, F k (f 0) :=
      Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin 3 => Fin n))
        (fun q => F k q.1) (fun f => F k (f 0)) (fun q => rfl)
    rw [← h3, Fintype.sum_prod_type]
    have h4 : ∀ l : Fin n, ∑ _r : Fin 2 → Fin n, F k l = ((n : ℝ) ^ 2) * F k l := by
      intro l
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun l _ => h4 l), ← Finset.mul_sum]
  rw [Finset.sum_congr rfl (fun k _ => h2 k), ← Finset.mul_sum]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_right_sum (g : SmoothRiemannianMetric I M) (x : M)
    (u : TangentSpace I x) {d : ℕ} (c : Fin d → ℝ) (v : Fin d → TangentSpace I x) :
    g.inner x u (∑ b, c b • v b) = ∑ b, c b * g.inner x u (v b) := by
  rw [map_sum]
  exact Finset.sum_congr rfl (fun b _ => by rw [map_smul, smul_eq_mul])

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_left_sum (g : SmoothRiemannianMetric I M) (x : M)
    {d : ℕ} (c : Fin d → ℝ) (v : Fin d → TangentSpace I x) (u : TangentSpace I x) :
    g.inner x (∑ a, c a • v a) u = ∑ a, c a * g.inner x (v a) u := by
  have h1 : g.inner x (∑ a, c a • v a) = ∑ a, c a • g.inner x (v a) := by
    rw [map_sum]
    exact Finset.sum_congr rfl (fun a _ => by rw [map_smul])
  rw [h1, sum_apply]
  exact Finset.sum_congr rfl (fun a _ => by
    rw [smul_apply, smul_eq_mul])

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma metric_inner_orthonormal_pair (g₁ : SmoothRiemannianMetric I M) (x : M)
    {d : ℕ} (B : Fin d → TangentSpace I x)
    (hB : ∀ a b, g₁.inner x (B a) (B b) = if a = b then (1 : ℝ) else 0)
    (c c' : Fin d → ℝ) :
    g₁.inner x (∑ a, c a • B a) (∑ b, c' b • B b) = ∑ a, c a * c' a := by
  rw [metric_inner_left_sum (I := I) (M := M) g₁ x c B]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [metric_inner_right_sum (I := I) (M := M) g₁ x (B a) c' B]
  congr 1
  rw [Finset.sum_congr rfl (fun b _ => by rw [hB a b, mul_ite, mul_one, mul_zero])]
  rw [Finset.sum_ite_eq]
  exact ite_eq_left (Finset.mem_univ a)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma sum_sq_component_le_of_orthonormal
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {δ : ℝ} (h1mδ : (0 : ℝ) < 1 - δ)
    (hcomp : ∀ u : TangentSpace I x,
      (1 - δ) * g₀.inner x u u ≤ g₁.inner x u u)
    {n : ℕ} (e : Fin n → TangentSpace I x)
    (hpars : ∀ v : TangentSpace I x, ∑ i, g₀.inner x (e i) v ^ 2 = g₀.inner x v v)
    {d : ℕ} (B : Fin d → TangentSpace I x)
    (hB : ∀ a b, g₁.inner x (B a) (B b) = if a = b then (1 : ℝ) else 0)
    (c : Fin d → ℝ) :
    ∑ k, (∑ a, c a * g₀.inner x (e k) (B a)) ^ 2 ≤
      (1 / (1 - δ)) * ∑ a, (c a) ^ 2 := by
  have h1 : ∀ k, (∑ a, c a * g₀.inner x (e k) (B a)) =
      g₀.inner x (e k) (∑ a, c a • B a) := by
    intro k
    rw [metric_inner_right_sum (I := I) (M := M) g₀ x (e k) c B]
  rw [Finset.sum_congr rfl (fun k _ => by rw [h1 k])]
  rw [hpars (∑ a, c a • B a)]
  have h2 := hcomp (∑ a, c a • B a)
  rw [metric_inner_orthonormal_pair (I := I) (M := M) g₁ x B hB c c] at h2
  have h3 : ∀ a, c a * c a = (c a) ^ 2 := fun a => (sq (c a)).symm
  rw [Finset.sum_congr rfl (fun a _ => h3 a)] at h2
  have h4 : g₀.inner x (∑ a, c a • B a) (∑ a, c a • B a) * (1 - δ) ≤
      ∑ a, (c a) ^ 2 := by nlinarith [h2]
  calc g₀.inner x (∑ a, c a • B a) (∑ a, c a • B a)
      ≤ (∑ a, (c a) ^ 2) / (1 - δ) := (le_div_iff₀ h1mδ).mpr h4
    _ = (1 / (1 - δ)) * ∑ a, (c a) ^ 2 := by ring

private lemma div_pow_div_arith {t : ℝ} (ht : t ≠ 0) (u : ℝ) :
    (u / t) ^ 2 / t = u ^ 2 / t ^ 3 := by
  field_simp

private lemma one_div_mul_pow_arith {t : ℝ} (ht : t ≠ 0) (D u : ℝ) :
    (1 / t) * (D * (u / t ^ 3)) = D * (u / t ^ 4) := by
  field_simp

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma weight_row_g0norm_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) {δ δW : ℝ}
    (h1mδ : (0 : ℝ) < 1 - δ) (hδW0 : 0 ≤ δW)
    (hcomp : ∀ u : TangentSpace I x,
      (1 - δ) * g₀.inner x u u ≤ g₁.inner x u u)
    {d : ℕ} (B : Fin d → TangentSpace I x)
    (hB : ∀ a b, g₁.inner x (B a) (B b) = if a = b then (1 : ℝ) else 0)
    (hB0 : ∀ a, g₀.inner x (B a) (B a) ≤ 1 / (1 - δ))
    (Wx : Tensor0SSpace 2 I x)
    (hWx : ∀ v w : TangentSpace I x,
      |Tensor0SSpace.eval Wx ![v, w]| ≤
        δW * Real.sqrt (g₀.inner x v v) * Real.sqrt (g₀.inner x w w))
    (a : Fin d) :
    g₀.inner x
        (∑ b, Tensor0SSpace.eval Wx ![B a, B b] • B b)
        (∑ b, Tensor0SSpace.eval Wx ![B a, B b] • B b) ≤
      δW ^ 2 / (1 - δ) ^ 3 := by
  classical
  set c : Fin d → ℝ :=
    fun b => Tensor0SSpace.eval Wx ![B a, B b] with hc_def
  set w : TangentSpace I x := ∑ b, c b • B b with hw_def
  set X : ℝ := g₁.inner x w w with hX_def
  have hX_sum : X = ∑ b, c b * c b := by
    rw [hX_def, hw_def]
    exact metric_inner_orthonormal_pair (I := I) (M := M) g₁ x B hB c c
  have hX0 : 0 ≤ X := by
    rw [hX_sum]
    exact Finset.sum_nonneg (fun b _ => mul_self_nonneg _)
  have hupd : ∀ z : TangentSpace I x, (![B a, z] : Fin 2 → TangentSpace I x) =
      Function.update ![B a, B a] 1 z := by
    intro z
    funext i
    fin_cases i <;> simp [Function.update]
  have hWaw : Tensor0SSpace.eval Wx ![B a, w] = X := by
    rw [hupd w, hw_def]
    have hms : Tensor0SSpace.eval Wx
        (Function.update ![B a, B a] 1 (∑ b, c b • B b)) =
        ∑ b, Tensor0SSpace.eval Wx
          (Function.update ![B a, B a] 1 (c b • B b)) :=
      Wx.toMultilinearMap.map_update_sum Finset.univ (1 : Fin 2)
        (fun b => c b • B b) ![B a, B a]
    rw [hms]
    have hterm : ∀ b : Fin d,
      Tensor0SSpace.eval Wx
            (Function.update ![B a, B a] 1 (c b • B b)) =
          c b * c b := by
      intro b
      have hcb : Wx ![B a, B b] = c b := by
        change Tensor0SSpace.eval Wx ![B a, B b] = c b
        exact (congrFun hc_def b).symm
      change Wx (Function.update ![B a, B a] 1 (c b • B b)) = c b * c b
      rw [Tensor0SSpace.map_update_smul Wx ![B a, B a]
        (1 : Fin 2) (c b) (B b), ← hupd (B b),
        smul_eq_mul, hcb]
    rw [Finset.sum_congr rfl (fun b _ => hterm b), ← hX_sum]
  have hg0w : g₀.inner x w w ≤ X / (1 - δ) := by
    have h1 := hcomp w
    rw [← hX_def] at h1
    rw [le_div_iff₀ h1mδ]
    nlinarith [h1]
  have hkey : X ≤ (δW / (1 - δ)) * Real.sqrt X := by
    have h1 : |Tensor0SSpace.eval Wx ![B a, w]| ≤
        δW * Real.sqrt (g₀.inner x (B a) (B a)) * Real.sqrt (g₀.inner x w w) :=
      hWx (B a) w
    rw [hWaw, abs_of_nonneg hX0] at h1
    have h2 : Real.sqrt (g₀.inner x (B a) (B a)) ≤ Real.sqrt (1 / (1 - δ)) :=
      Real.sqrt_le_sqrt (hB0 a)
    have h3 : Real.sqrt (g₀.inner x w w) ≤ Real.sqrt (X * (1 / (1 - δ))) := by
      refine Real.sqrt_le_sqrt ?_
      rw [mul_one_div]
      exact hg0w
    have h4 : Real.sqrt (X * (1 / (1 - δ))) =
        Real.sqrt X * Real.sqrt (1 / (1 - δ)) := Real.sqrt_mul hX0 _
    have h1mδ_inv_nonneg : (0 : ℝ) ≤ 1 / (1 - δ) := by positivity
    have h5 : X ≤ δW * Real.sqrt (1 / (1 - δ)) *
        (Real.sqrt X * Real.sqrt (1 / (1 - δ))) := by
      calc X ≤ δW * Real.sqrt (g₀.inner x (B a) (B a)) * Real.sqrt (g₀.inner x w w) := h1
        _ ≤ δW * Real.sqrt (1 / (1 - δ)) * Real.sqrt (g₀.inner x w w) := by
            have h6 := mul_le_mul_of_nonneg_left h2 hδW0
            exact mul_le_mul_of_nonneg_right h6 (Real.sqrt_nonneg _)
        _ ≤ δW * Real.sqrt (1 / (1 - δ)) *
            (Real.sqrt X * Real.sqrt (1 / (1 - δ))) := by
            rw [← h4]
            exact mul_le_mul_of_nonneg_left h3
              (mul_nonneg hδW0 (Real.sqrt_nonneg _))
    calc X ≤ δW * Real.sqrt (1 / (1 - δ)) *
          (Real.sqrt X * Real.sqrt (1 / (1 - δ))) := h5
      _ = δW * (Real.sqrt (1 / (1 - δ)) * Real.sqrt (1 / (1 - δ))) * Real.sqrt X := by
          ring
      _ = δW * (1 / (1 - δ)) * Real.sqrt X := by
          rw [Real.mul_self_sqrt h1mδ_inv_nonneg]
      _ = (δW / (1 - δ)) * Real.sqrt X := by ring
  have hXle : X ≤ (δW / (1 - δ)) ^ 2 := by
    have hc_nn : (0 : ℝ) ≤ δW / (1 - δ) := div_nonneg hδW0 (le_of_lt h1mδ)
    nlinarith [hkey, Real.sq_sqrt hX0, Real.sqrt_nonneg X,
      sq_nonneg (Real.sqrt X - δW / (1 - δ))]
  calc g₀.inner x w w ≤ X / (1 - δ) := hg0w
    _ ≤ (δW / (1 - δ)) ^ 2 / (1 - δ) := by gcongr
    _ = δW ^ 2 / (1 - δ) ^ 3 := div_pow_div_arith (ne_of_gt h1mδ) δW

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_curvatureActionMonomialTrace_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ : ℝ} (hδ1 : δ < 1)
    (hδP : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ P) δ)
    (W : Π b : M, Tensor0SSpace 2 I b) {δW : ℝ} (hδW0 : 0 ≤ δW)
    (hW : ∀ (y : M) (v w : TangentSpace I y),
      |Tensor0SSpace.eval (W y) ![v, w]| ≤
        δW * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w))
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x)) ≤
      (deTurckTermFibreConst (Module.finrank ℝ E) * (δW / (1 - δ) ^ 2)) ^ 2 := by
  classical
  have h1mδ : (0 : ℝ) < 1 - δ := by linarith
  obtain ⟨n, e, hn, horth, hpars, hriemannianFiberNormSq⟩ :=
    exists_orthonormal_frame_riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
  have hnE : n = Module.finrank ℝ E := hn
  subst hnE
  have hcomp : ∀ u : TangentSpace I x,
      (1 - δ) * g₀.inner x u u ≤ g₁.inner x u u := by
    intro u
    have h := hδP x u u
    have huu : 0 ≤ g₀.inner x u u := metric_inner_self_nonneg (I := I) (M := M) g₀ x u
    have heq : δ * Real.sqrt (g₀.inner x u u) * Real.sqrt (g₀.inner x u u) =
        δ * g₀.inner x u u := by
      rw [mul_assoc, Real.mul_self_sqrt huu]
    rw [heq] at h
    have hlb := (abs_le.mp h).1
    have hti := htie x u u
    nlinarith [hlb, hti]
  have hBackground1 : ∀ a b : Fin (Module.finrank ℝ E),
      g₁.inner x (smoothOrthoFrame (I := I) g₁ x a x)
        (smoothOrthoFrame (I := I) g₁ x b x) = if a = b then (1 : ℝ) else 0 :=
    fun a b => smoothOrthoFrame_orthonormal_at_center (I := I) g₁ x a b
  have hB0 : ∀ a : Fin (Module.finrank ℝ E),
      g₀.inner x (smoothOrthoFrame (I := I) g₁ x a x)
        (smoothOrthoFrame (I := I) g₁ x a x) ≤ 1 / (1 - δ) := by
    intro a
    have h1 := hcomp (smoothOrthoFrame (I := I) g₁ x a x)
    have h2 : g₁.inner x (smoothOrthoFrame (I := I) g₁ x a x)
        (smoothOrthoFrame (I := I) g₁ x a x) = 1 := by
      rw [hBackground1 a a]
      simp
    have h0 : 0 ≤ g₀.inner x (smoothOrthoFrame (I := I) g₁ x a x)
        (smoothOrthoFrame (I := I) g₁ x a x) :=
      metric_inner_self_nonneg (I := I) (M := M) g₀ x _
    rw [le_div_iff₀ h1mδ]
    nlinarith [h1, h2]
  set Wm : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun a b => Tensor0SSpace.eval (W x)
      ![smoothOrthoFrame (I := I) g₁ x a x,
        smoothOrthoFrame (I := I) g₁ x b x] with hWm_def
  set A : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k a => g₀.inner x (e k) (smoothOrthoFrame (I := I) g₁ x a x) with hA_def
  set V : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) → ℝ :=
    fun k l => ∑ a, ∑ b, Wm a b * (A k a * A l b) with hV_def
  have hcomp_eq : ∀ (K : Fin 4 → Fin (Module.finrank ℝ E))
      (J : Fin 2 → Fin (Module.finrank ℝ E)),
      fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            TensorRSSpace.ofCLM
              (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
          (Module.finrank ℝ E) e K J =
        V (K (σ.symm 0)) (K (σ.symm 1)) *
          ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
            (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
    intro K J
    have hcomp_eval : fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
        (Module.finrank ℝ E) e K J =
        Tensor0SSpace.eval
          ((curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x)
            (coframeS (I := I) (M := M) g₀ x 4 e K))
          (fun i => e (J i)) := by
      unfold fiberNormSqComponent coframeS
      rfl
    rw [hcomp_eval]
    rw [show curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x =
        curvatureActionMonomialFrameTrace (I := I) (M := M) W σ
          (smoothOrthoFrame (I := I) g₁ x) x from rfl]
    rw [curvatureDecompositionMonomialFibFixedFrame_eval]
    have hterm : ∀ a b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval
            (coframeS (I := I) (M := M) g₀ x 4 e K)
            (fun i => (Fin.cons (smoothOrthoFrame (I := I) g₁ x a x)
              (Fin.cons (smoothOrthoFrame (I := I) g₁ x b x)
                (fun i => e (J i))) : Fin 4 → TangentSpace I x) (σ i)) =
          (A (K (σ.symm 0)) a * A (K (σ.symm 1)) b) *
            ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
              (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
      intro a b
      set tup : Fin 4 → TangentSpace I x :=
        (Fin.cons (smoothOrthoFrame (I := I) g₁ x a x)
          (Fin.cons (smoothOrthoFrame (I := I) g₁ x b x)
            (fun i => e (J i))) : Fin 4 → TangentSpace I x) with htup_def
      have step1 : Tensor0SSpace.eval
          (coframeS (I := I) (M := M) g₀ x 4 e K) (fun i => tup (σ i)) =
          ∏ k : Fin 4, g₀.inner x (e (K k)) (tup (σ k)) :=
        coframeS_apply (I := I) (M := M) g₀ x 4 e K
          (fun i => tup (σ i))
      set f : Fin 4 → ℝ :=
        fun j => g₀.inner x (e (K (σ.symm j))) (tup j) with hf_def
      have step2 : (∏ k : Fin 4, g₀.inner x (e (K k)) (tup (σ k))) =
          ∏ i : Fin 4, f (σ i) :=
        Finset.prod_congr rfl (fun k _ => by
          simp only [hf_def, Equiv.symm_apply_apply])
      have step3 : (∏ i : Fin 4, f (σ i)) = ∏ j : Fin 4, f j := Equiv.prod_comp σ f
      have step4 : (∏ j : Fin 4, f j) = f 0 * f 1 * f 2 * f 3 := Fin.prod_univ_four f
      have hf0 : f 0 = A (K (σ.symm 0)) a := by
        simp only [hf_def]
        rfl
      have hf1 : f 1 = A (K (σ.symm 1)) b := by
        simp only [hf_def]
        rfl
      have hf2 : f 2 = if K (σ.symm 2) = J 0 then (1 : ℝ) else 0 := by
        simp only [hf_def]
        rw [show tup 2 = e (J 0) from rfl]
        exact horth (K (σ.symm 2)) (J 0)
      have hf3 : f 3 = if K (σ.symm 3) = J 1 then (1 : ℝ) else 0 := by
        simp only [hf_def]
        rw [show tup 3 = e (J 1) from rfl]
        exact horth (K (σ.symm 3)) (J 1)
      rw [step1, step2, step3, step4, hf0, hf1, hf2, hf3]
      ring
    have hsum_split : (∑ a : Fin (Module.finrank ℝ E), ∑ b : Fin (Module.finrank ℝ E),
        Tensor0SSpace.eval (W x)
            ![smoothOrthoFrame (I := I) g₁ x a x,
              smoothOrthoFrame (I := I) g₁ x b x] *
          Tensor0SSpace.eval
            (coframeS (I := I) (M := M) g₀ x 4 e K)
            (fun i => (Fin.cons (smoothOrthoFrame (I := I) g₁ x a x)
              (Fin.cons (smoothOrthoFrame (I := I) g₁ x b x)
                (fun i => e (J i))) : Fin 4 → TangentSpace I x) (σ i))) =
        V (K (σ.symm 0)) (K (σ.symm 1)) *
          ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
            (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
      have hper : ∀ a b : Fin (Module.finrank ℝ E),
          Tensor0SSpace.eval (W x)
              ![smoothOrthoFrame (I := I) g₁ x a x,
                smoothOrthoFrame (I := I) g₁ x b x] *
            Tensor0SSpace.eval
              (coframeS (I := I) (M := M) g₀ x 4 e K)
              (fun i => (Fin.cons (smoothOrthoFrame (I := I) g₁ x a x)
                (Fin.cons (smoothOrthoFrame (I := I) g₁ x b x)
                  (fun i => e (J i))) : Fin 4 → TangentSpace I x) (σ i)) =
          (Wm a b * (A (K (σ.symm 0)) a * A (K (σ.symm 1)) b)) *
            ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
              (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
        intro a b
        rw [hterm a b]
        rw [show Tensor0SSpace.eval (W x)
            ![smoothOrthoFrame (I := I) g₁ x a x,
              smoothOrthoFrame (I := I) g₁ x b x] = Wm a b from rfl]
        ring
      rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl
        (fun b _ => hper a b))]
      rw [show V (K (σ.symm 0)) (K (σ.symm 1)) =
          ∑ a, ∑ b, Wm a b * (A (K (σ.symm 0)) a * A (K (σ.symm 1)) b) from rfl]
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl (fun a _ => by rw [Finset.sum_mul])
    exact hsum_split
  have hJcollapse : ∀ K : Fin 4 → Fin (Module.finrank ℝ E),
      ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
        (fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            TensorRSSpace.ofCLM
              (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
          (Module.finrank ℝ E) e K J) ^ 2 =
        (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 := by
    intro K
    have h1 : ∀ J : Fin 2 → Fin (Module.finrank ℝ E),
        (fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            TensorRSSpace.ofCLM
              (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
          (Module.finrank ℝ E) e K J) ^ 2 =
        (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 *
          ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
            (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) := by
      intro J
      rw [hcomp_eq K J]
      by_cases h2 : K (σ.symm 2) = J 0 <;> by_cases h3 : K (σ.symm 3) = J 1 <;>
        simp [h2, h3]
    rw [Finset.sum_congr rfl (fun J _ => h1 J), ← Finset.mul_sum]
    have hcount : ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
        ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
          (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) = 1 := by
      have h4 : ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
          ((if K (σ.symm 2) = J 0 then (1 : ℝ) else 0) *
            (if K (σ.symm 3) = J 1 then (1 : ℝ) else 0)) =
          ∑ p : Fin (Module.finrank ℝ E) × Fin (Module.finrank ℝ E),
            ((if K (σ.symm 2) = p.1 then (1 : ℝ) else 0) *
              (if K (σ.symm 3) = p.2 then (1 : ℝ) else 0)) :=
        Fintype.sum_equiv (piFinTwoEquiv (fun _ : Fin 2 => Fin (Module.finrank ℝ E)))
          _ _ (fun J => rfl)
      rw [h4, Fintype.sum_prod_type]
      have h5 : ∀ j0 : Fin (Module.finrank ℝ E),
          (∑ j1 : Fin (Module.finrank ℝ E),
            (if K (σ.symm 2) = j0 then (1 : ℝ) else 0) *
              (if K (σ.symm 3) = j1 then (1 : ℝ) else 0)) =
          (if K (σ.symm 2) = j0 then (1 : ℝ) else 0) := by
        intro j0
        rw [← Finset.mul_sum, Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ _), mul_one]
      rw [Finset.sum_congr rfl (fun j0 _ => h5 j0), Finset.sum_ite_eq,
        ite_eq_left (Finset.mem_univ _)]
    rw [hcount, mul_one]
  have hKcollapse : ∑ K : Fin 4 → Fin (Module.finrank ℝ E),
      (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 =
      ((Module.finrank ℝ E : ℝ) ^ 2) * ∑ k, ∑ l, (V k l) ^ 2 := by
    have h1 : ∑ K : Fin 4 → Fin (Module.finrank ℝ E),
        (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 =
        ∑ K : Fin 4 → Fin (Module.finrank ℝ E), (V (K 0) (K 1)) ^ 2 :=
      Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl (Fin (Module.finrank ℝ E))))
        (fun K => (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2)
        (fun K => (V (K 0) (K 1)) ^ 2) (fun K => rfl)
    rw [h1]
    exact sum_fun_fin_four_eval_zero_one (fun k l => (V k l) ^ 2)
  have hVsum : ∑ k, ∑ l, (V k l) ^ 2 ≤
      (Module.finrank ℝ E : ℝ) * (δW ^ 2 / (1 - δ) ^ 4) := by
    have hq_eq : ∀ (a l : Fin (Module.finrank ℝ E)),
        (∑ b, Wm a b * A l b) =
          g₀.inner x (e l) (∑ b, Wm a b • smoothOrthoFrame (I := I) g₁ x b x) := by
      intro a l
      rw [metric_inner_right_sum (I := I) (M := M) g₀ x (e l) (Wm a)
        (fun b => smoothOrthoFrame (I := I) g₁ x b x)]
    have hV_swap : ∀ k l, V k l = ∑ a, (∑ b, Wm a b * A l b) * A k a := by
      intro k l
      rw [show V k l = ∑ a, ∑ b, Wm a b * (A k a * A l b) from rfl]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => ?_)
      ring
    have hcol : ∀ l : Fin (Module.finrank ℝ E),
        ∑ k, (V k l) ^ 2 ≤ (1 / (1 - δ)) * ∑ a, (∑ b, Wm a b * A l b) ^ 2 := by
      intro l
      rw [Finset.sum_congr rfl (fun k _ => by rw [hV_swap k l])]
      exact sum_sq_component_le_of_orthonormal (I := I) (M := M) g₀ g₁ x h1mδ hcomp
        e hpars (fun a => smoothOrthoFrame (I := I) g₁ x a x) hBackground1
        (fun a => ∑ b, Wm a b * A l b)
    have hrow_col : ∀ a : Fin (Module.finrank ℝ E),
        ∑ l, (∑ b, Wm a b * A l b) ^ 2 ≤ δW ^ 2 / (1 - δ) ^ 3 := by
      intro a
      rw [Finset.sum_congr rfl (fun l _ => by rw [hq_eq a l])]
      rw [hpars (∑ b, Wm a b • smoothOrthoFrame (I := I) g₁ x b x)]
      exact weight_row_g0norm_le (I := I) (M := M) g₀ g₁ x h1mδ hδW0 hcomp
        (fun a => smoothOrthoFrame (I := I) g₁ x a x) hBackground1 hB0 (W x) (hW x) a
    calc ∑ k, ∑ l, (V k l) ^ 2 = ∑ l, ∑ k, (V k l) ^ 2 := Finset.sum_comm
      _ ≤ ∑ l : Fin (Module.finrank ℝ E),
            (1 / (1 - δ)) * ∑ a, (∑ b, Wm a b * A l b) ^ 2 :=
          Finset.sum_le_sum (fun l _ => hcol l)
      _ = (1 / (1 - δ)) * ∑ a, ∑ l, (∑ b, Wm a b * A l b) ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ ≤ (1 / (1 - δ)) * ∑ _a : Fin (Module.finrank ℝ E), δW ^ 2 / (1 - δ) ^ 3 := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum (fun a _ => hrow_col a)
      _ = (Module.finrank ℝ E : ℝ) * (δW ^ 2 / (1 - δ) ^ 4) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          exact one_div_mul_pow_arith (ne_of_gt h1mδ) _ _
  have hriemannianFiberNormSq_eq := hriemannianFiberNormSq
    (show TensorRSSpace 4 2 I x from
      TensorRSSpace.ofCLM
        (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
  rw [hriemannianFiberNormSq_eq]
  have hsummand : ∀ (K : Fin 4 → Fin (Module.finrank ℝ E))
      (J : Fin 2 → Fin (Module.finrank ℝ E)),
      fiberNormSqSummand (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
        (Module.finrank ℝ E) e K J =
      (fiberNormSqComponent (I := I) (M := M) g₀ x 4 2
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
        (Module.finrank ℝ E) e K J) ^ 2 :=
    fun K J => fiberNormSqSummand_eq_component_sq (I := I) (M := M) g₀ x 4 2 _ _ e K J
  calc ∑ K : Fin 4 → Fin (Module.finrank ℝ E),
        ∑ J : Fin 2 → Fin (Module.finrank ℝ E),
        fiberNormSqSummand (I := I) (M := M) g₀ x 4 2
          (show TensorRSSpace 4 2 I x from
            TensorRSSpace.ofCLM
              (curvatureActionMonomialTrace (I := I) (M := M) g₁ W σ x))
          (Module.finrank ℝ E) e K J
      = ∑ K : Fin 4 → Fin (Module.finrank ℝ E),
          (V (K (σ.symm 0)) (K (σ.symm 1))) ^ 2 := by
        refine Finset.sum_congr rfl (fun K _ => ?_)
        rw [Finset.sum_congr rfl (fun J _ => hsummand K J)]
        exact hJcollapse K
    _ = ((Module.finrank ℝ E : ℝ) ^ 2) * ∑ k, ∑ l, (V k l) ^ 2 := hKcollapse
    _ ≤ ((Module.finrank ℝ E : ℝ) ^ 2) *
          ((Module.finrank ℝ E : ℝ) * (δW ^ 2 / (1 - δ) ^ 4)) := by
        refine mul_le_mul_of_nonneg_left hVsum (by positivity)
    _ = (deTurckTermFibreConst (Module.finrank ℝ E) * (δW / (1 - δ) ^ 2)) ^ 2 := by
        rw [mul_pow, sq_de_turck_term_fibre_const, div_pow]
        ring

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem riemannianFiberNormSq_curvatureDecompositionMonomialBiContrFib_le
    (g₀ g₁ : SmoothRiemannianMetric I M) (P : SmoothCcTensor g₀ 0 2)
    (htie : ∀ (y : M) (v w : TangentSpace I y),
      g₁.inner y v w = g₀.inner y v w + ccTensorBilinSymm (I := I) g₀ P y v w)
    {δ : ℝ} (hδ1 : δ < 1)
    (hδP : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ P) δ)
    (W : Π b : M, Tensor0SSpace 2 I b) {δW : ℝ} (hδW0 : 0 ≤ δW)
    (hW : ∀ (y : M) (v w : TangentSpace I y),
      |Tensor0SSpace.eval (W y) ![v, w]| ≤
        δW * Real.sqrt (g₀.inner y v v) * Real.sqrt (g₀.inner y w w))
    (σ : Equiv.Perm (Fin 4)) (x : M) :
    riemannianFiberNormSq (I := I) (M := M) g₀ 4 2 x
        (show TensorRSSpace 4 2 I x from
          TensorRSSpace.ofCLM
            (curvatureDecompositionMonomialBiContrFib (I := I) (M := M) g₁ W σ x)) ≤
      (deTurckTermFibreConst (Module.finrank ℝ E) * (δW / (1 - δ) ^ 2)) ^ 2 := by
  simpa only [curvatureDecompositionMonomialBiContrFib] using
    riemannianFiberNormSq_curvatureActionMonomialTrace_le
      (I := I) (M := M) g₀ g₁ P htie hδ1 hδP W hδW0 hW σ x

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Curvature/DecompositionMonomialBounds.lean ======
