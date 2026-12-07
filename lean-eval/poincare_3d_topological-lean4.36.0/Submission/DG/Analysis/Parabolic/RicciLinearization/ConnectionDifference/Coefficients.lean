-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/PathLinearization.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/FibreOperators.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/LichnerowiczVelocity.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/CoefficientFields.lean, DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Coefficients.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.Deriv.Slope
import Submission.DG.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.ConnectionDifference.JetTower
import Submission.DG.Analysis.Sobolev.TensorHilbert.MetricPerturbation.InverseCometricMultiplier
import Submission.DG.Geometry.Operator.Gradient.MetricSharpSmoothness
import Submission.DG.Geometry.Curvature.CurvatureOperator.Sections
import Submission.DG.Analysis.Parabolic.RicciLinearization.CovariantJetDecomposition.CoefficientFields
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ReindexingTermDecomposition
import Submission.DG.Geometry.Metric.DeTurck.ConnectionDifference.Identities
import Submission.DG.Tensor.Multilinear.Bundle.ModelProduct

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/PathLinearization.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section NormedLinearizedKoszulCovector

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def ccTensorRetagMetric (g' : SmoothRiemannianMetric I M) {g : SmoothRiemannianMetric I M}
    (S : SmoothCcTensor g 0 2) : SmoothCcTensor g' 0 2 :=
  { toSection := S.toSection
    hasCompactSupport := S.hasCompactSupport }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma ccTensorBilin_ccTensorRetagMetric (g' : SmoothRiemannianMetric I M)
    {g : SmoothRiemannianMetric I M} (S : SmoothCcTensor g 0 2) (b : M)
    (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g' (ccTensorRetagMetric (I := I) g' S) b u w =
      smoothCcTensorBilinForm (I := I) g S b u w := rfl

def linearizedKoszulCovec (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (x : M) (u ζ : TangentSpace I x) : TangentSpace I x →ₗ[ℝ] ℝ :=
  (1 / 2 : ℝ) •
    (((unitModel (I := I) (M := M) g' 3
          (covGrad (I := I) (M := M) g' 0 2 S) x).toContinuousLinearMap ![ζ, u, 0] 2).toLinearMap
      + ((unitModel (I := I) (M := M) g' 3
          (covGrad (I := I) (M := M) g' 0 2 S) x).toContinuousLinearMap ![u, ζ, 0] 2).toLinearMap
      - ((unitModel (I := I) (M := M) g' 3
          (covGrad (I := I) (M := M) g' 0 2 S) x).toContinuousLinearMap ![0, ζ, u] 0).toLinearMap)

private lemma vec3_update_zero {F : Type*} (a b c z : F) :
    Function.update ![a, b, c] 0 z = ![z, b, c] := by
  funext k
  fin_cases k <;> simp [Function.update]

private lemma vec3_update_one {F : Type*} (a b c z : F) :
    Function.update ![a, b, c] 1 z = ![a, z, c] := by
  funext k
  fin_cases k <;> simp [Function.update]

private lemma vec3_update_two {F : Type*} (a b c z : F) :
    Function.update ![a, b, c] 2 z = ![a, b, z] := by
  funext k
  fin_cases k <;> simp [Function.update]

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma linearizedKoszulCovec_apply (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (x : M) (u ζ z : TangentSpace I x) :
    linearizedKoszulCovec (I := I) g' S x u ζ z =
      (1 / 2 : ℝ) *
        (unitModel (I := I) (M := M) g' 3 (covGrad (I := I) (M := M) g' 0 2 S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
              tangentSpaceModelContinuousLinearEquiv (I := I) x u,
              tangentSpaceModelContinuousLinearEquiv (I := I) x z]
          + unitModel (I := I) (M := M) g' 3 (covGrad (I := I) (M := M) g' 0 2 S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x u,
              tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
              tangentSpaceModelContinuousLinearEquiv (I := I) x z]
          - unitModel (I := I) (M := M) g' 3 (covGrad (I := I) (M := M) g' 0 2 S) x
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x z,
              tangentSpaceModelContinuousLinearEquiv (I := I) x ζ,
              tangentSpaceModelContinuousLinearEquiv (I := I) x u]) := by
  set G := unitModel (I := I) (M := M) g' 3 (covGrad (I := I) (M := M) g' 0 2 S) x with hG
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have h1 : ((G.toContinuousLinearMap ![e ζ, e u, 0] 2).toLinearMap) (e z) =
      G ![e ζ, e u, e z] := by
    change G (Function.update ![e ζ, e u, 0] 2 (e z)) = G ![e ζ, e u, e z]
    rw [vec3_update_two]
  have h2 : ((G.toContinuousLinearMap ![e u, e ζ, 0] 2).toLinearMap) (e z) =
      G ![e u, e ζ, e z] := by
    change G (Function.update ![e u, e ζ, 0] 2 (e z)) = G ![e u, e ζ, e z]
    rw [vec3_update_two]
  have h3 : ((G.toContinuousLinearMap ![0, e ζ, e u] 0).toLinearMap) (e z) =
      G ![e z, e ζ, e u] := by
    change G (Function.update ![0, e ζ, e u] 0 (e z)) = G ![e z, e ζ, e u]
    rw [vec3_update_zero]
  change ((1 / 2 : ℝ) •
      ((G.toContinuousLinearMap ![e ζ, e u, 0] 2).toLinearMap
        + (G.toContinuousLinearMap ![e u, e ζ, 0] 2).toLinearMap
        - (G.toContinuousLinearMap ![0, e ζ, e u] 0).toLinearMap)) (e z) = _
  rw [LinearMap.smul_apply, LinearMap.sub_apply, LinearMap.add_apply, h1, h2, h3]
  rw [smul_eq_mul]

end NormedLinearizedKoszulCovector

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma continuous_linearizedKoszulCovec_fst (g' : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g' 0 2) (x : M) (ζ z : TangentSpace I x) :
    Continuous (fun u : TangentSpace I x =>
      linearizedKoszulCovec (I := I) g' S x u ζ z) := by
  set G := unitModel (I := I) (M := M) g' 3 (covGrad (I := I) (M := M) g' 0 2 S) x with hG
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  have heq : (fun u : TangentSpace I x => linearizedKoszulCovec (I := I) g' S x u ζ z) =
      fun u : TangentSpace I x => (1 / 2 : ℝ) *
        ((G.toContinuousLinearMap ![e ζ, e ζ, e z] 1) (e u)
          + (G.toContinuousLinearMap ![e ζ, e ζ, e z] 0) (e u)
          - (G.toContinuousLinearMap ![e z, e ζ, e ζ] 2) (e u)) := by
    funext u
    rw [linearizedKoszulCovec_apply]
    have e1 : (G.toContinuousLinearMap ![e ζ, e ζ, e z] 1) (e u) = G ![e ζ, e u, e z] := by
      change G (Function.update ![e ζ, e ζ, e z] 1 (e u)) = _
      rw [vec3_update_one]
    have e2 : (G.toContinuousLinearMap ![e ζ, e ζ, e z] 0) (e u) = G ![e u, e ζ, e z] := by
      change G (Function.update ![e ζ, e ζ, e z] 0 (e u)) = _
      rw [vec3_update_zero]
    have e3 : (G.toContinuousLinearMap ![e z, e ζ, e ζ] 2) (e u) = G ![e z, e ζ, e u] := by
      change G (Function.update ![e z, e ζ, e ζ] 2 (e u)) = _
      rw [vec3_update_two]
    rw [← e1, ← e2, ← e3]
  rw [heq]
  exact continuous_const.mul
    ((((G.toContinuousLinearMap ![e ζ, e ζ, e z] 1).continuous.comp e.continuous).add
      ((G.toContinuousLinearMap ![e ζ, e ζ, e z] 0).continuous.comp e.continuous)).sub
      ((G.toContinuousLinearMap ![e z, e ζ, e ζ] 2).continuous.comp e.continuous))

def linearizedConnSharp (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (x : M) (u ζ : TangentSpace I x) : TangentSpace I x :=
  DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g' x
    (linearizedKoszulCovec (I := I) g' S x u ζ)

omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma inner_linearizedConnSharp (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (x : M) (u ζ z : TangentSpace I x) :
    g'.inner x (linearizedConnSharp (I := I) g' S x u ζ) z =
      linearizedKoszulCovec (I := I) g' S x u ζ z :=
  DifferentialGeometry.Geometry.Operator.inner_metricSharp (I := I) g' x
    (linearizedKoszulCovec (I := I) g' S x u ζ) z

def covDerivLinearizedConn (g' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g' 0 2)
    (X Y Z : Π b : M, TangentSpace I b) (x : M) : TangentSpace I x :=
  (LeviCivita (I := I) g').toFun
      (fun b : M => linearizedConnSharp (I := I) g' S b (Z b) (Y b)) x (X x)
    - linearizedConnSharp (I := I) g' S x (Z x)
        (covApply (LeviCivita (I := I) g') X Y x)
    - linearizedConnSharp (I := I) g' S x
        (covApply (LeviCivita (I := I) g') X Z x) (Y x)

section NormedRealizedVelocity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

variable (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)

def realizedVelocityCc
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ : ℝ) : SmoothCcTensor (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) 0 2 :=
  ccTensorRetagMetric (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
    (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))

end NormedRealizedVelocity

variable (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] in
lemma realizedVelocityCc_bilin
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s₀ : ℝ) (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u w =
      (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ).inner b u w
        - (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ').inner b u w := by
  have htrans : smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u w =
      smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) b u w :=
        rfl
  have hsub : ∀ (p q : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ (T - T') b p q =
        smoothCcTensorBilinForm (I := I) g₀ T b p q - smoothCcTensorBilinForm (I := I) g₀ T' b p
          q := by
    intro p q
    rw [ccTensorBilin_apply, ccTensorBilin_apply, ccTensorBilin_apply]
    have hmulti : (ccTensorMultilinear (I := I) g₀ (T - T') b : Tensor0SSpace 2 I b) =
        (ccTensorMultilinear (I := I) g₀ T b : Tensor0SSpace 2 I b)
          - (ccTensorMultilinear (I := I) g₀ T' b : Tensor0SSpace 2 I b) := by
      unfold ccTensorMultilinear
      rw [SmoothCcTensor.toSection_sub]
      rfl
    have hmodel : ccTensorModel (I := I) g₀ (T - T') b =
        ccTensorModel (I := I) g₀ T b - ccTensorModel (I := I) g₀ T' b := by
      unfold ccTensorModel
      rw [hmulti, Tensor0SSpace.toModel_sub]
    rw [hmodel, sub_apply]
  rw [htrans, smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ (T - T') b u w,
    tensorSectionRealizeMetric_inner, tensorSectionRealizeMetric_inner]
  simp only [ccTensorBilinSymm_apply]
  rw [hsub u w, hsub w u]
  ring

lemma one_mem_metricPerturbationPathDomain {δ δ' : ℝ} (hδ_lt : δ < 1) :
    (1 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
  change |1 - (1 : ℝ)| * δ' + |(1 : ℝ)| * δ < 1
  rw [sub_self, abs_zero, abs_one, zero_mul, one_mul, zero_add]
  exact hδ_lt

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
lemma metricPerturbationPath_inner_affine
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ s : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (b : M) (u w : TangentSpace I b) :
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner b u w =
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀).inner b u w
        + (s - s₀) *
          ((tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ).inner b u w
            - (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ').inner b u w) := by
  rw [metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hs,
    metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hs₀,
    ccTensorBilinSymm_convexPerturbation, ccTensorBilinSymm_convexPerturbation,
    tensorSectionRealizeMetric_inner, tensorSectionRealizeMetric_inner]
  ring

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma metricDiffCovDeriv_metricPerturbationPath_affine
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ s : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    metricDiffCovDeriv (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (fun b => X b) (fun b => Y b) (fun b => Z b) x =
      (s - s₀) *
        (metricDiffCovDeriv (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (fun b => X b) (fun b => Y b) (fun b => Z b) x
          - metricDiffCovDeriv (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ')
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (fun b => X b) (fun b => Y b) (fun b => Z b) x) := by
  classical
  set gsf := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s with hgsf
  set gs0 := metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀ with hgs0
  set gT := tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ with hgT
  set gT' := tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ' with hgT'
  set F0 : M → ℝ := fun b : M => gs0.inner b (Y b) (Z b) with hF0
  set FT : M → ℝ := fun b : M => gT.inner b (Y b) (Z b) with hFT
  set FT' : M → ℝ := fun b : M => gT'.inner b (Y b) (Z b) with hFT'
  have hd0 : MDifferentiableAt I 𝓘(ℝ) F0 x :=
    (contMDiff_g_inner_of_smooth_sections (I := I) (M := M) gs0 Y Z x).mdifferentiableAt
      (by simp)
  have hdT : MDifferentiableAt I 𝓘(ℝ) FT x :=
    (contMDiff_g_inner_of_smooth_sections (I := I) (M := M) gT Y Z x).mdifferentiableAt
      (by simp)
  have hdT' : MDifferentiableAt I 𝓘(ℝ) FT' x :=
    (contMDiff_g_inner_of_smooth_sections (I := I) (M := M) gT' Y Z x).mdifferentiableAt
      (by simp)
  have hdSub := hdT.sub hdT'
  have hdSmul := hdSub.const_smul (s - s₀)
  have hfun : (fun b : M => gsf.inner b (Y b) (Z b)) = F0 + (s - s₀) • (FT - FT') := by
    funext b
    have h := metricPerturbationPath_inner_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs b (Y b) (Z b)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hF0, hFT, hFT']
    exact h
  have hval : ∀ (p q : TangentSpace I x),
      gsf.inner x p q = gs0.inner x p q + (s - s₀) * (gT.inner x p q - gT'.inner x p q) :=
    fun p q => metricPerturbationPath_inner_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs x p q
  have hmfapp : directionalDeriv (I := I) (fun b : M => gsf.inner b (Y b) (Z b)) x (X x) =
      directionalDeriv (I := I) F0 x (X x)
        + (s - s₀) *
          (directionalDeriv (I := I) FT x (X x) - directionalDeriv (I := I) FT' x (X x)) := by
    simp only [directionalDeriv_eq]
    rw [hfun, mfderiv_add hd0 hdSmul, const_smul_mfderiv hdSub, mfderiv_sub hdT hdT']
    rfl
  simp only [metricDiffCovDeriv, metricCovDeriv]
  rw [show (fun b : M => gs0.inner b (Y b) (Z b)) = F0 from hF0.symm,
    show (fun b : M => gT.inner b (Y b) (Z b)) = FT from hFT.symm,
    show (fun b : M => gT'.inner b (Y b) (Z b)) = FT' from hFT'.symm]
  rw [hmfapp]
  rw [hval ((LeviCivita (I := I) gs0).toFun (fun b => Y b) x (X x)) (Z x),
    hval (Y x) ((LeviCivita (I := I) gs0).toFun (fun b => Z b) x (X x))]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma connectionDifference_metricPerturbationPath_inner_koszul
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ s : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    2 * (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner x
        (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x (Y x) (X x)) (Z x) =
      (s - s₀) *
        (2 * linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x (Y x) (X x) (Z x)) := by
  classical
  have hbil : ∀ (b : M) (u' w' : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u' w' =
        (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ).inner b u' w'
          - (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ').inner b u' w' :=
    fun b u' w' => realizedVelocityCc_bilin (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' s₀ b u' w'
  have hUM : ∀ (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      unitModel (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) 3
          (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) 0 2
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)) x
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (A x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (B x),
            tangentSpaceModelContinuousLinearEquiv (I := I) x (C x)] =
        metricDiffCovDeriv (I := I) (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (fun b => A b) (fun b => B b) (fun b => C b) x
          - metricDiffCovDeriv (I := I) (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ')
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (fun b => A b) (fun b => B b) (fun b => C b) x := by
    intro A B C
    have h := covGrad02_unitModel_eval_eq_metricDiffCovDeriv_sub (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      (tensorSectionRealizeMetric (I := I) g₀ T hδ_lt hδ)
      (tensorSectionRealizeMetric (I := I) g₀ T' hδ'_lt hδ')
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) hbil A B C x
    rw [unitModel,
      show unitTensor (I := I) (M := M) x = unitZeroSec (I := I) (M := M) x from rfl]
    rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x (A x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (B x),
        tangentSpaceModelContinuousLinearEquiv (I := I) x (C x)] : Fin 3 → E) =
      fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((![A x, B x, C x] : Fin 3 → TangentSpace I x) i) from by
          funext i
          fin_cases i <;> rfl]
    rw [Tensor0SSpace.toModel_apply_tangent]
    exact h
  have hkos := connectionDifference_koszul_metricDiff (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
    (X := fun b => X b) (Y := fun b => Y b) (Z := fun b => Z b) (x := x)
    X.mdifferentiableAt Y.mdifferentiableAt Z.mdifferentiableAt
  rw [hkos]
  rw [metricDiffCovDeriv_metricPerturbationPath_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs X Y Z x,
    metricDiffCovDeriv_metricPerturbationPath_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs Y X Z x,
    metricDiffCovDeriv_metricPerturbationPath_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ hs Z X Y x]
  rw [linearizedKoszulCovec_apply]
  rw [← hUM X Y Z, ← hUM Y X Z, ← hUM Z X Y]
  ring

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem connectionDifference_metricPerturbationPath_eq_smul_sharp
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ s : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (b : M) (u ζ : TangentSpace I b) :
    PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ =
      (s - s₀) •
        DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ) := by
  classical
  refine SmoothRiemannianMetric.eq_of_inner_eq (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (fun z => ?_)
  set Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) b ζ, smoothExtensionTangent_contMDiff (I := I) b ζ⟩
    with hXf
  set Yf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) b u, smoothExtensionTangent_contMDiff (I := I) b u⟩
    with hYf
  set Zf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) b z, smoothExtensionTangent_contMDiff (I := I) b z⟩
    with hZf
  have hXfb : (Xf b : TangentSpace I b) = ζ := smoothExtensionTangent_eq (I := I) b ζ
  have hYfb : (Yf b : TangentSpace I b) = u := smoothExtensionTangent_eq (I := I) b u
  have hZfb : (Zf b : TangentSpace I b) = z := smoothExtensionTangent_eq (I := I) b z
  have hkos := connectionDifference_metricPerturbationPath_inner_koszul (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    hs₀ hs Xf Yf Zf b
  rw [hXfb, hYfb, hZfb] at hkos
  have hR : (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner b
      ((s - s₀) •
        DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ)) z =
      (s - s₀) *
        linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ z := by
    rw [map_smul, smul_apply, smul_eq_mul]
    rw [DifferentialGeometry.Geometry.Operator.inner_metricSharp]
  rw [hR]
  linarith [hkos]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma linearizedKoszulCovec_eq_endpoint_flat
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    (b : M) (u ζ : TangentSpace I b) :
    linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ =
      (1 - s₀)⁻¹ •
        ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
          (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ)).toLinearMap := by
  classical
  have h1mem : (1 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    one_mem_metricPerturbationPathDomain hδ_lt
  have hs₀mem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs₀)
  have hne : (1 : ℝ) - s₀ ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs₀.2)
  ext z
  have hkey := connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    hs₀mem h1mem b u ζ
  have hinner : (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
      (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ) z =
      (1 - s₀) *
        linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b u ζ z := by
    rw [hkey, map_smul, smul_apply, smul_eq_mul,
      DifferentialGeometry.Geometry.Operator.inner_metricSharp]
  rw [LinearMap.smul_apply]
  rw [show (((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
      (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ)).toLinearMap) z =
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
        (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b u ζ) z from rfl]
  rw [hinner, smul_eq_mul]
  field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma linearizedKoszulCovec_basis_contMDiffOn
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  classical
  have hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b))) :=
    PDE.DeTurck.connectionDifference_contMDiff (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      Z.contMDiff Y.contMDiff
  have hflat : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) b
        (g0FlatCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) b
          (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (g0FlatField_contMDiff (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)) hΛ
  set Kf : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun z : M => Tensor0SSpace 1 I z)⟯ :=
    ⟨fun b : M => g0FlatCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) b
      (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b)), hflat⟩ with hKf
  have hbase := cotangentSection_chartComponent_contMDiffOn (I := I) Kf α j
  have heq : ∀ b ∈ (chartAt H α).source,
      linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) =
        (1 - s₀)⁻¹ *
          Tensor0SSpace.toModel (Kf b)
            (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) := by
    intro b _
    rw [linearizedKoszulCovec_eq_endpoint_flat (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀
      b (Z b) (Y b)]
    rw [LinearMap.smul_apply, smul_eq_mul]
    congr 1
  have hcomb : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => (1 - s₀)⁻¹ *
        Tensor0SSpace.toModel (Kf b)
          (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source :=
    contMDiffOn_const.mul hbase
  exact hcomb.congr heq

private def linearizedKoszulSharpField
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ s : ℝ) (Y Z : Π b : M, TangentSpace I b) : Π b : M, TangentSpace I b :=
  fun b =>
    DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b
      (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma sharpPsiField_contMDiff
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) (s : ℝ)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b' => Y b') (fun b' => Z b')
          b)) := by
  apply metricSharp_contMDiff_total (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (cv := fun b : M =>
      linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b))
  intro α j
  exact linearizedKoszulCovec_basis_contMDiffOn (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    hs₀ Y Z α j

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma sharpPsiField_jointContMDiffOn
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1
        (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ p.2 (fun b' => Y b') (fun b' => Z b')
          p.1))
      ((Set.univ : Set M) ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hinv : ∀ (α : M) (i j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => chartInvGramMatrix (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' p.2) α p.1 i j)
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) :=
    fun α i j => metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn_free
      (I := I) g₀ T T' hδ hδ' α i j
  have hcv : ∀ (α : M) (j : Fin (Module.finrank ℝ E)),
      ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ =>
          linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) p.1 (Z p.1) (Y p.1)
            (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j p.1))
        ((chartAt H α).source ×ˢ metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
    intro α j
    exact (linearizedKoszulCovec_basis_contMDiffOn (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀ Y Z α j).comp contMDiffOn_fst (fun p hp => hp.1)
  exact metricSharp_jointContMDiffOn (I := I)
    (gfam := fun s : ℝ => metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (cv := fun _ : ℝ => fun b : M =>
      linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) b (Z b) (Y b))
    metricPerturbationPathDomain_isOpen hinv hcv

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma continuousAt_leviCivita_toFun_slice
    (g' : SmoothRiemannianMetric I M) {S : Set ℝ} (hSopen : IsOpen S) {s₀ : ℝ} (hs₀S : s₀ ∈ S)
    (Φ : ∀ p : M × ℝ, TangentSpace I p.1)
    (hΦ : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (Φ p))
      ((Set.univ : Set M) ×ˢ S))
    (x : M) (e : TangentSpace I x) :
    ContinuousAt (fun s : ℝ =>
      (LeviCivita (I := I) g').toFun (fun b : M => Φ (b, s)) x e) s₀ := by
  classical
  set xhat : E := extChartAt I x x with hxhat
  set F : ℝ × E → E := fun q =>
    chartESectionRepr (I := I) x (fun b : M => Φ (b, q.1)) ((extChartAt I x).symm q.2)
    with hF
  have hgood : x ∈ chartLeviCivitaGoodSet (I := I) x :=
    self_mem_chartLeviCivitaGoodSet (I := I) (α := x)
  have hxsrc : x ∈ (extChartAt I x).source := mem_extChartAt_source x
  have h_projx : (extChartAt I x).symm xhat = x := (extChartAt I x).left_inv hxsrc
  have hxhatint : xhat ∈ interior (extChartAt I x).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) x
      ((extChartAt I x).map_source hxsrc)
  set U : Set (ℝ × E) := S ×ˢ interior (extChartAt I x).target with hU
  have hUopen : IsOpen U := hSopen.prod isOpen_interior
  have hq₀U : ((s₀, xhat) : ℝ × E) ∈ U := ⟨hs₀S, hxhatint⟩
  have hσMD : ∀ {s : ℝ}, s ∈ S → MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (Φ (b, s))) x := by
    intro s hs
    have h2 : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, E)) ∞
        (fun p : M × ℝ => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) p.1 (Φ p))
        (x, s) :=
      (hΦ (x, s) ⟨Set.mem_univ x, hs⟩).contMDiffAt
        ((isOpen_univ.prod hSopen).mem_nhds ⟨Set.mem_univ x, hs⟩)
    have hmap : ContMDiffAt I (I.prod 𝓘(ℝ, ℝ)) ∞ (fun b : M => ((b, s) : M × ℝ)) x :=
      (contMDiff_id.prodMk contMDiff_const).contMDiffAt
    exact ((h2.comp x hmap).mdifferentiableAt (by simp))
  have hJ : ContDiffAt ℝ ∞ F (s₀, xhat) := by
    have hmap : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun q : ℝ × E => (((extChartAt I x).symm q.2), q.1)) U := by
      refine ContMDiffOn.prodMk ?_ contMDiffOn_fst
      have hsnd : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
          (Prod.snd : ℝ × E → E) U := contMDiffOn_snd
      have hsymm : ContMDiffOn 𝓘(ℝ, E) I ∞ (extChartAt I x).symm
          (extChartAt I x).target := contMDiffOn_extChartAt_symm (I := I) x
      have hmaps : Set.MapsTo (Prod.snd : ℝ × E → E) U (extChartAt I x).target :=
        fun q hq => interior_subset hq.2
      exact hsymm.comp hsnd hmaps
    have hcomp := hΦ.comp hmap
      (fun q hq => ⟨Set.mem_univ _, hq.1⟩)
    have hcompAt : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) (I.prod 𝓘(ℝ, E)) ∞
        (fun q : ℝ × E => TotalSpace.mk' E (E := fun z : M => TangentSpace I z)
          ((extChartAt I x).symm q.2) (Φ (((extChartAt I x).symm q.2), q.1)))
        (s₀, xhat) :=
      (hcomp (s₀, xhat) hq₀U).contMDiffAt (hUopen.mem_nhds hq₀U)
    rw [Bundle.contMDiffAt_totalSpace] at hcompAt
    have hfib : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞
        (fun q : ℝ × E =>
          (trivializationAt E (TangentSpace I) ((extChartAt I x).symm xhat)
            (TotalSpace.mk' E (E := fun z : M => TangentSpace I z)
              ((extChartAt I x).symm q.2) (Φ (((extChartAt I x).symm q.2), q.1)))).2)
        (s₀, xhat) := hcompAt.2
    rw [h_projx] at hfib
    have hfib' : ContMDiffAt (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, E) ∞ F (s₀, xhat) := by
      refine hfib.congr_of_eventuallyEq ?_
      filter_upwards [hUopen.mem_nhds hq₀U] with q hq
      have hbsrc : (extChartAt I x).symm q.2 ∈ (chartAt H x).source := by
        have : (extChartAt I x).symm q.2 ∈ (extChartAt I x).source :=
          (extChartAt I x).map_target (interior_subset hq.2)
        rw [extChartAt_source_eq_chartAt_source (I := I)] at this
        exact this
      have hbbase : (extChartAt I x).symm q.2 ∈
          (trivializationAt E (TangentSpace I) x).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
        exact hbsrc
      exact chartE_section_repr_eq_trivialization_snd (I := I) x
        (fun b : M => Φ (b, q.1)) hbbase
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hfib'
    exact contMDiffAt_iff_contDiffAt.mp hfib'
  set u₀ : E := trivToE (I := I) x x e with hu₀
  have hkey : ∀ᶠ s in 𝓝 s₀,
      (LeviCivita (I := I) g').toFun (fun b : M => Φ (b, s)) x e =
        trivFromE (I := I) x x
          ((fderiv ℝ (fun y : E => F (s, y)) xhat) u₀
            + christoffelCorrection (I := I) g' x x (F (s, xhat)) e) := by
    filter_upwards [hSopen.mem_nhds hs₀S] with s hs
    rw [LeviCivita_chart_apply (I := I) g' x hgood (hσMD hs) e]
    rw [chartLeviCivita_apply (I := I) g' x (fun b : M => Φ (b, s)) hgood e]
    have hfun_eq : (chartESectionRepr (I := I) x (fun b : M => Φ (b, s)) ∘
        (extChartAt I x).symm) = fun y : E => F (s, y) := rfl
    have hval_eq : chartESectionRepr (I := I) x (fun b : M => Φ (b, s)) x = F (s, xhat) :=
      (congrArg (chartESectionRepr (I := I) x (fun b : M => Φ (b, s))) h_projx).symm
    rw [hfun_eq, hval_eq]
  have hFslice : ContinuousAt (fun s : ℝ => F (s, xhat)) s₀ := by
    have h1 : Filter.Tendsto (fun s : ℝ => ((s, xhat) : ℝ × E)) (𝓝 s₀) (𝓝 ((s₀, xhat) : ℝ × E)) :=
      (continuous_id.prodMk continuous_const).tendsto (s₀ : ℝ)
    exact hJ.continuousAt.tendsto.comp h1
  have hchrisY : Continuous (fun Yv : E => christoffelCorrection (I := I) g' x x Yv e) := by
    have heq : (fun Yv : E => christoffelCorrection (I := I) g' x x Yv e) =
        fun Yv : E =>
          ∑ i : Fin (Module.finrank ℝ E), ∑ j : Fin (Module.finrank ℝ E),
            ∑ k : Fin (Module.finrank ℝ E),
              (((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (trivToE (I := I) x x e)) i *
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Yv) j *
                  chartChristoffel (I := I) g' x i j k (extChartAt I x x)) •
                (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) k := by
      funext Yv
      exact christoffelCorrection_apply (I := I) g' x x Yv e
    rw [heq]
    refine continuous_finsetSum _ (fun i _ => continuous_finsetSum _ (fun j _ =>
      continuous_finsetSum _ (fun k _ => ?_)))
    have hcoord : Continuous (fun Yv : E => ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr Yv) j) :=
      LinearMap.continuous_of_finiteDimensional ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).coord j)
    exact (((continuous_const.mul hcoord).mul continuous_const).smul continuous_const)
  have hfd : ContDiffAt ℝ ∞ (fun s : ℝ => fderiv ℝ (fun y : E => F (s, y)) xhat) s₀ := by
    have hf : ContDiffAt ℝ ∞
        (Function.uncurry (fun (s : ℝ) (y : E) => F (s, y)))
        (s₀, (fun _ : ℝ => xhat) s₀) := hJ
    exact ContDiffAt.fderiv hf contDiffAt_const (by simp)
  have hRHS : ContinuousAt (fun s : ℝ =>
      trivFromE (I := I) x x
        ((fderiv ℝ (fun y : E => F (s, y)) xhat) u₀
          + christoffelCorrection (I := I) g' x x (F (s, xhat)) e)) s₀ := by
    have tfd : Filter.Tendsto
        (fun s : ℝ => (fderiv ℝ (fun y : E => F (s, y)) xhat) u₀) (𝓝 s₀)
        (𝓝 ((fderiv ℝ (fun y : E => F (s₀, y)) xhat) u₀)) :=
      ((ContinuousLinearMap.apply ℝ E u₀).continuous.tendsto
        (fderiv ℝ (fun y : E => F (s₀, y)) xhat)).comp hfd.continuousAt.tendsto
    have tch : Filter.Tendsto
        (fun s : ℝ => christoffelCorrection (I := I) g' x x (F (s, xhat)) e) (𝓝 s₀)
        (𝓝 (christoffelCorrection (I := I) g' x x (F (s₀, xhat)) e)) :=
      (hchrisY.tendsto (F (s₀, xhat))).comp hFslice.tendsto
    exact ((trivFromE (I := I) x x).continuous.tendsto _).comp (tfd.add tch)
  exact hRHS.congr (Filter.EventuallyEq.symm hkey)

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma continuousOn_metricPerturbationPath_invGram_slice
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (x : M) (i j : Fin (Module.finrank ℝ E)) :
    ContinuousOn
      (fun s : ℝ => chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j)
      (metricPerturbationPathDomain (δ := δ) (δ' := δ')) := by
  have hjoint := metricPerturbationPath_chartInvGramMatrix_jointContMDiffOn_free
    (I := I) g₀ T T' hδ hδ' x i j
  have hmap : ContMDiff 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun s : ℝ => (x, s)) :=
    contMDiff_const.prodMk contMDiff_id
  have hcomp := hjoint.comp hmap.contMDiffOn
    (fun s hs => ⟨mem_chart_source H x, hs⟩)
  exact hcomp.continuousOn

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma metricSharp_metricPerturbationPath_eq_invGram_sum
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (α₀ : TangentSpace I x →ₗ[ℝ] ℝ) :
    DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x α₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j *
              α₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x := by
  have hxbase : x ∈ (trivializationAt E (TangentSpace I) x).baseSet :=
    mem_baseSet_trivializationAt E (TangentSpace I) x
  have h := metricSharpChartLocal_eq_metricSharp (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x (fun _ : M => α₀) hxbase
  rw [← h]
  unfold metricSharpChartLocal
  rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tendsto_metricSharp_metricPerturbationPath_fixed
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (x : M) (α₀ : TangentSpace I x →ₗ[ℝ] ℝ) :
    Filter.Tendsto
      (fun s : ℝ => DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x α₀)
      (𝓝 s₀)
      (𝓝 (DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x α₀)) := by
  have heq : ∀ s : ℝ, DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x α₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j *
              α₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x :=
    fun s => metricSharp_metricPerturbationPath_eq_invGram_sum (I := I) g₀ T T' hδ hδ' s x α₀
  rw [heq s₀]
  refine Filter.Tendsto.congr (fun s => (heq s).symm) ?_
  refine tendsto_finsetSum _ (fun i _ => ?_)
  refine Filter.Tendsto.smul ?_ tendsto_const_nhds
  refine tendsto_finsetSum _ (fun j _ => ?_)
  have hinv : Filter.Tendsto
      (fun s : ℝ => chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j)
      (𝓝 s₀)
      (𝓝 (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x x i j)) := by
    have hcont := (continuousOn_metricPerturbationPath_invGram_slice (I := I) g₀ T T' hδ hδ' x i j)
    exact (hcont.continuousAt (metricPerturbationPathDomain_isOpen.mem_nhds hs₀)).tendsto
  exact hinv.mul tendsto_const_nhds

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma tendsto_metricSharp_metricPerturbationPath_varying
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (x : M) {κ : ℝ → TangentSpace I x →ₗ[ℝ] ℝ}
    (hκ : ∀ j : Fin (Module.finrank ℝ E),
      Filter.Tendsto (fun s : ℝ => κ s (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) (𝓝 s₀)
        (𝓝 (κ s₀ (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)))) :
    Filter.Tendsto
      (fun s : ℝ => DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x (κ s))
      (𝓝 s₀)
      (𝓝 (DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x (κ s₀))) := by
  have heq : ∀ s : ℝ,
      DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x (κ s) =
      ∑ i : Fin (Module.finrank ℝ E),
        (∑ j : Fin (Module.finrank ℝ E),
            chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j *
              κ s (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)) •
          DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x i x :=
    fun s => metricSharp_metricPerturbationPath_eq_invGram_sum (I := I) g₀ T T' hδ hδ' s x (κ s)
  rw [heq s₀]
  refine Filter.Tendsto.congr (fun s => (heq s).symm) ?_
  refine tendsto_finsetSum _ (fun i _ => ?_)
  refine Filter.Tendsto.smul ?_ tendsto_const_nhds
  refine tendsto_finsetSum _ (fun j _ => ?_)
  have hinv : Filter.Tendsto
      (fun s : ℝ => chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x x i j)
      (𝓝 s₀)
      (𝓝 (chartInvGramMatrix (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x x i j)) := by
    have hcont := (continuousOn_metricPerturbationPath_invGram_slice (I := I) g₀ T T' hδ hδ' x i j)
    exact (hcont.continuousAt (metricPerturbationPathDomain_isOpen.mem_nhds hs₀)).tendsto
  exact hinv.mul (hκ j)

variable (x : M) (v w : TangentSpace I x)

private def covDerivSharp
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ s : ℝ) (X Y Z : Π b : M, TangentSpace I b) : TangentSpace I x :=
  (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).toFun
      (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s Y Z) x (X x)
    - DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
        (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x (Z x)
          (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)) X Y x))
    - DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
        (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
          (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)) X Z x) (Y x))

private def slopeCore
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ s : ℝ) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
      (covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
          (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
          (smoothExtensionTangent (I := I) x v)
          (smoothExtensionTangent (I := I) x w)
        - covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
            (smoothExtensionTangent (I := I) x v)
            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
            (smoothExtensionTangent (I := I) x w)
        + (s - s₀) •
            DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
                (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
                  (smoothExtensionTangent (I := I) x v)
                  (smoothExtensionTangent (I := I) x w) x)
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
        - (s - s₀) •
            DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
                (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
                  (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                  (smoothExtensionTangent (I := I) x w) x)
                (smoothExtensionTangent (I := I) x v x))) i

omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma realizedRicciPathValue_eq_ricciTensor_metricPerturbationPath
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s =
      ricciTensor (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x v w := by
  obtain ⟨h0, h1⟩ := hs
  have hmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    abs_convex_smallConstant_lt_one hδ_lt hδ'_lt ⟨h0, h1⟩
  have hclamp : max 0 (min s 1) = s := by rw [min_eq_left h1, max_eq_right h0]
  rw [realizedRicciPathValue]
  have hmetric :
      realizedMetricPath (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
          (le_max_left 0 (min s 1))
          (max_le (zero_le_one) (le_trans (min_le_right s 1) (le_refl 1))) =
        metricPerturbationPath (I := I) g₀ T T' hδ hδ' s := by
    refine riemannianMetric_eq_of_inner _ _ (fun b' u' z' => ?_)
    rw [realizedMetricPath_inner, metricPerturbationPath_inner_of_mem (I := I) g₀ T T' hδ hδ' hmem,
      hclamp]
  rw [hmetric]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma covDerivConnectionDifference_metricPerturbationPath_eq_smul_covDerivSharp
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ'))
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    covDerivConnectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (fun b => X b) (fun b => Y b) (fun b => Z b) x =
      (s - s₀) •
        covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
          (fun b => X b) (fun b => Y b) (fun b => Z b) := by
  classical
  have hs₀mem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs₀)
  have hexpand : covDerivConnectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (fun b => X b) (fun b => Y b) (fun b => Z b) x =
      (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).toFun
          (diffSec (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
            (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
            (fun b => Y b) (fun b => Z b)) x (X x)
        - PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x (Z x)
            (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
              (fun b => X b) (fun b => Y b) x)
        - PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x
            (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
              (fun b => X b) (fun b => Z b) x) (Y x) := rfl
  rw [hexpand]
  have hdiffSec : diffSec (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
      (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
      (fun b => Y b) (fun b => Z b) =
      (s - s₀) • linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
        (fun b => Y b) (fun b => Z b) := by
    funext b
    rw [Pi.smul_apply]
    exact connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀mem hs b (Z b) (Y b)
  rw [hdiffSec]
  have hσ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b' => Y b') (fun b' => Z b')
          b)) x :=
    ((sharpPsiField_contMDiff (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ s Y Z)
      x).mdifferentiableAt (by simp)
  have hsmul := (LeviCivita (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).isCovariantDerivativeOnUniv.smul_const
    (σ := linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b => Y b) (fun b => Z b))
    (x := x) (s - s₀) hσ (Set.mem_univ x)
  rw [hsmul, smul_apply]
  rw [connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀mem hs x (Z x)
      (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
        (fun b => X b) (fun b => Y b) x),
    connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀mem hs x
      (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
        (fun b => X b) (fun b => Z b) x) (Y x)]
  rw [covDerivSharp]
  module

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma pathValue_sub_eq_mul_slopeCore
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s
        - realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s₀ =
      (s - s₀) * slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s := by
  classical
  have hs₀Icc : s₀ ∈ Set.Icc (0 : ℝ) 1 := Set.mem_Icc_of_Ioo hs₀
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs
  rw [realizedRicciPathValue_eq_ricciTensor_metricPerturbationPath (I := I) g₀ T T' x v w
      hδ_lt hδ hδ'_lt hδ' hs,
    realizedRicciPathValue_eq_ricciTensor_metricPerturbationPath (I := I) g₀ T T' x v w
      hδ_lt hδ hδ'_lt hδ' hs₀Icc]
  rw [ricciTensor_sub_eq_connectionDifference_palatini (I := I)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x v w]
  rw [slopeCore, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  set Bi : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
      smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩ with hBi
  set Vf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v,
      smoothExtensionTangent_contMDiff (I := I) x v⟩ with hVf
  set Wf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x w,
      smoothExtensionTangent_contMDiff (I := I) x w⟩ with hWf
  have hs₀mem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt hs₀Icc
  have hA : covDerivConnectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
      (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent (I := I) x w) x =
      (s - s₀) • covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
        (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x w) :=
    covDerivConnectionDifference_metricPerturbationPath_eq_smul_covDerivSharp (I := I) g₀ T T' x
      hδ_lt hδ hδ'_lt hδ' hs₀ hsmem Bi Vf Wf
  have hB : covDerivConnectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (smoothExtensionTangent (I := I) x v)
      (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
      (smoothExtensionTangent (I := I) x w) x =
      (s - s₀) • covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
        (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
        (smoothExtensionTangent (I := I) x w) :=
    covDerivConnectionDifference_metricPerturbationPath_eq_smul_covDerivSharp (I := I) g₀ T T' x
      hδ_lt hδ hδ'_lt hδ' hs₀ hsmem Vf Bi Wf
  have hQ1 : PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x
      (diffSec (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
        (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x w) x)
      (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x) =
      (s - s₀) • ((s - s₀) •
        DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
            (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
              (smoothExtensionTangent (I := I) x v)
              (smoothExtensionTangent (I := I) x w) x)
            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))) := by
    have h1 : diffSec (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
        (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x w) x =
        (s - s₀) • linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
          (smoothExtensionTangent (I := I) x v)
          (smoothExtensionTangent (I := I) x w) x :=
      connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
        hs₀mem hsmem x (smoothExtensionTangent (I := I) x w x)
        (smoothExtensionTangent (I := I) x v x)
    rw [h1, map_smul, smul_apply]
    congr 1
    exact connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀mem hsmem x
      (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
        (smoothExtensionTangent (I := I) x v)
        (smoothExtensionTangent (I := I) x w) x)
      (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
  have hQ2 : PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x
      (diffSec (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
        (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
        (smoothExtensionTangent (I := I) x w) x)
      (smoothExtensionTangent (I := I) x v x) =
      (s - s₀) • ((s - s₀) •
        DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
            (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
              (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
              (smoothExtensionTangent (I := I) x w) x)
            (smoothExtensionTangent (I := I) x v x))) := by
    have h1 : diffSec (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀))
        (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
        (smoothExtensionTangent (I := I) x w) x =
        (s - s₀) • linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
          (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
          (smoothExtensionTangent (I := I) x w) x :=
      connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
        hs₀mem hsmem x (smoothExtensionTangent (I := I) x w x)
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
    rw [h1, map_smul, smul_apply]
    congr 1
    exact connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      hs₀mem hsmem x
      (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
        (smoothExtensionTangent (I := I) x w) x)
      (smoothExtensionTangent (I := I) x v x)
  rw [hA, hB, hQ1, hQ2]
  rw [show ∀ (A B qa qb : TangentSpace I x),
      ((s - s₀) • A - (s - s₀) • B) + ((s - s₀) • ((s - s₀) • qa) - (s - s₀) • ((s - s₀) • qb))
        = (s - s₀) • (A - B + (s - s₀) • qa - (s - s₀) • qb) from
    fun A B qa qb => by module]
  rw [map_smul, Finsupp.smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma slopeCore_tendsto
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    Filter.Tendsto (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀) (𝓝 s₀)
      (𝓝 (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀)) := by
  classical
  have hs₀mem : s₀ ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs₀)
  set Vf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v,
      smoothExtensionTangent_contMDiff (I := I) x v⟩ with hVf
  set Wf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x w,
      smoothExtensionTangent_contMDiff (I := I) x w⟩ with hWf
  have hterm1 : ∀ (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (e : TangentSpace I x),
      Filter.Tendsto (fun s : ℝ =>
        (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).toFun
          (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b => Y b) (fun b => Z b)) x
            e)
        (𝓝 s₀)
        (𝓝 ((LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)).toFun
          (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s₀ (fun b => Y b) (fun b => Z b)) x
            e)) := by
    intro Y Z e
    have hC := continuousAt_leviCivita_toFun_slice (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) metricPerturbationPathDomain_isOpen hs₀mem
      (fun p : M × ℝ => linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ p.2
        (fun b => Y b) (fun b => Z b) p.1)
      (sharpPsiField_jointContMDiffOn (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs₀ Y Z)
      x e
    exact hC.tendsto
  have hfixed : ∀ (α₀ : TangentSpace I x →ₗ[ℝ] ℝ),
      Filter.Tendsto (fun s : ℝ =>
        DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x α₀) (𝓝 s₀)
        (𝓝 (DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x α₀)) :=
    fun α₀ => tendsto_metricSharp_metricPerturbationPath_fixed (I := I) g₀ T T' hδ hδ' hs₀mem x α₀
  have hcovSharp : ∀ (Xf Yf Zf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      Filter.Tendsto (fun s : ℝ =>
        covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s
          (fun b => Xf b) (fun b => Yf b) (fun b => Zf b)) (𝓝 s₀)
        (𝓝 (covDerivSharp (I := I) g₀ T T' x hδ hδ' s₀ s₀
          (fun b => Xf b) (fun b => Yf b) (fun b => Zf b))) := by
    intro Xf Yf Zf
    refine Filter.Tendsto.sub (Filter.Tendsto.sub ?_ ?_) ?_
    · exact hterm1 Yf Zf (Xf x)
    · exact hfixed _
    · exact hfixed _
  have hquad : ∀ (Yf Zf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (e : TangentSpace I x),
      Filter.Tendsto (fun s : ℝ =>
        (s - s₀) •
          DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
              (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
                (fun b => Yf b) (fun b => Zf b) x) e)) (𝓝 s₀)
        (𝓝 ((s₀ - s₀) •
          DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀) x
            (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
              (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s₀
                (fun b => Yf b) (fun b => Zf b) x) e))) := by
    intro Yf Zf e
    refine Filter.Tendsto.smul ?_ ?_
    · exact ((continuous_id.sub continuous_const).tendsto s₀)
    · refine tendsto_metricSharp_metricPerturbationPath_varying (I := I) g₀ T T' hδ hδ' hs₀mem x
        (κ := fun s : ℝ =>
          linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x
            (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s
              (fun b => Yf b) (fun b => Zf b) x) e) ?_
      intro j
      have hucont := continuous_linearizedKoszulCovec_fst (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x e
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) x j x)
      have hΨ : Filter.Tendsto (fun s : ℝ =>
          linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s (fun b => Yf b) (fun b => Zf b) x)
          (𝓝 s₀)
          (𝓝 (linearizedKoszulSharpField (I := I) g₀ T T' hδ hδ' s₀ s₀
            (fun b => Yf b) (fun b => Zf b) x)) :=
        hfixed (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀) x (Zf x) (Yf x))
      exact (hucont.tendsto _).comp hΨ
  simp only [slopeCore]
  refine tendsto_finsetSum _ (fun i _ => ?_)
  set Bi : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
      smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩ with hBi
  have hcoord : Continuous (fun u : TangentSpace I x => ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr u) i) :=
    LinearMap.continuous_of_finiteDimensional ((DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).coord i)
  refine (hcoord.tendsto _).comp ?_
  refine Filter.Tendsto.sub (Filter.Tendsto.add (Filter.Tendsto.sub ?_ ?_) ?_) ?_
  · exact hcovSharp Bi Vf Wf
  · exact hcovSharp Vf Bi Wf
  · exact hquad Vf Wf (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
  · exact hquad Bi Wf (smoothExtensionTangent (I := I) x v x)

omit [NeZero (Module.finrank ℝ E)] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
private lemma slopeCore_at_base
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s₀ : ℝ) :
    slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
          (covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)
              (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
              (smoothExtensionTangent (I := I) x v)
              (smoothExtensionTangent (I := I) x w) x
            - covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x w) x) i := by
  simp only [slopeCore, sub_self, zero_smul, add_zero, sub_zero]
  rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem linearizedRicciAt_eq_palatini_covDeriv
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s₀ : ℝ} (hs₀ : s₀ ∈ Set.Ioo (0 : ℝ) 1) :
    linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s₀ =
      ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
          (covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)
              (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
              (smoothExtensionTangent (I := I) x v)
              (smoothExtensionTangent (I := I) x w) x
            - covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s₀)
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s₀)
                (smoothExtensionTangent (I := I) x v)
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x w) x) i := by
  classical
  have hEv : (fun s : ℝ =>
      slope (realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w) s₀ s)
      =ᶠ[𝓝[≠] s₀] (fun s : ℝ => slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s) := by
    have hIoo : ∀ᶠ s in 𝓝 s₀, s ∈ Set.Ioo (0 : ℝ) 1 := isOpen_Ioo.mem_nhds hs₀
    filter_upwards [hIoo.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with s hsIoo hsne
    have hne : s ≠ s₀ := hsne
    rw [slope_def_field]
    rw [pathValue_sub_eq_mul_slopeCore (I := I) g₀ T T' x v w hδ_lt hδ hδ'_lt hδ' hs₀
      (Set.mem_Icc_of_Ioo hsIoo)]
    rw [mul_div_cancel_left₀ _ (sub_ne_zero.mpr hne)]
  have hT : Filter.Tendsto (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀) (𝓝[≠] s₀)
      (𝓝 (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀)) :=
    (slopeCore_tendsto (I := I) g₀ T T' x v w hδ_lt hδ hδ'_lt hδ' hs₀).mono_left
      nhdsWithin_le_nhds
  have hHas : HasDerivAt (realizedRicciPathValue (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w)
      (slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀) s₀ :=
    hasDerivAt_iff_tendsto_slope.mpr (Filter.Tendsto.congr' hEv.symm hT)
  have hderiv : linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x v w s₀ =
      slopeCore (I := I) g₀ T T' x v w hδ hδ' s₀ s₀ := hHas.deriv
  rw [hderiv]
  exact slopeCore_at_base (I := I) g₀ T T' x v w hδ hδ' s₀

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/PalatiniDecomposition/PathLinearization.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/FibreOperators.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def permOfImages {n : ℕ} (f g : Fin n → Fin n)
    (h₁ : Function.LeftInverse g f) (h₂ : Function.RightInverse g f) : Equiv.Perm (Fin n) :=
  ⟨f, g, h₁, h₂⟩

def perm210 : Equiv.Perm (Fin 2) :=
  permOfImages ![1, 0] ![1, 0] (by decide) (by decide)

def perm3102 : Equiv.Perm (Fin 3) :=
  permOfImages ![1, 0, 2] ![1, 0, 2] (by decide) (by decide)

def perm3120 : Equiv.Perm (Fin 3) :=
  permOfImages ![1, 2, 0] ![2, 0, 1] (by decide) (by decide)

def perm40312 : Equiv.Perm (Fin 4) :=
  permOfImages ![0, 3, 1, 2] ![0, 2, 3, 1] (by decide) (by decide)

def perm40213 : Equiv.Perm (Fin 4) :=
  permOfImages ![0, 2, 1, 3] ![0, 2, 1, 3] (by decide) (by decide)

def perm42301 : Equiv.Perm (Fin 4) :=
  permOfImages ![2, 3, 0, 1] ![2, 3, 0, 1] (by decide) (by decide)

def perm41302 : Equiv.Perm (Fin 4) :=
  permOfImages ![1, 3, 0, 2] ![2, 0, 3, 1] (by decide) (by decide)

def perm41203 : Equiv.Perm (Fin 4) :=
  permOfImages ![1, 2, 0, 3] ![2, 0, 1, 3] (by decide) (by decide)

def perm43012 : Equiv.Perm (Fin 4) :=
  permOfImages ![3, 0, 1, 2] ![1, 2, 3, 0] (by decide) (by decide)

def perm42013 : Equiv.Perm (Fin 4) :=
  permOfImages ![2, 0, 1, 3] ![1, 2, 0, 3] (by decide) (by decide)

def perm43201 : Equiv.Perm (Fin 4) :=
  permOfImages ![3, 2, 0, 1] ![2, 3, 1, 0] (by decide) (by decide)

def perm43102 : Equiv.Perm (Fin 4) :=
  permOfImages ![3, 1, 0, 2] ![2, 1, 3, 0] (by decide) (by decide)

def perm42103 : Equiv.Perm (Fin 4) :=
  permOfImages ![2, 1, 0, 3] ![2, 1, 0, 3] (by decide) (by decide)

def perm40231 : Equiv.Perm (Fin 4) :=
  permOfImages ![0, 2, 3, 1] ![0, 3, 1, 2] (by decide) (by decide)

def perm40321 : Equiv.Perm (Fin 4) :=
  permOfImages ![0, 3, 2, 1] ![0, 3, 2, 1] (by decide) (by decide)

noncomputable def slotPermCLM {d : ℕ} (ρ : Equiv.Perm (Fin d)) (x : M) :
    Tensor0SBundle.Tensor0SSpace d I x →L[ℝ] Tensor0SBundle.Tensor0SSpace d I x :=
  (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) d x).symm.toContinuousLinearMap.comp
    (((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          ρ).toContinuousLinearEquiv.toContinuousLinearMap).comp
      (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) d x).toContinuousLinearMap)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem slotPermCLM_apply {d : ℕ} (ρ : Equiv.Perm (Fin d)) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace d I x) :
    slotPermCLM (I := I) ρ x D =
      Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr ρ
          (Tensor0SBundle.Tensor0SSpace.toModel D)) := by
  rw [slotPermCLM]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
  rfl

noncomputable def tensorProdWithCLM (m k : ℕ) (x : M)
    (P : Tensor0SBundle.Tensor0SSpace m I x) :
    Tensor0SBundle.Tensor0SSpace k I x →L[ℝ] Tensor0SBundle.Tensor0SSpace (m + k) I x :=
  (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I)
      (m + k) x).symm.toContinuousLinearMap.comp
    ((Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        (Tensor0SBundle.Tensor0SSpace.toModel P)).comp
      (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) k x).toContinuousLinearMap)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem tensorProdWithCLM_apply (m k : ℕ) (x : M)
    (P : Tensor0SBundle.Tensor0SSpace m I x) (Q : Tensor0SBundle.Tensor0SSpace k I x) :
    tensorProdWithCLM (I := I) m k x P Q =
      Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
          (Tensor0SBundle.Tensor0SSpace.toModel P)
          (Tensor0SBundle.Tensor0SSpace.toModel Q)) := by
  rw [tensorProdWithCLM]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearEquiv.coe_coe, Bundle.continuousMultilinearMap.modelProductL_apply]
  rfl

noncomputable def tensorProdPairCLM (m k : ℕ) (x : M) :
    Tensor0SBundle.Tensor0SSpace m I x →L[ℝ]
      Tensor0SBundle.Tensor0SSpace k I x →L[ℝ] Tensor0SBundle.Tensor0SSpace (m + k) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SBundle.Tensor0SSpace m I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun P => tensorProdWithCLM (I := I) m k x P
      map_add' := fun P₁ P₂ => by
        apply ContinuousLinearMap.ext
        intro Q
        have hsplit : Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
            (Tensor0SBundle.Tensor0SSpace.toModel P₁ + Tensor0SBundle.Tensor0SSpace.toModel P₂)
            (Tensor0SBundle.Tensor0SSpace.toModel Q) =
          Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
              (Tensor0SBundle.Tensor0SSpace.toModel P₁) (Tensor0SBundle.Tensor0SSpace.toModel Q)
            + Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
              (Tensor0SBundle.Tensor0SSpace.toModel P₂)
              (Tensor0SBundle.Tensor0SSpace.toModel Q) := by
          apply ContinuousMultilinearMap.ext
          intro v
          simp only [Bundle.continuousMultilinearMap.modelProduct_apply, add_apply, add_mul]
        rw [add_apply, tensorProdWithCLM_apply, tensorProdWithCLM_apply,
          tensorProdWithCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_add, hsplit]
        exact map_add
          ((Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) (m + k) x).symm) _ _
      map_smul' := fun c P => by
        apply ContinuousLinearMap.ext
        intro Q
        have hsplit : Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
            (c • Tensor0SBundle.Tensor0SSpace.toModel P)
            (Tensor0SBundle.Tensor0SSpace.toModel Q) =
          c • Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
              (Tensor0SBundle.Tensor0SSpace.toModel P)
              (Tensor0SBundle.Tensor0SSpace.toModel Q) := by
          apply ContinuousMultilinearMap.ext
          intro v
          simp only [Bundle.continuousMultilinearMap.modelProduct_apply,
            smul_apply, smul_eq_mul]
          ring
        rw [RingHom.id_apply, smul_apply, tensorProdWithCLM_apply,
          tensorProdWithCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_smul, hsplit]
        exact map_smul
          ((Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) (m + k) x).symm) c _ }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem tensorProdPairCLM_apply (m k : ℕ) (x : M)
    (P : Tensor0SBundle.Tensor0SSpace m I x) :
    tensorProdPairCLM (I := I) m k x P = tensorProdWithCLM (I := I) m k x P := rfl

noncomputable def contractUnitCLM (n : ℕ) (x : M) :
    Tensor0SBundle.TensorRSSpace 1 (n + 1) I x →L[ℝ] Tensor0SBundle.Tensor0SSpace n I x :=
  (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) n x).symm.toContinuousLinearMap.comp
    ((ContinuousLinearMap.apply ℝ (Tensor0SBundle.Tensor0SModel n ℝ E)
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ))).comp
      ((Tensor0SBundle.tensorRSSpaceContinuousLinearEquiv (I := I) 0 n
        x).toContinuousLinearMap.comp
        (show Tensor0SBundle.TensorRSSpace 1 (n + 1) I x →L[ℝ]
            Tensor0SBundle.TensorRSSpace 0 n I x from
          Tensor0SBundle.contractTrace (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 0 n x)))

noncomputable def connContrCLM (m k : ℕ) (x : M)
    (B : Tensor0SBundle.TensorRSSpace 1 (k + 1) I x) :
    Tensor0SBundle.Tensor0SSpace (m + 1) I x →L[ℝ]
      Tensor0SBundle.Tensor0SSpace (m + 1 + k) I x :=
  haveI : FiniteDimensional ℝ (Tensor0SBundle.Tensor0SSpace (m + 1) I x) := inferInstance
  (contractUnitCLM (I := I) (m + 1 + k) x).comp
    (LinearMap.toContinuousLinearMap
      { toFun := fun D =>
          (tensorProdWithCLM (I := I) (m + 1) (k + 1) x D).comp
            (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
                Tensor0SBundle.Tensor0SSpace (k + 1) I x from B)
        map_add' := fun D₁ D₂ => by
          simp only [← tensorProdPairCLM_apply]
          rw [ContinuousLinearMap.map_add, ContinuousLinearMap.add_comp]
        map_smul' := fun c D => by
          simp only [← tensorProdPairCLM_apply, RingHom.id_apply]
          rw [ContinuousLinearMap.map_smul, ContinuousLinearMap.smul_comp] })

noncomputable def linearizedRicciConnectionDifferenceOrder1CLM (x : M)
    (A : Tensor0SBundle.TensorRSSpace 1 2 I x) :
    Tensor0SBundle.Tensor0SSpace 3 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x :=
  -((slotPermCLM (I := I) perm40312 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (slotPermCLM (I := I) perm3102 x))
      + (slotPermCLM (I := I) perm40213 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (slotPermCLM (I := I) perm3120 x))
      + (slotPermCLM (I := I) perm42301 x).comp (connContrCLM (I := I) 2 1 x A)
      + (slotPermCLM (I := I) perm41302 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (slotPermCLM (I := I) perm3102 x))
      + (slotPermCLM (I := I) perm41203 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (slotPermCLM (I := I) perm3120 x)))

noncomputable def linearizedRicciConnectionDifferenceOrder0CLM (x : M)
    (A : Tensor0SBundle.TensorRSSpace 1 2 I x)
    (DA : Tensor0SBundle.TensorRSSpace 1 3 I x) :
    Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x :=
  ((slotPermCLM (I := I) perm43201 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((slotPermCLM (I := I) perm3102 x).comp (connContrCLM (I := I) 1 1 x A)))
      + (slotPermCLM (I := I) perm42301 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((slotPermCLM (I := I) perm3102 x).comp
            ((connContrCLM (I := I) 1 1 x A).comp (slotPermCLM (I := I) perm210 x))))
      + (slotPermCLM (I := I) perm43102 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((slotPermCLM (I := I) perm3120 x).comp (connContrCLM (I := I) 1 1 x A)))
      + (slotPermCLM (I := I) perm41302 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((connContrCLM (I := I) 1 1 x A).comp (slotPermCLM (I := I) perm210 x)))
      + (slotPermCLM (I := I) perm41203 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp (connContrCLM (I := I) 1 1 x A))
      + (slotPermCLM (I := I) perm42103 x).comp
        ((connContrCLM (I := I) 2 1 x A).comp
          ((slotPermCLM (I := I) perm3120 x).comp
            ((connContrCLM (I := I) 1 1 x A).comp (slotPermCLM (I := I) perm210 x)))))
    - (slotPermCLM (I := I) perm43012 x).comp (connContrCLM (I := I) 1 2 x DA)
    - (slotPermCLM (I := I) perm42013 x).comp
      ((connContrCLM (I := I) 1 2 x DA).comp (slotPermCLM (I := I) perm210 x))

noncomputable def ricciCometricFourTraceCLM (g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  ((1 : ℝ) / 2) •
    ((cometricDoubleTraceFib (I := I) g₁ 2 x).comp (slotPermCLM (I := I) perm40231 x)
      + (cometricDoubleTraceFib (I := I) g₁ 2 x).comp (slotPermCLM (I := I) perm40321 x)
      - cometricDoubleTraceFib (I := I) g₁ 2 x
      - (cometricDoubleTraceFib (I := I) g₁ 2 x).comp (slotPermCLM (I := I) perm42301 x))

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/FibreOperators.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/LichnerowiczVelocity.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

section NormedVelocitySecondCovGrad

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def velocitySecondCovGradCc (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 0 4 where
  toSection :=
    (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection
  hasCompactSupport :=
    (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).hasCompactSupport

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private def unitModelTangent (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) : ℝ :=
  Tensor0SBundle.Tensor0SSpace.eval
    (unitEvalSection (I := I) (M := M) g n W x) v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitEvalSection_eval_eq_unitModelTangent (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.eval
        (unitEvalSection (I := I) (M := M) g n W x) v =
      unitModelTangent (I := I) (M := M) g n W x v := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_smul_two (g₀ : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g₀ 0 2) (x : M) :
    unitModel (I := I) (M := M) g₀ 2 (c • T) x =
      c • unitModel (I := I) (M := M) g₀ 2 T x := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    smul_apply, Tensor0SSpace.toModel_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_add_two (g₀ : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (x : M) :
    unitModel (I := I) (M := M) g₀ 2 (S + S') x =
      unitModel (I := I) (M := M) g₀ 2 S x + unitModel (I := I) (M := M) g₀ 2 S' x := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
    add_apply, Tensor0SSpace.toModel_add]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma unitModel_add_two_apply (g₀ : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (x : M) (v : Fin 2 → TangentSpace I x) :
    unitModelTangent (I := I) (M := M) g₀ 2 (S + S') x v =
      unitModelTangent (I := I) (M := M) g₀ 2 S x v +
        unitModelTangent (I := I) (M := M) g₀ 2 S' x v := by
  change unitModel (I := I) (M := M) g₀ 2 (S + S') x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) = _
  rw [unitModel_add_two, add_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma ccTensorBilin_sub_two (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (b : M) (p q : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (T - T') b p q =
      smoothCcTensorBilinForm (I := I) g₀ T b p q - smoothCcTensorBilinForm (I := I) g₀ T' b p
        q := by
  rw [ccTensorBilin_apply, ccTensorBilin_apply, ccTensorBilin_apply]
  have hmulti : (ccTensorMultilinear (I := I) g₀ (T - T') b : Tensor0SBundle.Tensor0SSpace 2 I b) =
      (ccTensorMultilinear (I := I) g₀ T b : Tensor0SBundle.Tensor0SSpace 2 I b)
        - (ccTensorMultilinear (I := I) g₀ T' b : Tensor0SBundle.Tensor0SSpace 2 I b) := by
    unfold ccTensorMultilinear
    rw [SmoothCcTensor.toSection_sub]
    rfl
  have hmodel : ccTensorModel (I := I) g₀ (T - T') b =
      ccTensorModel (I := I) g₀ T b - ccTensorModel (I := I) g₀ T' b := by
    unfold ccTensorModel
    rw [hmulti, Tensor0SBundle.Tensor0SSpace.toModel_sub]
  rw [hmodel, sub_apply]

end NormedVelocitySecondCovGrad

private lemma zero_mem_metricPerturbationPathDomain' {δ δ' : ℝ} (hδ'_lt : δ' < 1) :
    (0 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') := by
  change |1 - (0 : ℝ)| * δ' + |(0 : ℝ)| * δ < 1
  rw [sub_zero, abs_one, abs_zero, one_mul, zero_mul, add_zero]
  exact hδ'_lt

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma dualToCotangent_smul_c {x : M} (c : ℝ) (α : Module.Dual ℝ (TangentSpace I x)) :
    dualToCotangent (I := I) (x := x) (c • α)
      = c • dualToCotangent (I := I) (x := x) α := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  rw [map_smul, cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDual_dualToCotangent, cotangentToDual_dualToCotangent]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma ccTensorBilin_smul_c (g : SmoothRiemannianMetric I M) (c : ℝ)
    (S : SmoothCcTensor g 0 2) (b : M) (p q : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g (c • S) b p q = c * smoothCcTensorBilinForm (I := I) g S b p
      q := by
  rw [ccTensorBilin_apply, ccTensorBilin_apply]
  have hmulti : (ccTensorMultilinear (I := I) g (c • S) b : Tensor0SBundle.Tensor0SSpace 2 I b) =
      c • (ccTensorMultilinear (I := I) g S b : Tensor0SBundle.Tensor0SSpace 2 I b) := by
    unfold ccTensorMultilinear
    rw [SmoothCcTensor.toSection_smul]
    rfl
  have hmodel : ccTensorModel (I := I) g (c • S) b = c • ccTensorModel (I := I) g S b := by
    unfold ccTensorModel
    rw [hmulti, Tensor0SBundle.Tensor0SSpace.toModel_smul]
  rw [hmodel, smul_apply, smul_eq_mul]

omit [CompactSpace M] [SigmaCompactSpace M] in
omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma iteratedCovGrad_smul_c (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) = c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih => rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_smul_gen (g : SmoothRiemannianMetric I M) {n : ℕ}
    (c : ℝ) (W : SmoothCcTensor g 0 n) (x : M) :
    unitModel (I := I) (M := M) g n (c • W) x =
      c • unitModel (I := I) (M := M) g n W x := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
    smul_apply, Tensor0SBundle.Tensor0SSpace.toModel_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_sub_gen (g : SmoothRiemannianMetric I M) {n : ℕ}
    (S S' : SmoothCcTensor g 0 n) (x : M) :
    unitModel (I := I) (M := M) g n (S - S') x =
      unitModel (I := I) (M := M) g n S x - unitModel (I := I) (M := M) g n S' x := by
  simp only [unitModel]
  rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
    sub_apply, Tensor0SBundle.Tensor0SSpace.toModel_sub]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_smul_gen (g : SmoothRiemannianMetric I M) {n : ℕ}
    (c : ℝ) (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) :
    unitModelTangent (I := I) (M := M) g n (c • W) x v =
      c * unitModelTangent (I := I) (M := M) g n W x v := by
  change unitModel (I := I) (M := M) g n (c • W) x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) = _
  rw [unitModel_smul_gen, smul_apply, smul_eq_mul]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_sub_gen (g : SmoothRiemannianMetric I M) {n : ℕ}
    (S S' : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) :
    unitModelTangent (I := I) (M := M) g n (S - S') x v =
      unitModelTangent (I := I) (M := M) g n S x v -
        unitModelTangent (I := I) (M := M) g n S' x v := by
  change unitModel (I := I) (M := M) g n (S - S') x
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) = _
  rw [unitModel_sub_gen, sub_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_eq_unitModel (g : SmoothRiemannianMetric I M) {n : ℕ}
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → TangentSpace I x) :
    unitModelTangent (I := I) (M := M) g n W x v =
      unitModel (I := I) (M := M) g n W x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_unitModelTangent_symm (g : SmoothRiemannianMetric I M) {n : ℕ}
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → E) :
    unitModel (I := I) (M := M) g n W x v =
      unitModelTangent (I := I) (M := M) g n W x
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i)) := by
  rw [unitModelTangent_eq_unitModel]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private def tangentOfModel (x : M) (u : E) : TangentSpace I x :=
  (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tangentOfModel_eq (x : M) (u : E) :
    tangentOfModel (I := I) x u = (u : TangentSpace I x) := by
  let uT : TangentSpace I x := u
  change (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm u = uT
  apply (tangentSpaceModelContinuousLinearEquiv (I := I) x).injective
  rw [ContinuousLinearEquiv.apply_symm_apply]
  exact (tangentSpaceModelContinuousLinearEquiv_apply (I := I) x uT).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_unitModelTangent_modelArgs (g : SmoothRiemannianMetric I M) {n : ℕ}
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin n → E) :
    unitModel (I := I) (M := M) g n W x v =
      unitModelTangent (I := I) (M := M) g n W x
        (fun i => tangentOfModel (I := I) x (v i)) := by
  rw [unitModelTangent_eq_unitModel]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_three_apply_tangent (g : SmoothRiemannianMetric I M)
    (W : SmoothCcTensor g 0 3) (x : M) (a b c : TangentSpace I x) :
    unitModel (I := I) (M := M) g 3 W x
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x a,
          tangentSpaceModelContinuousLinearEquiv (I := I) x b,
          tangentSpaceModelContinuousLinearEquiv (I := I) x c] =
      unitModelTangent (I := I) (M := M) g 3 W x ![a, b, c] := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma koszulPair_eq_smul_dual_linearizedKoszul
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (Zf Yf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    koszulCovGradCovec (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0)
        Zf Yf b =
      ((0 : ℝ) - s) • dualToCotangent (I := I)
        (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Yf b) (Zf b)) := by
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs)
  have h0mem : (0 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    zero_mem_metricPerturbationPathDomain' hδ'_lt
  have hcd := connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    (s₀ := s) (s := 0) hsmem h0mem b (Yf b) (Zf b)
  rw [koszulCovGradCovec, hcd]
  have hlm : ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0).inner b
      (((0 : ℝ) - s) •
        DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) b
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Yf b) (Zf b)))).toLinearMap =
      ((0 : ℝ) - s) •
        (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Yf b) (Zf b)) := by
    apply LinearMap.ext
    intro z
    rw [LinearMap.smul_apply]
    change ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0).inner b
      (((0 : ℝ) - s) • DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) b _)) z = _
    rw [map_smul, smul_apply,
      DifferentialGeometry.Geometry.Operator.inner_metricSharp]
  rw [hlm, dualToCotangent_smul_c]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitEval_bilin_eq (g : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g 0 2) (y : M) (m : Fin 2 → TangentSpace I y) :
    (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
        (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
          S.toSection y) (unitZeroSec (I := I) (M := M) y)) m =
      smoothCcTensorBilinForm (I := I) g S y (m 0) (m 1) := by
  have hm : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rw [ccTensorBilin_apply]
  rw [show ccTensorModel (I := I) g S y ![m 0, m 1] =
      Tensor0SBundle.Tensor0SSpace.toModel
        (ccTensorMultilinear (I := I) g S y : Tensor0SBundle.Tensor0SSpace 2 I y)
        ![m 0, m 1] from rfl]
  conv_lhs => rw [hm]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma velocity_unitEval_domDomCongr_swap
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) :
    (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y) =
      ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
        (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
          (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
            (unitZeroSec (I := I) (M := M) y)) := by
  apply Tensor0SBundle.tensor0SSpace_ext 2 y
  intro m
  change Tensor0SBundle.Tensor0SSpace.eval
      ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y)) m =
    Tensor0SBundle.Tensor0SSpace.eval
      ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y))
      (fun i => m ((Equiv.swap (0 : Fin 2) 1) i))
  have hswapargs : Tensor0SBundle.Tensor0SSpace.eval
      ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y))
      (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) =
      smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 1) (m 0) := by
    change (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
      (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y)) (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) =
      smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 1) (m 0)
    have hswapvec : (fun i => m ((Equiv.swap (0 : Fin 2) 1) i)) = ![m 1, m 0] := by
      funext i
      fin_cases i <;> simp
    rw [hswapvec, unitEval_bilin_eq (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y]
    simp
  have hargs : Tensor0SBundle.Tensor0SSpace.eval
      ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y)) m =
      smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 0) (m 1) := by
    change (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I y) ℝ from
      (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y)) m = _
    rw [unitEval_bilin_eq (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y]
  rw [hargs, hswapargs]
  rw [show smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 0) (m 1) =
      smoothCcTensorBilinForm (I := I) g₀
        (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) y (m 0) (m 1) from rfl]
  rw [show smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (m 1) (m 0) =
      smoothCcTensorBilinForm (I := I) g₀
        (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) y (m 1) (m 0) from rfl]
  rw [smoothCcTensorBilinForm_ccTensor02Symm, smoothCcTensorBilinForm_ccTensor02Symm,
    ccTensorBilinSymm_apply, ccTensorBilinSymm_apply]
  ring

section NormedUnitEvaluation

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma unitEval_tensorSectionMDiffAt (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) :
    TensorSectionMDiffAt (I := I) n
      (fun y : M =>
        (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace n I y from
          W.toSection y) (unitZeroSec (I := I) (M := M) y)) x := by
  have hsm := ContMDiff.clm_bundle_apply (b := id) W.toSection.contMDiff
    (unitZeroSec (I := I) (M := M)).contMDiff
  exact ((hsm x).mdifferentiableAt (by simp))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma unitModel_covGrad_eval (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (x : M) (v : Fin (n + 1) → TangentSpace I x) :
    unitModelTangent (I := I) (M := M) g (n + 1) (covGrad (I := I) (M := M) g 0 n W) x v =
      Tensor0SBundle.Tensor0SSpace.eval
        (show Tensor0SBundle.Tensor0SSpace n I x from
          Tensor0SNabla.tensor0SCovariantDerivative I M n (LeviCivita (I := I) g)
            (fun y : M =>
              (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
                  Tensor0SBundle.Tensor0SSpace n I y from
                W.toSection y) (unitZeroSec (I := I) (M := M) y)) x (v 0))
        (Matrix.vecTail v) := by
  change Tensor0SBundle.Tensor0SSpace.eval
      ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace (n + 1) I x from
        (covGrad (I := I) (M := M) g 0 n W).toSection x)
        (unitZeroSec (I := I) (M := M) x)) v = _
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g 0 n W x
    (unitZeroSec (I := I) (M := M) x) v]
  congr 1
  rw [tensorCovDerivAt_def]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [TensorRSNabla.tensorRSCovariantDerivative_apply (I := I) (M := M) 0 n
    (LeviCivita (I := I) g) W.toSection (unitZeroSec (I := I) (M := M)) x (v 0)]
  rw [show (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g)
      (fun y : M => unitZeroSec (I := I) (M := M) y) x (v 0)) = 0 from
    Tensor0SNabla.tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (LeviCivita (I := I) g) x (v 0)]
  rw [map_zero, sub_zero]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma inverseMetricSharpFib_dualToCotangent (g : SmoothRiemannianMetric I M)
    (x : M) (φ : Module.Dual ℝ (TangentSpace I x)) :
    inverseMetricSharpFib (I := I) g x (dualToCotangent (I := I) φ) =
      DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g x φ := by
  rw [inverseMetricSharpFib_apply, cotangentToDualLinear_apply, cotangentToDual_dualToCotangent]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma cotangentToCLM_smul_c {x : M} (c : ℝ) (β : Tensor0SBundle.Tensor0SSpace 1 I x) :
    cotangentToCLM (I := I) (c • β) = c • cotangentToCLM (I := I) β := by
  apply ContinuousLinearMap.ext
  intro w
  rw [smul_apply]
  rw [show (cotangentToCLM (I := I) (c • β)) w = cotangentToDual (I := I) (c • β) w from rfl]
  rw [show (cotangentToCLM (I := I) β) w = cotangentToDual (I := I) β w from rfl]
  rw [cotangentToDual_apply, cotangentToDual_apply]
  rfl

end NormedUnitEvaluation

section NormedToModelApply

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

lemma toModel_apply_tangent {n : ℕ} (x : M)
    (D : Tensor0SBundle.Tensor0SSpace n I x) (m : Fin n → TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel D m =
      (show ContinuousMultilinearMap ℝ (fun _ : Fin n => TangentSpace I x) ℝ from D) m := rfl

end NormedToModelApply

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem cotangentCov_linearizedKoszul_eval
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    ((cotangentCov (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))).toFun
        (fun b : M => cotangentToCLM (I := I)
          (dualToCotangent (I := I)
            (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Y b) (Z b)))) x (X x)) ζ =
      (1 / 2 : ℝ) *
          (unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, Z x, Y x, ζ]
            + unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
                (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                  (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, Y x, Z x, ζ]
            - unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
                (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                  (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
              (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
              ![(LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                  (fun b => Z b) x (X x), Y x, ζ]
            + unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![Z x, (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Y b) x (X x), ζ]
            + unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![(LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Y b) x (X x), Z x, ζ]
            + unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![Y x, (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Z b) x (X x), ζ]
            - unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![ζ, (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Z b) x (X x), Y x]
            - unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
                (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                  (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                ![ζ, Z x, (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
                    (fun b => Y b) x (X x)]) := by
  classical
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs)
  have h0mem : (0 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    zero_mem_metricPerturbationPathDomain' hδ'_lt
  have hsne : (0 : ℝ) - s ≠ 0 := by
    have h0 : (0 : ℝ) - s < 0 := by linarith [hs.1]
    exact ne_of_lt h0
  have hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (((0 : ℝ) - s) • realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b u w =
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0).inner b u w -
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner b u w := by
    intro b u w
    rw [ccTensorBilin_smul_c,
      realizedVelocityCc_bilin (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' s b u w]
    have haff := metricPerturbationPath_inner_affine (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
      (s₀ := s) (s := 0) hsmem h0mem b u w
    linarith [haff]
  have h996 := koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0)
    (((0 : ℝ) - s) • realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) hbil X Y Z x ζ
  rw [cotangentToDual_dualToCotangent] at h996
  have hθ₀ : (fun b : M => cotangentToCLM (I := I)
        (dualToCotangent (I := I)
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Y b) (Z b)))) =
      ((0 : ℝ) - s)⁻¹ • (fun b : M => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) Z Y b)) := by
    funext b
    rw [Pi.smul_apply,
      koszulPair_eq_smul_dual_linearizedKoszul (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs Z Y b,
      cotangentToCLM_smul_c, smul_smul, inv_mul_cancel₀ hsne, one_smul]
  have hsc := (cotangentCov
      (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ'
        s))).isCovariantDerivativeOnUniv.smul_const
    (σ := fun b : M => cotangentToCLM (I := I)
      (koszulCovGradCovec (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) Z Y b))
    (x := x) (((0 : ℝ) - s)⁻¹)
    (koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 0) Z Y x)
    (Set.mem_univ x)
  rw [ContinuousLinearMap.coe_coe] at h996
  rw [hθ₀, hsc, smul_apply, smul_apply, smul_eq_mul]
  rw [h996]
  simp_rw [unitEvalSection_eval_eq_unitModelTangent]
  simp_rw [iteratedCovGrad_smul_c, covGrad_smul, unitModelTangent_smul_gen]
  field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma velocity_covGrad_swap12
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (a b c : TangentSpace I x) :
    unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, c] =
      unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, c, b] := by
  rw [unitModel_covGrad_eval (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x ![a, b, c],
    (unitModel_covGrad_eval (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x ![a, c, b])]
  simp only [Matrix.cons_val_zero, Matrix.tail_cons]
  have hnat := tensor0SCovariantDerivative_succ_domDomCongr (I := I) (M := M) 1
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (Equiv.swap (0 : Fin 2) 1)
    (fun y : M =>
      (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y))
    (fun y : M =>
      (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
        (unitZeroSec (I := I) (M := M) y))
    x a
    (unitEval_tensorSectionMDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x)
    (unitEval_tensorSectionMDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x)
    (fun y => velocity_unitEval_domDomCongr_swap (I := I) g₀ T T' hδ hδ' s y)
  have happ := congrArg
    (fun T : Tensor0SBundle.Tensor0SSpace 2 I x =>
      Tensor0SBundle.Tensor0SSpace.eval T ![b, c]) hnat
  have happ' : Tensor0SBundle.Tensor0SSpace.eval
      (show Tensor0SBundle.Tensor0SSpace 2 I x from
        Tensor0SNabla.tensor0SCovariantDerivative I M 2
          (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun y : M =>
            (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
                Tensor0SBundle.Tensor0SSpace 2 I y from
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
              (unitZeroSec (I := I) (M := M) y)) x a) ![b, c] =
    Tensor0SBundle.Tensor0SSpace.eval
      (show Tensor0SBundle.Tensor0SSpace 2 I x from
        Tensor0SNabla.tensor0SCovariantDerivative I M 2
          (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun y : M =>
            (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
                Tensor0SBundle.Tensor0SSpace 2 I y from
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection y)
              (unitZeroSec (I := I) (M := M) y)) x a)
      (fun i => (![b, c] : Fin 2 → TangentSpace I x) ((Equiv.swap (0 : Fin 2) 1) i)) := by
    exact happ
  have hvec : (fun i => (![b, c] : Fin 2 → TangentSpace I x) ((Equiv.swap (0 : Fin 2) 1) i)) =
      ![c, b] := by
    funext i
    fin_cases i <;> simp
  rw [hvec] at happ'
  exact happ'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma velocity_covGrad_unitEval_domDomCongr_swap12
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) :
    (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I y from
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (unitZeroSec (I := I) (M := M) y) =
      ContinuousMultilinearMap.domDomCongr (Equiv.swap (1 : Fin 3) 2)
        (show ContinuousMultilinearMap ℝ (fun _ : Fin 3 => TangentSpace I y) ℝ from
          (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I y from
            (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
            (unitZeroSec (I := I) (M := M) y)) := by
  apply Tensor0SBundle.tensor0SSpace_ext 3 y
  intro m
  change Tensor0SBundle.Tensor0SSpace.eval
      ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 3 I y from
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (unitZeroSec (I := I) (M := M) y)) m =
    Tensor0SBundle.Tensor0SSpace.eval
      ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 3 I y from
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (unitZeroSec (I := I) (M := M) y))
      (fun i => m ((Equiv.swap (1 : Fin 3) 2) i))
  have h1 : ∀ (mm : Fin 3 → TangentSpace I y),
      Tensor0SBundle.Tensor0SSpace.eval
        ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I y from
            (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
            (unitZeroSec (I := I) (M := M) y)) mm =
      unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) y mm := fun mm => rfl
  rw [h1, h1]
  have hm : m = ![m 0, m 1, m 2] := by
    funext i
    fin_cases i <;> simp
  have hmσ : (fun i => m ((Equiv.swap (1 : Fin 3) 2) i)) = ![m 0, m 2, m 1] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hmσ]
  conv_lhs => rw [hm]
  exact velocity_covGrad_swap12 (I := I) g₀ T T' hδ hδ' s y (m 0) (m 1) (m 2)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma velocity_secondCovGrad_swap23
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (a b c d : TangentSpace I x) :
    unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
        (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, c, d] =
      unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
        (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, d, c] := by
  have hunf : iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) =
      covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 3
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) := rfl
  rw [hunf]
  rw [unitModel_covGrad_eval (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
      (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, c, d],
    (unitModel_covGrad_eval (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
      (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![a, b, d, c])]
  simp only [Matrix.cons_val_zero, Matrix.tail_cons]
  have hnat := tensor0SCovariantDerivative_succ_domDomCongr (I := I) (M := M) 2
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (Equiv.swap (1 : Fin 3) 2)
    (fun y : M =>
      (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I y from
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (unitZeroSec (I := I) (M := M) y))
    (fun y : M =>
      (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I y from
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
        (unitZeroSec (I := I) (M := M) y))
    x a
    (unitEval_tensorSectionMDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
      (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x)
    (unitEval_tensorSectionMDiffAt (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
      (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x)
    (fun y => velocity_covGrad_unitEval_domDomCongr_swap12 (I := I) g₀ T T' hδ hδ' s y)
  have happ := congrArg
    (fun T : Tensor0SBundle.Tensor0SSpace 3 I x =>
      Tensor0SBundle.Tensor0SSpace.eval T ![b, c, d]) hnat
  have happ' : Tensor0SBundle.Tensor0SSpace.eval
      (show Tensor0SBundle.Tensor0SSpace 3 I x from
        Tensor0SNabla.tensor0SCovariantDerivative I M 3
          (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun y : M =>
            (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
                Tensor0SBundle.Tensor0SSpace 3 I y from
              (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
              (unitZeroSec (I := I) (M := M) y)) x a) ![b, c, d] =
    Tensor0SBundle.Tensor0SSpace.eval
      (show Tensor0SBundle.Tensor0SSpace 3 I x from
        Tensor0SNabla.tensor0SCovariantDerivative I M 3
          (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun y : M =>
            (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
                Tensor0SBundle.Tensor0SSpace 3 I y from
              (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
              (unitZeroSec (I := I) (M := M) y)) x a)
      (fun i => (![b, c, d] : Fin 3 → TangentSpace I x) ((Equiv.swap (1 : Fin 3) 2) i)) := by
    exact happ
  have hvec : (fun i => (![b, c, d] : Fin 3 → TangentSpace I x) ((Equiv.swap (1 : Fin 3) 2) i)) =
      ![b, d, c] := by
    funext i
    fin_cases i <;> simp [Equiv.swap_apply_def]
  rw [hvec] at happ'
  exact happ'

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lkc_eq_endpoint_flat
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (b : M) (u ζ : TangentSpace I b) :
    linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b u ζ =
      (1 - s)⁻¹ •
        ((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
          (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b u ζ)).toLinearMap := by
  classical
  have h1mem : (1 : ℝ) ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    one_mem_metricPerturbationPathDomain hδ_lt
  have hsmem : s ∈ metricPerturbationPathDomain (δ := δ) (δ' := δ') :=
    Icc_subset_metricPerturbationPathDomain hδ_lt hδ'_lt (Set.mem_Icc_of_Ioo hs)
  have hne : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (ne_of_gt hs.2)
  ext z
  have hkey := connectionDifference_metricPerturbationPath_eq_smul_sharp (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ'
    hsmem h1mem b u ζ
  have hinner : (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
      (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b u ζ) z =
      (1 - s) *
        linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b u ζ z := by
    rw [hkey, map_smul, smul_apply, smul_eq_mul,
      DifferentialGeometry.Geometry.Operator.inner_metricSharp]
  rw [LinearMap.smul_apply]
  rw [show (((metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
      (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b u ζ)).toLinearMap) z =
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1).inner b
        (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b u ζ) z from rfl]
  rw [hinner, smul_eq_mul]
  field_simp

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma lkc_basis_contMDiffOn
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (α : M) (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M =>
        linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source := by
  classical
  have hΛ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b))) :=
    PDE.DeTurck.connectionDifference_contMDiff (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      Z.contMDiff Y.contMDiff
  have hflat : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
      (fun b : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) b
        (g0FlatCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) b
          (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)))) :=
    ContMDiff.clm_bundle_apply (b := id)
      (g0FlatField_contMDiff (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)) hΛ
  set Kf : Cₛ^∞⟮I; Tensor0SBundle.Tensor0SModel 1 ℝ E,
      (fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z)⟯ :=
    ⟨fun b : M => g0FlatCLM (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1) b
      (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' 1)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)), hflat⟩ with hKf
  have hbase := cotangentSection_chartComponent_contMDiffOn (I := I) Kf α j
  have heq : ∀ b ∈ (chartAt H α).source,
      linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) =
        (1 - s)⁻¹ *
          Tensor0SBundle.Tensor0SSpace.toModel (Kf b)
            (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b) := by
    intro b _
    rw [lkc_eq_endpoint_flat (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs b (Z b) (Y b)]
    rw [LinearMap.smul_apply, smul_eq_mul]
    congr 1
  have hcomb : ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => (1 - s)⁻¹ *
        Tensor0SBundle.Tensor0SSpace.toModel (Kf b)
          (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j b))
      (chartAt H α).source :=
    contMDiffOn_const.mul hbase
  exact hcomb.congr heq

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma metricSharp_linearizedKoszulCovec_contMDiff
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)))) := by
  apply metricSharp_contMDiff_total (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (cv := fun b : M =>
      linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b))
  intro α j
  exact lkc_basis_contMDiffOn (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs Y Z α j

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem covDerivLinearizedConn_inner_towers
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s).inner x
        (covDerivLinearizedConn (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)
          (fun b => X b) (fun b => Y b) (fun b => Z b) x) ζ =
      (1 / 2 : ℝ) *
        (unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
            (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, Y x, Z x, ζ]
          + unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, Z x, Y x, ζ]
          - unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x ![X x, ζ, Y x, Z x]) := by
  classical
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) y)
          (dualToCotangent (I := I)
            (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (Z y) (Y y))))) x := by
    have hfun : (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
        ((inverseMetricSharpFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) y)
          (dualToCotangent (I := I)
            (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (Z y) (Y y))))) =
        (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y
          (DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) y
            (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (Z y) (Y y)))) := by
      funext y
      rw [inverseMetricSharpFib_dualToCotangent]
    rw [hfun]
    exact ((metricSharp_linearizedKoszulCovec_contMDiff (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs Y Z
      x).mdifferentiableAt
      (by simp))
  have hpar := inverseMetricSharpField_covGrad_eq_zero
    (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (fun y : M => dualToCotangent (I := I)
      (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y (Z y) (Y y)))
    hβ (X x)
  have hfield : (fun b : M =>
      linearizedConnSharp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)) =
      (fun b : M => (inverseMetricSharpFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) b)
        (dualToCotangent (I := I)
          (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
            (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) b (Z b) (Y b)))) := by
    funext b
    rw [inverseMetricSharpFib_dualToCotangent]
    rfl
  rw [covDerivLinearizedConn]
  rw [map_sub, map_sub, sub_apply, sub_apply]
  rw [hfield, hpar]
  rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_dualToCotangent,
    ContinuousLinearMap.coe_coe]
  rw [cotangentCov_linearizedKoszul_eval (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs X Z Y x ζ]
  rw [show linearizedConnSharp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x (Z x)
      (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (fun b => X b) (fun b => Y b) x) =
    DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
      (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x (Z x)
        (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun b => X b) (fun b => Y b) x)) from rfl]
  rw [show linearizedConnSharp (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x
      (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
        (fun b => X b) (fun b => Z b) x) (Y x) =
    DifferentialGeometry.Geometry.Operator.metricSharp (I := I)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
      (linearizedKoszulCovec (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) x
        (covApply (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (fun b => X b) (fun b => Z b) x) (Y x)) from rfl]
  rw [DifferentialGeometry.Geometry.Operator.inner_metricSharp,
    DifferentialGeometry.Geometry.Operator.inner_metricSharp]
  rw [linearizedKoszulCovec_apply, linearizedKoszulCovec_apply]
  rw [covApply_apply, covApply_apply]
  simp_rw [unitModel_three_apply_tangent]
  ring

private def perm4_1023 : Equiv.Perm (Fin 4) :=
  permOfImages ![1, 0, 2, 3] ![1, 0, 2, 3] (by decide) (by decide)

private lemma vec4_update_zero {F : Type*} (a b c d z : F) :
    Function.update ![a, b, c, d] 0 z = ![z, b, c, d] := by
  funext k
  fin_cases k <;> simp [Function.update]

private lemma vec4_update_three {F : Type*} (a b c d z : F) :
    Function.update ![a, b, c, d] 3 z = ![a, b, c, z] := by
  funext k
  fin_cases k <;> simp [Function.update]

private def cmmSlotPairCLM (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (p q : E) :
    E →L[ℝ] E →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun om => ContinuousMultilinearMap.toContinuousLinearMap
        (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![(0 : E), p, q, om] (0 : Fin 4)
      map_add' := fun om om' => by
        apply ContinuousLinearMap.ext
        intro u
        rw [add_apply]
        change (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
            (Function.update ![(0 : E), p, q, om + om'] 0 u) =
          (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
              (Function.update ![(0 : E), p, q, om] 0 u) +
            (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
              (Function.update ![(0 : E), p, q, om'] 0 u)
        rw [vec4_update_zero, vec4_update_zero, vec4_update_zero]
        have hupd : (![u, p, q, om + om'] : Fin 4 → E) =
            Function.update ![u, p, q, om] 3 (om + om') := by
          rw [vec4_update_three]
        rw [hupd]
        rw [ContinuousMultilinearMap.map_update_add
          (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![u, p, q, om] 3 om om']
        rw [vec4_update_three, vec4_update_three]
      map_smul' := fun c om => by
        apply ContinuousLinearMap.ext
        intro u
        rw [RingHom.id_apply, smul_apply]
        change (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
            (Function.update ![(0 : E), p, q, (c • om)] 0 u) =
          c • (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
              (Function.update ![(0 : E), p, q, om] 0 u)
        rw [vec4_update_zero, vec4_update_zero]
        have hupd : (![u, p, q, (c • om)] : Fin 4 → E) =
            Function.update ![u, p, q, om] 3 (c • om) := by
          rw [vec4_update_three]
        rw [hupd]
        rw [ContinuousMultilinearMap.map_update_smul
          (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![u, p, q, om] 3 c om]
        rw [vec4_update_three] }

omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorRank4OuterSlotBilinearCLM_apply (D : Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (p q om u : E) :
    cmmSlotPairCLM (E := E) D p q om u = D ![u, p, q, om] := by
  change (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ)
      (Function.update ![(0 : E), p, q, om] 0 u) = D ![u, p, q, om]
  rw [vec4_update_zero]

private def sharpCovCLM (g₁ : SmoothRiemannianMetric I M) (x : M) :
    (E →L[ℝ] ℝ) →L[ℝ] E :=
  (cometricLmodel (I := I) g₁ x).comp (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private def tangentSharpCovCLM (g₁ : SmoothRiemannianMetric I M) (x : M)
    (φ : E →L[ℝ] ℝ) : TangentSpace I x :=
  tangentOfModel (I := I) x (sharpCovCLM (I := I) (M := M) g₁ x φ)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private def modelBasisTangent (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) :
    Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
  B.map (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm.toLinearEquiv

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma tangent_model_equiv_tangentOfModel (x : M) (u : E) :
    tangentSpaceModelContinuousLinearEquiv (I := I) x (tangentOfModel (I := I) x u) = u := by
  exact ContinuousLinearEquiv.apply_symm_apply _ _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [NeZero (Module.finrank ℝ E)]
    [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
private lemma modelBasisTangent_apply (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (i : Fin (Module.finrank ℝ E)) :
    modelBasisTangent (I := I) x B i = tangentOfModel (I := I) x (B i) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma tangentSharpCovCLM_inner (g₁ : SmoothRiemannianMetric I M) (x : M)
    (φ : E →L[ℝ] ℝ) (u : TangentSpace I x) :
    g₁.inner x (tangentSharpCovCLM (I := I) (M := M) g₁ x φ) u =
      φ (tangentSpaceModelContinuousLinearEquiv (I := I) x u) := by
  rw [tangentSharpCovCLM, tangentOfModel_eq]
  change g₁.inner x
      (cometricLmodel (I := I) g₁ x
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ)) u = _
  exact cometricLmodel_covectorOfCLM_inner (I := I) g₁ x φ u

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sharpCovCLM_apply (g₁ : SmoothRiemannianMetric I M) (x : M) (φ : E →L[ℝ] ℝ) :
    sharpCovCLM (I := I) (M := M) g₁ x φ =
      cometricLmodel (I := I) g₁ x
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E) φ) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma inner_sharpCovCLM (g₁ : SmoothRiemannianMetric I M) (x : M)
    (φ : E →L[ℝ] ℝ) (u : TangentSpace I x) :
    g₁.inner x (sharpCovCLM (I := I) (M := M) g₁ x φ) u = φ (u : E) := by
  rw [sharpCovCLM_apply]
  exact cometricLmodel_covectorOfCLM_inner (I := I) g₁ x φ u

section NormedContinuousDualBasis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

lemma cDualBasis_eq_coord (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
    (k : Fin (Module.finrank ℝ E)) :
    B.cDualBasis k = LinearMap.toContinuousLinearMap (B.coord k) := by
  rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
  exact congrArg (fun L : E →ₗ[ℝ] ℝ => LinearMap.toContinuousLinearMap L)
    (congrFun (Module.Basis.coe_dualBasis B) k)

end NormedContinuousDualBasis

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sharp_dual_coeff_symm (g₁ : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (k l : Fin (Module.finrank ℝ E)) :
    B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) =
      B.cDualBasis k (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis l)) := by
  rw [← inner_sharpCovCLM (I := I) g₁ x (B.cDualBasis l)
    (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))]
  rw [← inner_sharpCovCLM (I := I) g₁ x (B.cDualBasis k)
    (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis l))]
  exact g₁.symm x _ _

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma sharpCov_basis_expand (g₁ : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (k : Fin (Module.finrank ℝ E)) :
    sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k) =
      ∑ l : Fin (Module.finrank ℝ E),
        (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) • B l := by
  have hl : ∀ l : Fin (Module.finrank ℝ E),
      B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) =
        B.repr (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) l := by
    intro l
    rw [cDualBasis_eq_coord (E := E)]
    rfl
  rw [show (∑ l : Fin (Module.finrank ℝ E),
      (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) • B l) =
      ∑ l : Fin (Module.finrank ℝ E),
        (B.repr (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) l) • B l from
    Finset.sum_congr rfl (fun l _ => by rw [hl l])]
  exact (B.sum_repr (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))).symm

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma bilinCLM_diag_swap (g₁ : SmoothRiemannianMetric I M) (x : M)
    (B : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E) (Λ : E →L[ℝ] E →L[ℝ] ℝ) :
    (∑ k : Fin (Module.finrank ℝ E),
        Λ (B k) (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) =
      ∑ k : Fin (Module.finrank ℝ E),
        Λ (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)) (B k) := by
  have hexp : ∀ k, sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k) =
      ∑ l : Fin (Module.finrank ℝ E),
        (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) • B l :=
    fun k => sharpCov_basis_expand (I := I) g₁ x B k
  calc
    (∑ k : Fin (Module.finrank ℝ E),
        Λ (B k) (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k)))
        = ∑ k : Fin (Module.finrank ℝ E), ∑ l : Fin (Module.finrank ℝ E),
            (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) *
              Λ (B k) (B l) := by
          refine Finset.sum_congr rfl (fun k _ => ?_)
          conv_lhs => rw [hexp k]
          rw [map_sum]
          refine Finset.sum_congr rfl (fun l _ => ?_)
          rw [map_smul, smul_eq_mul]
    _ = ∑ l : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
            (B.cDualBasis l (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis k))) *
              Λ (B k) (B l) := Finset.sum_comm
    _ = ∑ l : Fin (Module.finrank ℝ E), ∑ k : Fin (Module.finrank ℝ E),
            (B.cDualBasis k (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis l))) *
              Λ (B k) (B l) := by
          refine Finset.sum_congr rfl (fun l _ => Finset.sum_congr rfl (fun k _ => ?_))
          rw [sharp_dual_coeff_symm (I := I) g₁ x B l k]
    _ = ∑ l : Fin (Module.finrank ℝ E),
            Λ (sharpCovCLM (I := I) (M := M) g₁ x (B.cDualBasis l)) (B l) := by
          refine Finset.sum_congr rfl (fun l _ => ?_)
          conv_rhs => rw [hexp l]
          rw [map_sum, sum_apply]
          refine Finset.sum_congr rfl (fun k _ => ?_)
          rw [map_smul, smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotPair_trace_basis_indep (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (p q : E) :
    (∑ i : Fin (Module.finrank ℝ E),
        D ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i)]) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![(Module.finBasis ℝ E k : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k)] := by
  have h := cDualBasis_trace_basis_indep (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
    ((cmmSlotPairCLM (E := E) D p q).comp (sharpCovCLM (I := I) (M := M) g₁ x))
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ((cmmSlotPairCLM (E := E) D p q).comp (sharpCovCLM (I := I) (M := M) g₁ x))
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis k) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E k)) =
      ∑ i : Fin (Module.finrank ℝ E),
        D ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i)] from
    Finset.sum_congr rfl (fun i _ => by
      rw [ContinuousLinearMap.comp_apply, tensorRank4OuterSlotBilinearCLM_apply])] at h
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ((cmmSlotPairCLM (E := E) D p q).comp (sharpCovCLM (I := I) (M := M) g₁ x))
        ((Module.finBasis ℝ E).cDualBasis k) ((Module.finBasis ℝ E) k)) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![(Module.finBasis ℝ E k : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k)] from
    Finset.sum_congr rfl (fun k _ => by
      rw [ContinuousLinearMap.comp_apply, tensorRank4OuterSlotBilinearCLM_apply])] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotPair_trace_swap (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (p q : E) :
    (∑ i : Fin (Module.finrank ℝ E),
        D ![(DifferentialGeometry.Tensor.Coordinates.chartModelBasis E i : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i)]) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k), p, q,
          (Module.finBasis ℝ E k : E)] := by
  rw [slotPair_trace_basis_indep (I := I) g₁ x D p q]
  have hswap := bilinCLM_diag_swap (I := I) g₁ x (Module.finBasis ℝ E)
    ((cmmSlotPairCLM (E := E) D p q).flip)
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ((cmmSlotPairCLM (E := E) D p q).flip) ((Module.finBasis ℝ E) k)
        (sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k))) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![(Module.finBasis ℝ E k : E), p, q,
          sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k)] from
    Finset.sum_congr rfl (fun k _ => by
      rw [ContinuousLinearMap.flip_apply, tensorRank4OuterSlotBilinearCLM_apply])] at hswap
  rw [show (∑ k : Fin (Module.finrank ℝ E),
      ((cmmSlotPairCLM (E := E) D p q).flip)
        (sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k))
        ((Module.finBasis ℝ E) k)) =
      ∑ k : Fin (Module.finrank ℝ E),
        D ![sharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k), p, q,
          (Module.finBasis ℝ E k : E)] from
    Finset.sum_congr rfl (fun k _ => by
      rw [ContinuousLinearMap.flip_apply, tensorRank4OuterSlotBilinearCLM_apply])] at hswap
  exact hswap

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotPair_trace_swap_tangent (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 4 I x) (p q : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D
          ![DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i, p, q,
            tangentSharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i)]) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D
          ![tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((Module.finBasis ℝ E).cDualBasis k), p, q,
            modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] := by
  change (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
          tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x q,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i))]) =
    ∑ k : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x
            (tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((Module.finBasis ℝ E).cDualBasis k)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x q,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (modelBasisTangent (I := I) x (Module.finBasis ℝ E) k)]
  have h := slotPair_trace_swap (I := I) g₁ x
    (Tensor0SBundle.Tensor0SSpace.toModel D)
    (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
    (tangentSpaceModelContinuousLinearEquiv (I := I) x q)
  simpa only [tangentSharpCovCLM, modelBasisTangent_apply,
    DifferentialGeometry.Tensor.Coordinates.tangent_model_equiv_centered_chart_basis, tangent_model_equiv_tangentOfModel] using h

private def perm4_1032 : Equiv.Perm (Fin 4) :=
  permOfImages ![1, 0, 3, 2] ![1, 0, 3, 2] (by decide) (by decide)

omit [NeZero (Module.finrank ℝ E)] in
private lemma domDomCongr_0312_eval (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (a b c d : E) :
    ContinuousMultilinearMap.domDomCongr perm40312
      (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![a, b, c, d] = D ![a, d, b, c] := by
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma domDomCongr_1032_eval (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (a b c d : E) :
    ContinuousMultilinearMap.domDomCongr perm4_1032
      (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![a, b, c, d] = D ![b, a, d, c] := by
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma domDomCongr_1203_eval (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (a b c d : E) :
    ContinuousMultilinearMap.domDomCongr perm41203
      (D : ContinuousMultilinearMap ℝ (fun _ : Fin 4 => E) ℝ) ![a, b, c, d] = D ![b, c, a, d] := by
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma eval_domDomCongr_0312 (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.eval
        (Tensor0SBundle.Tensor0SSpace.domDomCongr D perm40312) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.eval D ![a, d, b, c] := by
  rw [Tensor0SBundle.Tensor0SSpace.eval_domDomCongr]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma eval_domDomCongr_1203 (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.eval
        (Tensor0SBundle.Tensor0SSpace.domDomCongr D perm41203) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.eval D ![b, c, a, d] := by
  rw [Tensor0SBundle.Tensor0SSpace.eval_domDomCongr]
  congr 1
  funext i
  fin_cases i <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private lemma slotPair_diag_swap_tangent (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 4 I x) (p q : TangentSpace I x) :
    (∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D
          ![p, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i,
            tangentSharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i), q]) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D
          ![p, tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i),
            DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i, q] := by
  change (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x q]) =
    ∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (tangentSharpCovCLM (I := I) (M := M) g₁ x
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i)),
          tangentSpaceModelContinuousLinearEquiv (I := I) x
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
          tangentSpaceModelContinuousLinearEquiv (I := I) x q]
  have hswap := bilinCLM_diag_swap (I := I) g₁ x (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E)
    ((cmmSlotPairCLM (E := E)
      (ContinuousMultilinearMap.domDomCongr perm4_1032
        (Tensor0SBundle.Tensor0SSpace.toModel D))
      (tangentSpaceModelContinuousLinearEquiv (I := I) x p)
      (tangentSpaceModelContinuousLinearEquiv (I := I) x q)).flip)
  simpa only [ContinuousLinearMap.flip_apply, tensorRank4OuterSlotBilinearCLM_apply,
    domDomCongr_1032_eval, DifferentialGeometry.Tensor.Coordinates.tangent_model_equiv_centered_chart_basis,
    tangentSharpCovCLM, tangent_model_equiv_tangentOfModel] using hswap

private lemma finCons_vec3_eq {F : Type*} (a b c d : F) :
    (Fin.cons a ![b, c, d] : Fin 4 → F) = ![a, b, c, d] := by
  funext i
  fin_cases i <;> rfl

private lemma finCons_cons_pair_eq {F : Type*} (a b : F) (v : Fin 2 → F) :
    (Fin.cons a (Fin.cons b v) : Fin 4 → F) = ![a, b, v 0, v 1] := by
  funext i
  fin_cases i <;> rfl

omit [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem linearizedRicciAt_eq_lichnerowicz_velocitySecondCovGrad
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) (x : M) (v : Fin 2 → TangentSpace I x) :
    linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
      unitModelTangent (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
          (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s)) x v := by
  classical
  have hD4rfl : ∀ (m : Fin 4 → TangentSpace I x),
      unitModelTangent (I := I) (M := M) g₀ 4 (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s) x m =
        unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x m := fun m => rfl
  have hconv : ∀ k : Fin (Module.finrank ℝ E),
      sharpCovCLM (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                  ((Module.finBasis ℝ E).cDualBasis k) =
        cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)) := fun k => rfl
  have hRHS : unitModelTangent (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ 4 2
        (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
        (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s)) x v =
      (1 / 2 : ℝ) *
        ((∑ k : Fin (Module.finrank ℝ E),
            unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                  ![tangentSharpCovCLM (I := I) (M := M)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                    ((Module.finBasis ℝ E).cDualBasis k), v 0, v 1,
                    modelBasisTangent (I := I) x (Module.finBasis ℝ E) k])
          + (∑ k : Fin (Module.finrank ℝ E),
              unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                  ![tangentSharpCovCLM (I := I) (M := M)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                    ((Module.finBasis ℝ E).cDualBasis k), v 1, v 0,
                    modelBasisTangent (I := I) x (Module.finBasis ℝ E) k])
          - (∑ k : Fin (Module.finrank ℝ E),
              unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                  ![tangentSharpCovCLM (I := I) (M := M)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                    ((Module.finBasis ℝ E).cDualBasis k),
                    modelBasisTangent (I := I) x (Module.finBasis ℝ E) k, v 0, v 1]))
      - (1 / 2 : ℝ) *
          (∑ k : Fin (Module.finrank ℝ E),
            unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                  ![v 0, v 1, tangentSharpCovCLM (I := I) (M := M)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                    ((Module.finBasis ℝ E).cDualBasis k),
                    modelBasisTangent (I := I) x (Module.finBasis ℝ E) k]) := by
    rw [show linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s =
        ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) -
          (1 / 2 : ℝ) • traceHessianCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) from rfl]
    rw [operatorFieldApplication_sub_left, operatorFieldApplication_smul_left,
      unitModelTangent_sub_gen, unitModelTangent_smul_gen]
    rw [unitModelTangent_eq_unitModel, unitModelTangent_eq_unitModel]
    rw [ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i))]
    rw [traceHessianCoeff_apply_eq (I := I) (M := M) g₀
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s) x
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i))]
    simp_rw [unitModel_eq_unitModelTangent_modelArgs]
    have hargsFront : ∀ (k : Fin (Module.finrank ℝ E)) (p q : TangentSpace I x),
        (fun i => tangentOfModel (I := I) x
          ((Fin.cons
            (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x p,
              tangentSpaceModelContinuousLinearEquiv (I := I) x q,
              (Module.finBasis ℝ E) k] : Fin 4 → E) i)) =
          ![tangentSharpCovCLM (I := I) (M := M)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              ((Module.finBasis ℝ E).cDualBasis k), p, q,
            modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] := by
      intro k p q
      funext i
      fin_cases i <;> simp [tangentSharpCovCLM, modelBasisTangent_apply, tangentOfModel, ← hconv k]
    have hargsPair : ∀ k : Fin (Module.finrank ℝ E),
        (fun i => tangentOfModel (I := I) x
          ((Fin.cons
            (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k)
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))) : Fin 4 → E) i)) =
          ![tangentSharpCovCLM (I := I) (M := M)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              ((Module.finBasis ℝ E).cDualBasis k),
            modelBasisTangent (I := I) x (Module.finBasis ℝ E) k, v 0, v 1] := by
      intro k
      funext i
      fin_cases i
      · simp [tangentSharpCovCLM, modelBasisTangent_apply, tangentOfModel, ← hconv k]
      · simp [tangentSharpCovCLM, modelBasisTangent_apply, tangentOfModel, ← hconv k]
      · exact ContinuousLinearEquiv.symm_apply_apply _ _
      · exact ContinuousLinearEquiv.symm_apply_apply _ _
    have htrace : ∀ k : Fin (Module.finrank ℝ E),
        ContinuousMultilinearMap.domDomCongr traceHessianSlotPerm
            (Tensor0SBundle.Tensor0SSpace.toModel
              ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
                  Tensor0SBundle.Tensor0SSpace 4 I x from
                (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s).toSection x)
                (unitTensor (I := I) (M := M) x)))
            (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              (Fin.cons ((Module.finBasis ℝ E) k)
                (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j)))) =
        unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                  ![v 0, v 1, tangentSharpCovCLM (I := I) (M := M)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                    ((Module.finBasis ℝ E).cDualBasis k),
                    modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] := by
      intro k
      rw [ContinuousMultilinearMap.domDomCongr_apply]
      change unitModel (I := I) (M := M) g₀ 4
          (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s) x _ = _
      rw [unitModel_eq_unitModelTangent_modelArgs]
      have hp0 : traceHessianSlotPerm 0 = 2 := by decide
      have hp1 : traceHessianSlotPerm 1 = 3 := by decide
      have hp2 : traceHessianSlotPerm 2 = 0 := by decide
      have hp3 : traceHessianSlotPerm 3 = 1 := by decide
      have hargs : (fun i => tangentOfModel (I := I) x
          ((Fin.cons
            (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k)
              (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))) : Fin 4 → E)
            (traceHessianSlotPerm i))) =
        ![v 0, v 1, tangentSharpCovCLM (I := I) (M := M)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
          ((Module.finBasis ℝ E).cDualBasis k),
          modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] := by
        funext i
        fin_cases i
        · have h := congrFun (hargsPair k) (traceHessianSlotPerm (0 : Fin 4))
          rw [hp0] at h
          exact h
        · have h := congrFun (hargsPair k) (traceHessianSlotPerm (1 : Fin 4))
          rw [hp1] at h
          exact h
        · have h := congrFun (hargsPair k) (traceHessianSlotPerm (2 : Fin 4))
          rw [hp2] at h
          exact h
        · have h := congrFun (hargsPair k) (traceHessianSlotPerm (3 : Fin 4))
          rw [hp3] at h
          exact h
      rw [hargs]
      exact hD4rfl _
    simp_rw [hargsFront, hargsPair, hD4rfl]
    rw [show (∑ k : Fin (Module.finrank ℝ E),
        ContinuousMultilinearMap.domDomCongr traceHessianSlotPerm
            (Tensor0SBundle.Tensor0SSpace.toModel
              ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
                  Tensor0SBundle.Tensor0SSpace 4 I x from
                (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s).toSection x)
                (unitTensor (I := I) (M := M) x)))
            (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              (Fin.cons ((Module.finBasis ℝ E) k)
                (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x (v j))))) =
        ∑ k : Fin (Module.finrank ℝ E),
          unitModelTangent (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 4
              (iteratedCovGrad (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2 2
                (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x
                  ![v 0, v 1, tangentSharpCovCLM (I := I) (M := M)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
                    ((Module.finBasis ℝ E).cDualBasis k),
                    modelBasisTangent (I := I) x (Module.finBasis ℝ E) k] from
      Finset.sum_congr rfl (fun k _ => htrace k)]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hRHS]
  let g₁ : SmoothRiemannianMetric I M :=
    metricPerturbationPath (I := I) g₀ T T' hδ hδ' s
  let W : SmoothCcTensor g₁ 0 2 := realizedVelocityCc (I := I) g₀ T T' hδ hδ' s
  let D : Tensor0SBundle.Tensor0SSpace 4 I x :=
    unitEvalSection (I := I) (M := M) g₁ 4 (iteratedCovGrad (I := I) g₁ 0 2 2 W) x
  let Bc : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x
  let Tc : Fin (Module.finrank ℝ E) → TangentSpace I x := fun i =>
    tangentSharpCovCLM (I := I) (M := M) g₁ x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).cDualBasis i)
  let Bm : Module.Basis (Fin (Module.finrank ℝ E)) ℝ (TangentSpace I x) :=
    modelBasisTangent (I := I) x (Module.finBasis ℝ E)
  let Tm : Fin (Module.finrank ℝ E) → TangentSpace I x := fun k =>
    tangentSharpCovCLM (I := I) (M := M) g₁ x ((Module.finBasis ℝ E).cDualBasis k)
  have hks := linearizedRicciAt_eq_palatini_covDeriv (I := I) (g₀ := g₀) (T := T) (T' := T')
    (x := x) (v := v 0) (w := v 1) hδ_lt hδ hδ'_lt hδ' (s₀ := s) hs
  rw [hks]
  change (∑ i : Fin (Module.finrank ℝ E),
      Bc.repr
        (covDerivLinearizedConn (I := I) g₁ W
            (smoothExtensionTangent (I := I) x (Bc i))
            (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (v 1)) x -
          covDerivLinearizedConn (I := I) g₁ W
            (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (Bc i))
            (smoothExtensionTangent (I := I) x (v 1)) x) i) =
    (1 / 2 : ℝ) *
        (((∑ k : Fin (Module.finrank ℝ E),
            Tensor0SBundle.Tensor0SSpace.eval D ![Tm k, v 0, v 1, Bm k]) +
          (∑ k : Fin (Module.finrank ℝ E),
            Tensor0SBundle.Tensor0SSpace.eval D ![Tm k, v 1, v 0, Bm k])) -
        (∑ k : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.eval D ![Tm k, Bm k, v 0, v 1])) -
      (1 / 2 : ℝ) *
        (∑ k : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.eval D ![v 0, v 1, Tm k, Bm k])
  have hsum : ∀ i : Fin (Module.finrank ℝ E),
      Bc.repr
        (covDerivLinearizedConn (I := I) g₁ W
            (smoothExtensionTangent (I := I) x (Bc i))
            (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (v 1)) x -
          covDerivLinearizedConn (I := I) g₁ W
            (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (Bc i))
            (smoothExtensionTangent (I := I) x (v 1)) x) i =
        (1 / 2 : ℝ) *
            (Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, v 0, v 1, Tc i] +
              Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, v 1, v 0, Tc i] -
              Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, Tc i, v 0, v 1]) -
          (1 / 2 : ℝ) *
            (Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i] +
              Tensor0SBundle.Tensor0SSpace.eval D ![v 0, v 1, Bc i, Tc i] -
              Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Tc i, Bc i, v 1]) := by
    intro i
    have hrepr : ∀ W₀ : TangentSpace I x,
        Bc.repr W₀ i = g₁.inner x W₀ (Tc i) := by
      intro W₀
      simp only [Bc, Tc, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_repr]
      rw [g₁.symm x W₀]
      rw [tangentSharpCovCLM_inner, DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply,
        cDualBasis_eq_coord]
      rfl
    rw [map_sub, Finsupp.sub_apply, hrepr, hrepr]
    let Bi : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (Bc i),
        smoothExtensionTangent_contMDiff (I := I) x (Bc i)⟩
    let V0f : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (v 0),
        smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩
    let V1f : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (v 1),
        smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩
    have hBix : (Bi x : TangentSpace I x) = Bc i := by
      change smoothExtensionTangent (I := I) x (Bc i) x = Bc i
      exact smoothExtensionTangent_eq (I := I) x (Bc i)
    have hV0x : (V0f x : TangentSpace I x) = v 0 := by
      change smoothExtensionTangent (I := I) x (v 0) x = v 0
      exact smoothExtensionTangent_eq (I := I) x (v 0)
    have hV1x : (V1f x : TangentSpace I x) = v 1 := by
      change smoothExtensionTangent (I := I) x (v 1) x = v 1
      exact smoothExtensionTangent_eq (I := I) x (v 1)
    have hA := covDerivLinearizedConn_inner_towers (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs
      Bi V0f V1f x (Tc i)
    have hB := covDerivLinearizedConn_inner_towers (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' hs
      V0f Bi V1f x (Tc i)
    rw [hBix, hV0x, hV1x] at hA hB
    change g₁.inner x
        (covDerivLinearizedConn (I := I) g₁ W
          (smoothExtensionTangent (I := I) x (Bc i))
          (smoothExtensionTangent (I := I) x (v 0))
          (smoothExtensionTangent (I := I) x (v 1)) x) (Tc i) =
      (1 / 2 : ℝ) *
        (Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, v 0, v 1, Tc i] +
          Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, v 1, v 0, Tc i] -
          Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, Tc i, v 0, v 1]) at hA
    change g₁.inner x
        (covDerivLinearizedConn (I := I) g₁ W
          (smoothExtensionTangent (I := I) x (v 0))
          (smoothExtensionTangent (I := I) x (Bc i))
          (smoothExtensionTangent (I := I) x (v 1)) x) (Tc i) =
      (1 / 2 : ℝ) *
        (Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i] +
          Tensor0SBundle.Tensor0SSpace.eval D ![v 0, v 1, Bc i, Tc i] -
          Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Tc i, Bc i, v 1]) at hB
    exact congrArg₂ (fun a b : ℝ => a - b) hA hB
  simp_rw [hsum]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have hTA1 : (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, v 0, v 1, Tc i]) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D ![Tm k, v 0, v 1, Bm k] := by
    simpa only [Bc, Tc, Bm, Tm] using
      slotPair_trace_swap_tangent (I := I) g₁ x D (v 0) (v 1)
  have hTA2 : (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, v 1, v 0, Tc i]) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D ![Tm k, v 1, v 0, Bm k] := by
    simpa only [Bc, Tc, Bm, Tm] using
      slotPair_trace_swap_tangent (I := I) g₁ x D (v 1) (v 0)
  have hTA3 : (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.eval D ![Bc i, Tc i, v 0, v 1]) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D ![Tm k, Bm k, v 0, v 1] := by
    simpa only [Bc, Tc, Bm, Tm, eval_domDomCongr_0312] using
      slotPair_trace_swap_tangent (I := I) g₁ x
        (Tensor0SBundle.Tensor0SSpace.domDomCongr D perm40312) (v 0) (v 1)
  have hTB2 : (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.eval D ![v 0, v 1, Bc i, Tc i]) =
      ∑ k : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D ![v 0, v 1, Tm k, Bm k] := by
    simpa only [Bc, Tc, Bm, Tm, eval_domDomCongr_1203] using
      slotPair_trace_swap_tangent (I := I) g₁ x
        (Tensor0SBundle.Tensor0SSpace.domDomCongr D perm41203) (v 0) (v 1)
  have hmid : (∑ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i]) =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Tc i, Bc i, v 1] := by
    have hstep1 : ∀ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i] =
          Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Bc i, Tc i, v 1] := by
      intro i
      change unitModelTangent (I := I) (M := M) g₁ 4
          (iteratedCovGrad (I := I) g₁ 0 2 2 W) x ![v 0, Bc i, v 1, Tc i] =
        unitModelTangent (I := I) (M := M) g₁ 4
          (iteratedCovGrad (I := I) g₁ 0 2 2 W) x ![v 0, Bc i, Tc i, v 1]
      exact velocity_secondCovGrad_swap23 (I := I) g₀ T T' hδ hδ' s x
        (v 0) (Bc i) (v 1) (Tc i)
    calc
      (∑ i : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Bc i, v 1, Tc i]) =
          ∑ i : Fin (Module.finrank ℝ E),
            Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Bc i, Tc i, v 1] :=
        Finset.sum_congr rfl (fun i _ => hstep1 i)
      _ = ∑ i : Fin (Module.finrank ℝ E),
          Tensor0SBundle.Tensor0SSpace.eval D ![v 0, Tc i, Bc i, v 1] := by
        simpa only [Bc, Tc] using
          slotPair_diag_swap_tangent (I := I) g₁ x D (v 0) (v 1)
  rw [hTA1, hTA2, hTA3, hTB2, hmid]
  ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/LichnerowiczVelocity.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/CoefficientFields.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section
set_option backward.isDefEq.respectTransparency false

open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem domDomCongrSectionContMDiff {d : ℕ} (ρ : Equiv.Perm (Fin d))
    (Z : ∀ x : M, Tensor0SBundle.Tensor0SSpace d I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x
        (Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr ρ
            (Tensor0SBundle.Tensor0SSpace.toModel (Z x))))) := by
  refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => (Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
        (ContinuousMultilinearMap.domDomCongr ρ
          (Tensor0SBundle.Tensor0SSpace.toModel (Z x))) :
          Tensor0SBundle.Tensor0SSpace d I x))).mpr ?_
  have hZcoord := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
    (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
    (fun x => Z x)).mp hZ
  intro τ x₀
  refine (hZcoord (τ ∘ ρ) x₀).congr_of_eventuallyEq ?_
  filter_upwards [Filter.univ_mem] with x _
  rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
  change (ContinuousMultilinearMap.domDomCongr ρ
      (Tensor0SBundle.Tensor0SSpace.toModel (Z x)))
      (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
        ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
          ((Module.finBasis ℝ E) (τ j)))) = _
  rw [ContinuousMultilinearMap.domDomCongr_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem slotPermCLM_field_contMDiff {d : ℕ} (ρ : Equiv.Perm (Fin d))
    (Z : ∀ x : M, Tensor0SBundle.Tensor0SSpace d I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x
        (slotPermCLM (I := I) ρ x (Z x))) := by
  refine (domDomCongrSectionContMDiff (I := I) ρ Z hZ).congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x t)
    (slotPermCLM_apply (I := I) ρ x (Z x))

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem tensorProdWithCLM_field_contMDiff (m k : ℕ)
    (P : ∀ x : M, Tensor0SBundle.Tensor0SSpace m I x)
    (Q : ∀ x : M, Tensor0SBundle.Tensor0SSpace k I x)
    (hP : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel m ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel m ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace m I z) x (P x)))
    (hQ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel k ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel k ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace k I z) x (Q x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (m + k) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + k) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + k) I z) x
        (tensorProdWithCLM (I := I) m k x (P x) (Q x))) := by
  intro x₀
  rw [Bundle.contMDiffAt_section (F := Tensor0SBundle.Tensor0SModel (m + k) ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + k) I z)]
  have hP' := (Bundle.contMDiffAt_section (F := Tensor0SBundle.Tensor0SModel m ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace m I z) x₀).mp (hP x₀)
  have hQ' := (Bundle.contMDiffAt_section (F := Tensor0SBundle.Tensor0SModel k ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace k I z) x₀).mp (hQ x₀)
  have h_combine : ContMDiffAt I 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (m + k) ℝ E) ∞
      (fun x => Bundle.continuousMultilinearMap.modelProductL (𝕜 := ℝ) (F := E) m k
        ((trivializationAt (Tensor0SBundle.Tensor0SModel m ℝ E)
          (fun z : M => Tensor0SBundle.Tensor0SSpace m I z) x₀ ⟨x, P x⟩).2)
        ((trivializationAt (Tensor0SBundle.Tensor0SModel k ℝ E)
          (fun z : M => Tensor0SBundle.Tensor0SSpace k I z) x₀ ⟨x, Q x⟩).2)) x₀ :=
    ((contMDiffAt_const (c := Bundle.continuousMultilinearMap.modelProductL
        (𝕜 := ℝ) (F := E) m k)).clm_apply hP').clm_apply hQ'
  refine h_combine.congr_of_eventuallyEq ?_
  have hbase := (trivializationAt E (TangentSpace I) x₀).open_baseSet.mem_nhds
    (mem_baseSet_trivializationAt _ _ x₀)
  filter_upwards [hbase] with x hx
  apply ContinuousMultilinearMap.ext
  intro v
  rw [Bundle.continuousMultilinearMap.modelProductL_apply,
    Bundle.continuousMultilinearMap.modelProduct_apply]
  set symmL := (trivializationAt E (TangentSpace I) x₀).symmL ℝ x with hsymmL
  change (Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) m k
      (Tensor0SBundle.Tensor0SSpace.toModel (P x))
      (Tensor0SBundle.Tensor0SSpace.toModel (Q x)))
      (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (symmL (v i))) = _
  rw [Bundle.continuousMultilinearMap.modelProduct_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connContrCLM_field_contMDiff (m k : ℕ)
    (Bf : ∀ x : M, Tensor0SBundle.TensorRSSpace 1 (k + 1) I x)
    (hBf : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 (k + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 (k + 1) ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 (k + 1) I z) x (Bf x)))
    (Df : ∀ x : M, Tensor0SBundle.Tensor0SSpace (m + 1) I x)
    (hDf : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (m + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + 1) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1) I z) x (Df x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (m + 1 + k) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + 1 + k) ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1 + k) I z) x
        (connContrCLM (I := I) m k x (Bf x) (Df x))) := by
  have hΨ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 1 (m + 1 + k + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 1 (m + 1 + k + 1) ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I z) x
        (show Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I x from
          (tensorProdWithCLM (I := I) (m + 1) (k + 1) x (Df x)).comp
            (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
                Tensor0SBundle.Tensor0SSpace (k + 1) I x from Bf x))) := by
    apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := Tensor0SBundle.Tensor0SModel 1 ℝ E)
      (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z)
      (F₂ := Tensor0SBundle.Tensor0SModel (m + 1 + k + 1) ℝ E)
      (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1 + k + 1) I z)
      (φ := fun x : M =>
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) x (Df x)).comp
          (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
              Tensor0SBundle.Tensor0SSpace (k + 1) I x from Bf x))
    intro om
    have hBom : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel (k + 1) ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (k + 1) ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace (k + 1) I z) x
          ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
              Tensor0SBundle.Tensor0SSpace (k + 1) I x from Bf x) (om x))) :=
      ContMDiff.clm_bundle_apply (b := id) hBf om.contMDiff
    have hprod := tensorProdWithCLM_field_contMDiff (I := I) (m + 1) (k + 1)
      (fun x => Df x)
      (fun x => (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace (k + 1) I x from Bf x) (om x))
      hDf hBom
    refine hprod.congr (fun x => ?_)
    exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + 1 + k + 1) ℝ E)
      (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1 + k + 1) I z) x t) rfl
  have hTr := contractTraceField_contMDiff (I := I) 0 (m + 1 + k)
    (fun x : M =>
      (show Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I x from
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) x (Df x)).comp
          (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
              Tensor0SBundle.Tensor0SSpace (k + 1) I x from Bf x)))
    hΨ
  have hEval := ContMDiff.clm_bundle_apply (b := id) hTr
    (unitZeroSec (I := I) (M := M)).contMDiff
  refine hEval.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel (m + 1 + k) ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace (m + 1 + k) I z) x t) rfl

set_option backward.isDefEq.respectTransparency false in
omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder1CLM_field_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, Tensor0SBundle.Tensor0SSpace 3 I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 3 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 3 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x
        (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Z x))) := by
  have hAsm := (connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
  have hpre102 := slotPermCLM_field_contMDiff (I := I) perm3102 Z hZ
  have hpre120 := slotPermCLM_field_contMDiff (I := I) perm3120 Z hZ
  have h₁ := slotPermCLM_field_contMDiff (I := I) perm40312 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) perm3102 x (Z x)) hpre102)
  have h₂ := slotPermCLM_field_contMDiff (I := I) perm40213 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) perm3120 x (Z x)) hpre120)
  have h₃ := slotPermCLM_field_contMDiff (I := I) perm42301 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => Z x) hZ)
  have h₄ := slotPermCLM_field_contMDiff (I := I) perm41302 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) perm3102 x (Z x)) hpre102)
  have h₅ := slotPermCLM_field_contMDiff (I := I) perm41203 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) perm3120 x (Z x)) hpre120)
  have hsum := ((((h₁.add_section h₂).add_section h₃).add_section h₄).add_section h₅).neg_section
  refine hsum.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x t) rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
theorem linearizedRicciConnectionDifferenceOrder0CLM_field_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, Tensor0SBundle.Tensor0SSpace 2 I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x
        (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((covGrad (I := I) (M := M) g₀ 1 2
              (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) (Z x))) := by
  have hAsm := (connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff
  have hDAsm := (covGrad (I := I) (M := M) g₀ 1 2
    (connectionDifferenceSection (I := I) g₁ g₀)).toSection.contMDiff
  have hZswap := slotPermCLM_field_contMDiff (I := I) perm210 Z hZ
  have hinnJ := connContrCLM_field_contMDiff (I := I) 1 1
    (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
    (fun x => Z x) hZ
  have hinnJ' := connContrCLM_field_contMDiff (I := I) 1 1
    (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
    (fun x => slotPermCLM (I := I) perm210 x (Z x)) hZswap
  have hu₃ := slotPermCLM_field_contMDiff (I := I) perm43201 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) perm3102 x
        (connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Z x)))
      (slotPermCLM_field_contMDiff (I := I) perm3102 _ hinnJ))
  have hu₄ := slotPermCLM_field_contMDiff (I := I) perm42301 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) perm3102 x
        (connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          (slotPermCLM (I := I) perm210 x (Z x))))
      (slotPermCLM_field_contMDiff (I := I) perm3102 _ hinnJ'))
  have hu₅ := slotPermCLM_field_contMDiff (I := I) perm43102 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) perm3120 x
        (connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Z x)))
      (slotPermCLM_field_contMDiff (I := I) perm3120 _ hinnJ))
  have hu₆ := slotPermCLM_field_contMDiff (I := I) perm41302 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
        (slotPermCLM (I := I) perm210 x (Z x)))
      hinnJ')
  have hu₇ := slotPermCLM_field_contMDiff (I := I) perm41203 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => connContrCLM (I := I) 1 1 x
        ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Z x))
      hinnJ)
  have hu₈ := slotPermCLM_field_contMDiff (I := I) perm42103 _
    (connContrCLM_field_contMDiff (I := I) 2 1
      (fun x => (connectionDifferenceSection (I := I) g₁ g₀).toSection x) hAsm
      (fun x => slotPermCLM (I := I) perm3120 x
        (connContrCLM (I := I) 1 1 x ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          (slotPermCLM (I := I) perm210 x (Z x))))
      (slotPermCLM_field_contMDiff (I := I) perm3120 _ hinnJ'))
  have hu₁ := slotPermCLM_field_contMDiff (I := I) perm43012 _
    (connContrCLM_field_contMDiff (I := I) 1 2
      (fun x => (covGrad (I := I) (M := M) g₀ 1 2
        (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) hDAsm
      (fun x => Z x) hZ)
  have hu₂ := slotPermCLM_field_contMDiff (I := I) perm42013 _
    (connContrCLM_field_contMDiff (I := I) 1 2
      (fun x => (covGrad (I := I) (M := M) g₀ 1 2
        (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) hDAsm
      (fun x => slotPermCLM (I := I) perm210 x (Z x)) hZswap)
  have hsum := (((((((hu₃.add_section hu₄).add_section hu₅).add_section
    hu₆).add_section hu₇).add_section hu₈).sub_section hu₁).sub_section hu₂)
  refine hsum.congr (fun x => ?_)
  apply TotalSpace.mk_inj.mpr
  rw [linearizedRicciConnectionDifferenceOrder0CLM]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply]
  rfl

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem ricciCometricFourTraceCLM_field_contMDiff (g₁ : SmoothRiemannianMetric I M)
    (Z : ∀ x : M, Tensor0SBundle.Tensor0SSpace 4 I x)
    (hZ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x (Z x))) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x
        (ricciCometricFourTraceCLM (I := I) g₁ x (Z x))) := by
  have ha := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2)
    (slotPermCLM_field_contMDiff (I := I) perm40231 Z hZ)
  have hb := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2)
    (slotPermCLM_field_contMDiff (I := I) perm40321 Z hZ)
  have hc := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) hZ
  have hd := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2)
    (slotPermCLM_field_contMDiff (I := I) perm42301 Z hZ)
  have hcomb := (((ha.add_section hb).sub_section hc).sub_section hd).const_smul_section
    (a := ((1 : ℝ) / 2))
  refine hcomb.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x t) rfl

noncomputable def linearizedRicciConnectionDifferenceOrder1CometricTracedCLM
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) :
    Tensor0SBundle.Tensor0SSpace 3 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  (ricciCometricFourTraceCLM (I := I) g₁ x).comp
    (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x))

noncomputable def linearizedRicciConnectionDifferenceOrder0CometricTracedCLM
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (x : M) :
    Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  (ricciCometricFourTraceCLM (I := I) g₁ x).comp
    (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      ((covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x))

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder0CometricTracedCLM_apply
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) (D : Tensor0SBundle.Tensor0SSpace 2 I x) :
    linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x D =
      ricciCometricFourTraceCLM (I := I) g₁ x
        (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) D) := by
  rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM, ContinuousLinearMap.comp_apply]

set_option backward.isDefEq.respectTransparency false in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrder1CometricTracedCLM_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 3 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 3 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 3 2 I z) x
        (linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 3 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 3 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (φ := fun x : M => linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)
  intro Y
  have hE1 := linearizedRicciConnectionDifferenceOrder1CLM_field_contMDiff (I := I) g₀ g₁
    (fun x => Y x) Y.contMDiff
  have hCK := ricciCometricFourTraceCLM_field_contMDiff (I := I) g₁
    (fun x => linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) (Y x)) hE1
  refine hCK.congr (fun x => ?_)
  apply TotalSpace.mk_inj.mpr
  rw [linearizedRicciConnectionDifferenceOrder1CometricTracedCLM,
    ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
theorem linearizedRicciConnectionDifferenceOrder0CometricTracedCLM_contMDiff
    (g₀ g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 2 I z) x
        (linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (φ := fun x : M => linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)
  intro Y
  have hE0 := linearizedRicciConnectionDifferenceOrder0CLM_field_contMDiff (I := I) g₀ g₁
    (fun x => Y x) Y.contMDiff
  have hCK := ricciCometricFourTraceCLM_field_contMDiff (I := I) g₁
    (fun x => linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
      ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      ((covGrad (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) (Y x)) hE0
  refine hCK.congr (fun x => ?_)
  apply TotalSpace.mk_inj.mpr
  rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM]
  rw [ContinuousLinearMap.comp_apply]

noncomputable def linearizedRicciConnectionDifferenceOrder1CoeffField
    (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 3 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 3 2 I x from
          linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x)
      contMDiff_toFun := linearizedRicciConnectionDifferenceOrder1CometricTracedCLM_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

noncomputable def linearizedRicciConnectionDifferenceOrder0CoeffField
    (g₀ g₁ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 2 2 I x from
          linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x)
      contMDiff_toFun := linearizedRicciConnectionDifferenceOrder0CometricTracedCLM_contMDiff (I := I) g₀ g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
omit [I.Boundaryless] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder1CoeffField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 3 2 I x from
        linearizedRicciConnectionDifferenceOrder1CometricTracedCLM (I := I) g₀ g₁ x) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder0CoeffField_toSection
    (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 2 I x from
        linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀ g₁ x) := rfl

def linearizedRicciConnectionDifferenceOrder1Coeff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 3 2 :=
  linearizedRicciConnectionDifferenceOrder1CoeffField (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)

def linearizedRicciConnectionDifferenceOrder0Coeff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : SmoothCcTensor g₀ 2 2 :=
  linearizedRicciConnectionDifferenceOrder0CoeffField (I := I) (M := M) g₀
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] theorem linearizedRicciConnectionDifferenceOrder0Coeff_toSection
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀
      (ccTensorBilinSymm (I := I) g₀ T') δ')
    (s : ℝ) (x : M) :
    (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 2 I x from
        linearizedRicciConnectionDifferenceOrder0CometricTracedCLM (I := I) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x) := rfl

omit [SigmaCompactSpace M] in
theorem linearizedRicciConnectionDifferenceOrder0Coeff_eq_base_add_sub
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) :
    linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s =
      linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
        + (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s
            - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s) := by
  abel

omit [I.Boundaryless] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
theorem linearizedRicciConnectionDifferenceOrder1Coeff_eq_base_add_sub
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) :
    linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s =
      linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s
        + (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s
            - linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s) := by
  abel

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/CoefficientFields.lean ======

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Coefficients.lean ======
section

open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle MeasureTheory intervalIntegral
open scoped Manifold Topology ContDiff BigOperators Matrix Interval

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
open DifferentialGeometry.Analysis.Sobolev.Chart
open DifferentialGeometry.Analysis.Laplacian.TensorRegularity
open DifferentialGeometry.Analysis.Sobolev.TensorHilbert

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel_empty_eq_iso {y : M} (T : Tensor0SBundle.Tensor0SSpace 0 I y)
    (m : Fin 0 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel T m = Tensor0SNabla.tensor0Iso I M y T := by
  have h0 : Tensor0SNabla.tensor0Iso I M y T =
      (continuousMultilinearCurryFin0 ℝ E ℝ)
        ((Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) 0 y) T) := rfl
  rw [h0, continuousMultilinearCurryFin0_apply]
  exact congrArg _ (funext fun i => i.elim0)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma curried_tsmdiffAt (n : ℕ)
    (W : Π y : M, Tensor0SBundle.Tensor0SSpace (n + 1) I y) {x : M}
    (hW : TensorSectionMDiffAt (I := I) (n + 1) W x)
    (Y : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    TensorSectionMDiffAt (I := I) n
      (fun y : M => Tensor0SNabla.curriedSection I M W y (Y y)) x := by
  classical
  unfold TensorSectionMDiffAt
  have hCurried := mdifferentiableAt_curriedSection_of_section (I := I) (M := M) n W hW
  have hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := E) (F₂ := Tensor0SBundle.Tensor0SModel n ℝ E)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => Tensor0SBundle.Tensor0SSpace n I x)
    (IM := I) (IB := I)
    (b := id) (ϕ := fun y : M => Tensor0SNabla.curriedSection I M W y)
    (v := fun y : M => Y y) hCurried hY

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma deriv0_eq_extDeriv (g : SmoothRiemannianMetric I M)
    (sc : Π y : M, Tensor0SBundle.Tensor0SSpace 0 I y) (x : M) (v : TangentSpace I x) :
    Tensor0SNabla.tensor0Iso I M x
        (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g) sc x v) =
      mvfderiv (I := I) (Tensor0SNabla.scalarFn I M sc) x v := by
  rw [Tensor0SNabla.tensor0SCovariantDerivative_apply_zero]
  exact (Tensor0SNabla.tensor0Iso I M x).apply_symm_apply _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma curried2_toModel_eval
    (W : Π y : M, Tensor0SBundle.Tensor0SSpace 2 I y)
    (Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    Tensor0SNabla.scalarFn I M
        (fun z : M => Tensor0SNabla.curriedSection I M
          (fun w : M => Tensor0SNabla.curriedSection I M W w (Yf w)) z (Zf z)) y =
      Tensor0SBundle.Tensor0SSpace.toModel (W y) ![Yf y, Zf y] := by
  rw [show Tensor0SNabla.scalarFn I M
      (fun z : M => Tensor0SNabla.curriedSection I M
        (fun w : M => Tensor0SNabla.curriedSection I M W w (Yf w)) z (Zf z)) y =
      Tensor0SNabla.tensor0Iso I M y
        (Tensor0SNabla.curriedSection I M
          (fun w : M => Tensor0SNabla.curriedSection I M W w (Yf w)) y (Zf y)) from rfl]
  rw [← toModel_empty_eq_iso (I := I) (M := M) _ (fun i : Fin 0 => i.elim0)]
  rw [Tensor0SNabla.curriedSection_apply]
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := Tensor0SNabla.curriedSection I M W y (Yf y)) (v0 := Zf y)
      (vs := (fun i : Fin 0 => i.elim0))]
  rw [Tensor0SNabla.curriedSection_apply]
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := W y) (v0 := Yf y)
    (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) y (Zf y))
      (fun i : Fin 0 => i.elim0))]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma curried3_toModel_eval
    (W : Π y : M, Tensor0SBundle.Tensor0SSpace 3 I y)
    (Bf Cf Df : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    Tensor0SNabla.scalarFn I M
        (fun z : M => Tensor0SNabla.curriedSection I M
          (fun w : M => Tensor0SNabla.curriedSection I M
            (fun u : M => Tensor0SNabla.curriedSection I M W u (Bf u)) w (Cf w)) z (Df z)) y =
      Tensor0SBundle.Tensor0SSpace.toModel (W y) ![Bf y, Cf y, Df y] := by
  rw [show Tensor0SNabla.scalarFn I M
      (fun z : M => Tensor0SNabla.curriedSection I M
        (fun w : M => Tensor0SNabla.curriedSection I M
          (fun u : M => Tensor0SNabla.curriedSection I M W u (Bf u)) w (Cf w)) z (Df z)) y =
      Tensor0SNabla.tensor0Iso I M y
        (Tensor0SNabla.curriedSection I M
          (fun w : M => Tensor0SNabla.curriedSection I M
            (fun u : M => Tensor0SNabla.curriedSection I M W u (Bf u)) w (Cf w)) y (Df y)) from rfl]
  rw [← toModel_empty_eq_iso (I := I) (M := M) _ (fun i : Fin 0 => i.elim0)]
  rw [Tensor0SNabla.curriedSection_apply]
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := Tensor0SNabla.curriedSection I M
        (fun u : M => Tensor0SNabla.curriedSection I M W u (Bf u)) y (Cf y)) (v0 := Df y)
      (vs := (fun i : Fin 0 => i.elim0))]
  rw [Tensor0SNabla.curriedSection_apply]
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := Tensor0SNabla.curriedSection I M W y (Bf y)) (v0 := Cf y)
    (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) y (Df y))
      (fun i : Fin 0 => i.elim0))]
  rw [Tensor0SNabla.curriedSection_apply]
  rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
    (T := W y) (v0 := Bf y)]
  exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma tensor0SCovariantDerivative_two_toModel (g : SmoothRiemannianMetric I M)
    (W : Π y : M, Tensor0SBundle.Tensor0SSpace 2 I y) {x : M}
    (hW : TensorSectionMDiffAt (I := I) 2 W x)
    (Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) g) W x v)
        ![Yf x, Zf x] =
      mvfderiv (I := I) (Tensor0SNabla.scalarFn I M
          (fun y : M => Tensor0SNabla.curriedSection I M
            (fun z : M => Tensor0SNabla.curriedSection I M W z (Yf z)) y (Zf y))) x v
        - Tensor0SBundle.Tensor0SSpace.toModel (W x)
            ![(LeviCivita (I := I) g).toFun (fun y => Yf y) x v, Zf x]
        - Tensor0SBundle.Tensor0SSpace.toModel (W x)
            ![Yf x, (LeviCivita (I := I) g).toFun (fun y => Zf y) x v] := by
  classical
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel (I := I) (M := M) g 1 W hW
    Yf v ![Zf x]
  have hWY : TensorSectionMDiffAt (I := I) 1
      (fun y : M => Tensor0SNabla.curriedSection I M W y (Yf y)) x :=
    curried_tsmdiffAt (I := I) (M := M) 1 W hW Yf
  have hpeel2 := tensor0SCovariantDerivative_succ_consEval_peel (I := I) (M := M) g 0
    (fun y : M => Tensor0SNabla.curriedSection I M W y (Yf y)) hWY
    Zf v (fun i : Fin 0 => i.elim0)
  have hcons1 : (Fin.cons (Yf x : E) ![(Zf x : E)] : Fin 2 → E) =
      ![(Yf x : E), (Zf x : E)] := by
    funext i; fin_cases i <;> rfl
  have hcons2 : (Fin.cons
      (((LeviCivita (I := I) g).toFun (fun y => Yf y) x v : TangentSpace I x) : E)
      ![(Zf x : E)] : Fin 2 → E) =
      ![(((LeviCivita (I := I) g).toFun (fun y => Yf y) x v : TangentSpace I x) : E),
        (Zf x : E)] := by
    funext i; fin_cases i <;> rfl
  simp only [tangentSpaceModelContinuousLinearEquiv_apply] at hpeel1
  with_unfolding_all
    rw [hcons1, hcons2] at hpeel1
  have hcons3 : (Fin.cons (Zf x : E) (fun i : Fin 0 => i.elim0) : Fin 1 → E) =
      ![(Zf x : E)] := by
    funext i
    fin_cases i
    rfl
  simp only [tangentSpaceModelContinuousLinearEquiv_apply] at hpeel2
  rw [hcons3] at hpeel2
  have hcorr2 : Tensor0SBundle.Tensor0SSpace.toModel
      (Tensor0SNabla.curriedSection I M W x (Yf x))
      (Fin.cons ((LeviCivita (I := I) g).toFun (fun y => Zf y) x v) (fun i : Fin 0 => i.elim0)) =
      Tensor0SBundle.Tensor0SSpace.toModel (W x)
        ![Yf x, (LeviCivita (I := I) g).toFun (fun y => Zf y) x v] := by
    rw [Tensor0SNabla.curriedSection_apply]
    let z := (((LeviCivita (I := I) g).toFun (fun y => Zf y) x v :
      TangentSpace I x) : E)
    have h := TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := W x) (v0 := Yf x) (vs := Fin.cons z (fun i : Fin 0 => i.elim0))
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h
    have htuple : (Fin.cons (Yf x : E) (Fin.cons z (fun i : Fin 0 => i.elim0)) :
        Fin 2 → E) = ![(Yf x : E), z] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple] at h
    exact h
  have hd0 : Tensor0SBundle.Tensor0SSpace.toModel
      (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g)
        (fun y : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M W z (Yf z)) y (Zf y)) x v)
      (fun i : Fin 0 => i.elim0) =
      mvfderiv (I := I) (Tensor0SNabla.scalarFn I M
        (fun y : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M W z (Yf z)) y (Zf y))) x v := by
    rw [toModel_empty_eq_iso (I := I) (M := M)]
    exact deriv0_eq_extDeriv (I := I) (M := M) g _ x v
  refine hpeel1.trans ?_
  have hs := congrArg (fun z : ℝ => z - Tensor0SBundle.Tensor0SSpace.toModel (W x)
    ![(LeviCivita (I := I) g).toFun (fun y => Yf y) x v, Zf x]) hpeel2
  have hdegree : Tensor0SBundle.Tensor0SSpace.toModel
      (Tensor0SNabla.tensor0SCovariantDerivative I M (0 + 1) (LeviCivita (I := I) g)
        (fun y : M => Tensor0SNabla.curriedSection I M W y (Yf y)) x v) ![Zf x] =
      Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g)
          (fun y : M => Tensor0SNabla.curriedSection I M W y (Yf y)) x v) ![Zf x] := by
    rfl
  have hs' := (congrArg (fun z : ℝ => z - Tensor0SBundle.Tensor0SSpace.toModel (W x)
    ![(LeviCivita (I := I) g).toFun (fun y => Yf y) x v, Zf x]) hdegree.symm).trans hs
  rw [hcorr2, hd0] at hs'
  let A : ℝ := Tensor0SBundle.Tensor0SSpace.toModel
    (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g)
      (fun y : M => Tensor0SNabla.curriedSection I M W y (Yf y)) x v) ![Zf x]
  let B : ℝ := Tensor0SBundle.Tensor0SSpace.toModel (W x)
    ![(LeviCivita (I := I) g).toFun (fun y => Yf y) x v, Zf x]
  let C : ℝ := Tensor0SBundle.Tensor0SSpace.toModel (W x)
    ![Yf x, (LeviCivita (I := I) g).toFun (fun y => Zf y) x v]
  let D : ℝ := mvfderiv (I := I) (Tensor0SNabla.scalarFn I M
    (fun y : M => Tensor0SNabla.curriedSection I M
      (fun z : M => Tensor0SNabla.curriedSection I M W z (Yf z)) y (Zf y))) x v
  change A - B = D - B - C
  have hsNamed : A - B = (D - C) - B := by
    dsimp only [A, B, C, D]
    exact hs'
  linarith

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma tensor0SCovariantDerivative_three_toModel (g : SmoothRiemannianMetric I M)
    (W : Π y : M, Tensor0SBundle.Tensor0SSpace 3 I y) {x : M}
    (hW : TensorSectionMDiffAt (I := I) 3 W x)
    (Bf Cf Df : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 3 (LeviCivita (I := I) g) W x v)
        ![Bf x, Cf x, Df x] =
      mvfderiv (I := I) (Tensor0SNabla.scalarFn I M
          (fun y : M => Tensor0SNabla.curriedSection I M
            (fun z : M => Tensor0SNabla.curriedSection I M
              (fun u : M => Tensor0SNabla.curriedSection I M W u (Bf u)) z (Cf z)) y (Df y))) x v
        - Tensor0SBundle.Tensor0SSpace.toModel (W x)
            ![(LeviCivita (I := I) g).toFun (fun y => Bf y) x v, Cf x, Df x]
        - Tensor0SBundle.Tensor0SSpace.toModel (W x)
            ![Bf x, (LeviCivita (I := I) g).toFun (fun y => Cf y) x v, Df x]
        - Tensor0SBundle.Tensor0SSpace.toModel (W x)
            ![Bf x, Cf x, (LeviCivita (I := I) g).toFun (fun y => Df y) x v] := by
  classical
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel (I := I) (M := M) g 2 W hW
    Bf v ![Cf x, Df x]
  have hWB : TensorSectionMDiffAt (I := I) 2
      (fun y : M => Tensor0SNabla.curriedSection I M W y (Bf y)) x :=
    curried_tsmdiffAt (I := I) (M := M) 2 W hW Bf
  have hcons1 : (Fin.cons (Bf x : E) ![(Cf x : E), (Df x : E)] : Fin 3 → E) =
      ![(Bf x : E), (Cf x : E), (Df x : E)] := by
    funext i; fin_cases i <;> rfl
  have hcons2 : (Fin.cons
      (((LeviCivita (I := I) g).toFun (fun y => Bf y) x v : TangentSpace I x) : E)
      ![(Cf x : E), (Df x : E)] : Fin 3 → E) =
      ![(((LeviCivita (I := I) g).toFun (fun y => Bf y) x v : TangentSpace I x) : E),
        (Cf x : E), (Df x : E)] := by
    funext i; fin_cases i <;> rfl
  simp only [tangentSpaceModelContinuousLinearEquiv_apply] at hpeel1
  with_unfolding_all
    rw [hcons1, hcons2] at hpeel1
  have hpeelrest := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) g
    (fun y : M => Tensor0SNabla.curriedSection I M W y (Bf y)) hWB Cf Df v
  have hcorrC : Tensor0SBundle.Tensor0SSpace.toModel
      (Tensor0SNabla.curriedSection I M W x (Bf x))
      ![(LeviCivita (I := I) g).toFun (fun y => Cf y) x v, Df x] =
      Tensor0SBundle.Tensor0SSpace.toModel (W x)
        ![Bf x, (LeviCivita (I := I) g).toFun (fun y => Cf y) x v, Df x] := by
    rw [Tensor0SNabla.curriedSection_apply]
    let c := (((LeviCivita (I := I) g).toFun (fun y => Cf y) x v :
      TangentSpace I x) : E)
    have h := TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := W x) (v0 := Bf x) (vs := ![c, (Df x : E)])
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h
    have htuple : (Fin.cons (Bf x : E) ![c, (Df x : E)] : Fin 3 → E) =
        ![(Bf x : E), c, (Df x : E)] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple] at h
    exact h
  have hcorrD : Tensor0SBundle.Tensor0SSpace.toModel
      (Tensor0SNabla.curriedSection I M W x (Bf x))
      ![Cf x, (LeviCivita (I := I) g).toFun (fun y => Df y) x v] =
      Tensor0SBundle.Tensor0SSpace.toModel (W x)
        ![Bf x, Cf x, (LeviCivita (I := I) g).toFun (fun y => Df y) x v] := by
    rw [Tensor0SNabla.curriedSection_apply]
    let d := (((LeviCivita (I := I) g).toFun (fun y => Df y) x v :
      TangentSpace I x) : E)
    have h := TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)
      (T := W x) (v0 := Bf x) (vs := ![(Cf x : E), d])
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h
    have htuple : (Fin.cons (Bf x : E) ![(Cf x : E), d] : Fin 3 → E) =
        ![(Bf x : E), (Cf x : E), d] := by
      funext i
      fin_cases i <;> rfl
    rw [htuple] at h
    exact h
  refine hpeel1.trans ?_
  rw [hpeelrest, hcorrC, hcorrD]
  with_unfolding_all
    abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
lemma bridge02_eval (gA gB : SmoothRiemannianMetric I M)
    (W : Π y : M, Tensor0SBundle.Tensor0SSpace 2 I y) {x : M}
    (hW : TensorSectionMDiffAt (I := I) 2 W x)
    (v p q : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) gA) W x v)
        ![p, q] =
      Tensor0SBundle.Tensor0SSpace.toModel
          (Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) gB) W x v)
          ![p, q]
        - Tensor0SBundle.Tensor0SSpace.toModel (W x)
            ![PDE.DeTurck.connectionDifference (I := I) gA gB x p v, q]
        - Tensor0SBundle.Tensor0SSpace.toModel (W x)
            ![p, PDE.DeTurck.connectionDifference (I := I) gA gB x q v] := by
  classical
  obtain ⟨Yf, hYx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x p
  obtain ⟨Zf, hZx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x q
  have hA := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) gA W hW Yf Zf v
  have hB := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) gB W hW Yf Zf v
  have hcdY := PDE.DeTurck.connectionDifference_apply (I := I) gA gB (σ := fun y => Yf y)
    Yf.mdifferentiableAt v
  have hcdZ := PDE.DeTurck.connectionDifference_apply (I := I) gA gB (σ := fun y => Zf y)
    Zf.mdifferentiableAt v
  have hsplitY : Tensor0SBundle.Tensor0SSpace.toModel (W x)
      ![(LeviCivita (I := I) gA).toFun (fun y => Yf y) x v, Zf x] =
      Tensor0SBundle.Tensor0SSpace.toModel (W x)
        ![(LeviCivita (I := I) gB).toFun (fun y => Yf y) x v, Zf x]
      + Tensor0SBundle.Tensor0SSpace.toModel (W x)
        ![PDE.DeTurck.connectionDifference (I := I) gA gB x (Yf x) v, Zf x] := by
    with_unfolding_all
      change (W x) ![(LeviCivita (I := I) gA).toFun (fun y => Yf y) x v, Zf x] =
        (W x) ![(LeviCivita (I := I) gB).toFun (fun y => Yf y) x v, Zf x] +
          (W x) ![PDE.DeTurck.connectionDifference (I := I) gA gB x (Yf x) v, Zf x]
    have hAB : (LeviCivita (I := I) gA).toFun (fun y => Yf y) x v =
        (LeviCivita (I := I) gB).toFun (fun y => Yf y) x v
          + PDE.DeTurck.connectionDifference (I := I) gA gB x (Yf x) v := by
      rw [hcdY]; abel
    rw [hAB]
    have hupd : ∀ z : TangentSpace I x,
        (![z, Zf x] : Fin 2 → TangentSpace I x) = Function.update ![0, Zf x] 0 z := by
      intro z
      funext i
      fin_cases i <;> simp [Function.update]
    with_unfolding_all
      rw [hupd, hupd ((LeviCivita (I := I) gB).toFun (fun y => Yf y) x v),
        hupd (PDE.DeTurck.connectionDifference (I := I) gA gB x (Yf x) v)]
    exact ContinuousMultilinearMap.map_update_add _ _ 0 _ _
  have hsplitZ : Tensor0SBundle.Tensor0SSpace.toModel (W x)
      ![Yf x, (LeviCivita (I := I) gA).toFun (fun y => Zf y) x v] =
      Tensor0SBundle.Tensor0SSpace.toModel (W x)
        ![Yf x, (LeviCivita (I := I) gB).toFun (fun y => Zf y) x v]
      + Tensor0SBundle.Tensor0SSpace.toModel (W x)
        ![Yf x, PDE.DeTurck.connectionDifference (I := I) gA gB x (Zf x) v] := by
    with_unfolding_all
      change (W x) ![Yf x, (LeviCivita (I := I) gA).toFun (fun y => Zf y) x v] =
        (W x) ![Yf x, (LeviCivita (I := I) gB).toFun (fun y => Zf y) x v] +
          (W x) ![Yf x, PDE.DeTurck.connectionDifference (I := I) gA gB x (Zf x) v]
    have hAB : (LeviCivita (I := I) gA).toFun (fun y => Zf y) x v =
        (LeviCivita (I := I) gB).toFun (fun y => Zf y) x v
          + PDE.DeTurck.connectionDifference (I := I) gA gB x (Zf x) v := by
      rw [hcdZ]; abel
    rw [hAB]
    have hupd : ∀ z : TangentSpace I x,
        (![Yf x, z] : Fin 2 → TangentSpace I x) = Function.update ![Yf x, 0] 1 z := by
      intro z
      funext i
      fin_cases i <;> simp [Function.update]
    with_unfolding_all
      rw [hupd, hupd ((LeviCivita (I := I) gB).toFun (fun y => Zf y) x v),
        hupd (PDE.DeTurck.connectionDifference (I := I) gA gB x (Zf x) v)]
    exact ContinuousMultilinearMap.map_update_add _ _ 1 _ _
  rw [← hYx, ← hZx]
  rw [hA, hB, hsplitY, hsplitZ]
  ring

section NormedCovectorExtension

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
lemma exists_covector_section_eq (x : M) (β : Tensor0SBundle.Tensor0SSpace 1 I x) :
    ∃ om : Cₛ^(⊤ : ℕ∞)⟮I; Tensor0SBundle.Tensor0SModel 1 ℝ E,
        (fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z)⟯, om x = β := by
  let : TopologicalSpace (TotalSpace (Tensor0SBundle.Tensor0SModel 1 ℝ E)
      (fun y : M => Tensor0SBundle.Tensor0SSpace 1 I y)) :=
    Tensor0SBundle.tensor0SBundleTopology 1
  let : FiberBundle (Tensor0SBundle.Tensor0SModel 1 ℝ E)
      (fun y : M => Tensor0SBundle.Tensor0SSpace 1 I y) := Tensor0SBundle.tensor0SBundleFiber 1
  let : VectorBundle ℝ (Tensor0SBundle.Tensor0SModel 1 ℝ E)
      (fun y : M => Tensor0SBundle.Tensor0SSpace 1 I y) := Tensor0SBundle.tensor0SBundle_vector 1
  let : ContMDiffVectorBundle ((⊤ : ℕ∞) : WithTop ℕ∞) (Tensor0SBundle.Tensor0SModel 1 ℝ E)
      (fun y : M => Tensor0SBundle.Tensor0SSpace 1 I y) I :=
    Tensor0SBundle.tensor0SBundle_smooth _ 1
  exact ContMDiffSection.exists_eq_at x β

end NormedCovectorExtension

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
lemma covDerivConnectionDifference_expand (g₁ g₀ : SmoothRiemannianMetric I M)
    (Xf Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (LeviCivita (I := I) g₀).toFun
        (fun y : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y)) x (Xf x) =
      covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x
        + PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Yf x)
            ((LeviCivita (I := I) g₀).toFun (fun y => Zf y) x (Xf x))
        + PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((LeviCivita (I := I) g₀).toFun (fun y => Yf y) x (Xf x)) (Zf x) := by
  have hexpand : covDerivConnectionDifference (I := I) g₀ g₁
      (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x =
      (LeviCivita (I := I) g₀).toFun
          (fun y : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y)) x (Xf x)
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Yf x)
            ((LeviCivita (I := I) g₀).toFun (fun y => Zf y) x (Xf x))
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((LeviCivita (I := I) g₀).toFun (fun y => Yf y) x (Xf x)) (Zf x) := rfl
  rw [hexpand]
  abel

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma covDerivConnectionDifference_symm23 (g₁ g₀ : SmoothRiemannianMetric I M)
    (Xf Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x =
      covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Yf y) (fun y => Zf y) x := by
  have h1 : covDerivConnectionDifference (I := I) g₀ g₁
      (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x =
      (LeviCivita (I := I) g₀).toFun
          (fun y : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y)) x (Xf x)
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Yf x)
            ((LeviCivita (I := I) g₀).toFun (fun y => Zf y) x (Xf x))
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((LeviCivita (I := I) g₀).toFun (fun y => Yf y) x (Xf x)) (Zf x) := rfl
  have h2 : covDerivConnectionDifference (I := I) g₀ g₁
      (fun y => Xf y) (fun y => Yf y) (fun y => Zf y) x =
      (LeviCivita (I := I) g₀).toFun
          (fun y : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ y (Zf y) (Yf y)) x (Xf x)
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Zf x)
            ((LeviCivita (I := I) g₀).toFun (fun y => Yf y) x (Xf x))
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((LeviCivita (I := I) g₀).toFun (fun y => Zf y) x (Xf x)) (Yf x) := rfl
  rw [h1, h2]
  have hsec : (fun y : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ y (Zf y) (Yf y)) =
      (fun y : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y)) := by
    funext y
    exact PDE.DeTurck.connectionDifference_symm (I := I) g₁ g₀ y (Zf y) (Yf y)
  rw [hsec]
  rw [PDE.DeTurck.connectionDifference_symm (I := I) g₁ g₀ x (Zf x)
    ((LeviCivita (I := I) g₀).toFun (fun y => Yf y) x (Xf x))]
  rw [PDE.DeTurck.connectionDifference_symm (I := I) g₁ g₀ x
    ((LeviCivita (I := I) g₀).toFun (fun y => Zf y) x (Xf x)) (Yf x)]
  abel

def connectionDifferenceVecField (g₁ g₀ : SmoothRiemannianMetric I M)
    (Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯ :=
  ⟨fun y : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y),
    PDE.DeTurck.connectionDifference_contMDiff (I := I) g₁ g₀ Yf.contMDiff Zf.contMDiff⟩

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
@[simp] lemma connectionDifferenceVecField_apply (g₁ g₀ : SmoothRiemannianMetric I M)
    (Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (y : M) :
    connectionDifferenceVecField (I := I) (M := M) g₁ g₀ Yf Zf y =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ y (Yf y) (Zf y) := rfl

section NormedContractionCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] in
lemma modelTensorWithCovectorFirst_zero_unit
    (α : Tensor0SBundle.Tensor0SModel 1 ℝ E) :
    Tensor0SBundle.modelTensorWithCovectorFirst (𝕜 := ℝ) (E := E) 0 α
      (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) = α := by
  apply ContinuousMultilinearMap.ext
  intro v
  rw [Tensor0SBundle.modelTensorWithCovectorFirst]
  simp only [LinearMap.coe_toContinuousLinearMap', LinearMap.coe_mk, AddHom.coe_mk]
  rw [Bundle.continuousMultilinearMap.modelProduct_apply,
    ContinuousMultilinearMap.constOfIsEmpty_apply, mul_one]
  exact congrArg α (funext fun j => rfl)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma connContrCLM_toModel_apply (m k : ℕ) (x : M)
    (B : Tensor0SBundle.TensorRSSpace 1 (k + 1) I x)
    (D : Tensor0SBundle.Tensor0SSpace (m + 1) I x) (u : Fin (m + 1 + k) → E) :
    Tensor0SBundle.Tensor0SSpace.toModel (connContrCLM (I := I) m k x B D) u =
      ∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D
            (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.castAdd (k + 1)) *
          (Tensor0SBundle.TensorRSSpace.toModel B
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis i)))
            (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.natAdd (m + 1)) := by
  classical
  have h0 : connContrCLM (I := I) m k x B D =
      contractUnitCLM (I := I) (m + 1 + k) x
        (show Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I x from
          (tensorProdWithCLM (I := I) (m + 1) (k + 1) x D).comp
            (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
                Tensor0SBundle.Tensor0SSpace (k + 1) I x from B)) := rfl
  rw [h0]
  set Ψ : Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I x :=
    (show Tensor0SBundle.TensorRSSpace 1 (m + 1 + k + 1) I x from
      (tensorProdWithCLM (I := I) (m + 1) (k + 1) x D).comp
        (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
            Tensor0SBundle.Tensor0SSpace (k + 1) I x from B)) with hΨ
  have hA : Tensor0SBundle.Tensor0SSpace.toModel
      (contractUnitCLM (I := I) (m + 1 + k) x Ψ) =
      (Tensor0SBundle.modelContractTrace (𝕜 := ℝ) (E := E) 0 (m + 1 + k)
        (Tensor0SBundle.TensorRSSpace.toModel Ψ))
        (ContinuousMultilinearMap.constOfIsEmpty ℝ (fun _ : Fin 0 => E) (1 : ℝ)) := rfl
  have hTB : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.TensorRSSpace.toModel Ψ
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis i)) =
      Bundle.continuousMultilinearMap.modelProduct (𝕜 := ℝ) (F := E) (m + 1) (k + 1)
        (Tensor0SBundle.Tensor0SSpace.toModel D)
        (Tensor0SBundle.TensorRSSpace.toModel B
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i))) := by
    intro i
    set β := Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis i) with hβ
    rw [show β = Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β) from
      (Tensor0SBundle.Tensor0SSpace.toModel_ofModel (I := I) (x := x) β).symm]
    rw [← toModel_tensorRS_apply (I := I) 1 (m + 1 + k + 1) x Ψ
      (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)]
    rw [← toModel_tensorRS_apply (I := I) 1 (k + 1) x B
      (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)]
    rw [show (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace (m + 1 + k + 1) I x from Ψ)
          (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β) =
        (tensorProdWithCLM (I := I) (m + 1) (k + 1) x D)
          ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ]
              Tensor0SBundle.Tensor0SSpace (k + 1) I x from B)
            (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)) from rfl]
    rw [tensorProdWithCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
  rw [hA, Tensor0SBundle.model_contract_trace_apply, sum_apply,
    sum_apply]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Tensor0SBundle.model_contract_covariant_bilinear_apply,
    Tensor0SBundle.model_contract_contravariant_first_bilinear_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    modelTensorWithCovectorFirst_zero_unit, hTB i]
  exact Bundle.continuousMultilinearMap.modelProduct_apply (m + 1) (k + 1)
    (Tensor0SBundle.Tensor0SSpace.toModel D)
    (Tensor0SBundle.TensorRSSpace.toModel B
      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis i)))
    (Fin.cons ((Module.finBasis ℝ E) i) u)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma sum_cons_coeff_collapse {n : ℕ} {x : M}
    (D : Tensor0SBundle.Tensor0SSpace (n + 1) I x)
    (w : Fin n → E) (c : Fin (Module.finrank ℝ E) → ℝ) :
    (∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D (Fin.cons ((Module.finBasis ℝ E) i) w) * c i) =
      Tensor0SBundle.Tensor0SSpace.toModel D
        (Fin.cons (∑ i : Fin (Module.finrank ℝ E), c i • (Module.finBasis ℝ E) i) w) := by
  classical
  have hupd : ∀ z : E, (Fin.cons z w : Fin (n + 1) → E) =
      Function.update (Fin.cons (0 : E) w) 0 z := by
    intro z
    rw [Fin.update_cons_zero]
  rw [hupd (∑ i : Fin (Module.finrank ℝ E), c i • (Module.finBasis ℝ E) i)]
  rw [show Tensor0SBundle.Tensor0SSpace.toModel D
      (Function.update (Fin.cons (0 : E) w) 0
        (∑ i : Fin (Module.finrank ℝ E), c i • (Module.finBasis ℝ E) i)) =
      (Tensor0SBundle.Tensor0SSpace.toModel D).toMultilinearMap
        (Function.update (Fin.cons (0 : E) w) 0
          (∑ i : Fin (Module.finrank ℝ E), c i • (Module.finBasis ℝ E) i)) from rfl]
  rw [MultilinearMap.map_update_sum]
  refine (Finset.sum_congr rfl (fun i _ => ?_)).symm
  rw [MultilinearMap.map_update_smul, RingHom.id_apply]
  rw [show (Tensor0SBundle.Tensor0SSpace.toModel D).toMultilinearMap
      (Function.update (Fin.cons (0 : E) w) 0 ((Module.finBasis ℝ E) i)) =
      Tensor0SBundle.Tensor0SSpace.toModel D
        (Function.update (Fin.cons (0 : E) w) 0 ((Module.finBasis ℝ E) i)) from rfl]
  rw [← hupd ((Module.finBasis ℝ E) i)]
  rw [smul_eq_mul, mul_comm]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma sum_cons_cDual_collapse {n : ℕ} {x : M}
    (D : Tensor0SBundle.Tensor0SSpace (n + 1) I x) (w : Fin n → E) (V : E) :
    (∑ i : Fin (Module.finrank ℝ E),
        Tensor0SBundle.Tensor0SSpace.toModel D (Fin.cons ((Module.finBasis ℝ E) i) w) *
          ((Module.finBasis ℝ E).cDualBasis i) V) =
      Tensor0SBundle.Tensor0SSpace.toModel D (Fin.cons V w) := by
  classical
  have hV : (∑ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis i) V • (Module.finBasis ℝ E) i) = V := by
    have hci : ∀ i : Fin (Module.finrank ℝ E),
        ((Module.finBasis ℝ E).cDualBasis i) V = (Module.finBasis ℝ E).repr V i := by
      intro i
      rw [cDualBasis_eq_coord (E := E)]
      rfl
    rw [show (∑ i : Fin (Module.finrank ℝ E),
        ((Module.finBasis ℝ E).cDualBasis i) V • (Module.finBasis ℝ E) i) =
        ∑ i : Fin (Module.finrank ℝ E),
          ((Module.finBasis ℝ E).repr V i) • (Module.finBasis ℝ E) i from
      Finset.sum_congr rfl (fun i _ => by rw [hci i])]
    exact (Module.finBasis ℝ E).sum_repr V
  rw [sum_cons_coeff_collapse (I := I) (M := M) D w
    (fun i => ((Module.finBasis ℝ E).cDualBasis i) V), hV]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connectionDifference_model_coeff (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (i : Fin (Module.finrank ℝ E)) (w : Fin 2 → E) :
    (Tensor0SBundle.TensorRSSpace.toModel
        (show Tensor0SBundle.TensorRSSpace 1 2 I x from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis i))) w =
      ((Module.finBasis ℝ E).cDualBasis i)
        ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((w 0 : E)) ((w 1 : E)) : TangentSpace I x) :
          E) := by
  classical
  set β := Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
    ((Module.finBasis ℝ E).cDualBasis i) with hβdef
  have h1 : Tensor0SBundle.TensorRSSpace.toModel
      (show Tensor0SBundle.TensorRSSpace 1 2 I x from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection x) β =
      Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)) := by
    rw [toModel_tensorRS_apply (I := I) 1 2 x _
      (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β),
      Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
  rw [h1]
  rw [show (show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
      (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
      (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β) =
      connectionDifferencePairing (I := I) g₁ g₀ x
        (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β) from rfl]
  rw [toModel_apply_tangent (I := I) (M := M) x _ (fun j => ((w j : E) : TangentSpace I x))]
  rw [show (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ from
      connectionDifferencePairing (I := I) g₁ g₀ x
        (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β))
      (fun j => ((w j : E) : TangentSpace I x)) =
      (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)
        (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((w 0 : E)) ((w 1 : E))) from rfl]
  rw [show (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)
      (fun _ : Fin 1 => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((w 0 : E)) ((w 1 : E))) =
      Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)
        (fun _ : Fin 1 => ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
          ((w 0 : E)) ((w 1 : E)) : TangentSpace I x) : E)) from rfl]
  rw [Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
  let z : TangentSpace I x := PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 0))
    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (w 1))
  let zE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x z
  change (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis i))
      (fun _ : Fin 1 => zE) = ((Module.finBasis ℝ E).cDualBasis i) zE
  rw [Tensor0SBundle.model_covectorOfCLM_apply]

end NormedContractionCoordinates

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consCast21 (z : E) (u : Fin 4 → E) :
    (Fin.cons z u ∘ Fin.castAdd 2 : Fin 3 → E) = ![z, u 0, u 1] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consNat21 (z : E) (u : Fin 4 → E) :
    (Fin.cons z u ∘ Fin.natAdd 3 : Fin 2 → E) = ![u 2, u 3] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consCast11 (z : E) (u : Fin 3 → E) :
    (Fin.cons z u ∘ Fin.castAdd 2 : Fin 2 → E) = ![z, u 0] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consNat11 (z : E) (u : Fin 3 → E) :
    (Fin.cons z u ∘ Fin.natAdd 2 : Fin 2 → E) = ![u 1, u 2] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consCast12 (z : E) (u : Fin 4 → E) :
    (Fin.cons z u ∘ Fin.castAdd 3 : Fin 2 → E) = ![z, u 0] := by
  funext j
  fin_cases j <;> rfl

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NeZero (Module.finrank ℝ E)] in
private lemma consNat12 (z : E) (u : Fin 4 → E) :
    (Fin.cons z u ∘ Fin.natAdd 2 : Fin 3 → E) = ![u 1, u 2, u 3] := by
  funext j
  fin_cases j <;> rfl

section NormedConnContr21

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connContr21_insert (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 3 I x) (u : Fin 4 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (connContrCLM (I := I) 2 1 x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) D) u =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E), u 0, u 1] := by
  classical
  rw [connContrCLM_toModel_apply (I := I) (M := M) 2 1 x _ D u]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.castAdd 2) *
        (Tensor0SBundle.TensorRSSpace.toModel
            (show Tensor0SBundle.TensorRSSpace 1 2 I x from
              (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.natAdd 3) =
      Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) ![u 0, u 1]) *
        ((Module.finBasis ℝ E).cDualBasis i)
          ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) :
            TangentSpace I x) : E) := by
    intro i
    rw [consCast21, consNat21, connectionDifference_model_coeff (I := I) (M := M) g₁ g₀ x i (![u 2, u 3])]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [sum_cons_cDual_collapse (I := I) (M := M) D ![u 0, u 1]
    ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 2 : E)) ((u 3 : E)) : TangentSpace I x) : E)]
  rfl

end NormedConnContr21

section NormedConnContr11And12

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connContr11_insert (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 2 I x) (u : Fin 3 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (connContrCLM (I := I) 1 1 x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) D) u =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 1 : E)) ((u 2 : E)) :
            TangentSpace I x) : E), u 0] := by
  classical
  rw [connContrCLM_toModel_apply (I := I) (M := M) 1 1 x _ D u]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.castAdd 2) *
        (Tensor0SBundle.TensorRSSpace.toModel
            (show Tensor0SBundle.TensorRSSpace 1 2 I x from
              (connectionDifferenceSection (I := I) g₁ g₀).toSection x)
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.natAdd 2) =
      Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) ![u 0]) *
        ((Module.finBasis ℝ E).cDualBasis i)
          ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 1 : E)) ((u 2 : E)) :
            TangentSpace I x) : E) := by
    intro i
    rw [consCast11, consNat11, connectionDifference_model_coeff (I := I) (M := M) g₁ g₀ x i (![u 1, u 2])]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [sum_cons_cDual_collapse (I := I) (M := M) D ![u 0]
    ((PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x ((u 1 : E)) ((u 2 : E)) : TangentSpace I x) : E)]
  rfl

def rs13ContrVec (x : M) (B : Tensor0SBundle.TensorRSSpace 1 3 I x)
    (q : Fin 3 → E) : E :=
  ∑ i : Fin (Module.finrank ℝ E),
    ((Tensor0SBundle.TensorRSSpace.toModel B
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis i))) q) • (Module.finBasis ℝ E) i

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma connContr12_insert (x : M) (B : Tensor0SBundle.TensorRSSpace 1 3 I x)
    (D : Tensor0SBundle.Tensor0SSpace 2 I x) (u : Fin 4 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel (connContrCLM (I := I) 1 2 x B D) u =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![rs13ContrVec (I := I) (M := M) x B ![u 1, u 2, u 3], u 0] := by
  classical
  rw [connContrCLM_toModel_apply (I := I) (M := M) 1 2 x B D u]
  have hterm : ∀ i : Fin (Module.finrank ℝ E),
      Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.castAdd 3) *
        (Tensor0SBundle.TensorRSSpace.toModel B
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i)))
          (Fin.cons ((Module.finBasis ℝ E) i) u ∘ Fin.natAdd 2) =
      Tensor0SBundle.Tensor0SSpace.toModel D
          (Fin.cons ((Module.finBasis ℝ E) i) ![u 0]) *
        ((Tensor0SBundle.TensorRSSpace.toModel B
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis i))) ![u 1, u 2, u 3]) := by
    intro i
    rw [consCast12, consNat12]
    rw [show (![((Module.finBasis ℝ E) i : E), u 0] : Fin 2 → E) =
        Fin.cons ((Module.finBasis ℝ E) i) ![u 0] from
      funext fun j => by fin_cases j <;> rfl]
  rw [Finset.sum_congr rfl (fun i _ => hterm i)]
  rw [sum_cons_coeff_collapse (I := I) (M := M) D ![u 0]
    (fun i => (Tensor0SBundle.TensorRSSpace.toModel B
      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis i))) ![u 1, u 2, u 3])]
  rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma rs13ContrVec_covGrad_eq (g₁ g₀ : SmoothRiemannianMetric I M)
    (Xf Yf Zf : Cₛ^(⊤ : ℕ∞)⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    rs13ContrVec (I := I) (M := M) x
        (show Tensor0SBundle.TensorRSSpace 1 3 I x from
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
        ![((Xf x : TangentSpace I x) : E), ((Yf x : TangentSpace I x) : E),
          ((Zf x : TangentSpace I x) : E)] =
      ((covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x :
        TangentSpace I x) : E) := by
  classical
  have hcoeff : ∀ i : Fin (Module.finrank ℝ E),
      (Tensor0SBundle.TensorRSSpace.toModel
          (show Tensor0SBundle.TensorRSSpace 1 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis i)))
        ![((Xf x : TangentSpace I x) : E), ((Yf x : TangentSpace I x) : E),
          ((Zf x : TangentSpace I x) : E)] =
      ((Module.finBasis ℝ E).cDualBasis i)
        ((covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x :
          TangentSpace I x) : E) := by
    intro i
    set β := Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis i) with hβdef
    obtain ⟨om, homx⟩ := exists_covector_section_eq (I := I) (M := M) x
      (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)
    have h1 : Tensor0SBundle.TensorRSSpace.toModel
        (show Tensor0SBundle.TensorRSSpace 1 3 I x from
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x) β =
        Tensor0SBundle.Tensor0SSpace.toModel
          ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            (om x)) := by
      rw [homx]
      rw [toModel_tensorRS_apply (I := I) 1 3 x _
        (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β),
        Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
    rw [h1]
    have h2 := connectionDifferenceSection_covGrad_eq_covDerivConnectionDifference (I := I) (M := M) g₁ g₀ om Xf Yf Zf x
    simp only [tangentSpaceModelContinuousLinearEquiv_apply] at h2
    with_unfolding_all
      rw [show (Fin.cons (Xf x : E) (Fin.cons (Yf x : E) ![(Zf x : E)]) : Fin 3 → E) =
          ![(Xf x : E), (Yf x : E), (Zf x : E)] from by
        funext j
        fin_cases j <;> rfl] at h2
    rw [show Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          (om x))
        ![((Xf x : TangentSpace I x) : E), ((Yf x : TangentSpace I x) : E),
          ((Zf x : TangentSpace I x) : E)] =
        Tensor0SBundle.Tensor0SSpace.toModel
          ((show Tensor0SBundle.Tensor0SSpace 1 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I x from
            (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            (om x))
          (fun j => (![((Xf x : TangentSpace I x) : E), ((Yf x : TangentSpace I x) : E),
            ((Zf x : TangentSpace I x) : E)] j : TangentSpace I x)) from rfl]
    rw [h2, homx]
    rw [show (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)
        (fun _ : Fin 1 => covDerivConnectionDifference (I := I) g₀ g₁
          (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x) =
        Tensor0SBundle.Tensor0SSpace.toModel
          (Tensor0SBundle.Tensor0SSpace.ofModel (I := I) (x := x) β)
          (fun _ : Fin 1 => ((covDerivConnectionDifference (I := I) g₀ g₁
            (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x : TangentSpace I x) : E)) from rfl]
    rw [Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
    let z : TangentSpace I x := covDerivConnectionDifference (I := I) g₀ g₁
      (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x
    let zE : E := tangentSpaceModelContinuousLinearEquiv (I := I) x z
    change (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis i))
        (fun _ : Fin 1 => zE) = ((Module.finBasis ℝ E).cDualBasis i) zE
    rw [Tensor0SBundle.model_covectorOfCLM_apply]
  rw [rs13ContrVec]
  rw [Finset.sum_congr rfl (fun i _ => by rw [hcoeff i])]
  have hci : ∀ i : Fin (Module.finrank ℝ E),
      ((Module.finBasis ℝ E).cDualBasis i)
        ((covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x :
          TangentSpace I x) : E) =
      (Module.finBasis ℝ E).repr
        ((covDerivConnectionDifference (I := I) g₀ g₁ (fun y => Xf y) (fun y => Zf y) (fun y => Yf y) x :
          TangentSpace I x) : E) i := by
    intro i
    rw [cDualBasis_eq_coord (E := E)]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => by rw [hci i])]
  exact (Module.finBasis ℝ E).sum_repr _

end NormedConnContr11And12

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_0312_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm40312 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![a, d, b, c] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_0213_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm40213 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![a, c, b, d] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_2301_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm42301 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![c, d, a, b] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_1302_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm41302 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![b, d, a, c] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_1203_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm41203 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![b, c, a, d] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_3201_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm43201 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![d, c, a, b] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_3102_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm43102 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![d, b, a, c] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_2103_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm42103 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![c, b, a, d] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_3012_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm43012 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![d, a, b, c] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_2013_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm42013 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![c, a, b, d] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_0231_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm40231 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![a, c, d, b] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm4_0321_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 4 I x)
    (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm40321 x D) ![a, b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![a, d, c, b] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm3_102_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x)
    (a b c : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm3102 x D) ![a, b, c] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![b, a, c] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm3_120_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 3 I x)
    (a b c : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm3120 x D) ![a, b, c] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![b, c, a] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma slotPerm2_10_toModel (x : M) (D : Tensor0SBundle.Tensor0SSpace 2 I x)
    (a b : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (slotPermCLM (I := I) perm210 x D) ![a, b] =
      Tensor0SBundle.Tensor0SSpace.toModel D ![b, a] := by
  rw [slotPermCLM_apply, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    ContinuousMultilinearMap.domDomCongr_apply]
  exact congrArg _ (funext fun j => by fin_cases j <;> rfl)

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connContr21_insert_apply (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 3 I x) (p q r s : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (connContrCLM (I := I) 2 1 x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) D) ![p, q, r, s] =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x r s, p, q] :=
  connContr21_insert (I := I) (M := M) g₁ g₀ x D ![p, q, r, s]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
lemma connContr11_insert_apply (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 2 I x) (p q r : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (connContrCLM (I := I) 1 1 x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) D) ![p, q, r] =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q r, p] :=
  connContr11_insert (I := I) (M := M) g₁ g₀ x D ![p, q, r]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma connContr12_insert_apply (x : M) (B : Tensor0SBundle.TensorRSSpace 1 3 I x)
    (D : Tensor0SBundle.Tensor0SSpace 2 I x) (p q r s : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (connContrCLM (I := I) 1 2 x B D) ![p, q, r, s] =
      Tensor0SBundle.Tensor0SSpace.toModel D
        ![rs13ContrVec (I := I) (M := M) x B ![q, r, s], p] :=
  connContr12_insert (I := I) (M := M) x B D ![p, q, r, s]

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma order1CLM_toModel_eval (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (Z : Tensor0SBundle.Tensor0SSpace 3 I x) (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x) Z) ![a, b, c, d] =
      -(Tensor0SBundle.Tensor0SSpace.toModel Z
          ![a, PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x b c, d]
        + Tensor0SBundle.Tensor0SSpace.toModel Z
            ![a, c, PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x b d]
        + Tensor0SBundle.Tensor0SSpace.toModel Z
            ![PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a b, c, d]
        + Tensor0SBundle.Tensor0SSpace.toModel Z
            ![b, PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a c, d]
        + Tensor0SBundle.Tensor0SSpace.toModel Z
            ![b, c, PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a d]) := by
  rw [linearizedRicciConnectionDifferenceOrder1CLM]
  rw [neg_apply, add_apply,
    add_apply, add_apply,
    add_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  rw [Tensor0SBundle.Tensor0SSpace.toModel_neg, Tensor0SBundle.Tensor0SSpace.toModel_add,
    Tensor0SBundle.Tensor0SSpace.toModel_add, Tensor0SBundle.Tensor0SSpace.toModel_add,
    Tensor0SBundle.Tensor0SSpace.toModel_add]
  rw [neg_apply, add_apply, add_apply, add_apply, add_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [slotPerm4_0312_toModel, slotPerm4_0213_toModel, slotPerm4_2301_toModel,
    slotPerm4_1302_toModel, slotPerm4_1203_toModel]
  rw [connContr21_insert_apply, connContr21_insert_apply, connContr21_insert_apply,
    connContr21_insert_apply, connContr21_insert_apply]
  rw [slotPerm3_102_toModel, slotPerm3_120_toModel, slotPerm3_102_toModel,
    slotPerm3_120_toModel]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma order0CLM_toModel_eval (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (hT : Tensor0SBundle.Tensor0SSpace 2 I x) (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((connectionDifferenceSection (I := I) g₁ g₀).toSection x)
          ((covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          hT) ![a, b, c, d] =
      (Tensor0SBundle.Tensor0SSpace.toModel hT
          ![PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a b) c, d]
        + Tensor0SBundle.Tensor0SSpace.toModel hT
            ![c, PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a b) d]
        + Tensor0SBundle.Tensor0SSpace.toModel hT
            ![PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x b
              (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a c), d]
        + Tensor0SBundle.Tensor0SSpace.toModel hT
            ![PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a c,
              PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x b d]
        + Tensor0SBundle.Tensor0SSpace.toModel hT
            ![PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x b c,
              PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a d]
        + Tensor0SBundle.Tensor0SSpace.toModel hT
            ![c, PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x b
              (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a d)])
      - Tensor0SBundle.Tensor0SSpace.toModel hT
          ![rs13ContrVec (I := I) (M := M) x
            ((covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            ![a, b, c], d]
      - Tensor0SBundle.Tensor0SSpace.toModel hT
          ![c, rs13ContrVec (I := I) (M := M) x
            ((covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
            (![a, b, d])] := by
  rw [linearizedRicciConnectionDifferenceOrder0CLM]
  simp only [sub_apply, add_apply,
    ContinuousLinearMap.comp_apply]
  simp only [Tensor0SBundle.Tensor0SSpace.toModel_sub,
    Tensor0SBundle.Tensor0SSpace.toModel_add]
  simp only [sub_apply, add_apply]
  rw [slotPerm4_3201_toModel, slotPerm4_2301_toModel, slotPerm4_3102_toModel,
    slotPerm4_1302_toModel, slotPerm4_1203_toModel, slotPerm4_2103_toModel,
    slotPerm4_3012_toModel, slotPerm4_2013_toModel]
  rw [connContr21_insert_apply, connContr21_insert_apply, connContr21_insert_apply,
    connContr21_insert_apply, connContr21_insert_apply, connContr21_insert_apply]
  rw [connContr12_insert_apply, connContr12_insert_apply]
  rw [slotPerm3_102_toModel, slotPerm3_102_toModel, slotPerm3_120_toModel,
    slotPerm3_120_toModel]
  rw [connContr11_insert_apply, connContr11_insert_apply, connContr11_insert_apply,
    connContr11_insert_apply, connContr11_insert_apply, connContr11_insert_apply]
  rw [slotPerm2_10_toModel, slotPerm2_10_toModel, slotPerm2_10_toModel]
  congr 1
  exact slotPerm2_10_toModel (I := I) (M := M) x hT _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] [SigmaCompactSpace M] in
lemma covGradUnit_toModel_eval (g : SmoothRiemannianMetric I M) (n : ℕ)
    (W : SmoothCcTensor g 0 n) (y : M) (p : TangentSpace I y)
    (w : Fin n → TangentSpace I y) :
    Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
            Tensor0SBundle.Tensor0SSpace (n + 1) I y from
          (covGrad (I := I) (M := M) g 0 n W).toSection y)
          (unitZeroSec (I := I) (M := M) y))
        (Fin.cons p w) =
      Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M n (LeviCivita (I := I) g)
          (fun z : M =>
            (show Tensor0SBundle.Tensor0SSpace 0 I z →L[ℝ]
                Tensor0SBundle.Tensor0SSpace n I z from
              W.toSection z) (unitZeroSec (I := I) (M := M) z)) y p) w := by
  change Tensor0SBundle.Tensor0SSpace.eval
      ((show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ]
          Tensor0SBundle.Tensor0SSpace (n + 1) I y from
        (covGrad (I := I) (M := M) g 0 n W).toSection y)
        (unitZeroSec (I := I) (M := M) y)) (Fin.cons p w) =
    Tensor0SBundle.Tensor0SSpace.eval
      (Tensor0SNabla.tensor0SCovariantDerivative I M n (LeviCivita (I := I) g)
        (fun z : M =>
          (show Tensor0SBundle.Tensor0SSpace 0 I z →L[ℝ]
              Tensor0SBundle.Tensor0SSpace n I z from
            W.toSection z) (unitZeroSec (I := I) (M := M) z)) y p) w
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g 0 n W y
    (unitZeroSec (I := I) (M := M) y) (Fin.cons p w)]
  congr 1
  rw [tensorCovDerivAt_def]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [show (Fin.cons p w : Fin (n + 1) → TangentSpace I y) 0 = p from rfl]
  rw [TensorRSNabla.tensorRSCovariantDerivative_apply (I := I) (M := M) 0 n
    (LeviCivita (I := I) g) W.toSection (unitZeroSec (I := I) (M := M)) y p]
  rw [show (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g)
      (fun z : M => unitZeroSec (I := I) (M := M) z) y p) = 0 from
    Tensor0SNabla.tensor0SCovariantDerivative_unitZero_eq_zero (I := I) (M := M)
      (LeviCivita (I := I) g) y p]
  rw [map_zero, sub_zero]

private def symmVelocityDiffSec (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2) :
    Π y : M, Tensor0SBundle.Tensor0SSpace 2 I y :=
  fun y : M =>
    (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I y from
      (ccTensor02Symm (I := I) (M := M) g₀ (T - T')).toSection y) (unitZeroSec (I := I) (M := M) y)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma hUnitSec_tsmdiffAt (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (y : M) :
    TensorSectionMDiffAt (I := I) 2 (symmVelocityDiffSec (I := I) (M := M) g₀ T T') y :=
  unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 2
    (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) y

private def symmVelocityDiffCovGradBaseSec (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) :
    Π y : M, Tensor0SBundle.Tensor0SSpace 3 I y :=
  fun y : M =>
    (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I y from
      (covGrad (I := I) (M := M) g₀ 0 2
        (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection y)
      (unitZeroSec (I := I) (M := M) y)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma kZeroSec_tsmdiffAt (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (y : M) :
    TensorSectionMDiffAt (I := I) 3 (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') y :=
  unitEval_tensorSectionMDiffAt (I := I) (M := M) g₀ 3
    (covGrad (I := I) (M := M) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) y

private def symmVelocityDiffCovGradRealizedSec (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) : Π y : M, Tensor0SBundle.Tensor0SSpace 3 I y :=
  fun y : M =>
    (show Tensor0SBundle.Tensor0SSpace 0 I y →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I y from
      (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection y)
      (unitZeroSec (I := I) (M := M) y)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma kOneSec_tsmdiffAt (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) :
    TensorSectionMDiffAt (I := I) 3
      (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) y :=
  unitEval_tensorSectionMDiffAt (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
    (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) y

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma kZeroSec_eval (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (y : M) (p q r : TangentSpace I y) :
    Tensor0SBundle.Tensor0SSpace.toModel
      (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' y) ![p, q, r] =
      Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) g₀)
          (symmVelocityDiffSec (I := I) (M := M) g₀ T T') y p) ![q, r] := by
  have h := covGradUnit_toModel_eval (I := I) (M := M) g₀ 2
    (ccTensor02Symm (I := I) (M := M) g₀ (T - T')) y p ![q, r]
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma kOneSec_eval (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) (p q r : TangentSpace I y) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s y) ![p, q, r] =
      Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 2
          (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (symmVelocityDiffSec (I := I) (M := M) g₀ T T') y p) ![q, r] := by
  have h := covGradUnit_toModel_eval (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 2
    (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s) y p ![q, r]
  rw [show (fun z : M =>
      (show Tensor0SBundle.Tensor0SSpace 0 I z →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I z from
        (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s).toSection z)
        (unitZeroSec (I := I) (M := M) z)) =
      symmVelocityDiffSec (I := I) (M := M) g₀ T T' from rfl] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma kSec_bridge (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (y : M) (p q r : TangentSpace I y) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s y) ![p, q, r] =
      Tensor0SBundle.Tensor0SSpace.toModel
        (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' y) ![p, q, r]
        - Tensor0SBundle.Tensor0SSpace.toModel (symmVelocityDiffSec (I := I) (M := M) g₀ T T' y)
            ![PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y q p, r]
        - Tensor0SBundle.Tensor0SSpace.toModel (symmVelocityDiffSec (I := I) (M := M) g₀ T T' y)
            ![q, PDE.DeTurck.connectionDifference (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y r p] := by
  rw [kOneSec_eval (I := I) (M := M) g₀ T T' hδ hδ' s y p q r,
    kZeroSec_eval (I := I) (M := M) g₀ T T' y p q r]
  exact bridge02_eval (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    (symmVelocityDiffSec (I := I) (M := M) g₀ T T')
    (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' y) p q r

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma velocityFibre_toModel_eval (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (m : Fin 4 → TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 4
        (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s) x m =
      Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 3
          (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) x (m 0))
            ![m 1, m 2, m 3] := by
  have hm : m = Fin.cons (m 0) ![m 1, m 2, m 3] := by
    funext j
    fin_cases j <;> rfl
  have h := covGradUnit_toModel_eval (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 3
    (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
      (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)) x (m 0) ![m 1, m 2, m 3]
  rw [show (fun z : M =>
      (show Tensor0SBundle.Tensor0SSpace 0 I z →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I z from
        (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
          (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s)).toSection z)
        (unitZeroSec (I := I) (M := M) z)) =
      symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s from rfl] at h
  rw [show unitModel (I := I) (M := M) g₀ 4
      (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s) x m =
      Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 4 I x from
          (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 3
            (covGrad (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) 0 2
              (realizedVelocityCc (I := I) g₀ T T' hδ hδ' s))).toSection x)
          (unitZeroSec (I := I) (M := M) x)) m from rfl]
  conv_lhs => rw [hm]
  exact h

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma w2Fibre_toModel_eval (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (x : M) (m : Fin 4 → TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x m =
      Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 3 (LeviCivita (I := I) g₀)
          (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') x (m 0)) ![m 1, m 2, m 3] := by
  have hm : m = Fin.cons (m 0) ![m 1, m 2, m 3] := by
    funext j
    fin_cases j <;> rfl
  have h := covGradUnit_toModel_eval (I := I) (M := M) g₀ 3
    (covGrad (I := I) (M := M) g₀ 0 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))
    x (m 0) ![m 1, m 2, m 3]
  rw [show (fun z : M =>
      (show Tensor0SBundle.Tensor0SSpace 0 I z →L[ℝ] Tensor0SBundle.Tensor0SSpace 3 I z from
        (covGrad (I := I) (M := M) g₀ 0 2
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection z)
        (unitZeroSec (I := I) (M := M) z)) =
      symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' from rfl] at h
  rw [show unitModel (I := I) (M := M) g₀ 4
      (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))) x m =
      Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 4 I x from
          (covGrad (I := I) (M := M) g₀ 0 3
            (covGrad (I := I) (M := M) g₀ 0 2
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))).toSection x)
          (unitZeroSec (I := I) (M := M) x)) m from rfl]
  conv_lhs => rw [hm]
  exact h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel3_add_slot0 {x : M} (T : Tensor0SBundle.Tensor0SSpace 3 I x)
    (p p' q r : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel T ![p + p', q, r] =
      Tensor0SBundle.Tensor0SSpace.toModel T ![p, q, r]
        + Tensor0SBundle.Tensor0SSpace.toModel T ![p', q, r] := by
  with_unfolding_all
    change T ![p + p', q, r] = T ![p, q, r] + T ![p', q, r]
  have hupd : ∀ z : TangentSpace I x,
      (![z, q, r] : Fin 3 → TangentSpace I x) = Function.update ![0, q, r] 0 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (p + p'), hupd p, hupd p']
  exact ContinuousMultilinearMap.map_update_add _ _ 0 _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel3_add_slot1 {x : M} (T : Tensor0SBundle.Tensor0SSpace 3 I x)
    (p q q' r : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel T ![p, q + q', r] =
      Tensor0SBundle.Tensor0SSpace.toModel T ![p, q, r]
        + Tensor0SBundle.Tensor0SSpace.toModel T ![p, q', r] := by
  with_unfolding_all
    change T ![p, q + q', r] = T ![p, q, r] + T ![p, q', r]
  have hupd : ∀ z : TangentSpace I x,
      (![p, z, r] : Fin 3 → TangentSpace I x) = Function.update ![p, 0, r] 1 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (q + q'), hupd q, hupd q']
  exact ContinuousMultilinearMap.map_update_add _ _ 1 _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel3_add_slot2 {x : M} (T : Tensor0SBundle.Tensor0SSpace 3 I x)
    (p q r r' : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel T ![p, q, r + r'] =
      Tensor0SBundle.Tensor0SSpace.toModel T ![p, q, r]
        + Tensor0SBundle.Tensor0SSpace.toModel T ![p, q, r'] := by
  with_unfolding_all
    change T ![p, q, r + r'] = T ![p, q, r] + T ![p, q, r']
  have hupd : ∀ z : TangentSpace I x,
      (![p, q, z] : Fin 3 → TangentSpace I x) = Function.update ![p, q, 0] 2 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (r + r'), hupd r, hupd r']
  exact ContinuousMultilinearMap.map_update_add _ _ 2 _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel2_add_slot0 {x : M} (T : Tensor0SBundle.Tensor0SSpace 2 I x)
    (p p' q : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel T ![p + p', q] =
      Tensor0SBundle.Tensor0SSpace.toModel T ![p, q]
        + Tensor0SBundle.Tensor0SSpace.toModel T ![p', q] := by
  with_unfolding_all
    change T ![p + p', q] = T ![p, q] + T ![p', q]
  have hupd : ∀ z : TangentSpace I x,
      (![z, q] : Fin 2 → TangentSpace I x) = Function.update ![0, q] 0 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (p + p'), hupd p, hupd p']
  exact ContinuousMultilinearMap.map_update_add _ _ 0 _ _

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma toModel2_add_slot1 {x : M} (T : Tensor0SBundle.Tensor0SSpace 2 I x)
    (p q q' : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel T ![p, q + q'] =
      Tensor0SBundle.Tensor0SSpace.toModel T ![p, q]
        + Tensor0SBundle.Tensor0SSpace.toModel T ![p, q'] := by
  with_unfolding_all
    change T ![p, q + q'] = T ![p, q] + T ![p, q']
  have hupd : ∀ z : TangentSpace I x,
      (![p, z] : Fin 2 → TangentSpace I x) = Function.update ![p, 0] 1 z := by
    intro z
    funext j
    fin_cases j <;> simp [Function.update]
  with_unfolding_all
    rw [hupd (q + q'), hupd q, hupd q']
  exact ContinuousMultilinearMap.map_update_add _ _ 1 _ _

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem kOneSec_deriv_eq_covariantJet_kernel (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (a b c d : TangentSpace I x) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 3
          (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s))
          (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) x a) ![b, c, d] =
      Tensor0SBundle.Tensor0SSpace.toModel
          (Tensor0SNabla.tensor0SCovariantDerivative I M 3 (LeviCivita (I := I) g₀)
            (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') x a) ![b, c, d]
        + Tensor0SBundle.Tensor0SSpace.toModel
            (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
              ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
              (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x)) ![a, b, c, d]
        + Tensor0SBundle.Tensor0SSpace.toModel
            (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
              ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
              ((covGrad (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
              (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x)) ![a, b, c, d] := by
  classical
  obtain ⟨Af, hAx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x a
  obtain ⟨Bf, hBx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x b
  obtain ⟨Cf, hCx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x c
  obtain ⟨Df, hDx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x d
  rw [← hAx, ← hBx, ← hCx, ← hDx]
  have hL := tensor0SCovariantDerivative_three_toModel (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
    (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s)
    (kOneSec_tsmdiffAt (I := I) (M := M) g₀ T T' hδ hδ' s x) Bf Cf Df (Af x)
  have hR := tensor0SCovariantDerivative_three_toModel (I := I) (M := M) g₀
    (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T')
    (kZeroSec_tsmdiffAt (I := I) (M := M) g₀ T T' x) Bf Cf Df (Af x)
  have hDB : (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
      (fun y => Bf y) x (Af x) =
      (LeviCivita (I := I) g₀).toFun (fun y => Bf y) x (Af x)
        + PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
            (Bf x) (Af x) := by
    rw [PDE.DeTurck.connectionDifference_apply (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
      (σ := fun y => Bf y) Bf.mdifferentiableAt (Af x)]
    abel
  have hDC : (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
      (fun y => Cf y) x (Af x) =
      (LeviCivita (I := I) g₀).toFun (fun y => Cf y) x (Af x)
        + PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
            (Cf x) (Af x) := by
    rw [PDE.DeTurck.connectionDifference_apply (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
      (σ := fun y => Cf y) Cf.mdifferentiableAt (Af x)]
    abel
  have hDD : (LeviCivita (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toFun
      (fun y => Df y) x (Af x) =
      (LeviCivita (I := I) g₀).toFun (fun y => Df y) x (Af x)
        + PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
            (Df x) (Af x) := by
    rw [PDE.DeTurck.connectionDifference_apply (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
      (σ := fun y => Df y) Df.mdifferentiableAt (Af x)]
    abel
  rw [hDB, hDC, hDD, toModel3_add_slot0, toModel3_add_slot1, toModel3_add_slot2] at hL
  rw [kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      ((LeviCivita (I := I) g₀).toFun (fun y => Bf y) x (Af x)) (Cf x) (Df x),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (Bf x) (Af x)) (Cf x) (Df x),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (Bf x) ((LeviCivita (I := I) g₀).toFun (fun y => Cf y) x (Af x)) (Df x),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (Bf x) (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (Cf x) (Af x)) (Df x),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (Bf x) (Cf x) ((LeviCivita (I := I) g₀).toFun (fun y => Df y) x (Af x)),
    kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s x
      (Bf x) (Cf x) (PDE.DeTurck.connectionDifference (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Df x) (Af x))] at hL
  have hexpC1 := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) g₀
    (symmVelocityDiffSec (I := I) (M := M) g₀ T T')
    (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' x)
    (connectionDifferenceVecField (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf)
    Df (Af x)
  have hexpC2 := tensor0SCovariantDerivative_two_toModel (I := I) (M := M) g₀
    (symmVelocityDiffSec (I := I) (M := M) g₀ T T')
    (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' x) Cf
    (connectionDifferenceVecField (I := I) (M := M) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf)
    (Af x)
  rw [show (fun y : M =>
      (connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) y) =
      (fun y : M => PDE.DeTurck.connectionDifference (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y (Cf y) (Bf y)) from rfl] at hexpC1
  rw [covDerivConnectionDifference_expand (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Cf Bf x] at hexpC1
  rw [show ((connectionDifferenceVecField (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) x : TangentSpace I x) =
      PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (Cf x) (Bf x) from rfl] at hexpC1
  rw [toModel2_add_slot0, toModel2_add_slot0] at hexpC1
  rw [← kZeroSec_eval (I := I) (M := M) g₀ T T' x (Af x)
    (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Cf x) (Bf x)) (Df x)] at hexpC1
  rw [show (fun y : M =>
      (connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y) =
      (fun y : M => PDE.DeTurck.connectionDifference (I := I)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y (Df y) (Bf y)) from rfl] at hexpC2
  rw [covDerivConnectionDifference_expand (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Df Bf x] at hexpC2
  rw [show ((connectionDifferenceVecField (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) x : TangentSpace I x) =
      PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
        (Df x) (Bf x) from rfl] at hexpC2
  rw [toModel2_add_slot1, toModel2_add_slot1] at hexpC2
  rw [← kZeroSec_eval (I := I) (M := M) g₀ T T' x (Af x) (Cf x)
    (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Df x) (Bf x))] at hexpC2
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Bf x) (Af x)]
    at hL
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Cf x) (Af x)]
    at hL
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Df x) (Af x)]
    at hL
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    x (Cf x) (Bf x)] at hL
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    x (Cf x) (Bf x)] at hexpC1
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    x (Df x) (Bf x)] at hL
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀
    x (Df x) (Bf x)] at hexpC2
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Cf x)
    (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Af x) (Bf x))] at hL
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x (Df x)
    (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Af x) (Bf x))] at hL
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
    (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Af x) (Cf x)) (Bf x)] at hL
  rw [PDE.DeTurck.connectionDifference_symm (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
    (PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
      (Af x) (Df x)) (Bf x)] at hL
  rw [covDerivConnectionDifference_symm23 (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Cf Bf x] at hexpC1
  rw [covDerivConnectionDifference_symm23 (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Df Bf x] at hexpC2
  have hscal : ∀ y : M,
      Tensor0SNabla.scalarFn I M
        (fun y' : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M
            (fun u : M => Tensor0SNabla.curriedSection I M
              (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) u (Bf u)) z
                (Cf z)) y' (Df y')) y =
      Tensor0SNabla.scalarFn I M
        (fun y' : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M
            (fun u : M => Tensor0SNabla.curriedSection I M
              (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') u (Bf u)) z (Cf z)) y'
                (Df y')) y
        - Tensor0SNabla.scalarFn I M
            (fun y' : M => Tensor0SNabla.curriedSection I M
              (fun z : M => Tensor0SNabla.curriedSection I M
                (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z
                ((connectionDifferenceVecField (I := I) (M := M)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) z)) y' (Df y')) y
        - Tensor0SNabla.scalarFn I M
            (fun y' : M => Tensor0SNabla.curriedSection I M
              (fun z : M => Tensor0SNabla.curriedSection I M
                (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z (Cf z)) y'
              ((connectionDifferenceVecField (I := I) (M := M)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y')) y := by
    intro y
    rw [curried3_toModel_eval (I := I) (M := M)
      (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) Bf Cf Df y]
    rw [curried3_toModel_eval (I := I) (M := M)
      (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') Bf Cf Df y]
    rw [curried2_toModel_eval (I := I) (M := M)
      (symmVelocityDiffSec (I := I) (M := M) g₀ T T')
      (connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) Df y]
    rw [curried2_toModel_eval (I := I) (M := M)
      (symmVelocityDiffSec (I := I) (M := M) g₀ T T') Cf
      (connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y]
    rw [show ((connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) y : TangentSpace I y) =
        PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y
          (Cf y) (Bf y) from rfl]
    rw [show ((connectionDifferenceVecField (I := I) (M := M)
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y : TangentSpace I y) =
        PDE.DeTurck.connectionDifference (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ y
          (Df y) (Bf y) from rfl]
    rw [kSec_bridge (I := I) (M := M) g₀ T T' hδ hδ' s y (Bf y) (Cf y) (Df y)]
  have hMD0 : MDifferentiableAt I 𝓘(ℝ)
      (Tensor0SNabla.scalarFn I M
        (fun y' : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M
            (fun u : M => Tensor0SNabla.curriedSection I M
              (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') u (Bf u)) z (Cf z)) y'
                (Df y'))) x :=
    (Tensor0SNabla.mdifferentiableAt_scalarFn_iff_section I M _).mpr
      (curried_tsmdiffAt (I := I) (M := M) 0 _
        (curried_tsmdiffAt (I := I) (M := M) 1 _
          (curried_tsmdiffAt (I := I) (M := M) 2 _
            (kZeroSec_tsmdiffAt (I := I) (M := M) g₀ T T' x) Bf) Cf) Df)
  have hMDC1 : MDifferentiableAt I 𝓘(ℝ)
      (Tensor0SNabla.scalarFn I M
        (fun y' : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M
            (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z
            ((connectionDifferenceVecField (I := I) (M := M)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) z)) y' (Df y'))) x :=
    (Tensor0SNabla.mdifferentiableAt_scalarFn_iff_section I M _).mpr
      (curried_tsmdiffAt (I := I) (M := M) 0 _
        (curried_tsmdiffAt (I := I) (M := M) 1 _
          (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' x)
          (connectionDifferenceVecField (I := I) (M := M)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf)) Df)
  have hMDC2 : MDifferentiableAt I 𝓘(ℝ)
      (Tensor0SNabla.scalarFn I M
        (fun y' : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M
            (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z (Cf z)) y'
          ((connectionDifferenceVecField (I := I) (M := M)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y'))) x :=
    (Tensor0SNabla.mdifferentiableAt_scalarFn_iff_section I M _).mpr
      (curried_tsmdiffAt (I := I) (M := M) 0 _
        (curried_tsmdiffAt (I := I) (M := M) 1 _
          (hUnitSec_tsmdiffAt (I := I) (M := M) g₀ T T' x) Cf)
        (connectionDifferenceVecField (I := I) (M := M)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf))
  have hExt : mvfderiv (I := I)
      (Tensor0SNabla.scalarFn I M
        (fun y' : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M
            (fun u : M => Tensor0SNabla.curriedSection I M
              (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) u (Bf u)) z
                (Cf z)) y' (Df y'))) x
        (Af x) =
      mvfderiv (I := I)
        (Tensor0SNabla.scalarFn I M
          (fun y' : M => Tensor0SNabla.curriedSection I M
            (fun z : M => Tensor0SNabla.curriedSection I M
              (fun u : M => Tensor0SNabla.curriedSection I M
                (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') u (Bf u)) z (Cf z)) y'
                  (Df y'))) x (Af x)
      - mvfderiv (I := I)
          (Tensor0SNabla.scalarFn I M
            (fun y' : M => Tensor0SNabla.curriedSection I M
              (fun z : M => Tensor0SNabla.curriedSection I M
                (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z
                ((connectionDifferenceVecField (I := I) (M := M)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) z)) y' (Df y'))) x (Af x)
      - mvfderiv (I := I)
          (Tensor0SNabla.scalarFn I M
            (fun y' : M => Tensor0SNabla.curriedSection I M
              (fun z : M => Tensor0SNabla.curriedSection I M
                (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z (Cf z)) y'
              ((connectionDifferenceVecField (I := I) (M := M)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y'))) x (Af x) := by
    have hfx : Tensor0SNabla.scalarFn I M
        (fun y' : M => Tensor0SNabla.curriedSection I M
          (fun z : M => Tensor0SNabla.curriedSection I M
            (fun u : M => Tensor0SNabla.curriedSection I M
              (symmVelocityDiffCovGradRealizedSec (I := I) (M := M) g₀ T T' hδ hδ' s) u (Bf u)) z
                (Cf z)) y' (Df y')) =
        (Tensor0SNabla.scalarFn I M
          (fun y' : M => Tensor0SNabla.curriedSection I M
            (fun z : M => Tensor0SNabla.curriedSection I M
              (fun u : M => Tensor0SNabla.curriedSection I M
                (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T') u (Bf u)) z (Cf z)) y'
                  (Df y'))
          - Tensor0SNabla.scalarFn I M
              (fun y' : M => Tensor0SNabla.curriedSection I M
                (fun z : M => Tensor0SNabla.curriedSection I M
                  (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z
                  ((connectionDifferenceVecField (I := I) (M := M)
                    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Cf Bf) z)) y' (Df y')))
          - Tensor0SNabla.scalarFn I M
              (fun y' : M => Tensor0SNabla.curriedSection I M
                (fun z : M => Tensor0SNabla.curriedSection I M
                  (symmVelocityDiffSec (I := I) (M := M) g₀ T T') z (Cf z)) y'
                ((connectionDifferenceVecField (I := I) (M := M)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Df Bf) y')) := by
      funext y
      have h := hscal y
      rw [h]
      rfl
    rw [hfx]
    rw [_root_.mvfderiv_sub (I := I) (hMD0.sub hMDC1) hMDC2,
      _root_.mvfderiv_sub (I := I) hMD0 hMDC1]
    rw [sub_apply, sub_apply]
  have hE1 := order1CLM_toModel_eval (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
    (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x) (Af x) (Bf x) (Cf x) (Df x)
  have hE0 := order0CLM_toModel_eval (I := I) (M := M)
    (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ x
    (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x) (Af x) (Bf x) (Cf x) (Df x)
  rw [rs13ContrVec_covGrad_eq (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Bf Cf x,
    rs13ContrVec_covGrad_eq (I := I) (M := M)
      (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀ Af Bf Df x] at hE0
  linarith [hL, hR, hExt, hexpC1, hexpC2, hE1, hE0]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] in
omit [SigmaCompactSpace M] in
private lemma lichnerowiczFib_toModel_eq_fourTrace (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T')
      δ')
    (s : ℝ) (x : M) (P : Tensor0SBundle.Tensor0SSpace 4 I x)
    (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s).toSection x) P) v =
      Tensor0SBundle.Tensor0SSpace.toModel
        (ricciCometricFourTraceCLM (I := I)
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x P) v := by
  classical
  have hsplit : (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ]
        Tensor0SBundle.Tensor0SSpace 2 I x from
      (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s).toSection x) P =
      (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x) P
      - (1 / 2 : ℝ) •
        ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          (traceHessianCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x) P) := by
    rw [show (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s) =
        ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
          - (1 / 2 : ℝ) • traceHessianCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) from rfl]
    have hts : ((ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
          (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)
        - (1 / 2 : ℝ) • traceHessianCoeff (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x :
        Tensor0SBundle.TensorRSSpace 4 2 I x) =
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x
          - (1 / 2 : ℝ) • (traceHessianCoeff (I := I) (M := M) g₀
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x := by
      rw [SmoothCcTensor.toSection_sub, ContMDiffSection.coe_sub, Pi.sub_apply,
        SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply]
    rw [hts]
    rfl
  rw [hsplit]
  rw [Tensor0SBundle.Tensor0SSpace.toModel_sub, Tensor0SBundle.Tensor0SSpace.toModel_smul]
  with_unfolding_all
    rw [sub_apply, smul_apply, smul_eq_mul]
  rw [show (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ]
        Tensor0SBundle.Tensor0SSpace 2 I x from
      (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x) P =
      ricciDeTurckPrincipalCoefficientAtPoint (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x P from
        rfl]
  rw [ricciDeTurckPrincipalCoefficientFiber_toModel,
    ricciPrincipalCoefficientDoubleTraceModel_apply (E := E)
      (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x)]
  rw [show (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ]
        Tensor0SBundle.Tensor0SSpace 2 I x from
      (traceHessianCoeff (I := I) (M := M) g₀
        (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s)).toSection x) P =
      traceHessianFib (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x P from rfl]
  rw [traceHessianFib_toModel,
    modelDoubleTrace_apply (E := E) 2
      (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x)]
  rw [ricciCometricFourTraceCLM]
  rw [smul_apply, Tensor0SBundle.Tensor0SSpace.toModel_smul,
    smul_apply, smul_eq_mul]
  rw [sub_apply, sub_apply,
    add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [Tensor0SBundle.Tensor0SSpace.toModel_sub, Tensor0SBundle.Tensor0SSpace.toModel_sub,
    Tensor0SBundle.Tensor0SSpace.toModel_add]
  rw [sub_apply, sub_apply, add_apply]
  rw [cometricDoubleTraceFib_toModel, cometricDoubleTraceFib_toModel,
    cometricDoubleTraceFib_toModel, cometricDoubleTraceFib_toModel]
  rw [slotPermCLM_apply, slotPermCLM_apply, slotPermCLM_apply]
  rw [Tensor0SBundle.Tensor0SSpace.toModel_ofModel, Tensor0SBundle.Tensor0SSpace.toModel_ofModel,
    Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
  rw [modelDoubleTrace_apply, modelDoubleTrace_apply, modelDoubleTrace_apply,
    modelDoubleTrace_apply]
  have h0231 : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr perm40231
        (Tensor0SBundle.Tensor0SSpace.toModel P)
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v)) =
      Tensor0SBundle.Tensor0SSpace.toModel P
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ![v 0, v 1, (Module.finBasis ℝ E) k]) := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  have h0321 : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr perm40321
        (Tensor0SBundle.Tensor0SSpace.toModel P)
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v)) =
      Tensor0SBundle.Tensor0SSpace.toModel P
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          ![v 1, v 0, (Module.finBasis ℝ E) k]) := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  have h2301 : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr perm42301
        (Tensor0SBundle.Tensor0SSpace.toModel P)
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v)) =
      Tensor0SBundle.Tensor0SSpace.toModel P
        ![v 0, v 1,
          cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k] := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  have hth : ∀ k : Fin (Module.finrank ℝ E),
      ContinuousMultilinearMap.domDomCongr traceHessianSlotPerm
        (Tensor0SBundle.Tensor0SSpace.toModel P)
        (Fin.cons (cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) v)) =
      Tensor0SBundle.Tensor0SSpace.toModel P
        ![v 0, v 1,
          cometricLmodel (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k] := by
    intro k
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    exact congrArg _ (funext fun j => by fin_cases j <;> rfl)
  rw [Finset.sum_congr rfl (fun k _ => h0231 k), Finset.sum_congr rfl (fun k _ => h0321 k),
    Finset.sum_congr rfl (fun k _ => h2301 k), Finset.sum_congr rfl (fun k _ => hth k)]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  ring

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem lichnerowicz_velocitySecondCovGrad_eq_covariantJet_symm
    (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    {δ : ℝ} (_hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (_hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ')
    {s : ℝ} (_hs : s ∈ Set.Ioo (0 : ℝ) 1) (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
          (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s)) x v =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 2 2
            (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s)
            (iteratedCovGrad (I := I) g₀ 0 2 0 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x v
        + unitModel (I := I) (M := M) g₀ 2
            (operatorFieldApply (I := I) (M := M) g₀ 3 2
              (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)
              (iteratedCovGrad (I := I) g₀ 0 2 1 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
                v
        + unitModel (I := I) (M := M) g₀ 2
            (operatorFieldApply (I := I) (M := M) g₀ 4 2
              (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
              (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
                v := by
  classical
  have hVelocity : (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
        Tensor0SBundle.Tensor0SSpace 4 I x from
      (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s).toSection x)
      (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 4 I x from
        (iteratedCovGrad (I := I) g₀ 0 2 2
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection x)
        (unitTensor (I := I) (M := M) x)
      + linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
          (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x)
      + linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
          ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
          (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x) := by
    apply Tensor0SBundle.tensor0SSpace_ext 4 x
    intro m
    have h2 := velocityFibre_toModel_eval (I := I) (M := M) g₀ T T' hδ hδ' s x m
    have h3 := kOneSec_deriv_eq_covariantJet_kernel (I := I) (M := M) g₀ T T' hδ hδ' s x
      (m 0) (m 1) (m 2) (m 3)
    have h4 := w2Fibre_toModel_eval (I := I) (M := M) g₀ T T' x m
    have hm4 : m = ![m 0, m 1, m 2, m 3] := by
      funext j
      fin_cases j <;> rfl
    refine h2.trans (h3.trans ?_)
    rw [← h4, add_apply, add_apply]
    refine congrArg₂ (· + ·) ?_ ?_
    · refine congrArg₂ (· + ·) rfl ?_
      change (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
          ((connectionDifferenceSection (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
          (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x))
          ![m 0, m 1, m 2, m 3] = _
      exact congrArg _ hm4.symm
    · change (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
          ((connectionDifferenceSection (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
          ((covGrad (I := I) (M := M) g₀ 1 2
            (connectionDifferenceSection (I := I)
              (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
          (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x))
          ![m 0, m 1, m 2, m 3] = _
      exact congrArg _ hm4.symm
  rw [show unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ 4 2
        (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
        (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s)) x v =
      Tensor0SBundle.Tensor0SSpace.toModel
        ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 2 I x from
          (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s).toSection x)
          ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
              Tensor0SBundle.Tensor0SSpace 4 I x from
            (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s).toSection x)
            (unitTensor (I := I) (M := M) x))) v from rfl]
  with_unfolding_all
    rw [hVelocity, map_add, map_add, Tensor0SBundle.Tensor0SSpace.toModel_add,
      Tensor0SBundle.Tensor0SSpace.toModel_add, add_apply, add_apply]
  rw [lichnerowiczFib_toModel_eq_fourTrace (I := I) (M := M) g₀ T T' hδ hδ' s x
      (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
        ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
        (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x)) v,
    lichnerowiczFib_toModel_eq_fourTrace (I := I) (M := M) g₀ T T' hδ hδ' s x
      (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
        ((connectionDifferenceSection (I := I) (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
        ((covGrad (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
        (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x)) v]
  rw [show Tensor0SBundle.Tensor0SSpace.toModel
      ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I x from
        (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
            Tensor0SBundle.Tensor0SSpace 4 I x from
          (iteratedCovGrad (I := I) g₀ 0 2 2
            (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection x)
          (unitTensor (I := I) (M := M) x))) v =
      unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
          (iteratedCovGrad (I := I) g₀ 0 2 2
            (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x v from rfl]
  have horder1Input :
      ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 3 I x from
        (iteratedCovGrad (I := I) g₀ 0 2 1
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection x)
        (unitTensor (I := I) (M := M) x)) =
        symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x := rfl
  have horder1 :
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 3 2
            (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)
            (iteratedCovGrad (I := I) g₀ 0 2 1
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x v =
        Tensor0SBundle.Tensor0SSpace.toModel
          (ricciCometricFourTraceCLM (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (linearizedRicciConnectionDifferenceOrder1CLM (I := I) x
              ((connectionDifferenceSection (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
              (symmVelocityDiffCovGradBaseSec (I := I) (M := M) g₀ T T' x))) v := by
    rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply]
    rw [linearizedRicciConnectionDifferenceOrder1Coeff,
      linearizedRicciConnectionDifferenceOrder1CoeffField_toSection]
    rw [linearizedRicciConnectionDifferenceOrder1CometricTracedCLM,
      ContinuousLinearMap.comp_apply, horder1Input]
  have horder0Input :
      ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ]
          Tensor0SBundle.Tensor0SSpace 2 I x from
        (iteratedCovGrad (I := I) g₀ 0 2 0
          (ccTensor02Symm (I := I) (M := M) g₀ (T - T'))).toSection x)
        (unitTensor (I := I) (M := M) x)) =
        symmVelocityDiffSec (I := I) (M := M) g₀ T T' x := rfl
  have horder0 :
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 2 2
            (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s)
            (iteratedCovGrad (I := I) g₀ 0 2 0
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x v =
        Tensor0SBundle.Tensor0SSpace.toModel
          (ricciCometricFourTraceCLM (I := I)
            (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) x
            (linearizedRicciConnectionDifferenceOrder0CLM (I := I) x
              ((connectionDifferenceSection (I := I)
                (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀).toSection x)
              ((covGrad (I := I) (M := M) g₀ 1 2
                (connectionDifferenceSection (I := I)
                  (metricPerturbationPath (I := I) g₀ T T' hδ hδ' s) g₀)).toSection x)
              (symmVelocityDiffSec (I := I) (M := M) g₀ T T' x))) v := by
    rw [unitModel, operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply]
    rw [linearizedRicciConnectionDifferenceOrder0Coeff,
      linearizedRicciConnectionDifferenceOrder0CoeffField_toSection]
    rw [linearizedRicciConnectionDifferenceOrder0CometricTracedCLM,
      ContinuousLinearMap.comp_apply, horder0Input]
  rw [horder1, horder0]
  ring

omit [SigmaCompactSpace M] in
theorem linearizedRicciAt_eq_covariantJet_connectionDifferenceCoeff (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2)
    (hTsymm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T x v w = smoothCcTensorBilinForm (I := I) g₀ T x w v)
    (hT'symm : ∀ (x : M) (v w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ T' x v w = smoothCcTensorBilinForm (I := I) g₀ T' x w v)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T) δ)
    {δ' : ℝ} (hδ'_lt : δ' < 1)
    (hδ' : metricCauchySchwarzBound (I := I) (M := M) g₀ (ccTensorBilinSymm (I := I) g₀ T') δ') :
    ∀ (s : ℝ), s ∈ Set.Ioo (0 : ℝ) 1 →
      ∀ (x : M) (v : Fin 2 → TangentSpace I x),
        linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
          unitModel (I := I) (M := M) g₀ 2
            (operatorFieldApply (I := I) (M := M) g₀ 2 2
                (linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s
                  + (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s
                      - linearizedRicciOrderZeroBaseCoeff (I := I) g₀ T T' hδ hδ' s))
                (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
              + operatorFieldApply (I := I) (M := M) g₀ 3 2
                (linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s
                  + (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s
                      - linearizedRicciFirstOrderBaseCoeff (I := I) g₀ T T' hδ hδ' s))
                (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
              + operatorFieldApply (I := I) (M := M) g₀ 4 2
                (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
                (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) := by
  intro s hs x v
  have hsubsymm : ∀ (b : M) (p q : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ (T - T') b p q = smoothCcTensorBilinForm (I := I) g₀
        (T - T') b q p := by
    intro b p q
    rw [ccTensorBilin_sub_two, ccTensorBilin_sub_two, hTsymm b p q, hT'symm b p q]
  have hcollapse : ccTensor02Symm (I := I) (M := M) g₀ (T - T') = T - T' :=
    ccTensor02Symm_eq_self (I := I) (M := M) g₀ (T - T') hsubsymm
  rw [← linearizedRicciConnectionDifferenceOrder0Coeff_eq_base_add_sub (I := I) g₀ T T' hδ hδ' s,
    ← linearizedRicciConnectionDifferenceOrder1Coeff_eq_base_add_sub (I := I) g₀ T T' hδ hδ' s]
  let A := operatorFieldApply (I := I) (M := M) g₀ 2 2
    (linearizedRicciConnectionDifferenceOrder0Coeff (I := I) g₀ T T' hδ hδ' s)
    (iteratedCovGrad (I := I) g₀ 0 2 0 (T - T'))
  let B := operatorFieldApply (I := I) (M := M) g₀ 3 2
    (linearizedRicciConnectionDifferenceOrder1Coeff (I := I) g₀ T T' hδ hδ' s)
    (iteratedCovGrad (I := I) g₀ 0 2 1 (T - T'))
  let C := operatorFieldApply (I := I) (M := M) g₀ 4 2
    (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
    (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))
  let vE : Fin 2 → E := fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)
  change linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
    unitModel (I := I) (M := M) g₀ 2 (A + B + C) x vE
  have hAB : unitModel (I := I) (M := M) g₀ 2 (A + B) x vE =
      unitModel (I := I) (M := M) g₀ 2 A x vE +
        unitModel (I := I) (M := M) g₀ 2 B x vE := by
    simp only [unitModel]
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, Tensor0SBundle.Tensor0SSpace.toModel_add, add_apply]
  have hABC : unitModel (I := I) (M := M) g₀ 2 (A + B + C) x vE =
      unitModel (I := I) (M := M) g₀ 2 (A + B) x vE +
        unitModel (I := I) (M := M) g₀ 2 C x vE := by
    simp only [unitModel]
    rw [SmoothCcTensor.toSection_add, ContMDiffSection.coe_add, Pi.add_apply,
      add_apply, Tensor0SBundle.Tensor0SSpace.toModel_add, add_apply]
  rw [hABC, hAB]
  dsimp only [A, B, C]
  rw [← hcollapse]
  have hlin := linearizedRicciAt_eq_lichnerowicz_velocitySecondCovGrad (I := I) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' hs x v
  change linearizedRicciAt (I := I) g₀ T T' hδ_lt hδ hδ'_lt hδ' x (v 0) (v 1) s =
    unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ 4 2
        (linearizedRicciSecondOrderFieldLichnerowicz (I := I) g₀ T T' hδ hδ' s)
        (velocitySecondCovGradCc (I := I) g₀ T T' hδ hδ' s)) x vE at hlin
  rw [hlin]
  exact lichnerowicz_velocitySecondCovGrad_eq_covariantJet_symm (I := I) (M := M) g₀ T T'
    hδ_lt hδ hδ'_lt hδ' hs x vE

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/ConnectionDifference/Coefficients.lean ======
