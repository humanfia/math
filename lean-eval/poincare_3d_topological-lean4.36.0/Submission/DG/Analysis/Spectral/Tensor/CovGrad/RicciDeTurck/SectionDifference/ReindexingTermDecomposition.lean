-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/RoughLaplacian/ConnectionDifference/CovariantDerivative.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/KoszulCovariantDerivative.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/KoszulSecondCovariantDerivative.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/PrincipalEndomorphismTrace.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/SymmetrizedReindexedCoefficient.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Algebra/CoefficientReindexing.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/ReindexingTermDecomposition.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.CurvatureOperator.ConnectionDifference.RicciPalatini
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Defs
import Submission.DG.Geometry.Connection.TensorNabla.Differentiability.Cotangent
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.CovariantCompatibility
import Submission.DG.Tensor.Multilinear.Bundle.Evaluation
import Submission.DG.Geometry.Connection.Realization.SmoothSections
import Submission.DG.Tensor.Multilinear.Bundle.Basis
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.Linearization
import Submission.DG.Geometry.Connection.MetricCompatibility.Commutation.FirstOrder
import Submission.DG.Geometry.Connection.LeviCivita.Christoffel.DifferenceKoszul
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Geometry.Metric.TensorInner.Cotangent.InverseMetricField
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.InverseMetric
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Metric.CometricDoubleTrace
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Permutation.Naturality
import Submission.DG.Geometry.Curvature.RoughLaplacian.RicciTrace.Basic
import Submission.DG.Geometry.Curvature.CurvatureOperator.TensorAction.Field
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.Covariant
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.UnitModel

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/RoughLaplacian/ConnectionDifference/CovariantDerivative.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Curvature

open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators Matrix

namespace DifferentialGeometry
namespace Geometry
namespace Curvature

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.PDE.DeTurck
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.TensorMultilinear
open DifferentialGeometry.TensorRSNabla

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma tensor0SOne_apply_add (x : M) (om : Tensor0SSpace 1 I x)
    (a b : TangentSpace I x) :
    om (fun _ : Fin 1 => a + b) = om (fun _ : Fin 1 => a) + om (fun _ : Fin 1 => b) := by
  let φ := continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ
    (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)
  have ha : (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)
      (fun _ : Fin 1 => a) = φ a := by rfl
  have hb : (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)
      (fun _ : Fin 1 => b) = φ b := by rfl
  have hab : (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)
      (fun _ : Fin 1 => a + b) = φ (a + b) := by rfl
  change (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ) (fun _ => a + b) =
    _
  rw [hab, ha, hb, map_add]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma tensor0SOne_apply_smul (x : M) (om : Tensor0SSpace 1 I x)
    (c : ℝ) (a : TangentSpace I x) :
    om (fun _ : Fin 1 => c • a) = c • om (fun _ : Fin 1 => a) := by
  let φ := continuousMultilinearCurryFin1 ℝ (TangentSpace I x) ℝ
    (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)
  have ha : (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)
      (fun _ : Fin 1 => a) = φ a := by rfl
  have hca : (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)
      (fun _ : Fin 1 => c • a) = φ (c • a) := by rfl
  change (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ) (fun _ => c • a) =
    _
  rw [hca, ha, map_smul]

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma tensor0SOne_apply_neg (x : M) (om : Tensor0SSpace 1 I x)
    (a : TangentSpace I x) :
    om (fun _ : Fin 1 => -a) = -om (fun _ : Fin 1 => a) := by
  have h := tensor0SOne_apply_smul (I := I) x om (-1) a
  simp only [neg_smul, one_smul] at h
  exact h

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] in
private lemma tensor0SOne_apply_sub (x : M) (om : Tensor0SSpace 1 I x)
    (a b : TangentSpace I x) :
    om (fun _ : Fin 1 => a - b) = om (fun _ : Fin 1 => a) - om (fun _ : Fin 1 => b) := by
  rw [show (fun _ : Fin 1 => a - b) = (fun _ : Fin 1 => a + (-b)) from by
    funext _; rw [sub_eq_add_neg]]
  rw [tensor0SOne_apply_add (I := I) x om, tensor0SOne_apply_neg (I := I) x om, sub_eq_add_neg]

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
def connectionDifferencePairing (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) : Tensor0SSpace 2 I x :=
  (show ContinuousMultilinearMap ℝ (fun _ : Fin 2 => TangentSpace I x) ℝ from
    { toFun := fun YZ => om (fun _ : Fin 1 => connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1))
      map_update_add' := by
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        intro _ YZ i Y Y'
        fin_cases i <;>
          · simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Function.update_self,
              Function.update_of_ne, ne_eq, hne10, hne01, not_false_eq_true,
              add_apply, map_add]
            rw [tensor0SOne_apply_add (I := I) x om]
      map_update_smul' := by
        have hne10 : (1 : Fin 2) ≠ 0 := by decide
        have hne01 : (0 : Fin 2) ≠ 1 := by decide
        intro _ YZ i c Y
        fin_cases i <;>
          · simp only [Fin.isValue, Fin.mk_zero, Fin.mk_one, Function.update_self,
              Function.update_of_ne, ne_eq, hne10, hne01, not_false_eq_true,
              smul_apply, map_smul, RingHom.id_apply]
            rw [tensor0SOne_apply_smul (I := I) x om]
      cont := by
        have hpair : Continuous (fun YZ : Fin 2 → TangentSpace I x => (YZ 0, YZ 1)) :=
          (continuous_apply 0).prodMk (continuous_apply 1)
        have hbil : Continuous (fun YZ : Fin 2 → TangentSpace I x =>
            connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) :=
          (connectionDifference (I := I) g₁ g₀ x).continuous₂.comp hpair
        exact ((ContinuousMultilinearMap.coe_continuous
          (om : ContinuousMultilinearMap ℝ (fun _ : Fin 1 => TangentSpace I x) ℝ)).comp
          (continuous_pi (fun _ => hbil))) } : Tensor0SSpace 2 I x)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] in
@[simp] lemma connectionDifferencePairing_apply (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x) :
    (connectionDifferencePairing (I := I) g₁ g₀ x om) YZ =
      om (fun _ : Fin 1 => connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] in
lemma connectionDifferencePairing_add (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (om om' : Tensor0SSpace 1 I x) :
    connectionDifferencePairing (I := I) g₁ g₀ x (om + om') =
      connectionDifferencePairing (I := I) g₁ g₀ x om + connectionDifferencePairing (I := I) g₁ g₀ x om' := by
  rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] in
lemma connectionDifferencePairing_smul (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (c : ℝ) (om : Tensor0SSpace 1 I x) :
    connectionDifferencePairing (I := I) g₁ g₀ x (c • om) =
      c • connectionDifferencePairing (I := I) g₁ g₀ x om := by
  rfl

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] in
def connectionDifferenceFib (g₁ g₀ : SmoothRiemannianMetric I M) (x : M) :
    TensorRSSpace 1 2 I x :=
  TensorRSSpace.ofCLM
    (LinearMap.toContinuousLinearMap
      { toFun := fun om => connectionDifferencePairing (I := I) g₁ g₀ x om
        map_add' := connectionDifferencePairing_add g₁ g₀ x
        map_smul' := connectionDifferencePairing_smul g₁ g₀ x })

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] in
@[simp] lemma connectionDifferenceFib_apply (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from connectionDifferenceFib (I := I) g₁ g₀ x) om =
      connectionDifferencePairing (I := I) g₁ g₀ x om := rfl

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] in
lemma connectionDifferenceFib_apply_eval (g₁ g₀ : SmoothRiemannianMetric I M) (x : M)
    (om : Tensor0SSpace 1 I x) (YZ : Fin 2 → TangentSpace I x) :
    ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from connectionDifferenceFib (I := I) g₁ g₀ x) om) YZ =
      om (fun _ : Fin 1 => connectionDifference (I := I) g₁ g₀ x (YZ 0) (YZ 1)) := by
  rw [connectionDifferenceFib_apply, connectionDifferencePairing_apply]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
theorem connectionDifferenceFib_contMDiff (g₁ g₀ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun z : M => TensorRSSpace 1 2 I z) x (connectionDifferenceFib (I := I) g₁ g₀ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun x : M => Tensor0SSpace 1 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun x : M => (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      connectionDifferenceFib (I := I) g₁ g₀ x))
  intro om
  let := Tensor0SBundle.tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  have hsec : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun z : M => Tensor0SSpace 2 I z) x
        (connectionDifferencePairing (I := I) g₁ g₀ x (om x))) := by
    refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x : M => (connectionDifferencePairing (I := I) g₁ g₀ x (om x) :
        Bundle.continuousMultilinearMap ℝ 2 E (TangentSpace I) x))).mpr ?_
    intro σ x₀
    set b := Module.finBasis ℝ E with hb
    set e₁ := trivializationAt E (TangentSpace I : M → Type _) x₀ with he₁def
    have he₁ : x₀ ∈ e₁.baseSet := mem_baseSet_trivializationAt E (TangentSpace I) x₀
    have hframe := e₁.isLocalFrameOn_localFrame_baseSet I (⊤ : ℕ∞) b
    obtain ⟨Y, hY⟩ := hframe.exists_contMDiffSection_eqOn_nhd e₁.open_baseSet he₁
    have hconn : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) x
          (((connectionDifference (I := I) g₁ g₀ x) (Y (σ 0) x)) (Y (σ 1) x))) :=
      connectionDifference_contMDiff (I := I) g₁ g₀ (Y (σ 0)).contMDiff (Y (σ 1)).contMDiff
    have hscalar : ContMDiffAt I 𝓘(ℝ, ℝ) ∞
        (fun x : M => Tensor0SSpace.toModel (om x)
          (fun _ : Fin 1 => ((connectionDifference (I := I) g₁ g₀ x) (Y (σ 0) x)) (Y (σ 1) x))) x₀ :=
      TensorMultilinear.contMDiffAt_section_apply (n := 1) (x₀ := x₀)
        (fun x : M => om x) (om.contMDiff x₀)
        (fun _ : Fin 1 => fun x : M => ((connectionDifference (I := I) g₁ g₀ x) (Y (σ 0) x)) (Y (σ 1) x))
        (fun _ => (hconn x₀))
    refine hscalar.congr_of_eventuallyEq ?_
    have h_base₁ : ∀ᶠ x in 𝓝 x₀, x ∈ e₁.baseSet := e₁.open_baseSet.mem_nhds he₁
    filter_upwards [h_base₁, hY] with x hx₁ hYx
    rw [continuousMultilinearMap_basis_repr]
    have hframe0 : e₁.symmL ℝ x (b (σ 0)) = (Y (σ 0)) x := by
      rw [hYx (σ 0), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
      simp only [Trivialization.basisAt, Module.Basis.map_apply,
        Trivialization.linearEquivAt_symm_apply]
      exact e₁.symmL_apply hx₁ (b (σ 0))
    have hframe1 : e₁.symmL ℝ x (b (σ 1)) = (Y (σ 1)) x := by
      rw [hYx (σ 1), Trivialization.localFrame_apply_of_mem_baseSet (hx := hx₁)]
      simp only [Trivialization.basisAt, Module.Basis.map_apply,
        Trivialization.linearEquivAt_symm_apply]
      exact e₁.symmL_apply hx₁ (b (σ 1))
    change (connectionDifferencePairing (I := I) g₁ g₀ x (om x))
        (fun j : Fin 2 => e₁.symmL ℝ x (b (σ j))) = _
    rw [connectionDifferencePairing_apply]
    rw [Tensor0SSpace.toModel, tensor0SSpace_continuousLinearEquiv_apply]
    rw [hframe0, hframe1]
    rfl
  refine hsec.congr ?_
  intro x
  rfl

def connectionDifferenceSection (g₁ g₀ : SmoothRiemannianMetric I M) : SmoothCcTensor g₀ 1 2 where
  toSection :=
    { toFun := fun x : M => connectionDifferenceFib (I := I) g₁ g₀ x
      contMDiff_toFun := connectionDifferenceFib_contMDiff (I := I) g₁ g₀ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

def connectionDifferenceSectionWith (gBase g₁ g₀ : SmoothRiemannianMetric I M) :
    SmoothCcTensor gBase 1 2 where
  toSection :=
    { toFun := fun x : M => connectionDifferenceFib (I := I) g₁ g₀ x
      contMDiff_toFun := connectionDifferenceFib_contMDiff (I := I) g₁ g₀ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma connectionDifferenceSection_toSection (g₁ g₀ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceSection (I := I) g₁ g₀).toSection x = connectionDifferenceFib (I := I) g₁ g₀ x := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
@[simp] theorem connectionDifferenceSection_self (g : SmoothRiemannianMetric I M) :
    connectionDifferenceSection (I := I) g g = 0 := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [connectionDifferenceSection_toSection]
  apply ContinuousLinearMap.ext
  intro om
  apply ContinuousMultilinearMap.ext
  intro YZ
  change (connectionDifferencePairing (I := I) g g x om) YZ = 0
  rw [connectionDifferencePairing_apply, PDE.DeTurck.connectionDifference_self]
  change om (0 : Fin 1 → TangentSpace I x) = 0
  exact ContinuousMultilinearMap.map_zero om

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
@[simp] lemma connectionDifferenceSectionWith_toSection
    (gBase g₁ g₀ : SmoothRiemannianMetric I M) (x : M) :
    (connectionDifferenceSectionWith (I := I) gBase g₁ g₀).toSection x =
      connectionDifferenceFib (I := I) g₁ g₀ x := rfl

omit [NeZero (Module.finrank ℝ E)] in
private lemma connectionDifferenceSection_tensorCovDerivAt_homSplit
    (g₁ g₀ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯)
    (X : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
        tensorCovDerivAt (I := I) (M := M) g₀ 1 2
          (connectionDifferenceSection (I := I) g₁ g₀) x
          (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)))
        (om x) =
      Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) g₀)
          (fun y : M => connectionDifferencePairing (I := I) g₁ g₀ y (om y)) x (X x) -
        connectionDifferencePairing (I := I) g₁ g₀ x
          (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
            (fun y : M => om y) x (X x)) := by
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun z : M => TensorRSSpace 1 2 I z) y
        ((connectionDifferenceSection (I := I) g₁ g₀).toSection y)) x :=
    (connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hw : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E))
      (fun y : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) y (om y)) x :=
    om.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) y (X y)) x :=
    X.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  rw [tensorCovDerivAt_def (I := I) (M := M) g₀ 1 2
    (connectionDifferenceSection (I := I) g₁ g₀) x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x)),
    ContinuousLinearEquiv.symm_apply_apply]
  have hsplit := tensorRSCovariantDerivative_apply_of_mdifferentiableAt (I := I) (M := M)
    1 2 (LeviCivita (I := I) g₀)
    (fun y : M => (connectionDifferenceSection (I := I) g₁ g₀).toSection y) (fun y : M => om y)
    (fun y : M => X y) hτ hw hV
  have hval : (fun y : M =>
        (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 2 I y from
          (connectionDifferenceSection (I := I) g₁ g₀).toSection y) (om y)) =
      (fun y : M => connectionDifferencePairing (I := I) g₁ g₀ y (om y)) := by
    funext y
    rw [connectionDifferenceSection_toSection]
    rfl
  rw [hsplit, hval]
  rfl

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma tensorSectionMDiffAt_connectionDifferencePairing
    (g₁ g₀ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯) (x : M) :
    TensorSectionMDiffAt (I := I) 2
      (fun y : M => connectionDifferencePairing (I := I) g₁ g₀ y (om y)) x := by
  classical
  have hval : (fun y : M => connectionDifferencePairing (I := I) g₁ g₀ y (om y)) =
      (fun y : M => (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 2 I y from
        (connectionDifferenceSection (I := I) g₁ g₀).toSection y) (om y)) := by
    funext y
    rw [connectionDifferenceSection_toSection]
    rfl
  rw [hval]
  unfold TensorSectionMDiffAt
  have hτ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun z : M => TensorRSSpace 1 2 I z) y
        ((connectionDifferenceSection (I := I) g₁ g₀).toSection y)) x :=
    (connectionDifferenceSection (I := I) g₁ g₀).toSection.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hw : MDifferentiableAt I (I.prod 𝓘(ℝ, Tensor0SModel 1 ℝ E))
      (fun y : M => TotalSpace.mk' (Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SSpace 1 I z) y (om y)) x :=
    om.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := Tensor0SModel 1 ℝ E) (F₂ := Tensor0SModel 2 ℝ E)
    (E₁ := fun y : M => Tensor0SSpace 1 I y)
    (E₂ := fun y : M => Tensor0SSpace 2 I y)
    (IM := I) (IB := I)
    (b := id)
    (ϕ := fun y : M => (show Tensor0SSpace 1 I y →L[ℝ] Tensor0SSpace 2 I y from
      (connectionDifferenceSection (I := I) g₁ g₀).toSection y))
    (v := fun y : M => om y) hτ hw

omit [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma connectionDifferencePairing_covariantDerivative02_eval
    (g₁ g₀ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) g₀)
          (fun y : M => connectionDifferencePairing (I := I) g₁ g₀ y (om y)) x (X x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) =
      directionalDeriv (I := I)
          (fun b : M => om b (fun _ : Fin 1 => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))) x (X x)
        - om x (fun _ : Fin 1 =>
            connectionDifference (I := I) g₁ g₀ x ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x))
        - om x (fun _ : Fin 1 =>
            connectionDifference (I := I) g₁ g₀ x (Y x) ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)))
      := by
  classical
  set V : Π b : M, Tensor0SSpace 2 I b :=
    fun b => connectionDifferencePairing (I := I) g₁ g₀ b (om b) with hVdef
  have hV : TensorSectionMDiffAt (I := I) 2 V x :=
    tensorSectionMDiffAt_connectionDifferencePairing (I := I) g₁ g₀ om x
  set W₁ : Π b : M, Tensor0SSpace 1 I b :=
    fun b => Tensor0SNabla.curriedSection I M V b (Y b) with hW₁
  have hW₁_mdiff : TensorSectionMDiffAt (I := I) 1 W₁ x := by
    have hY' : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
        (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
      Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
    unfold TensorSectionMDiffAt
    have hCurried := mdifferentiableAt_curriedSection_of_section (I := I) (M := M) 1 V hV
    exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
      (F₁ := E) (F₂ := Tensor0SModel 1 ℝ E)
      (E₁ := fun b : M => TangentSpace I b)
      (E₂ := fun b : M => Tensor0SSpace 1 I b)
      (IM := I) (IB := I)
      (b := id) (ϕ := fun y : M => Tensor0SNabla.curriedSection I M V y)
      (v := fun y : M => Y y) hCurried hY'
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel
    (I := I) (M := M) g₀ 1 V hV Y (X x)
      ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]
  have hpeel2 := tensor0SCovariantDerivative_succ_consEval_peel
    (I := I) (M := M) g₀ 0 W₁ hW₁_mdiff Z (X x) (fun i => Fin.elim0 i)
  have hbase : Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g₀)
          (fun b : M => Tensor0SNabla.curriedSection I M W₁ b (Z b)) x (X x))
        (fun i => Fin.elim0 i) =
      directionalDeriv (I := I)
        (fun b : M => om b (fun _ : Fin 1 => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))) x (X x) := by
    rw [tensor0SCovariantDerivative_zero_toModel_apply (I := I) (M := M) g₀
      (fun b : M => Tensor0SNabla.curriedSection I M W₁ b (Z b)) x (X x)]
    rw [directionalDeriv_eq]
    refine congrArg (fun f => (mfderiv I 𝓘(ℝ, ℝ) f x) (X x)) ?_
    funext b
    rw [scalarFn_eq_toModel_elim0 (I := I) (M := M)]
    show Tensor0SSpace.toModel (Tensor0SNabla.curriedSection I M W₁ b (Z b))
        (fun i => Fin.elim0 i) = _
    rw [Tensor0SNabla.curriedSection_apply (s := 0) (T := W₁)]
    rw [show Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) 0 b (W₁ b) (Z b))
          (fun i => Fin.elim0 i) =
        Tensor0SSpace.toModel (W₁ b)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Z b))
            (fun i => Fin.elim0 i)) from by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
          (T := W₁ b)
          (v0 := tangentSpaceModelContinuousLinearEquiv (I := I) b (Z b))
          (vs := (fun i => Fin.elim0 i))]
    change Tensor0SSpace.toModel (Tensor0SNabla.curriedSection I M V b (Y b))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Z b))
          (fun i => Fin.elim0 i)) = _
    rw [Tensor0SNabla.curriedSection_apply (s := 1) (T := V)]
    rw [show Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) 1 b (V b) (Y b))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Z b))
            (fun i => Fin.elim0 i)) =
        Tensor0SSpace.toModel (V b)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Z b))
              (fun i => Fin.elim0 i))) from by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
          (T := V b)
          (v0 := tangentSpaceModelContinuousLinearEquiv (I := I) b (Y b))
          (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (Z b))
            (fun i => Fin.elim0 i))]
    simp only [hVdef]
    rw [Tensor0SSpace.toModel, tensor0SSpace_continuousLinearEquiv_apply]
    rfl
  have hcorr2 : Tensor0SSpace.toModel (W₁ x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)))
          (fun i => Fin.elim0 i)) =
      om x (fun _ : Fin 1 =>
        connectionDifference (I := I) g₁ g₀ x (Y x) ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)))
      := by
    have hW₁x : W₁ x = Tensor0SNabla.curriedSection I M V x (Y x) := rfl
    rw [hW₁x, Tensor0SNabla.curriedSection_apply]
    rw [show Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) 1 x (V x) (Y x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)))
            (fun i => Fin.elim0 i)) =
        Tensor0SSpace.toModel (V x)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
              ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)))
              (fun i => Fin.elim0 i))) from by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
          (T := V x)
          (v0 := tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          (vs := Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)))
            (fun i => Fin.elim0 i))]
    simp only [hVdef]
    rw [Tensor0SSpace.toModel, tensor0SSpace_continuousLinearEquiv_apply]
    rfl
  have hcorr1 : Tensor0SSpace.toModel (V x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x))
            (fun i => Fin.elim0 i))) =
      om x (fun _ : Fin 1 =>
        connectionDifference (I := I) g₁ g₀ x ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x))
      := by
    simp only [hVdef]
    rw [Tensor0SSpace.toModel, tensor0SSpace_continuousLinearEquiv_apply]
    rfl
  rw [hpeel1]
  rw [show (fun y : M => Tensor0SNabla.curriedSection I M V y (Y y)) = W₁ from rfl]
  rw [show (![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)] : Fin 1 → E) =
      Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x))
        (fun i => Fin.elim0 i) from by
    funext k; refine Fin.cases rfl (fun j => j.elim0) k]
  rw [hpeel2, hbase, hcorr2, hcorr1]
  ring

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma connectionDifferencePairing_covariantDerivative01_eval
    (g₁ g₀ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    connectionDifferencePairing (I := I) g₁ g₀ x
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
          (fun y : M => om y) x (X x))
        (Fin.cons (Y x) ![Z x]) =
      directionalDeriv (I := I)
          (fun b : M => om b (fun _ : Fin 1 => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))) x (X x)
        - om x (fun _ : Fin 1 =>
            (LeviCivita (I := I) g₀).toFun
              (fun b => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) x (X x)) := by
  classical
  have hWYZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => (⟨b, connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)⟩ : TotalSpace E (TangentSpace I))) :=
    connectionDifference_contMDiff (I := I) g₁ g₀ Y.contMDiff Z.contMDiff
  set WYZ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ContMDiffSection.mk (fun b : M => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) hWYZ with hWYZdef
  have hom_mdiff : TensorSectionMDiffAt (I := I) 1 (fun y : M => om y) x :=
    om.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  have hpeel := tensor0SCovariantDerivative_succ_consEval_peel
    (I := I) (M := M) g₀ 0 (fun y : M => om y) hom_mdiff WYZ (X x) (fun i => Fin.elim0 i)
  have hLHS : connectionDifferencePairing (I := I) g₁ g₀ x
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
          (fun y : M => om y) x (X x))
        (Fin.cons (Y x) ![Z x]) =
      Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
          (fun y : M => om y) x (X x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (WYZ x))
          (fun i => Fin.elim0 i)) := by
    rw [connectionDifferencePairing_apply]
    rw [Tensor0SSpace.toModel, tensor0SSpace_continuousLinearEquiv_apply]
    refine congrArg _ ?_
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hWYZdef]
    rfl
  rw [hLHS, hpeel]
  have hbase : Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g₀)
          (fun y : M => Tensor0SNabla.curriedSection I M (fun y : M => om y) y (WYZ y)) x (X x))
        (fun i => Fin.elim0 i) =
      directionalDeriv (I := I)
        (fun b : M => om b (fun _ : Fin 1 => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))) x (X x) := by
    rw [tensor0SCovariantDerivative_zero_toModel_apply (I := I) (M := M) g₀
      (fun y : M => Tensor0SNabla.curriedSection I M (fun y : M => om y) y (WYZ y)) x (X x)]
    rw [directionalDeriv_eq]
    refine congrArg (fun f => (mfderiv I 𝓘(ℝ, ℝ) f x) (X x)) ?_
    funext b
    rw [scalarFn_eq_toModel_elim0 (I := I) (M := M)]
    show Tensor0SSpace.toModel
        (Tensor0SNabla.curriedSection I M (fun y : M => om y) b (WYZ b))
        (fun i => Fin.elim0 i) = _
    rw [Tensor0SNabla.curriedSection_apply (s := 0) (T := fun y : M => om y)]
    rw [show Tensor0SSpace.toModel
          (tensor0SCurry (I := I) (M := M) 0 b (om b) (WYZ b))
          (fun i => Fin.elim0 i) =
        Tensor0SSpace.toModel (om b)
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) b (WYZ b))
            (fun i => Fin.elim0 i)) from by
      simpa only [ContinuousLinearEquiv.symm_apply_apply] using
        TensorMultilinear.tensor0S_curry_toModel_apply (I := I) (M := M)
          (T := om b)
          (v0 := tangentSpaceModelContinuousLinearEquiv (I := I) b (WYZ b))
          (vs := (fun i => Fin.elim0 i))]
    refine congrArg _ ?_
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hWYZdef]
    rfl
  have hcorr : Tensor0SSpace.toModel ((fun y : M => om y) x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((LeviCivita (I := I) g₀).toFun (fun b => WYZ b) x (X x)))
          (fun i => Fin.elim0 i))
          =
      om x (fun _ : Fin 1 =>
        (LeviCivita (I := I) g₀).toFun
          (fun b => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) x (X x)) := by
    change Tensor0SSpace.toModel (om x)
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((LeviCivita (I := I) g₀).toFun (fun b => WYZ b) x (X x)))
          (fun i => Fin.elim0 i)) = _
    refine congrArg _ ?_
    funext k
    refine Fin.cases ?_ (fun j => j.elim0) k
    rw [hWYZdef]
    rfl
  rw [hbase, hcorr]

omit [NeZero (Module.finrank ℝ E)] in
theorem connectionDifferenceSection_covGrad_eq_covDerivConnectionDifference
    (g₁ g₀ : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, (fun x : M => Tensor0SSpace 1 I x)⟯)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀)).toSection x)
          (om x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)])) =
      om x (fun _ : Fin 1 => covDerivConnectionDifference (I := I) g₀ g₁ X Z Y x) := by
  classical
  rw [covGrad_toSection_apply_eval (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀) x
    (om x) (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]))]
  rw [show (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
        ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) : Fin 3 → E) 0 =
      tangentSpaceModelContinuousLinearEquiv (I := I) x (X x) from rfl]
  rw [show Matrix.vecTail
      (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) : Fin 3 → E) =
        Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)] from by
      funext k; simp only [Matrix.vecTail, Function.comp]
      refine Fin.cases rfl (fun j => ?_) k
      refine Fin.cases rfl (fun j' => ?_) j
      exact j'.elim0]
  rw [show (show Tensor0SSpace 1 I x →L[ℝ] Tensor0SSpace 2 I x from
      tensorCovDerivAt (I := I) (M := M) g₀ 1 2 (connectionDifferenceSection (I := I) g₁ g₀) x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x (X x))) (om x)
      = _ from connectionDifferenceSection_tensorCovDerivAt_homSplit (I := I) g₁ g₀ om X x]
  rw [show Tensor0SSpace.toModel
        (Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) g₀)
            (fun y : M => connectionDifferencePairing (I := I) g₁ g₀ y (om y)) x (X x) -
          connectionDifferencePairing (I := I) g₁ g₀ x
            (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
              (fun y : M => om y) x (X x)))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) =
      Tensor0SSpace.toModel
          (Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) g₀)
            (fun y : M => connectionDifferencePairing (I := I) g₁ g₀ y (om y)) x (X x))
          (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
            ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)])
        - Tensor0SSpace.toModel
            (connectionDifferencePairing (I := I) g₁ g₀ x
              (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
                (fun y : M => om y) x (X x)))
            (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) from by
      rw [Tensor0SSpace.toModel_sub]; rfl]
  rw [connectionDifferencePairing_covariantDerivative02_eval (I := I) g₁ g₀ om X Y Z x]
  rw [show Tensor0SSpace.toModel
        (connectionDifferencePairing (I := I) g₁ g₀ x
          (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
            (fun y : M => om y) x (X x)))
        (Fin.cons (tangentSpaceModelContinuousLinearEquiv (I := I) x (Y x))
          ![tangentSpaceModelContinuousLinearEquiv (I := I) x (Z x)]) =
      connectionDifferencePairing (I := I) g₁ g₀ x
        (Tensor0SNabla.tensor0SCovariantDerivative I M 1 (LeviCivita (I := I) g₀)
          (fun y : M => om y) x (X x))
        (Fin.cons (Y x) ![Z x]) from rfl]
  rw [connectionDifferencePairing_covariantDerivative01_eval (I := I) g₁ g₀ om X Y Z x]
  have hvec : covDerivConnectionDifference (I := I) g₀ g₁ X Z Y x =
      (LeviCivita (I := I) g₀).toFun (fun b => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) x (X x)
        - connectionDifference (I := I) g₁ g₀ x ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)
        - connectionDifference (I := I) g₁ g₀ x (Y x)
            ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)) := by
    have hexpand : covDerivConnectionDifference (I := I) g₀ g₁ X Z Y x =
        (LeviCivita (I := I) g₀).toFun (fun b => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) x (X x)
          - connectionDifference (I := I) g₁ g₀ x (Y x)
              ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x))
          - connectionDifference (I := I) g₁ g₀ x ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x))
              (Z x) := rfl
    rw [hexpand]; abel
  rw [show (fun _ : Fin 1 => covDerivConnectionDifference (I := I) g₀ g₁ X Z Y x)
      = (fun _ : Fin 1 =>
          (LeviCivita (I := I) g₀).toFun (fun b => connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) x (X x)
            - connectionDifference (I := I) g₁ g₀ x ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x))
              (Z x)
            - connectionDifference (I := I) g₁ g₀ x (Y x)
                ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)))
      from by funext k; rw [hvec]]
  rw [tensor0SOne_apply_sub (I := I) x (om x), tensor0SOne_apply_sub (I := I) x (om x)]
  ring

end Curvature
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/RoughLaplacian/ConnectionDifference/CovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/KoszulCovariantDerivative.lean ======
section

open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Analysis.Spectral.MetricRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma tensorSectionMDiffAt_curriedSection_apply_local
    (s : ℕ) (W : Π x : M, Tensor0SSpace (s + 1) I x) {x : M}
    (hW : TensorSectionMDiffAt (I := I) (s + 1) W x)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    TensorSectionMDiffAt (I := I) s
      (fun y : M => Tensor0SNabla.curriedSection I M W y (Y y)) x := by
  classical
  unfold TensorSectionMDiffAt
  have hCurried := mdifferentiableAt_curriedSection_of_section (I := I) (M := M) s W hW
  have hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := E) (F₂ := Tensor0SModel s ℝ E)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => Tensor0SSpace s I x)
    (IM := I) (IB := I)
    (b := id) (ϕ := fun y : M => Tensor0SNabla.curriedSection I M W y)
    (v := fun y : M => Y y) hCurried hY

private def bilinEvalFn (V : Π b : M, Tensor0SSpace 2 I b)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun b => Tensor0SSpace.eval (V b) (Fin.cons (Y b) ![Z b])

private def bilinCurriedSec (V : Π b : M, Tensor0SSpace 2 I b)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Π b : M, Tensor0SSpace 0 I b :=
  fun b => Tensor0SNabla.curriedSection I M
    (fun y : M => Tensor0SNabla.curriedSection I M V y (Y y)) b (Z b)

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma scalarFn_bilinCurriedSec
    (V : Π b : M, Tensor0SSpace 2 I b)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SNabla.scalarFn I M (bilinCurriedSec (I := I) (M := M) V Y Z) =
      bilinEvalFn (I := I) (M := M) V Y Z := by
  funext b
  rw [scalarFn_eq_toModel_elim0 (I := I) (M := M), bilinCurriedSec, bilinEvalFn]
  rw [show (fun i : Fin 0 => Fin.elim0 i) =
      (fun i : Fin 0 => tangentSpaceModelContinuousLinearEquiv (I := I) b i.elim0) from
    Subsingleton.elim _ _, Tensor0SSpace.toModel_apply_tangent]
  rw [Tensor0SNabla.curriedSection_apply (s := 0)
        (T := fun y : M => Tensor0SNabla.curriedSection I M V y (Y y))]
  rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := Tensor0SNabla.curriedSection I M V b (Y b)) (v0 := Z b)
        (vs := (fun i => Fin.elim0 i))]
  rw [Tensor0SNabla.curriedSection_apply (s := 1) (T := V)]
  rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
        (T := V b) (v0 := Y b) (vs := Fin.cons (Z b) (fun i => Fin.elim0 i))]
  congr 1

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem tensor0SCovariantDerivative02_consEval_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (V : Π b : M, Tensor0SSpace 2 I b) {x : M}
    (hV : TensorSectionMDiffAt (I := I) 2 V x)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SSpace.eval
        ((Tensor0SNabla.tensor0SCovariantDerivative I M 2 (LeviCivita (I := I) g₀)).toFun V x v)
        (Fin.cons (Y x) ![Z x]) =
      directionalDeriv (I := I) (bilinEvalFn (I := I) (M := M) V Y Z) x v
        - Tensor0SSpace.eval (V x)
            (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x v) ![Z x])
        - Tensor0SSpace.eval (V x)
            (Fin.cons (Y x) ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x v]) := by
  classical
  set W₁ : Π b : M, Tensor0SSpace 1 I b :=
    fun b => Tensor0SNabla.curriedSection I M V b (Y b) with hW₁
  have hW₁_mdiff : TensorSectionMDiffAt (I := I) 1 W₁ x :=
    tensorSectionMDiffAt_curriedSection_apply_local (I := I) (M := M) 1 V hV Y
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 1 V hV Y v ![Z x]
  have hpeel2 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 0 W₁ hW₁_mdiff Z v (fun i => Fin.elim0 i)
  have hbase : Tensor0SSpace.eval
      ((Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g₀)).toFun
        (fun b : M => Tensor0SNabla.curriedSection I M W₁ b (Z b)) x v)
      (fun i => Fin.elim0 i) =
      directionalDeriv (I := I) (bilinEvalFn (I := I) (M := M) V Y Z) x v := by
    rw [tensor0SCovariantDerivative_zero_eval_apply (I := I) (M := M) g₀
      (fun b : M => Tensor0SNabla.curriedSection I M W₁ b (Z b)) x v]
    rw [show (fun b : M => Tensor0SNabla.curriedSection I M W₁ b (Z b)) =
        bilinCurriedSec (I := I) (M := M) V Y Z from rfl]
    rw [scalarFn_bilinCurriedSec (I := I) (M := M) V Y Z]
  have hcorr2 : Tensor0SSpace.eval (W₁ x)
        (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x v) (fun i => Fin.elim0 i)) =
      Tensor0SSpace.eval (V x)
        (Fin.cons (Y x) ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x v]) := by
    have hW₁x : W₁ x = Tensor0SNabla.curriedSection I M V x (Y x) := rfl
    rw [hW₁x, Tensor0SNabla.curriedSection_apply]
    rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := V x) (v0 := Y x)
      (vs := Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x v)
        (fun i => Fin.elim0 i))]
    refine congrArg _ ?_
    funext k
    fin_cases k <;> rfl
  rw [hpeel1]
  rw [show (fun y : M => Tensor0SNabla.curriedSection I M V y (Y y)) = W₁ from rfl]
  rw [show (![Z x] : Fin 1 → TangentSpace I x) =
      Fin.cons (Z x) (fun i => Fin.elim0 i) from by
    funext k; refine Fin.cases rfl (fun j => j.elim0) k]
  rw [hpeel2, hbase, hcorr2]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad02_unitModel_eval_eq_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : TangentSpace I x)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons v (Fin.cons (Y x) ![Z x])) =
      directionalDeriv (I := I)
          (bilinEvalFn (I := I) (M := M)
            (unitEvalSection (I := I) (M := M) g₀ 2 S) Y Z) x v
        - Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 2 S x)
            (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x v) ![Z x])
        - Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 2 S x)
            (Fin.cons (Y x) ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x v]) := by
  classical
  have hV : TensorSectionMDiffAt (I := I) 2 (unitEvalSection (I := I) (M := M) g₀ 2 S) x :=
    ((contMDiff_unitEvalSection (I := I) (M := M) g₀ 2 S) x).mdifferentiableAt (by simp)
  rw [covGrad_toSection_apply_natural (I := I) (M := M) g₀ 0 2 S x
    (unitZeroSec (I := I) (M := M) x) (Fin.cons v (Fin.cons (Y x) ![Z x]))]
  rw [show (Fin.cons v (Fin.cons (Y x) ![Z x]) : Fin 3 → TangentSpace I x) 0 = v from rfl]
  rw [show Matrix.vecTail (Fin.cons v (Fin.cons (Y x) ![Z x]) : Fin 3 → TangentSpace I x)
        = Fin.cons (Y x) ![Z x] from by
      funext k; simp only [Matrix.vecTail, Function.comp]
      refine Fin.cases rfl (fun j => ?_) k
      refine Fin.cases rfl (fun j' => ?_) j
      exact j'.elim0]
  rw [tensorCovDerivAt_def (I := I) (M := M) g₀ 0 2 S x
    (tangentSpaceModelContinuousLinearEquiv (I := I) x v)]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [covDeriv_unit_eval_eq (I := I) (M := M) g₀ 2 S.toSection x v]
  exact tensor0SCovariantDerivative02_consEval_leibnizDefect (I := I) (M := M) g₀
    (unitEvalSection (I := I) (M := M) g₀ 2 S) hV Y Z v

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitEvalSection_eval_eq_ccTensorBilin
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) (b : M)
    (Y Z : TangentSpace I b) :
    Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S b) (Fin.cons Y ![Z]) =
      smoothCcTensorBilinForm (I := I) g₀ S b Y Z := by
  rw [ccTensorBilin_apply (I := I) g₀ S b Y Z]
  rw [ccTensorModel]
  rw [show ccTensorMultilinear (I := I) g₀ S b =
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from S.toSection b)
        (unitZeroSec (I := I) (M := M) b) from rfl]
  rw [unitEvalSection]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad02_unitModel_eval_eq_metricCovDeriv_sub
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w =
        g₁.inner b u w - g₁'.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons (X x) (Fin.cons (Y x) ![Z x])) =
      metricCovDeriv (I := I) g₁ (LeviCivita (I := I) g₀)
          (fun b => X b) (fun b => Y b) (fun b => Z b) x
        - metricCovDeriv (I := I) g₁' (LeviCivita (I := I) g₀)
          (fun b => X b) (fun b => Y b) (fun b => Z b) x := by
  classical
  rw [covGrad02_unitModel_eval_eq_leibnizDefect (I := I) (M := M) g₀ S x (X x) Y Z]
  have hfun : bilinEvalFn (I := I) (M := M) (unitEvalSection (I := I) (M := M) g₀ 2 S) Y Z =
      fun b : M => g₁.inner b (Y b) (Z b) - g₁'.inner b (Y b) (Z b) := by
    funext b
    rw [bilinEvalFn, unitEvalSection_eval_eq_ccTensorBilin (I := I) (M := M) g₀ S b (Y b) (Z b),
      hbil b (Y b) (Z b)]
  rw [hfun]
  have hcorrY : Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S x)
        (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) ![Z x]) =
      g₁.inner x ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)
        - g₁'.inner x ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x) := by
    rw [unitEvalSection_eval_eq_ccTensorBilin (I := I) (M := M) g₀ S x
      ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x), hbil]
  have hcorrZ : Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S x)
        (Fin.cons (Y x) ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)]) =
      g₁.inner x (Y x) ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x))
        - g₁'.inner x (Y x) ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)) := by
    rw [unitEvalSection_eval_eq_ccTensorBilin (I := I) (M := M) g₀ S x (Y x)
      ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)), hbil]
  rw [hcorrY, hcorrZ]
  have hg₁ : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => g₁.inner b (Y b) (Z b)) x :=
    (DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
      (I := I) (M := M) g₁ Y Z x).mdifferentiableAt (by simp)
  have hg₁' : MDifferentiableAt I 𝓘(ℝ, ℝ) (fun b : M => g₁'.inner b (Y b) (Z b)) x :=
    (DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
      (I := I) (M := M) g₁' Y Z x).mdifferentiableAt (by simp)
  have hsplit : directionalDeriv (I := I)
        (fun b : M => g₁.inner b (Y b) (Z b) - g₁'.inner b (Y b) (Z b)) x (X x) =
      directionalDeriv (I := I) (fun b : M => g₁.inner b (Y b) (Z b)) x (X x)
        - directionalDeriv (I := I) (fun b : M => g₁'.inner b (Y b) (Z b)) x (X x) := by
    rw [directionalDeriv_eq, directionalDeriv_eq, directionalDeriv_eq]
    rw [show (fun b : M => g₁.inner b (Y b) (Z b) - g₁'.inner b (Y b) (Z b)) =
        (fun b : M => g₁.inner b (Y b) (Z b)) - (fun b : M => g₁'.inner b (Y b) (Z b)) from rfl]
    rw [mfderiv_sub hg₁ hg₁']
    rfl
  rw [hsplit]
  rw [metricCovDeriv, metricCovDeriv]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem covGrad02_unitModel_eval_eq_metricDiffCovDeriv_sub
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w =
        g₁.inner b u w - g₁'.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons (X x) (Fin.cons (Y x) ![Z x])) =
      metricDiffCovDeriv (I := I) g₁ g₀
          (fun b => X b) (fun b => Y b) (fun b => Z b) x
        - metricDiffCovDeriv (I := I) g₁' g₀
          (fun b => X b) (fun b => Y b) (fun b => Z b) x := by
  rw [covGrad02_unitModel_eval_eq_metricCovDeriv_sub (I := I) (M := M) g₀ g₁ g₁' S hbil X Y Z x]
  rw [metricDiffCovDeriv_eq_metricCovDeriv (I := I) g₁ g₀
        (Y := fun b => Y b) (Z := fun b => Z b) Y.mdifferentiableAt Z.mdifferentiableAt,
      metricDiffCovDeriv_eq_metricCovDeriv (I := I) g₁' g₀
        (Y := fun b => Y b) (Z := fun b => Z b) Y.mdifferentiableAt Z.mdifferentiableAt]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma bilinEvalFn_unitEvalSection_eq_eval
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) (b : M)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    bilinEvalFn (I := I) (M := M) (unitEvalSection (I := I) (M := M) g₀ 2 S) Y Z b =
      Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S b)
        (Fin.cons (Y b) ![Z b]) := rfl

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem covGrad_domDomCongrSection_swap_eval
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : TangentSpace I x)
    (Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 0 2
            (domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S)).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons v (Fin.cons (Y x) ![Z x])) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
          (covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
          (unitZeroSec (I := I) (M := M) x))
        (Fin.cons v (Fin.cons (Z x) ![Y x])) := by
  classical
  have hswap : ∀ b : M, ∀ (P Q : TangentSpace I b),
      Tensor0SSpace.eval
          (unitEvalSection (I := I) (M := M) g₀ 2
            (domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) b) (Fin.cons P ![Q]) =
        Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S b)
          (Fin.cons Q ![P]) := by
    intro b P Q
    rw [← Tensor0SSpace.toModel_apply_tangent, ← Tensor0SSpace.toModel_apply_tangent]
    change unitModel (I := I) (M := M) g₀ 2
        (domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) b
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b
            (((Fin.cons P ![Q]) : Fin 2 → TangentSpace I b) i)) =
      unitModel (I := I) (M := M) g₀ 2 S b
        (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) b
          (((Fin.cons Q ![P]) : Fin 2 → TangentSpace I b) i))
    rw [domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap 0 1) S b]
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext k
    fin_cases k <;> simp [Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [covGrad02_unitModel_eval_eq_leibnizDefect (I := I) (M := M) g₀
        (domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) x v Y Z,
      covGrad02_unitModel_eval_eq_leibnizDefect (I := I) (M := M) g₀ S x v Z Y]
  have hbil : bilinEvalFn (I := I) (M := M)
        (unitEvalSection (I := I) (M := M) g₀ 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S)) Y Z =
      bilinEvalFn (I := I) (M := M) (unitEvalSection (I := I) (M := M) g₀ 2 S) Z Y := by
    funext b
    rw [bilinEvalFn_unitEvalSection_eq_eval, bilinEvalFn_unitEvalSection_eq_eval]
    exact hswap b (Y b) (Z b)
  rw [hbil]
  have hcorr1 : Tensor0SSpace.eval
        (unitEvalSection (I := I) (M := M) g₀ 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) x)
        (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x v) ![Z x]) =
      Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S x)
        (Fin.cons (Z x) ![(LeviCivita (I := I) g₀).toFun (fun b => Y b) x v]) :=
    hswap x ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x v) (Z x)
  have hcorr2 : Tensor0SSpace.eval
        (unitEvalSection (I := I) (M := M) g₀ 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap 0 1) S) x)
        (Fin.cons (Y x) ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x v]) =
      Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 2 S x)
        (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x v) ![Y x]) :=
    hswap x (Y x) ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x v)
  rw [hcorr1, hcorr2]
  ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/ConnectionDifference/KoszulCovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/KoszulSecondCovariantDerivative.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

def covGradEval (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  Tensor0SSpace.eval
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 3 I x from
      (covGrad (I := I) (M := M) g₀ 0 2 S).toSection x)
      (unitZeroSec (I := I) (M := M) x))
    (Fin.cons (X x) (Fin.cons (Y x) ![Z x]))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem connectionDifference_inner_eq_half_covGradKoszul
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w =
        g₁.inner b u w - g₀.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    2 * g₁.inner x
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x) (X x)) (Z x) =
      covGradEval (I := I) (M := M) g₀ S X Y Z x
        + covGradEval (I := I) (M := M) g₀ S Y X Z x
        - covGradEval (I := I) (M := M) g₀ S Z X Y x := by
  have hzero : ∀ (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      metricDiffCovDeriv (I := I) g₀ g₀ (fun b => P b) (fun b => Q b) (fun b => R b) x = 0 := by
    intro P Q R
    unfold metricDiffCovDeriv
    rw [sub_self]
  have hXYZ : covGradEval (I := I) (M := M) g₀ S X Y Z x =
      metricDiffCovDeriv (I := I) g₁ g₀ (fun b => X b) (fun b => Y b) (fun b => Z b) x := by
    rw [covGradEval, covGrad02_unitModel_eval_eq_metricDiffCovDeriv_sub
      (I := I) (M := M) g₀ g₁ g₀ S hbil X Y Z x, hzero X Y Z, sub_zero]
  have hYXZ : covGradEval (I := I) (M := M) g₀ S Y X Z x =
      metricDiffCovDeriv (I := I) g₁ g₀ (fun b => Y b) (fun b => X b) (fun b => Z b) x := by
    rw [covGradEval, covGrad02_unitModel_eval_eq_metricDiffCovDeriv_sub
      (I := I) (M := M) g₀ g₁ g₀ S hbil Y X Z x, hzero Y X Z, sub_zero]
  have hZXY : covGradEval (I := I) (M := M) g₀ S Z X Y x =
      metricDiffCovDeriv (I := I) g₁ g₀ (fun b => Z b) (fun b => X b) (fun b => Y b) x := by
    rw [covGradEval, covGrad02_unitModel_eval_eq_metricDiffCovDeriv_sub
      (I := I) (M := M) g₀ g₁ g₀ S hbil Z X Y x, hzero Z X Y, sub_zero]
  rw [hXYZ, hYXZ, hZXY]
  exact connectionDifference_koszul_metricDiff (I := I) g₁ g₀
    X.mdifferentiableAt Y.mdifferentiableAt Z.mdifferentiableAt

def koszulCovGradCovec (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    Tensor0SSpace 1 I x :=
  dualToCotangent (I := I)
    ((g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x) (X x))).toLinearMap)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem koszulCovGradCovec_dual_apply
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    cotangentToDual (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x) ζ =
      g₁.inner x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x) (X x)) ζ := by
  rw [koszulCovGradCovec, cotangentToDual_dualToCotangent]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem koszulCovGradCovec_dual_apply_covGrad
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w =
        g₁.inner b u w - g₀.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    cotangentToDual (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x) (Z x) =
      (1 / 2 : ℝ) *
        (covGradEval (I := I) (M := M) g₀ S X Y Z x
          + covGradEval (I := I) (M := M) g₀ S Y X Z x
          - covGradEval (I := I) (M := M) g₀ S Z X Y x) := by
  rw [koszulCovGradCovec_dual_apply (I := I) (M := M) g₀ g₁ X Y x (Z x)]
  have h := connectionDifference_inner_eq_half_covGradKoszul (I := I) (M := M) g₀ g₁ S hbil X Y Z x
  linarith [h]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem connectionDifference_eq_operatorFieldApplication_invGram_covGrad
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x) (X x) =
      inverseMetricSharpFib (I := I) g₁ x
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x) := by
  refine (SmoothRiemannianMetric.eq_of_inner_eq g₁ (fun ζ => ?_)).symm
  rw [inverseMetricSharpFib_inner (I := I) g₁ x
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x) ζ,
      cotangentToDualLinear_apply,
      koszulCovGradCovec_dual_apply (I := I) (M := M) g₀ g₁ X Y x ζ]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem cotangentCov_leviCivita_diff
    (g₀ g₁ : SmoothRiemannianMetric I M)
    {θ : Π b : M, TangentSpace I b →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent (I := I) θ x)
    (v w : TangentSpace I x) :
    ((cotangentCov (LeviCivita (I := I) g₁)).toFun θ x v) w -
        ((cotangentCov (LeviCivita (I := I) g₀)).toFun θ x v) w =
      -θ x (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v) := by
  classical
  set X : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x v with hXdef
  set Y : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x w with hYdef
  have hX := smoothExtensionTangent_mdiff (I := I) x v x
  have hY := smoothExtensionTangent_mdiff (I := I) x w x
  have hXx : X x = v := smoothExtensionTangent_eq (I := I) x v
  have hYx : Y x = w := smoothExtensionTangent_eq (I := I) x w
  have h₁ : ((cotangentCov (LeviCivita (I := I) g₁)).toFun θ x v) w =
      cotangentScalar ((LeviCivita (I := I) g₁).toFun) θ x X Y := by
    rw [cotangentCov_toFun, cotangentCovFun_apply,
        show v = X x from hXx.symm, show w = Y x from hYx.symm,
        cotangentCovAt_apply_of_diff (LeviCivita (I := I) g₁) hθ hX hY]
  have h₀ : ((cotangentCov (LeviCivita (I := I) g₀)).toFun θ x v) w =
      cotangentScalar ((LeviCivita (I := I) g₀).toFun) θ x X Y := by
    rw [cotangentCov_toFun, cotangentCovFun_apply,
        show v = X x from hXx.symm, show w = Y x from hYx.symm,
        cotangentCovAt_apply_of_diff (LeviCivita (I := I) g₀) hθ hX hY]
  rw [h₁, h₀, cotangentScalar_def, cotangentScalar_def]
  have hconn : PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v =
      (LeviCivita (I := I) g₁).toFun Y x v - (LeviCivita (I := I) g₀).toFun Y x v := by
    have := PDE.DeTurck.connectionDifference_apply (I := I) g₁ g₀ (σ := Y) hY v
    rw [hYx] at this
    exact this
  rw [hconn, hXx]
  rw [map_sub]
  ring

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem cotangentToCLM_koszulCovGradCovec
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (b : M) :
    cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b) =
      g₁.inner b (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) := by
  rw [koszulCovGradCovec]
  apply ContinuousLinearMap.ext
  intro w
  exact cotangentToDual_dualToCotangent (I := I)
    ((g₁.inner b (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))).toLinearMap) ▸
      (rfl : cotangentToDual (I := I) (dualToCotangent (I := I)
        ((g₁.inner b (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b))).toLinearMap)) w =
        cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b) w)

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem koszulCovGradCovecCLM_mdiffAtCotangent
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    MDiffAtCotangent (I := I)
      (fun b : M => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x := by
  have hflat : (fun b : M => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) =
      metricFlat (I := I) g₁
        (fun b : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) := by
    funext b
    rw [cotangentToCLM_koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b]
    rfl
  rw [hflat]
  have hconn_sm := PDE.DeTurck.connectionDifference_contMDiff (I := I) g₁ g₀ Y.contMDiff Z.contMDiff
  have hconn_at := (hconn_sm x).mdifferentiableAt (by simp)
  exact metricFlat_mdiff (I := I) g₁ hconn_at

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_principal_align
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (w : TangentSpace I x) :
    ((cotangentCov (LeviCivita (I := I) g₁)).toFun
        (fun b : M => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)) w =
      ((cotangentCov (LeviCivita (I := I) g₀)).toFun
          (fun b : M => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)) w
        - cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w (X x)) := by
  have hθ := koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M) g₀ g₁ Z Y x
  have hbridge := cotangentCov_leviCivita_diff (I := I) (M := M) g₀ g₁ hθ (X x) w
  linarith [hbridge]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_eq_invGramSharp_graded
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x =
      inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((cotangentCov (LeviCivita (I := I) g₁)).toFun
              (fun b : M => cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)))
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            (inverseMetricSharpFib (I := I) g₁ x
              (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)) (X x)
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x)
            ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x))
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x) := by
  classical
  set K : Π b : M, Tensor0SSpace 1 I b :=
    fun b => koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b with hKdef
  have hWeq : (fun b : M => inverseMetricSharpFib (I := I) g₁ b (K b)) =
      (fun b : M => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b)) := by
    funext b
    exact (connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁ Z Y b).symm
  set W : Π b : M, TangentSpace I b :=
    fun b => PDE.DeTurck.connectionDifference (I := I) g₁ g₀ b (Y b) (Z b) with hWdef
  have hW_sm : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (W b)) :=
    PDE.DeTurck.connectionDifference_contMDiff (I := I) g₁ g₀ Y.contMDiff Z.contMDiff
  have hW_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (W b)) x :=
    (hW_sm x).mdifferentiableAt (by simp)
  have hWsharp_at : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
        (inverseMetricSharpFib (I := I) g₁ b (K b))) x := by
    have hfun : (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b
          (inverseMetricSharpFib (I := I) g₁ b (K b))) =
        (fun b : M => TotalSpace.mk' E (E := fun z : M => TangentSpace I z) b (W b)) := by
      funext b; rw [congrFun hWeq b]
    rw [hfun]; exact hW_at
  have hswap : (LeviCivita (I := I) g₀).toFun (fun b => W b) x (X x) =
      (LeviCivita (I := I) g₁).toFun (fun b => W b) x (X x) -
        PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (W x) (X x) := by
    have h := PDE.DeTurck.connectionDifference_apply (I := I) g₁ g₀ (σ := fun b => W b) (x := x) hW_at (X x)
    rw [h]; abel
  have hpar := inverseMetricSharpField_covGrad_eq_zero (I := I) g₁ K hWsharp_at (X x)
  have hW1 : (LeviCivita (I := I) g₁).toFun (fun b => W b) x (X x) =
      inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((cotangentCov (LeviCivita (I := I) g₁)).toFun
            (fun b : M => cotangentToCLM (I := I) (K b)) x (X x))) := by
    rw [show (fun b => W b) =
        (fun b : M => inverseMetricSharpFib (I := I) g₁ b (K b)) from hWeq.symm]
    exact hpar
  have hWx : W x = inverseMetricSharpFib (I := I) g₁ x (K x) := by
    have := congrFun hWeq x
    rw [hWdef]; exact this.symm
  have hexpand : covDerivConnectionDifference (I := I) g₀ g₁
        (fun b => X b) (fun b => Z b) (fun b => Y b) x =
      (LeviCivita (I := I) g₀).toFun (fun b => W b) x (X x)
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x)
            ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x))
        - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
            ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x) := rfl
  rw [hexpand, hswap, hW1, hWx]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_diff_endpoint_graded
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    covDerivConnectionDifference (I := I) g₀ g₁ (fun b => X b) (fun b => Z b) (fun b => Y b) x
        - covDerivConnectionDifference (I := I) g₀ g₁' (fun b => X b) (fun b => Z b) (fun b => Y b) x =
      (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                (fun b : M => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)))
          - inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b : M => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x (X x))))
        + (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b : M => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x (X x)))
            - inverseMetricSharpFib (I := I) g₁' x
                (dualToCotangent (I := I)
                  ((cotangentCov (LeviCivita (I := I) g₁')).toFun
                    (fun b : M => cotangentToCLM (I := I)
                      (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x (X x))))
        - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              (inverseMetricSharpFib (I := I) g₁ x
                (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)) (X x)
            - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                (inverseMetricSharpFib (I := I) g₁' x
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y x)) (X x))
        - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (Y x)
              ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x))
            - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x (Y x)
                ((LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x)))
        - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
              ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)
            - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                ((LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)) (Z x)) := by
  rw [covDerivConnectionDifference_eq_invGramSharp_graded (I := I) (M := M) g₀ g₁ X Y Z x,
      covDerivConnectionDifference_eq_invGramSharp_graded (I := I) (M := M) g₀ g₁' X Y Z x]
  abel

def koszulDoubleTraceSlotPerm : Equiv.Perm (Fin 4) :=
  Equiv.Perm.decomposeFin.symm (0, finRotate 3)

abbrev koszulSlotPerm := koszulDoubleTraceSlotPerm

private theorem koszulSlotPerm_apply :
    koszulDoubleTraceSlotPerm 0 = 0 ∧ koszulDoubleTraceSlotPerm 1 = 2 ∧ koszulDoubleTraceSlotPerm 2
      = 3 ∧ koszulDoubleTraceSlotPerm 3 = 1 := by
  unfold koszulDoubleTraceSlotPerm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

noncomputable def ricciPrincipalCoefficientDoubleTraceModel
    (L : Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E) :
    Tensor0SBundle.Tensor0SModel 4 ℝ E →L[ℝ] Tensor0SBundle.Tensor0SModel 2 ℝ E :=
  (1 / 2 : ℝ) •
    ((modelDoubleTrace (E := E) 2 L).comp
          ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            koszulDoubleTraceSlotPerm).toContinuousLinearEquiv.toContinuousLinearMap)
      + (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((modelDoubleTrace (E := E) 2 L).comp
            ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
              koszulDoubleTraceSlotPerm).toContinuousLinearEquiv.toContinuousLinearMap))
      - modelDoubleTrace (E := E) 2 L)

abbrev combinedTrace42Model
    (L : Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E) :
    Tensor0SBundle.Tensor0SModel 4 ℝ E →L[ℝ] Tensor0SBundle.Tensor0SModel 2 ℝ E :=
  ricciPrincipalCoefficientDoubleTraceModel L

omit [NeZero (Module.finrank ℝ E)] in
theorem ricciPrincipalCoefficientDoubleTraceModel_apply
    (L : Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E)
    (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (m : Fin 2 → E) :
    ricciPrincipalCoefficientDoubleTraceModel (E := E) L D m =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (D (Fin.cons (L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))
              ![m 0, m 1, (Module.finBasis ℝ E) k])
            + D (Fin.cons (L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ![m 1, m 0, (Module.finBasis ℝ E) k])
            - D (Fin.cons (L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                (Fin.cons ((Module.finBasis ℝ E) k) m))) := by
  classical
  obtain ⟨hp0, hp1, hp2, hp3⟩ := koszulSlotPerm_apply
  have hcongr_eq : ∀ (D' : Tensor0SBundle.Tensor0SModel 4 ℝ E),
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          koszulDoubleTraceSlotPerm).toContinuousLinearEquiv.toContinuousLinearMap D' =
        ContinuousMultilinearMap.domDomCongr koszulDoubleTraceSlotPerm D' := by
    intro D'
    rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  have hswap_eq : ∀ (T : Tensor0SBundle.Tensor0SModel 2 ℝ E),
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          (Equiv.swap (0 : Fin 2) 1)).toContinuousLinearEquiv.toContinuousLinearMap T =
        ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1) T := by
    intro T
    rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  have hT03 : ∀ (mm : Fin 2 → E),
      modelDoubleTrace (E := E) 2 L
          (ContinuousMultilinearMap.domDomCongr koszulDoubleTraceSlotPerm D) mm =
        ∑ k : Fin (Module.finrank ℝ E),
          D (Fin.cons (L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
              ![mm 0, mm 1, (Module.finBasis ℝ E) k]) := by
    intro mm
    rw [modelDoubleTrace_apply (E := E) 2 L _ mm]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    congr 1
    funext j
    have hperm : koszulDoubleTraceSlotPerm j = ![(0 : Fin 4), 2, 3, 1] j := by
      fin_cases j
      · exact hp0
      · exact hp1
      · exact hp2
      · exact hp3
    rw [hperm]
    fin_cases j <;> rfl
  rw [ricciPrincipalCoefficientDoubleTraceModel]
  rw [smul_apply, smul_apply, smul_eq_mul]
  congr 1
  rw [sub_apply, sub_apply, add_apply, add_apply]
  rw [modelDoubleTrace_apply (E := E) 2 L D m]
  rw [ContinuousLinearMap.comp_apply, hcongr_eq, hT03 m]
  rw [ContinuousLinearMap.comp_apply, hswap_eq, ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousLinearMap.comp_apply, hcongr_eq, hT03 (fun i => m (Equiv.swap (0 : Fin 2) 1 i))]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  have htuple : (![m (Equiv.swap (0 : Fin 2) 1 0), m (Equiv.swap (0 : Fin 2) 1 1),
        (Module.finBasis ℝ E) k] : Fin 3 → E) = ![m 1, m 0, (Module.finBasis ℝ E) k] := by
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right]
  rw [htuple]

alias combinedTrace42Model_apply := ricciPrincipalCoefficientDoubleTraceModel_apply

noncomputable def ricciDeTurckPrincipalCoefficientAtPoint (g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) 2 x).symm.toContinuousLinearMap.comp
    ((ricciPrincipalCoefficientDoubleTraceModel (E := E) (cometricLmodel (I := I) g₁ x)).comp
      (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) 4 x).toContinuousLinearMap)

abbrev ricciDeTurckPrincipalCoefficientFiber (g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  ricciDeTurckPrincipalCoefficientAtPoint g₁ x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem ricciDeTurckPrincipalCoefficientFiber_toModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 4 I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁ x D) =
      ricciPrincipalCoefficientDoubleTraceModel (E := E) (cometricLmodel (I := I) g₁ x)
        (Tensor0SBundle.Tensor0SSpace.toModel D) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciDeTurckPrincipalCoefficientFiber_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) x
        (ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
      (V₁ := fun x : M => Tensor0SBundle.Tensor0SSpace 4 I x)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x)
    (φ := fun x => ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁ x)
  intro Y
  let κ : Equiv.Perm (Fin 4) := koszulDoubleTraceSlotPerm
  have hreindex : ∀ {d : ℕ} (ρ : Equiv.Perm (Fin d))
      (Z : ∀ x : M, Tensor0SBundle.Tensor0SSpace d I x)
      (_hZ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x (Z x))),
      ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel d ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel d ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace d I z) x
          (Tensor0SBundle.Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.domDomCongr ρ
              (Tensor0SBundle.Tensor0SSpace.toModel (Z x))))) := by
    intro d ρ Z hZ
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
    change Tensor0SBundle.Tensor0SSpace.eval
      (Tensor0SBundle.Tensor0SSpace.ofModel
        (ContinuousMultilinearMap.domDomCongr ρ
          (Tensor0SBundle.Tensor0SSpace.toModel (Z x))))
      (fun j => (Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
        ((Module.finBasis ℝ E) (τ j))) = _
    rw [Tensor0SBundle.Tensor0SSpace.eval_ofModel,
      ContinuousMultilinearMap.domDomCongr_apply]
    rfl
  have hYκ := hreindex κ (fun x => Y x) Y.contMDiff
  have hT03field := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) hYκ
  have hCDTfield := ContMDiff.clm_bundle_apply (b := id)
    (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) Y.contMDiff
  have hswapfield := hreindex (Equiv.swap (0 : Fin 2) 1)
    (fun x => (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        cometricDoubleTraceFib (I := I) g₁ 2 x)
        (Tensor0SBundle.Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr κ (Tensor0SBundle.Tensor0SSpace.toModel (Y x)))))
    hT03field
  have hcomb := ((hT03field.add_section hswapfield).sub_section hCDTfield).const_smul_section
    (a := (1 / 2 : ℝ))
  refine hcomb.congr (fun x => ?_)
  have hfib : ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁ x (Y x) =
      (1 / 2 : ℝ) •
        ((((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
                cometricDoubleTraceFib (I := I) g₁ 2 x)
              (Tensor0SBundle.Tensor0SSpace.ofModel
                (ContinuousMultilinearMap.domDomCongr κ
                  (Tensor0SBundle.Tensor0SSpace.toModel (Y x)))))
            + Tensor0SBundle.Tensor0SSpace.ofModel
                (ContinuousMultilinearMap.domDomCongr (Equiv.swap (0 : Fin 2) 1)
                  (Tensor0SBundle.Tensor0SSpace.toModel
                    ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ]
                          Tensor0SBundle.Tensor0SSpace 2 I x from
                        cometricDoubleTraceFib (I := I) g₁ 2 x)
                      (Tensor0SBundle.Tensor0SSpace.ofModel
                        (ContinuousMultilinearMap.domDomCongr κ
                          (Tensor0SBundle.Tensor0SSpace.toModel (Y x))))))))
          - (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
              cometricDoubleTraceFib (I := I) g₁ 2 x) (Y x)) := by
    apply Tensor0SBundle.Tensor0SSpace.toModel_injective
    beta_reduce
    rw [ricciDeTurckPrincipalCoefficientFiber_toModel]
    simp only [Tensor0SBundle.Tensor0SSpace.toModel_smul, Tensor0SBundle.Tensor0SSpace.toModel_sub,
      Tensor0SBundle.Tensor0SSpace.toModel_add, cometricDoubleTraceFib_toModel,
      Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
    rw [ricciPrincipalCoefficientDoubleTraceModel]
    rw [smul_apply, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x t) hfib.symm

noncomputable def ricciDeTurckPrincipalCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 4 2 I x from ricciDeTurckPrincipalCoefficientAtPoint (I := I)
          g₁ x)
      contMDiff_toFun := ricciDeTurckPrincipalCoefficientFiber_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] theorem ricciDeTurckPrincipalCoefficient_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 4 2 I x from ricciDeTurckPrincipalCoefficientAtPoint (I := I) g₁
        x) := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁) W) x v =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (unitModel (I := I) (M := M) g₀ 4 W x
              (Fin.cons (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ![v 0, v 1, (Module.finBasis ℝ E) k])
            + unitModel (I := I) (M := M) g₀ 4 W x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ![v 1, v 0, (Module.finBasis ℝ E) k])
            - unitModel (I := I) (M := M) g₀ 4 W x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  (Fin.cons ((Module.finBasis ℝ E) k) v))) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          W.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [ricciDeTurckPrincipalCoefficient_toSection, ricciDeTurckPrincipalCoefficientFiber_toModel,
    ricciPrincipalCoefficientDoubleTraceModel_apply (E := E) (cometricLmodel (I := I) g₁ x)]
  rfl

noncomputable def cometricDoubleTraceCoefficient (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 4 2 I x from cometricDoubleTraceFib (I := I) g₁ 2 x)
      contMDiff_toFun := cometricDoubleTraceFib_contMDiff (I := I) g₁ 2 }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] theorem cometricDoubleTraceCoefficient_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 4 2 I x from cometricDoubleTraceFib (I := I) g₁ 2 x) := rfl

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem cometricDoubleTraceCoefficient_operatorFieldApplication_eq_roughLaplacian
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁) W) x v =
      ∑ k : Fin (Module.finrank ℝ E),
        unitModel (I := I) (M := M) g₀ 4 W x
          (Fin.cons (cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))
            (Fin.cons ((Module.finBasis ℝ E) k) v)) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          W.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (cometricDoubleTraceCoefficient (I := I) (M := M) g₀ g₁).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [cometricDoubleTraceCoefficient_toSection, cometricDoubleTraceFib_toModel,
    modelDoubleTrace_apply (E := E) 2 (cometricLmodel (I := I) g₁ x)]
  rfl

omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem covDerivConnectionDifference_tracedPrincipal_eq_operatorFieldApply
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
          (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (unitModel (I := I) (M := M) g₀ 4 (iteratedCovGrad (I := I) g₀ 0 2 2 S) x
              (Fin.cons (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))
                ![v 0, v 1, (Module.finBasis ℝ E) k])
            + unitModel (I := I) (M := M) g₀ 4 (iteratedCovGrad (I := I) g₀ 0 2 2 S) x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ![v 1, v 0, (Module.finBasis ℝ E) k])
            - unitModel (I := I) (M := M) g₀ 4 (iteratedCovGrad (I := I) g₀ 0 2 2 S) x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  (Fin.cons ((Module.finBasis ℝ E) k) v))) :=
  ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace (I := I) (M := M) g₀ g₁
    (iteratedCovGrad (I := I) g₀ 0 2 2 S) x v

private def trilinearSectionEvalFn (V : Π b : M, Tensor0SSpace 3 I b)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) : M → ℝ :=
  fun b => Tensor0SSpace.eval (V b) (Fin.cons (A b) (Fin.cons (B b) ![C b]))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma triMDiffAt_curried
    (s : ℕ) (W : Π x : M, Tensor0SSpace (s + 1) I x) {x : M}
    (hW : TensorSectionMDiffAt (I := I) (s + 1) W x)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    TensorSectionMDiffAt (I := I) s
      (fun y : M => Tensor0SNabla.curriedSection I M W y (Y y)) x := by
  classical
  unfold TensorSectionMDiffAt
  have hCurried := mdifferentiableAt_curriedSection_of_section (I := I) (M := M) s W hW
  have hY : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => TotalSpace.mk' E (E := TangentSpace I) y (Y y)) x :=
    Y.contMDiff.contMDiffAt.mdifferentiableAt (by simp)
  exact MDifferentiableAt.clm_bundle_apply (𝕜 := ℝ)
    (F₁ := E) (F₂ := Tensor0SModel s ℝ E)
    (E₁ := fun x : M => TangentSpace I x)
    (E₂ := fun x : M => Tensor0SSpace s I x)
    (IM := I) (IB := I)
    (b := id) (ϕ := fun y : M => Tensor0SNabla.curriedSection I M W y)
    (v := fun y : M => Y y) hCurried hY

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private theorem tensor0SCovariantDerivative03_consEval_leibnizDefect
    (g₀ : SmoothRiemannianMetric I M) (V : Π b : M, Tensor0SSpace 3 I b) {x : M}
    (hV : TensorSectionMDiffAt (I := I) 3 V x)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (v : TangentSpace I x) :
    Tensor0SSpace.eval
        ((Tensor0SNabla.tensor0SCovariantDerivative I M 3 (LeviCivita (I := I) g₀)).toFun V x v)
        (Fin.cons (A x) (Fin.cons (B x) ![C x])) =
      directionalDeriv (I := I) (trilinearSectionEvalFn (I := I) (M := M) V A B C) x v
        - Tensor0SSpace.eval (V x)
            (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => A b) x v) (Fin.cons (B x) ![C x]))
        - Tensor0SSpace.eval (V x)
            (Fin.cons (A x) (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => B b) x v) ![C x]))
        - Tensor0SSpace.eval (V x)
            (Fin.cons (A x) (Fin.cons (B x)
              ![(LeviCivita (I := I) g₀).toFun (fun b => C b) x v])) := by
  classical
  set W₂ : Π b : M, Tensor0SSpace 2 I b :=
    fun b => Tensor0SNabla.curriedSection I M V b (A b) with hW₂
  have hW₂_mdiff : TensorSectionMDiffAt (I := I) 2 W₂ x :=
    triMDiffAt_curried (I := I) (M := M) 2 V hV A
  set W₁ : Π b : M, Tensor0SSpace 1 I b :=
    fun b => Tensor0SNabla.curriedSection I M W₂ b (B b) with hW₁
  have hW₁_mdiff : TensorSectionMDiffAt (I := I) 1 W₁ x :=
    triMDiffAt_curried (I := I) (M := M) 1 W₂ hW₂_mdiff B
  have hpeel1 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 2 V hV A v (Fin.cons (B x) ![C x])
  have hpeel2 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 1 W₂ hW₂_mdiff B v ![C x]
  have hpeel3 := tensor0SCovariantDerivative_succ_consEval_peel_natural
    (I := I) (M := M) g₀ 0 W₁ hW₁_mdiff C v (fun i => Fin.elim0 i)
  have hbase : Tensor0SSpace.eval
      ((Tensor0SNabla.tensor0SCovariantDerivative I M 0 (LeviCivita (I := I) g₀)).toFun
        (fun b : M => Tensor0SNabla.curriedSection I M W₁ b (C b)) x v)
      (fun i => Fin.elim0 i) =
      directionalDeriv (I := I) (trilinearSectionEvalFn (I := I) (M := M) V A B C) x v := by
    rw [tensor0SCovariantDerivative_zero_eval_apply (I := I) (M := M) g₀
      (fun b : M => Tensor0SNabla.curriedSection I M W₁ b (C b)) x v]
    have hscalar : Tensor0SNabla.scalarFn I M
        (fun b : M => Tensor0SNabla.curriedSection I M W₁ b (C b)) =
        trilinearSectionEvalFn (I := I) (M := M) V A B C := by
      funext b
      rw [scalarFn_eq_eval_elim0 (I := I) (M := M)]
      rw [Tensor0SNabla.curriedSection_apply (s := 0)
            (T := W₁)]
      rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
            (T := W₁ b) (v0 := C b) (vs := (fun i => Fin.elim0 i))]
      change Tensor0SSpace.eval (W₁ b) (Fin.cons (C b) (fun i => Fin.elim0 i)) = _
      rw [hW₁]
      change Tensor0SSpace.eval (Tensor0SNabla.curriedSection I M W₂ b (B b))
        (Fin.cons (C b) (fun i => Fin.elim0 i)) = _
      rw [Tensor0SNabla.curriedSection_apply (s := 1) (T := W₂)]
      rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
            (T := W₂ b) (v0 := B b) (vs := Fin.cons (C b) (fun i => Fin.elim0 i))]
      rw [hW₂]
      change Tensor0SSpace.eval (Tensor0SNabla.curriedSection I M V b (A b))
        (Fin.cons (B b) (Fin.cons (C b) (fun i => Fin.elim0 i))) = _
      rw [Tensor0SNabla.curriedSection_apply (s := 2) (T := V)]
      rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
            (T := V b) (v0 := A b) (vs := Fin.cons (B b) (Fin.cons (C b) (fun i => Fin.elim0 i)))]
      rw [trilinearSectionEvalFn]
      apply congrArg
      funext k
      fin_cases k <;> rfl
    rw [hscalar]
  have hcorrC : Tensor0SSpace.eval (W₁ x)
        (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => C b) x v) (fun i => Fin.elim0 i)) =
      Tensor0SSpace.eval (V x)
        (Fin.cons (A x) (Fin.cons (B x) ![(LeviCivita (I := I) g₀).toFun (fun b => C b) x v])) := by
    rw [hW₁]
    change Tensor0SSpace.eval (Tensor0SNabla.curriedSection I M W₂ x (B x))
      (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => C b) x v) (fun i => Fin.elim0 i)) = _
    rw [Tensor0SNabla.curriedSection_apply (s := 1) (T := W₂)]
    rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := W₂ x) (v0 := B x)
      (vs := Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => C b) x v) (fun i => Fin.elim0 i))]
    rw [hW₂]
    change Tensor0SSpace.eval (Tensor0SNabla.curriedSection I M V x (A x))
      (Fin.cons (B x) (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => C b) x v)
        (fun i => Fin.elim0 i))) = _
    rw [Tensor0SNabla.curriedSection_apply (s := 2) (T := V)]
    rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := V x) (v0 := A x)
      (vs := Fin.cons (B x) (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => C b) x v)
        (fun i => Fin.elim0 i)))]
    apply congrArg
    funext k
    fin_cases k <;> rfl
  have hcorrB : Tensor0SSpace.eval (W₂ x)
        (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => B b) x v)
          (Fin.cons (C x) (fun i => Fin.elim0 i))) =
      Tensor0SSpace.eval (V x)
        (Fin.cons (A x) (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => B b) x v) ![C x])) := by
    rw [hW₂]
    change Tensor0SSpace.eval (Tensor0SNabla.curriedSection I M V x (A x))
      (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => B b) x v)
        (Fin.cons (C x) (fun i => Fin.elim0 i))) = _
    rw [Tensor0SNabla.curriedSection_apply (s := 2) (T := V)]
    rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := V x) (v0 := A x)
      (vs := Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => B b) x v)
        (Fin.cons (C x) (fun i => Fin.elim0 i)))]
    apply congrArg
    funext k
    fin_cases k <;> rfl
  rw [hpeel1]
  rw [show (fun y : M => Tensor0SNabla.curriedSection I M V y (A y)) = W₂ from rfl]
  rw [hpeel2]
  rw [show (fun y : M => Tensor0SNabla.curriedSection I M W₂ y (B y)) = W₁ from rfl]
  rw [show (![C x] : Fin 1 → TangentSpace I x) = Fin.cons (C x) (fun i => Fin.elim0 i) from by
    funext k; refine Fin.cases rfl (fun j => j.elim0) k]
  rw [hpeel3, hbase, hcorrC, hcorrB]
  have hfin1 : ∀ (u : TangentSpace I x), (![u] : Fin 1 → TangentSpace I x) =
      Fin.cons u (fun i => Fin.elim0 i) := by
    intro u; funext k; refine Fin.cases rfl (fun j => j.elim0) k
  rw [hfin1 ((LeviCivita (I := I) g₀).toFun (fun b => C b) x v),
      hfin1 (C x)]
  ring

private def covGradUnitEvalSection (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2) :
    Π b : M, Tensor0SSpace 3 I b :=
  unitEvalSection (I := I) (M := M) g₀ 3 (covGrad (I := I) (M := M) g₀ 0 2 S)

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma covGradEval_eq_triEvalFn (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) :
    (fun b : M => covGradEval (I := I) (M := M) g₀ S A B C b) =
      trilinearSectionEvalFn (I := I) (M := M) (covGradUnitEvalSection (I := I) (M := M) g₀ S) A B C
        := rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma covGrad2UnitV_mdiff (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) :
    TensorSectionMDiffAt (I := I) 3 (covGradUnitEvalSection (I := I) (M := M) g₀ S) x := by
  have h := contMDiff_unitEvalSection (M := M) g₀ 3 (covGrad (I := I) (M := M) g₀ 0 2 S)
  exact (h x).mdifferentiableAt (by simp)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma covGrad2UnitV_nabla3_eq_iteratedCovGrad
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (x : M) (v : TangentSpace I x) (m : Fin 3 → TangentSpace I x) :
    Tensor0SSpace.eval
        ((Tensor0SNabla.tensor0SCovariantDerivative I M 3 (LeviCivita (I := I) g₀)).toFun
          (covGradUnitEvalSection (I := I) (M := M) g₀ S) x v) m =
      Tensor0SSpace.eval
        (unitEvalSection (I := I) (M := M) g₀ 4
          (iteratedCovGrad (I := I) g₀ 0 2 2 S) x) (Fin.cons v m) := by
  classical
  have hiter : iteratedCovGrad (I := I) g₀ 0 2 2 S =
      covGrad (I := I) (M := M) g₀ 0 3 (covGrad (I := I) (M := M) g₀ 0 2 S) := by
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, iteratedCovGrad_zero]
  rw [hiter, unitEvalSection_apply,
    covGrad_apply_unit_eval (I := I) (M := M) g₀ 3
      (covGrad (I := I) (M := M) g₀ 0 2 S) x (Fin.cons v m)]
  have hvt : Matrix.vecTail (Fin.cons v m) = m := by
    funext k; simp only [Matrix.vecTail, Function.comp]; rw [Fin.cons_succ]
  have h0 : (Fin.cons v m : Fin 4 → TangentSpace I x) 0 = v := rfl
  rw [h0, hvt, tensorCovDerivAt_def (I := I) (M := M) g₀ 0 3
      (covGrad (I := I) (M := M) g₀ 0 2 S) x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v),
    ContinuousLinearEquiv.symm_apply_apply,
    covDeriv_unit_eval_eq (I := I) (M := M) g₀ 3
      (covGrad (I := I) (M := M) g₀ 0 2 S).toSection x v]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma covGradEval_directionalDeriv
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    directionalDeriv (I := I) (fun b : M => covGradEval (I := I) (M := M) g₀ S A B C b) x v =
      Tensor0SSpace.eval
          (unitEvalSection (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x)
          (Fin.cons v (Fin.cons (A x) (Fin.cons (B x) ![C x])))
        + Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![(LeviCivita (I := I) g₀).toFun (fun b => A b) x v, B x, C x]
        + Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![A x, (LeviCivita (I := I) g₀).toFun (fun b => B b) x v, C x]
        + Tensor0SSpace.eval
            (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![A x, B x, (LeviCivita (I := I) g₀).toFun (fun b => C b) x v] := by
  classical
  have hpeel := tensor0SCovariantDerivative03_consEval_leibnizDefect (I := I) (M := M) g₀
    (covGradUnitEvalSection (I := I) (M := M) g₀ S) (covGrad2UnitV_mdiff (I := I) (M := M) g₀ S x) A
      B C v
  have hprin := covGrad2UnitV_nabla3_eq_iteratedCovGrad (I := I) (M := M) g₀ S x v
    (Fin.cons (A x) (Fin.cons (B x) ![C x]))
  rw [covGradEval_eq_triEvalFn (I := I) (M := M) g₀ S A B C]
  rw [show directionalDeriv (I := I) (trilinearSectionEvalFn (I := I) (M := M)
        (covGradUnitEvalSection (I := I) (M := M) g₀ S) A B C) x v =
      Tensor0SSpace.eval
        ((Tensor0SNabla.tensor0SCovariantDerivative I M 3 (LeviCivita (I := I) g₀)).toFun
          (covGradUnitEvalSection (I := I) (M := M) g₀ S) x v)
        (Fin.cons (A x) (Fin.cons (B x) ![C x]))
        + Tensor0SSpace.eval (covGradUnitEvalSection (I := I) (M := M) g₀ S x)
            (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => A b) x v) (Fin.cons (B x) ![C x]))
        + Tensor0SSpace.eval (covGradUnitEvalSection (I := I) (M := M) g₀ S x)
            (Fin.cons (A x) (Fin.cons ((LeviCivita (I := I) g₀).toFun (fun b => B b) x v) ![C x]))
        + Tensor0SSpace.eval (covGradUnitEvalSection (I := I) (M := M) g₀ S x)
            (Fin.cons (A x) (Fin.cons (B x) ![(LeviCivita (I := I) g₀).toFun (fun b => C b) x v]))
      from by rw [hpeel]; ring]
  rw [hprin]
  rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma covGradEval_mdifferentiableAt
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (A B C : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    MDifferentiableAt I 𝓘(ℝ, ℝ)
      (fun b : M => covGradEval (I := I) (M := M) g₀ S A B C b) x := by
  classical
  have h3 := covGrad2UnitV_mdiff (I := I) (M := M) g₀ S x
  have h2 := triMDiffAt_curried (I := I) (M := M) 2 (covGradUnitEvalSection (I := I) (M := M) g₀ S)
    h3 A
  have h1 := triMDiffAt_curried (I := I) (M := M) 1
    (fun y : M => Tensor0SNabla.curriedSection I M (covGradUnitEvalSection (I := I) (M := M) g₀ S) y
      (A y))
    h2 B
  have h0 := triMDiffAt_curried (I := I) (M := M) 0
    (fun y : M => Tensor0SNabla.curriedSection I M
      (fun z : M => Tensor0SNabla.curriedSection I M (covGradUnitEvalSection (I := I) (M := M) g₀ S)
        z (A z))
      y (B y)) h1 C
  have hscalar := (Tensor0SNabla.mdifferentiableAt_scalarFn_iff_section (I := I) (M := M)
    (fun y : M => Tensor0SNabla.curriedSection I M
      (fun z : M => Tensor0SNabla.curriedSection I M
        (fun w : M => Tensor0SNabla.curriedSection I M
          (covGradUnitEvalSection (I := I) (M := M) g₀ S) w (A w)) z (B z)) y (C y)) (x := x)).mpr
            h0
  have hfun : Tensor0SNabla.scalarFn I M
      (fun y : M => Tensor0SNabla.curriedSection I M
        (fun z : M => Tensor0SNabla.curriedSection I M
          (fun w : M => Tensor0SNabla.curriedSection I M
            (covGradUnitEvalSection (I := I) (M := M) g₀ S) w (A w)) z (B z)) y (C y)) =
      (fun b : M => covGradEval (I := I) (M := M) g₀ S A B C b) := by
    funext b
    set V₃ : Π y : M, Tensor0SSpace 3 I y := covGradUnitEvalSection (I := I) (M := M) g₀ S with hV₃
    set W₂ : Π y : M, Tensor0SSpace 2 I y :=
      fun z : M => Tensor0SNabla.curriedSection I M V₃ z (A z) with hW₂
    set W₁ : Π y : M, Tensor0SSpace 1 I y :=
      fun z : M => Tensor0SNabla.curriedSection I M W₂ z (B z) with hW₁
    rw [scalarFn_eq_eval_elim0 (I := I) (M := M)]
    rw [Tensor0SNabla.curriedSection_apply (s := 0) (T := W₁)]
    rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := W₁ b) (v0 := C b) (vs := (fun i => Fin.elim0 i))]
    rw [hW₁]
    change Tensor0SSpace.eval (Tensor0SNabla.curriedSection I M W₂ b (B b))
      (Fin.cons (C b) (fun i => Fin.elim0 i)) = _
    rw [Tensor0SNabla.curriedSection_apply (s := 1) (T := W₂)]
    rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := W₂ b) (v0 := B b) (vs := Fin.cons (C b) (fun i => Fin.elim0 i))]
    rw [hW₂]
    change Tensor0SSpace.eval (Tensor0SNabla.curriedSection I M V₃ b (A b))
      (Fin.cons (B b) (Fin.cons (C b) (fun i => Fin.elim0 i))) = _
    rw [Tensor0SNabla.curriedSection_apply (s := 2) (T := V₃)]
    rw [TensorMultilinear.tensor0S_curry_apply_eval (I := I) (M := M)
      (T := V₃ b) (v0 := A b) (vs := Fin.cons (B b) (Fin.cons (C b) (fun i => Fin.elim0 i)))]
    rw [hV₃, covGradEval, covGradUnitEvalSection, unitEvalSection]
    apply congrArg
    funext k
    fin_cases k <;> rfl
  rw [hfun] at hscalar
  exact hscalar

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem koszulCovGradCovec_covDeriv_eq_secondCovGrad
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (X Y Z : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    cotangentToDual (I := I)
        (dualToCotangent (I := I)
          ((cotangentCov (LeviCivita (I := I) g₀)).toFun
            (fun b => cotangentToCLM (I := I)
              (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x))) ζ =
      (1 / 2 : ℝ) *
          (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x)
              ![X x, Z x, Y x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x)
                ![X x, Y x, Z x, ζ]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x)
                ![X x, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x), Y x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![Z x, (LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x), ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![(LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x), Z x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![Y x, (LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x), ζ]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![ζ, (LeviCivita (I := I) g₀).toFun (fun b => Z b) x (X x), Y x]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x)
                ![ζ, Z x, (LeviCivita (I := I) g₀).toFun (fun b => Y b) x (X x)]) := by
  classical
  rw [cotangentToDual_apply, dualToCotangent_apply]
  have hθ := koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M) g₀ g₁ Z Y x
  let ζf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x ζ, smoothExtensionTangent_contMDiff (I := I) x ζ⟩
  let Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (X x), smoothExtensionTangent_contMDiff (I := I) x (X x)⟩
  have hζfx : ζf x = ζ := smoothExtensionTangent_eq (I := I) x ζ
  have hXfx : Xf x = X x := smoothExtensionTangent_eq (I := I) x (X x)
  have hXfmd := smoothExtensionTangent_mdiff (I := I) x (X x) x
  have hζfmd := smoothExtensionTangent_mdiff (I := I) x ζ x
  have hcov : ((cotangentCov (LeviCivita (I := I) g₀)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (X x)) ζ =
      cotangentScalar ((LeviCivita (I := I) g₀).toFun)
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x (fun b => Xf b)
            (fun b => ζf b) := by
    rw [cotangentCov_toFun, cotangentCovFun_apply, ← hXfx, ← hζfx]
    exact cotangentCovAt_apply_of_diff (LeviCivita (I := I) g₀) hθ hXfmd hζfmd
  rw [ContinuousLinearMap.coe_coe, hcov, cotangentScalar_def]
  have hpairfun : (fun b : M => (cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) (ζf b)) =
      (fun b : M => (1 / 2 : ℝ) *
        (covGradEval (I := I) (M := M) g₀ S Z Y ζf b
          + covGradEval (I := I) (M := M) g₀ S Y Z ζf b
          - covGradEval (I := I) (M := M) g₀ S ζf Z Y b)) := by
    funext b
    have h := koszulCovGradCovec_dual_apply_covGrad (I := I) (M := M) g₀ g₁ S hbil Z Y ζf b
    rw [show (cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) (ζf b) =
        cotangentToDual (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b) (ζf b) from rfl]
    rw [h]
  have hext : mvfderiv (I := I)
        (fun b : M => (cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) (ζf b)) x (Xf x) =
      (1 / 2 : ℝ) *
        (directionalDeriv (I := I) (fun b : M => covGradEval (I := I) (M := M) g₀ S Z Y ζf b) x
          (Xf x)
          + directionalDeriv (I := I) (fun b : M => covGradEval (I := I) (M := M) g₀ S Y Z ζf b) x
            (Xf x)
          - directionalDeriv (I := I) (fun b : M => covGradEval (I := I) (M := M) g₀ S ζf Z Y b) x
            (Xf x)) := by
    have hf := covGradEval_mdifferentiableAt (I := I) (M := M) g₀ S Z Y ζf x
    have hg := covGradEval_mdifferentiableAt (I := I) (M := M) g₀ S Y Z ζf x
    have hh := covGradEval_mdifferentiableAt (I := I) (M := M) g₀ S ζf Z Y x
    have hmf0 := (((hf.hasMFDerivAt.add hg.hasMFDerivAt).sub hh.hasMFDerivAt).const_smul
      (1 / 2 : ℝ))
    have heq : (fun b : M => (cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) (ζf b)) =ᶠ[nhds x]
        ((1 / 2 : ℝ) • (fun b : M =>
          covGradEval (I := I) (M := M) g₀ S Z Y ζf b
            + covGradEval (I := I) (M := M) g₀ S Y Z ζf b
            - covGradEval (I := I) (M := M) g₀ S ζf Z Y b)) := by
      filter_upwards [Filter.univ_mem] with b _
      rw [Pi.smul_apply, smul_eq_mul]
      exact congrFun hpairfun b
    have hmf := hmf0.congr_of_eventuallyEq heq
    change mfderiv I 𝓘(ℝ, ℝ)
        (fun b : M => (cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) (ζf b)) x (Xf x) = _
    rw [hmf.mfderiv]
    rfl
  rw [hext, hXfx]
  have hθext : (cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x))
        ((LeviCivita (I := I) g₀).toFun (fun b => ζf b) x (X x)) =
      (1 / 2 : ℝ) *
        (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
            (covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![Z x, Y x, (LeviCivita (I := I) g₀).toFun (fun b => ζf b) x (X x)]
          + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![Y x, Z x, (LeviCivita (I := I) g₀).toFun (fun b => ζf b) x (X x)]
          - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![(LeviCivita (I := I) g₀).toFun (fun b => ζf b) x (X x), Z x, Y x]) := by
    set w : TangentSpace I x := (LeviCivita (I := I) g₀).toFun (fun b => ζf b) x (X x) with hw
    let wf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x w, smoothExtensionTangent_contMDiff (I := I) x w⟩
    have hwfx : wf x = w := smoothExtensionTangent_eq (I := I) x w
    have h := koszulCovGradCovec_dual_apply_covGrad (I := I) (M := M) g₀ g₁ S hbil Z Y wf x
    rw [show (cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)) w =
        cotangentToDual (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x) (wf x) from by
      rw [hwfx]; rfl]
    rw [h]
    have hcg : ∀ (A B : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
        covGradEval (I := I) (M := M) g₀ S A B wf x =
          Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
            (covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![A x, B x, w] := by
      intro A B
      rw [covGradEval, unitEvalSection_apply, hwfx]
      congr 1
    have hcg2 : covGradEval (I := I) (M := M) g₀ S wf Z Y x =
        Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
          (covGrad (I := I) (M := M) g₀ 0 2 S) x) ![w, Z x, Y x] := by
      rw [covGradEval, unitEvalSection_apply, hwfx]
      congr 1
    rw [hcg Z Y, hcg Y Z, hcg2]
  rw [hθext]
  rw [covGradEval_directionalDeriv (I := I) (M := M) g₀ S Z Y ζf x (X x),
      covGradEval_directionalDeriv (I := I) (M := M) g₀ S Y Z ζf x (X x),
      covGradEval_directionalDeriv (I := I) (M := M) g₀ S ζf Z Y x (X x)]
  rw [hζfx]
  have ht1 : (Fin.cons (X x) (Fin.cons (Z x) (Fin.cons (Y x) ![ζ])) : Fin 4 → TangentSpace I x) =
      ![X x, Z x, Y x, ζ] := by funext k; fin_cases k <;> rfl
  have ht2 : (Fin.cons (X x) (Fin.cons (Y x) (Fin.cons (Z x) ![ζ])) : Fin 4 → TangentSpace I x) =
      ![X x, Y x, Z x, ζ] := by funext k; fin_cases k <;> rfl
  have ht3 : (Fin.cons (X x) (Fin.cons ζ (Fin.cons (Z x) ![Y x])) : Fin 4 → TangentSpace I x) =
      ![X x, ζ, Z x, Y x] := by funext k; fin_cases k <;> rfl
  rw [ht1, ht2, ht3]
  ring

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/KoszulSecondCovariantDerivative.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/PrincipalEndomorphismTrace.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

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

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] in
theorem trace_eq_basis_repr_sum (G : E →ₗ[ℝ] E) :
    ∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr (G ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i =
      LinearMap.trace ℝ E G := by
  classical
  rw [LinearMap.trace_eq_matrix_trace ℝ (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E), Matrix.trace]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem cometricLmodel_finBasis_inner_eq_kronecker (g₁ : SmoothRiemannianMetric I M) (x : M)
    (j k : Fin (Module.finrank ℝ E)) :
    g₁.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (cometricLmodel (I := I) g₁ x
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k))))
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) j)) =
      if j = k then 1 else 0 := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  change g₁.inner x
      (e.symm ((cometricLmodel (I := I) g₁ x)
        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
          ((Module.finBasis ℝ E).cDualBasis k))))
      (e.symm ((Module.finBasis ℝ E) j)) = _
  change g₁.inner x
      (inverseMetricSharpFib (I := I) g₁ x
        ((Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (𝕜 := ℝ) (I := I) 1 x).symm
          (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k))))
      (e.symm ((Module.finBasis ℝ E) j)) = _
  rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_apply]
  change ((Module.finBasis ℝ E).cDualBasis k) ((Module.finBasis ℝ E) j) = _
  rw [show ((Module.finBasis ℝ E).cDualBasis k) =
      LinearMap.toContinuousLinearMap ((Module.finBasis ℝ E).coord k) from by
    rw [Module.Basis.cDualBasis, Module.Basis.map_apply]
    congr 1
    exact congrFun (Module.Basis.coe_dualBasis (Module.finBasis ℝ E)) k]
  rw [LinearMap.coe_toContinuousLinearMap', Module.Basis.coord_apply, Module.Basis.repr_self]
  rw [Finsupp.single_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem trace_eq_cometricLmodel_pairing_sum (g₁ : SmoothRiemannianMetric I M) (x : M)
    (G : E →ₗ[ℝ] E) :
    ∑ k : Fin (Module.finrank ℝ E),
        g₁.inner x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            (G (cometricLmodel (I := I) g₁ x
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                ((Module.finBasis ℝ E).cDualBasis k)))))
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((Module.finBasis ℝ E) k)) =
      LinearMap.trace ℝ E G := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  set d : Fin (Module.finrank ℝ E) → E := fun k =>
    cometricLmodel (I := I) g₁ x
      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
        ((Module.finBasis ℝ E).cDualBasis k)) with hd
  set ε : Fin (Module.finrank ℝ E) → Module.Dual ℝ E := fun k =>
    { toFun := fun m => g₁.inner x (e.symm m) (e.symm ((Module.finBasis ℝ E) k))
      map_add' := by
        intro m n
        rw [map_add, map_add, add_apply]
      map_smul' := by
        intro c m
        rw [map_smul, map_smul, smul_apply]
        rfl } with hε
  have hev_same : ∀ k, ε k (d k) = 1 := by
    intro k
    rw [hε, hd]
    change g₁.inner x (e.symm (d k)) (e.symm ((Module.finBasis ℝ E) k)) = 1
    rw [hd]
    have h := cometricLmodel_finBasis_inner_eq_kronecker (I := I) g₁ x k k
    rw [ite_eq_left rfl] at h
    with_unfolding_all exact h
  have hev_ne : Pairwise fun i j => ε i (d j) = 0 := by
    intro i j hij
    rw [hε, hd]
    change g₁.inner x (e.symm (d j)) (e.symm ((Module.finBasis ℝ E) i)) = 0
    rw [hd]
    have h := cometricLmodel_finBasis_inner_eq_kronecker (I := I) g₁ x i j
    rw [ite_eq_right hij] at h
    with_unfolding_all exact h
  have htot : ∀ {m₁ m₂ : E}, (∀ k, ε k m₁ = ε k m₂) → m₁ = m₂ := by
    intro m₁ m₂ hm
    apply e.symm.injective
    apply SmoothRiemannianMetric.eq_of_inner_eq g₁ (x := x)
    intro ζ
    have hζ : e ζ = ∑ k : Fin (Module.finrank ℝ E),
        (Module.finBasis ℝ E).repr (e ζ) k • (Module.finBasis ℝ E) k :=
      ((Module.finBasis ℝ E).sum_repr (e ζ)).symm
    have hζ' : ζ = ∑ k : Fin (Module.finrank ℝ E),
        (Module.finBasis ℝ E).repr (e ζ) k • e.symm ((Module.finBasis ℝ E) k) := by
      apply e.injective
      simpa only [map_sum, map_smul, e.apply_symm_apply] using hζ
    rw [hζ']
    simp only [map_sum, map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk := hm k
    rw [hε] at hk
    change (Module.finBasis ℝ E).repr (e ζ) k *
        g₁.inner x (e.symm m₁) (e.symm ((Module.finBasis ℝ E) k)) =
      (Module.finBasis ℝ E).repr (e ζ) k *
        g₁.inner x (e.symm m₂) (e.symm ((Module.finBasis ℝ E) k))
    exact congrArg ((Module.finBasis ℝ E).repr (e ζ) k * ·) hk
  have hdual : Module.DualBases d ε :=
    { eval_same := hev_same, eval_of_ne := hev_ne, total := htot }
  rw [LinearMap.trace_eq_matrix_trace ℝ hdual.basis, Matrix.trace]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  rw [Module.DualBases.coe_basis]
  have hrepr : hdual.basis.repr (G (d k)) k = ε k (G (d k)) := by
    rw [Module.DualBases.basis_repr_apply, Module.DualBases.coeffs_apply]
  rw [hrepr, hε]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private def unitModelTangent (g : SmoothRiemannianMetric I M) (s : ℕ)
    (W : SmoothCcTensor g 0 s) (x : M) (m : Fin s → TangentSpace I x) : ℝ :=
  unitModel (I := I) (M := M) g s W x
    (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (m i))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_eq_eval
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 s)
    (x : M) (m : Fin s → TangentSpace I x) :
    unitModelTangent (I := I) (M := M) g s W x m =
      Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g s W x) m := by
  rw [unitModelTangent, unitModel, unitEvalSection_apply]
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_update_add
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 s)
    (x : M) (m : Fin s → TangentSpace I x) (i : Fin s) (u v : TangentSpace I x) :
    unitModelTangent (I := I) (M := M) g s W x (Function.update m i (u + v)) =
      unitModelTangent (I := I) (M := M) g s W x (Function.update m i u) +
        unitModelTangent (I := I) (M := M) g s W x (Function.update m i v) := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let A := unitModel (I := I) (M := M) g s W x
  change A (fun j => e (Function.update m i (u + v) j)) =
    A (fun j => e (Function.update m i u j)) +
      A (fun j => e (Function.update m i v j))
  rw [show (fun j => e (Function.update m i (u + v) j)) =
      Function.update (fun j => e (m j)) i (e u + e v) by
        funext j
        by_cases h : j = i <;> simp [h, map_add],
    A.map_update_add]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModelTangent_update_smul
    (g : SmoothRiemannianMetric I M) (s : ℕ) (W : SmoothCcTensor g 0 s)
    (x : M) (m : Fin s → TangentSpace I x) (i : Fin s) (c : ℝ) (u : TangentSpace I x) :
    unitModelTangent (I := I) (M := M) g s W x (Function.update m i (c • u)) =
      c • unitModelTangent (I := I) (M := M) g s W x (Function.update m i u) := by
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  let A := unitModel (I := I) (M := M) g s W x
  change A (fun j => e (Function.update m i (c • u) j)) =
    c • A (fun j => e (Function.update m i u j))
  rw [show (fun j => e (Function.update m i (c • u) j)) =
      Function.update (fun j => e (m j)) i (c • e u) by
        funext j
        by_cases h : j = i <;> simp [h, map_smul],
    A.map_update_smul]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma dualToCotangent_addC {x : M} (α β : Module.Dual ℝ (TangentSpace I x)) :
    dualToCotangent (I := I) (x := x) (α + β)
      = dualToCotangent (I := I) (x := x) α + dualToCotangent (I := I) (x := x) β := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  rw [map_add, cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDualLinear_apply, cotangentToDual_dualToCotangent,
    cotangentToDual_dualToCotangent, cotangentToDual_dualToCotangent]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma dualToCotangent_smulC {x : M} (c : ℝ) (α : Module.Dual ℝ (TangentSpace I x)) :
    dualToCotangent (I := I) (x := x) (c • α)
      = c • dualToCotangent (I := I) (x := x) α := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  rw [map_smul, cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDual_dualToCotangent, cotangentToDual_dualToCotangent]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma dualToCotangent_subC {x : M} (α β : Module.Dual ℝ (TangentSpace I x)) :
    dualToCotangent (I := I) (x := x) (α - β)
      = dualToCotangent (I := I) (x := x) α - dualToCotangent (I := I) (x := x) β := by
  apply cotangentToDualLinear_injective (I := I) (x := x)
  rw [map_sub, cotangentToDualLinear_apply, cotangentToDualLinear_apply,
    cotangentToDualLinear_apply, cotangentToDual_dualToCotangent,
    cotangentToDual_dualToCotangent, cotangentToDual_dualToCotangent]

private def alignedPrincipalEndo (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : E →ₗ[ℝ] E where
  toFun := fun v => tangentSpaceModelContinuousLinearEquiv (I := I) x
    (inverseMetricSharpFib (I := I) g₁ x
      (dualToCotangent (I := I)
        (((cotangentCov (LeviCivita (I := I) g₀)).toFun
          (fun b => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
  map_add' := fun v v' => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (LeviCivita (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
    change e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((A (e.symm (v + v')) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      e (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)))) +
        e (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))
    rw [map_add, map_add]
    change e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          (((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)) +
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_addC, map_add, map_add]
  map_smul' := fun c v => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (LeviCivita (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
    change e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((A (e.symm (c • v)) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      c • e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))
    rw [map_smul, map_smul]
    change e (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          (c • ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_smulC, map_smul, map_smul]

private def g1PrincipalVec (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) g₁ x
    (dualToCotangent (I := I)
      (((cotangentCov (LeviCivita (I := I) g₁)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x v :
        TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))

private def alignedPrincipalCorrectionVec (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) g₁ x
    (dualToCotangent (I := I)
      (-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v)
          map_add' := by
            intro w w'
            rw [show PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (w + w') v =
              PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v +
                PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (c • w) v =
              c • PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ)))

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] private lemma alignedPrincipalEndoC_apply (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            (((cotangentCov (LeviCivita (I := I) g₀)).toFun
              (fun b => cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x v :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) := by
  simp [alignedPrincipalEndo]

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma g1Principal_splitC
    (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    g1PrincipalVec (I := I) (M := M) g₀ g₁ Z Y x v =
      inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          (((cotangentCov (LeviCivita (I := I) g₀)).toFun
            (fun b => cotangentToCLM (I := I)
              (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x v :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))
        + alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁ Z Y x v := by
  classical
  rw [g1PrincipalVec, alignedPrincipalCorrectionVec]
  rw [← map_add]
  congr 1
  rw [← dualToCotangent_addC]
  congr 1
  ext w
  rw [LinearMap.add_apply]
  set Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v, smoothExtensionTangent_contMDiff (I := I) x v⟩ with hXfdef
  have hXfx : Xf x = v := smoothExtensionTangent_eq (I := I) x v
  have halign := covDerivConnectionDifference_principal_align (I := I) (M := M) g₀ g₁ Xf Y Z x w
  rw [hXfx] at halign
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe, halign]
  rw [show ((-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v)
          map_add' := by
            intro w w'
            rw [show PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (w + w') v =
              PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v +
                PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (c • w) v =
              c • PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) w)
              =
      -(cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y x)
        (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v)) from rfl]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma alignedPrincipalEndoC_inner_secondKoszul
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v ζ : TangentSpace I x) :
    g₁.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x v))) ζ =
      (1 / 2 : ℝ) *
          (unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x
              ![v, Z x, Y x, ζ]
            + unitModelTangent (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x
                ![v, Y x, Z x, ζ]
            - unitModelTangent (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x
                ![v, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (unitModelTangent (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x
              ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x v, Y x, ζ]
            + unitModelTangent (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![Z x, (LeviCivita (I := I) g₀).toFun (fun b => Y b) x v, ζ]
            + unitModelTangent (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![(LeviCivita (I := I) g₀).toFun (fun b => Y b) x v, Z x, ζ]
            + unitModelTangent (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![Y x, (LeviCivita (I := I) g₀).toFun (fun b => Z b) x v, ζ]
            - unitModelTangent (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![ζ, (LeviCivita (I := I) g₀).toFun (fun b => Z b) x v, Y x]
            - unitModelTangent (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S) x
                ![ζ, Z x, (LeviCivita (I := I) g₀).toFun (fun b => Y b) x v]) := by
  classical
  let Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v, smoothExtensionTangent_contMDiff (I := I) x v⟩
  have hXfx : Xf x = v := smoothExtensionTangent_eq (I := I) x v
  rw [alignedPrincipalEndoC_apply]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [inverseMetricSharpFib_inner (I := I) g₁ x _ ζ, cotangentToDualLinear_apply]
  rw [← hXfx]
  have hbridge := koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M) g₀ g₁ S hbil Xf Y Z
    x ζ
  rw [hXfx]
  rw [hXfx] at hbridge
  convert hbridge using 1
  all_goals with_unfolding_all rfl

def secondKoszulFrameRemainder (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (1 / 2 : ℝ) *
    ∑ k : Fin (Module.finrank ℝ E),
      (unitModelTangent (I := I) (M := M) g₀ 3
          (covGrad (I := I) (M := M) g₀ 0 2 S) x
          ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                (cometricLmodel (I := I) g₁ x
                (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)))), Y x,
            (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)]
        + unitModelTangent (I := I) (M := M) g₀ 3
            (covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![Z x, (LeviCivita (I := I) g₀).toFun (fun b => Y b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))),
              (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)]
        + unitModelTangent (I := I) (M := M) g₀ 3
            (covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![(LeviCivita (I := I) g₀).toFun (fun b => Y b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))), Z x,
              (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)]
        + unitModelTangent (I := I) (M := M) g₀ 3
            (covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![Y x, (LeviCivita (I := I) g₀).toFun (fun b => Z b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))),
              (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k)]
        - unitModelTangent (I := I) (M := M) g₀ 3
            (covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![(tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k),
              (LeviCivita (I := I) g₀).toFun (fun b => Z b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)))), Y x]
        - unitModelTangent (I := I) (M := M) g₀ 3
            (covGrad (I := I) (M := M) g₀ 0 2 S) x
            ![(tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((Module.finBasis ℝ E) k), Z x,
              (LeviCivita (I := I) g₀).toFun (fun b => Y b) x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                  (cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k))))])

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma alignedPrincipalEndoC_trace_eq
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    LinearMap.trace ℝ E (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + secondKoszulFrameRemainder (I := I) (M := M) g₀ g₁ S Z Y x := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  rw [← trace_eq_cometricLmodel_pairing_sum (I := I) (M := M) g₁ x
    (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x)]
  have hcoord : (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)) =
      ![e (Z x), e (Y x)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoord]
  rw [covDerivConnectionDifference_tracedPrincipal_eq_operatorFieldApply (I := I) (M := M)
    g₀ g₁ S x ![e (Z x), e (Y x)]]
  rw [secondKoszulFrameRemainder]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let d := cometricLmodel (I := I) g₁ x
    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis k))
  let b := (Module.finBasis ℝ E) k
  have h := alignedPrincipalEndoC_inner_secondKoszul (I := I) (M := M) g₀ g₁ S hbil Z Y x
    (e.symm d) (e.symm b)
  convert h using 1
  all_goals with_unfolding_all rfl

def alignedPrincipalCorrectionTrace (g₀ g₁ : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁ Z Y x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))) i

def palatiniTracedPrincipalRemainder (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  secondKoszulFrameRemainder (I := I) (M := M) g₀ g₁ S Z Y x
    + alignedPrincipalCorrectionTrace (I := I) (M := M) g₀ g₁ Z Y x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem palatini_tracedPrincipal_eq_combinedTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x := by
  classical
  have hsumeq : (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      ∑ i : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
          + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁ Z Y x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    have hsplit := g1Principal_splitC (I := I) (M := M) g₀ g₁ Z Y x
      (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
    unfold g1PrincipalVec at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply]
    rw [← alignedPrincipalEndoC_apply]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
  rw [hsumeq, Finset.sum_add_distrib]
  rw [trace_eq_basis_repr_sum (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ Z Y x)]
  rw [alignedPrincipalEndoC_trace_eq (I := I) (M := M) g₀ g₁ S hbil Z Y x]
  rw [palatiniTracedPrincipalRemainder, alignedPrincipalCorrectionTrace]
  ring

def koszulZSlotPerm1 : Equiv.Perm (Fin 4) :=
  (Equiv.swap (0 : Fin 4) 2).trans ((Equiv.swap (0 : Fin 4) 3).trans (Equiv.swap (0 : Fin 4) 1))

def koszulZSlotPerm2 : Equiv.Perm (Fin 4) :=
  (Equiv.swap (0 : Fin 4) 2).trans (Equiv.swap (1 : Fin 4) 3)

def koszulZSlotPerm3 : Equiv.Perm (Fin 4) :=
  Equiv.swap (0 : Fin 4) 2


private theorem zSlotPerm_apply :
    (koszulZSlotPerm1 0 = 2 ∧ koszulZSlotPerm1 1 = 0 ∧ koszulZSlotPerm1 2 = 3 ∧ koszulZSlotPerm1 3 =
      1) ∧
    (koszulZSlotPerm2 0 = 2 ∧ koszulZSlotPerm2 1 = 3 ∧ koszulZSlotPerm2 2 = 0 ∧ koszulZSlotPerm2 3 =
      1) ∧
    (koszulZSlotPerm3 0 = 2 ∧ koszulZSlotPerm3 1 = 1 ∧ koszulZSlotPerm3 2 = 0 ∧ koszulZSlotPerm3 3 =
      3) := by
  unfold koszulZSlotPerm1 koszulZSlotPerm2 koszulZSlotPerm3
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩ <;> decide

noncomputable def combinedTrace42ModelZSlot
    (L : Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E) :
    Tensor0SBundle.Tensor0SModel 4 ℝ E →L[ℝ] Tensor0SBundle.Tensor0SModel 2 ℝ E :=
  (1 / 2 : ℝ) •
    ((modelDoubleTrace (E := E) 2 L).comp
          ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            koszulZSlotPerm1).toContinuousLinearEquiv.toContinuousLinearMap)
      + (modelDoubleTrace (E := E) 2 L).comp
          ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            koszulZSlotPerm2).toContinuousLinearEquiv.toContinuousLinearMap)
      - (modelDoubleTrace (E := E) 2 L).comp
          ((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            koszulZSlotPerm3).toContinuousLinearEquiv.toContinuousLinearMap))


omit [NeZero (Module.finrank ℝ E)] in
theorem combinedTrace42ModelZ_apply
    (L : Tensor0SBundle.Tensor0SModel 1 ℝ E →L[ℝ] E)
    (D : Tensor0SBundle.Tensor0SModel 4 ℝ E) (m : Fin 2 → E) :
    combinedTrace42ModelZSlot (E := E) L D m =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (D ![m 0, L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                  ((Module.finBasis ℝ E).cDualBasis k)), m 1, (Module.finBasis ℝ E) k]
            + D ![m 0, m 1, L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k]
            - D ![m 0, (Module.finBasis ℝ E) k, L
              (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)), m 1]) := by
  classical
  have hcongr_eq : ∀ (σ : Equiv.Perm (Fin 4)) (D' : Tensor0SBundle.Tensor0SModel 4 ℝ E),
      (ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
          σ).toContinuousLinearEquiv.toContinuousLinearMap D' =
        ContinuousMultilinearMap.domDomCongr σ D' := by
    intro σ D'
    rw [ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  have htrace : ∀ (σ : Equiv.Perm (Fin 4)) (tup : Fin (Module.finrank ℝ E) → Fin 4 → E)
      (_htup : ∀ k, (fun j =>
        (![L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k, m 0, m 1] :
          Fin 4 → E) (σ j)) = tup k),
      modelDoubleTrace (E := E) 2 L
          (ContinuousMultilinearMap.domDomCongr σ D) m =
        ∑ k : Fin (Module.finrank ℝ E), D (tup k) := by
    intro σ tup htup
    rw [modelDoubleTrace_apply (E := E) 2 L _ m]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rw [show (Fin.cons (L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)))
          (Fin.cons ((Module.finBasis ℝ E) k) m) : Fin 4 → E) =
        ![L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
              ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k, m 0, m 1] from by
      funext j; fin_cases j <;> rfl]
    rw [← htup k]
  rw [combinedTrace42ModelZSlot]
  rw [smul_apply, smul_apply, smul_eq_mul]
  congr 1
  rw [sub_apply, sub_apply,
    add_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    hcongr_eq, hcongr_eq, hcongr_eq]
  rw [htrace koszulZSlotPerm1
    (fun k => ![m 0, L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)), m 1, (Module.finBasis ℝ E) k]) (by
        intro k
        funext j
        fin_cases j <;>
          simp only [koszulZSlotPerm1, Fin.isValue, Equiv.trans_apply, Equiv.swap_apply_def] <;>
            rfl)]
  rw [htrace koszulZSlotPerm2
    (fun k => ![m 0, m 1, L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k]) (by
        intro k
        funext j
        fin_cases j <;>
          simp only [koszulZSlotPerm2, Fin.isValue, Equiv.trans_apply, Equiv.swap_apply_def] <;>
            rfl)]
  rw [htrace koszulZSlotPerm3 (fun k => ![m 0, (Module.finBasis ℝ E) k,
        L (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
            ((Module.finBasis ℝ E).cDualBasis k)), m 1]) (by
        intro k
        funext j
        fin_cases j <;>
          simp only [koszulZSlotPerm3, Fin.isValue, Equiv.swap_apply_def] <;> rfl)]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]

noncomputable def ricciDeTurckPrincipalCoefficientZSlotFib (g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) 2 x).symm.toContinuousLinearMap.comp
    ((combinedTrace42ModelZSlot (E := E) (cometricLmodel (I := I) g₁ x)).comp
      (Tensor0SBundle.tensor0SSpaceContinuousLinearEquiv (I := I) 4 x).toContinuousLinearMap)


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] theorem ricciDeTurckPrincipalCoefficientZFib_toModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 4 I x) :
    Tensor0SBundle.Tensor0SSpace.toModel (ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x D) =
      combinedTrace42ModelZSlot (E := E) (cometricLmodel (I := I) g₁ x)
        (Tensor0SBundle.Tensor0SSpace.toModel D) := rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciDeTurckPrincipalCoefficientZFib_contMDiff (g₁ : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 4 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 4 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 4 2 I z) x
        (ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x)) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 4 ℝ E)
      (V₁ := fun x : M => Tensor0SBundle.Tensor0SSpace 4 I x)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₂ := fun x : M => Tensor0SBundle.Tensor0SSpace 2 I x)
    (φ := fun x => ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x)
  intro Y
  have hreindex : ∀ (ρ : Equiv.Perm (Fin 4))
      (Z : ∀ x : M, Tensor0SBundle.Tensor0SSpace 4 I x)
      (_hZ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x (Z x))),
      ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 4 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 4 ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace 4 I z) x
          (Tensor0SBundle.Tensor0SSpace.ofModel
            (ContinuousMultilinearMap.domDomCongr ρ
              (Tensor0SBundle.Tensor0SSpace.toModel (Z x))))) := by
    intro ρ Z hZ
    refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => (Tensor0SBundle.Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr ρ
            (Tensor0SBundle.Tensor0SSpace.toModel (Z x))) :
            Tensor0SBundle.Tensor0SSpace 4 I x))).mpr ?_
    have hZcoord := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => Z x)).mp hZ
    intro τ x₀
    refine (hZcoord (τ ∘ ρ) x₀).congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with x _
    rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
    with_unfolding_all
      change (ContinuousMultilinearMap.domDomCongr ρ
          (Tensor0SBundle.Tensor0SSpace.toModel (Z x)))
          (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
            ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
              ((Module.finBasis ℝ E) (τ j)))) = _
      rw [ContinuousMultilinearMap.domDomCongr_apply]
      rfl
  have hcdt : ∀ (ρ : Equiv.Perm (Fin 4)),
      ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.Tensor0SModel 2 ℝ E)) ∞
        (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
          (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x
          ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
              cometricDoubleTraceFib (I := I) g₁ 2 x)
            (Tensor0SBundle.Tensor0SSpace.ofModel
              (ContinuousMultilinearMap.domDomCongr ρ
                (Tensor0SBundle.Tensor0SSpace.toModel (Y x)))))) := by
    intro ρ
    exact ContMDiff.clm_bundle_apply (b := id)
      (cometricDoubleTraceFib_contMDiff (I := I) g₁ 2) (hreindex ρ (fun x => Y x) Y.contMDiff)
  have hcomb := (((hcdt koszulZSlotPerm1).add_section (hcdt koszulZSlotPerm2)).sub_section
    (hcdt koszulZSlotPerm3)).const_smul_section (a := (1 / 2 : ℝ))
  refine hcomb.congr (fun x => ?_)
  have hfib : ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x (Y x) =
      (1 / 2 : ℝ) •
        (((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
                cometricDoubleTraceFib (I := I) g₁ 2 x)
              (Tensor0SBundle.Tensor0SSpace.ofModel
                (ContinuousMultilinearMap.domDomCongr koszulZSlotPerm1
                  (Tensor0SBundle.Tensor0SSpace.toModel (Y x))))
            + (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
                cometricDoubleTraceFib (I := I) g₁ 2 x)
                (Tensor0SBundle.Tensor0SSpace.ofModel
                  (ContinuousMultilinearMap.domDomCongr koszulZSlotPerm2
                    (Tensor0SBundle.Tensor0SSpace.toModel (Y x)))))
          - (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
              cometricDoubleTraceFib (I := I) g₁ 2 x)
              (Tensor0SBundle.Tensor0SSpace.ofModel
                (ContinuousMultilinearMap.domDomCongr koszulZSlotPerm3
                  (Tensor0SBundle.Tensor0SSpace.toModel (Y x))))) := by
    apply Tensor0SBundle.Tensor0SSpace.toModel_injective
    beta_reduce
    rw [ricciDeTurckPrincipalCoefficientZFib_toModel]
    simp only [Tensor0SBundle.Tensor0SSpace.toModel_smul, Tensor0SBundle.Tensor0SSpace.toModel_sub,
      Tensor0SBundle.Tensor0SSpace.toModel_add, cometricDoubleTraceFib_toModel,
      Tensor0SBundle.Tensor0SSpace.toModel_ofModel]
    rw [combinedTrace42ModelZSlot]
    rw [smul_apply, sub_apply,
      add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv,
      ContinuousLinearEquiv.coe_coe, LinearIsometryEquiv.coe_toContinuousLinearEquiv]
    rfl
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply]
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
    (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x t) hfib.symm

noncomputable def ricciDeTurckPrincipalCoefficientZSlot (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 4 2 I x from ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁
          x)
      contMDiff_toFun := ricciDeTurckPrincipalCoefficientZFib_contMDiff (I := I) g₁ }
  hasCompactSupport := HasCompactSupport.of_compactSpace _


omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] theorem ricciDeTurckPrincipalCoefficientZ_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 4 2 I x from ricciDeTurckPrincipalCoefficientZSlotFib (I := I) g₁ x)
        := rfl


omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciDeTurckPrincipalCoefficientZ_operatorFieldApplication_eq_combinedTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → TangentSpace I x) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁) W) x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) =
      (1 / 2 : ℝ) *
        ∑ k : Fin (Module.finrank ℝ E),
          (unitModel (I := I) (M := M) g₀ 4 W x
              ![tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0),
                cometricLmodel (I := I) g₁ x
                  (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                    ((Module.finBasis ℝ E).cDualBasis k)),
                tangentSpaceModelContinuousLinearEquiv (I := I) x (v 1),
                (Module.finBasis ℝ E) k]
            + unitModel (I := I) (M := M) g₀ 4 W x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (v 1),
                  cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k]
            - unitModel (I := I) (M := M) g₀ 4 W x
                ![tangentSpaceModelContinuousLinearEquiv (I := I) x (v 0),
                  (Module.finBasis ℝ E) k, cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)),
                  tangentSpaceModelContinuousLinearEquiv (I := I) x (v 1)]) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          W.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 4 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 4 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [ricciDeTurckPrincipalCoefficientZ_toSection, ricciDeTurckPrincipalCoefficientZFib_toModel,
    combinedTrace42ModelZ_apply (E := E) (cometricLmodel (I := I) g₁ x)]
  rfl

private def secondCovGradZSlotCovec (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e : TangentSpace I x) :
    TangentSpace I x →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun ζ => (1 / 2 : ℝ) *
        (unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ]
          + unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ]
          - unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x])
      map_add' := by
        intro ζ ζ'
        have h1 : unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ + ζ'] =
            unitModelTangent (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ] +
              unitModelTangent (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ'] := by
          rw [show (![V x, e, W x, ζ + ζ'] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, e, W x, ζ] 3 (ζ + ζ') from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_add,
            show (Function.update ![V x, e, W x, ζ] 3 ζ : Fin 4 → TangentSpace I x) =
              ![V x, e, W x, ζ] from by funext j; fin_cases j <;> rfl,
            show (Function.update ![V x, e, W x, ζ] 3 ζ' : Fin 4 → TangentSpace I x) =
              ![V x, e, W x, ζ'] from by funext j; fin_cases j <;> rfl]
        have h2 : unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ + ζ'] =
            unitModelTangent (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ] +
              unitModelTangent (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ'] := by
          rw [show (![V x, W x, e, ζ + ζ'] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, W x, e, ζ] 3 (ζ + ζ') from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_add,
            show (Function.update ![V x, W x, e, ζ] 3 ζ : Fin 4 → TangentSpace I x) =
              ![V x, W x, e, ζ] from by funext j; fin_cases j <;> rfl,
            show (Function.update ![V x, W x, e, ζ] 3 ζ' : Fin 4 → TangentSpace I x) =
              ![V x, W x, e, ζ'] from by funext j; fin_cases j <;> rfl]
        have h3 : unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ + ζ', e, W x] =
            unitModelTangent (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x] +
              unitModelTangent (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ', e, W x] := by
          rw [show (![V x, ζ + ζ', e, W x] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, ζ, e, W x] 1 (ζ + ζ') from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_add,
            show (Function.update ![V x, ζ, e, W x] 1 ζ : Fin 4 → TangentSpace I x) =
              ![V x, ζ, e, W x] from by funext j; fin_cases j <;> rfl,
            show (Function.update ![V x, ζ, e, W x] 1 ζ' : Fin 4 → TangentSpace I x) =
              ![V x, ζ', e, W x] from by funext j; fin_cases j <;> rfl]
        rw [h1, h2, h3]; ring
      map_smul' := by
        intro c ζ
        have h1 : unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, c • ζ] =
            c • unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ] := by
          rw [show (![V x, e, W x, c • ζ] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, e, W x, ζ] 3 (c • ζ) from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_smul,
            show (Function.update ![V x, e, W x, ζ] 3 ζ : Fin 4 → TangentSpace I x) =
              ![V x, e, W x, ζ] from by funext j; fin_cases j <;> rfl]
        have h2 : unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, c • ζ] =
            c • unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ] := by
          rw [show (![V x, W x, e, c • ζ] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, W x, e, ζ] 3 (c • ζ) from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_smul,
            show (Function.update ![V x, W x, e, ζ] 3 ζ : Fin 4 → TangentSpace I x) =
              ![V x, W x, e, ζ] from by funext j; fin_cases j <;> rfl]
        have h3 : unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, c • ζ, e, W x] =
            c • unitModelTangent (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x] := by
          rw [show (![V x, c • ζ, e, W x] : Fin 4 → TangentSpace I x) =
              Function.update ![V x, ζ, e, W x] 1 (c • ζ) from by
                funext j; fin_cases j <;> rfl,
            unitModelTangent_update_smul,
            show (Function.update ![V x, ζ, e, W x] 1 ζ : Fin 4 → TangentSpace I x) =
              ![V x, ζ, e, W x] from by funext j; fin_cases j <;> rfl]
        rw [h1, h2, h3]
        simp only [smul_eq_mul, RingHom.id_apply]
        ring }


omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma zPrincipalCovec_apply (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e ζ : TangentSpace I x) :
    secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e ζ =
      (1 / 2 : ℝ) *
        (unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ]
          + unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ]
          - unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x]) := rfl


omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma zPrincipalCovec_add (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e e' : TangentSpace I x) :
    secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (e + e') =
      secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e
        + secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e' := by
  ext ζ
  rw [add_apply, zPrincipalCovec_apply, zPrincipalCovec_apply,
    zPrincipalCovec_apply]
  have h1 : unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e + e', W x, ζ] =
      unitModelTangent (I := I) (M := M) g₀ 4
          (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ] +
        unitModelTangent (I := I) (M := M) g₀ 4
          (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e', W x, ζ] := by
    rw [show (![V x, e + e', W x, ζ] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, e, W x, ζ] 1 (e + e') from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_add,
      show (Function.update ![V x, e, W x, ζ] 1 e : Fin 4 → TangentSpace I x) = ![V x, e, W x, ζ]
        from by
        funext j; fin_cases j <;> rfl,
      show (Function.update ![V x, e, W x, ζ] 1 e' : Fin 4 → TangentSpace I x) = ![V x, e', W x, ζ]
        from by
        funext j; fin_cases j <;> rfl]
  have h2 : unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e + e', ζ] =
      unitModelTangent (I := I) (M := M) g₀ 4
          (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ] +
        unitModelTangent (I := I) (M := M) g₀ 4
          (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e', ζ] := by
    rw [show (![V x, W x, e + e', ζ] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, W x, e, ζ] 2 (e + e') from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_add,
      show (Function.update ![V x, W x, e, ζ] 2 e : Fin 4 → TangentSpace I x) = ![V x, W x, e, ζ]
        from by
        funext j; fin_cases j <;> rfl,
      show (Function.update ![V x, W x, e, ζ] 2 e' : Fin 4 → TangentSpace I x) = ![V x, W x, e', ζ]
        from by
        funext j; fin_cases j <;> rfl]
  have h3 : unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e + e', W x] =
      unitModelTangent (I := I) (M := M) g₀ 4
          (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x] +
        unitModelTangent (I := I) (M := M) g₀ 4
          (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e', W x] := by
    rw [show (![V x, ζ, e + e', W x] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, ζ, e, W x] 2 (e + e') from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_add,
      show (Function.update ![V x, ζ, e, W x] 2 e : Fin 4 → TangentSpace I x) = ![V x, ζ, e, W x]
        from by
        funext j; fin_cases j <;> rfl,
      show (Function.update ![V x, ζ, e, W x] 2 e' : Fin 4 → TangentSpace I x) = ![V x, ζ, e', W x]
        from by
        funext j; fin_cases j <;> rfl]
  rw [h1, h2, h3]; ring


omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma zPrincipalCovec_smul (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (c : ℝ) (e : TangentSpace I x) :
    secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (c • e) =
      c • secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e := by
  ext ζ
  rw [smul_apply, zPrincipalCovec_apply, zPrincipalCovec_apply]
  have h1 : unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, c • e, W x, ζ] =
      c • unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ] := by
    rw [show (![V x, c • e, W x, ζ] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, e, W x, ζ] 1 (c • e) from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_smul,
      show (Function.update ![V x, e, W x, ζ] 1 e : Fin 4 → TangentSpace I x) = ![V x, e, W x, ζ]
        from by
        funext j; fin_cases j <;> rfl]
  have h2 : unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, c • e, ζ] =
      c • unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ] := by
    rw [show (![V x, W x, c • e, ζ] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, W x, e, ζ] 2 (c • e) from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_smul,
      show (Function.update ![V x, W x, e, ζ] 2 e : Fin 4 → TangentSpace I x) = ![V x, W x, e, ζ]
        from by
        funext j; fin_cases j <;> rfl]
  have h3 : unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, c • e, W x] =
      c • unitModelTangent (I := I) (M := M) g₀ 4
        (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x] := by
    rw [show (![V x, ζ, c • e, W x] : Fin 4 → TangentSpace I x) =
        Function.update ![V x, ζ, e, W x] 2 (c • e) from by funext j; fin_cases j <;> rfl,
      unitModelTangent_update_smul,
      show (Function.update ![V x, ζ, e, W x] 2 e : Fin 4 → TangentSpace I x) = ![V x, ζ, e, W x]
        from by
        funext j; fin_cases j <;> rfl]
  rw [h1, h2, h3]
  simp only [smul_eq_mul]; ring

def alignedPrincipalEndoZSlot (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : E →ₗ[ℝ] E where
  toFun := fun e => tangentSpaceModelContinuousLinearEquiv (I := I) x
    (inverseMetricSharpFib (I := I) g₁ x
      (dualToCotangent (I := I)
        ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm e) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
  map_add' := fun e e' => by
    let m := tangentSpaceModelContinuousLinearEquiv (I := I) x
    change m (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm (e + e')) :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) =
      m (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e) :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) +
        m (inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e') :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
    rw [map_add]
    rw [show ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x
          (m.symm e + m.symm e') : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)) =
        ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e) :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) +
          ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e') :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) from by
      exact congrArg (fun A : TangentSpace I x →L[ℝ] ℝ =>
        (A : Module.Dual ℝ (TangentSpace I x)))
          (zPrincipalCovec_add (I := I) (M := M) g₀ S V W x (m.symm e) (m.symm e')),
      dualToCotangent_addC, map_add, map_add]
  map_smul' := fun c e => by
    let m := tangentSpaceModelContinuousLinearEquiv (I := I) x
    change m (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm (c • e)) :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) =
      c • m (inverseMetricSharpFib (I := I) g₁ x
        (dualToCotangent (I := I)
          ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e) :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
    rw [map_smul]
    rw [show ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (c • m.symm e) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) =
        c • ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x (m.symm e) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) from by
      exact congrArg (fun A : TangentSpace I x →L[ℝ] ℝ =>
        (A : Module.Dual ℝ (TangentSpace I x)))
          (zPrincipalCovec_smul (I := I) (M := M) g₀ S V W x c (m.symm e)),
      dualToCotangent_smulC, map_smul, map_smul]


omit [BoundarylessManifold I M] [CompactSpace M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private lemma alignedPrincipalEndoCZ_inner (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e ζ : TangentSpace I x) :
    g₁.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x e))) ζ =
      (1 / 2 : ℝ) *
        (unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, e, W x, ζ]
          + unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x, e, ζ]
          - unitModelTangent (I := I) (M := M) g₀ 4
            (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, ζ, e, W x]) := by
  change g₁.inner x (inverseMetricSharpFib (I := I) g₁ x
    (dualToCotangent (I := I)
      ((secondCovGradZSlotCovec (I := I) (M := M) g₀ S V W x e :
        TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) ζ = _
  rw [inverseMetricSharpFib_inner (I := I) g₁ x _ ζ, cotangentToDualLinear_apply,
    cotangentToDual_dualToCotangent]
  exact zPrincipalCovec_apply (I := I) (M := M) g₀ S V W x e ζ


omit [BoundarylessManifold I M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
lemma alignedPrincipalEndoCZ_trace_eq (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    LinearMap.trace ℝ E (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i)) := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  rw [← trace_eq_cometricLmodel_pairing_sum (I := I) (M := M) g₁ x
    (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x)]
  rw [ricciDeTurckPrincipalCoefficientZ_operatorFieldApplication_eq_combinedTrace
    (I := I) (M := M) g₀ g₁ (iteratedCovGrad (I := I) g₀ 0 2 2 S) x ![V x, W x]]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  let d := cometricLmodel (I := I) g₁ x
    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis k))
  let b := (Module.finBasis ℝ E) k
  have h := alignedPrincipalEndoCZ_inner (I := I) (M := M) g₀ g₁ S V W x
    (e.symm d) (e.symm b)
  convert h using 1
  all_goals with_unfolding_all rfl


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem alignedPrincipalEndoC_sub_endoCZ_inner (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (e ζ : TangentSpace I x) :
    g₁.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndo (I := I) (M := M) g₀ g₁
              (⟨smoothExtensionTangent (I := I) x e,
                smoothExtensionTangent_contMDiff (I := I) x e⟩) W x
                (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
            - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x
                (tangentSpaceModelContinuousLinearEquiv (I := I) x e))) ζ =
      (1 / 2 : ℝ) *
        (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
            (covGrad (I := I) (M := M) g₀ 0 2 S) x)
            ![(LeviCivita (I := I) g₀).toFun
                (fun b => (⟨smoothExtensionTangent (I := I) x e,
                  smoothExtensionTangent_contMDiff (I := I) x e⟩ :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x (V x), W x, ζ]
          + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![e, (LeviCivita (I := I) g₀).toFun (fun b => W b) x (V x), ζ]
          + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![(LeviCivita (I := I) g₀).toFun (fun b => W b) x (V x), e, ζ]
          + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![W x, (LeviCivita (I := I) g₀).toFun
                (fun b => (⟨smoothExtensionTangent (I := I) x e,
                  smoothExtensionTangent_contMDiff (I := I) x e⟩ :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x (V x), ζ]
          - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![ζ, (LeviCivita (I := I) g₀).toFun
                (fun b => (⟨smoothExtensionTangent (I := I) x e,
                  smoothExtensionTangent_contMDiff (I := I) x e⟩ :
                    Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) b) x (V x), W x]
          - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S) x)
              ![ζ, e, (LeviCivita (I := I) g₀).toFun (fun b => W b) x (V x)]) := by
  classical
  set ei : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x e, smoothExtensionTangent_contMDiff (I := I) x e⟩ with hei
  have heix : ei x = e := smoothExtensionTangent_eq (I := I) x e
  rw [map_sub, map_sub, sub_apply]
  rw [alignedPrincipalEndoC_inner_secondKoszul (I := I) (M := M) g₀ g₁ S hbil ei W x (V x) ζ]
  rw [alignedPrincipalEndoCZ_inner (I := I) (M := M) g₀ g₁ S V W x e ζ]
  simp only [unitModelTangent_eq_eval]
  rw [heix]
  ring

def palatiniTracedPrincipalZRemainder (g₀ g₁ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (alignedPrincipalEndo (I := I) (M := M) g₀ g₁
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩)
          W x (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
        - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i)
  + (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩)
          W x (V x))) i)


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem palatini_tracedPrincipal_Zslot_eq_combinedTrace
    (g₀ g₁ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
        + palatiniTracedPrincipalZRemainder (I := I) (M := M) g₀ g₁ S V W x := by
  classical
  rw [← alignedPrincipalEndoCZ_trace_eq (I := I) (M := M) g₀ g₁ S V W x]
  rw [← trace_eq_basis_repr_sum (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x)]
  rw [palatiniTracedPrincipalZRemainder]
  have hsumeq : ∀ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
          + ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (alignedPrincipalEndo (I := I) (M := M) g₀ g₁
                  (⟨smoothExtensionTangent (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                    smoothExtensionTangent_contMDiff (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W x
                    (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
                - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
                  i
            + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (alignedPrincipalCorrectionVec (I := I) (M := M) g₀ g₁
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W x (V x))) i) := by
    intro i
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    set ei : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
        smoothExtensionTangent_contMDiff (I := I) x (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩ with hei
    have hsplit := g1Principal_splitC (I := I) (M := M) g₀ g₁ ei W x (V x)
    unfold g1PrincipalVec at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply, ← alignedPrincipalEndoC_apply]
    rw [show (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ ei W x (e (V x))) i =
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
        + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndo (I := I) (M := M) g₀ g₁ ei W x (e (V x))
              - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ g₁ S V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
                i from by
      rw [map_sub, Finsupp.sub_apply]
      ring]
    rw [add_assoc]
  rw [Finset.sum_congr rfl fun i _ => hsumeq i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/PrincipalEndomorphismTrace.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/SymmetrizedReindexedCoefficient.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def ccTensor02Symm (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    SmoothCcTensor g₀ 0 2 :=
  (1 / 2 : ℝ) • (T + domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_eq_ccTensorBilin (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    unitModel (I := I) (M := M) g₀ 2 S b ![u, w] = smoothCcTensorBilinForm (I := I) g₀ S b u w := by
  rw [ccTensorBilin_apply (I := I) g₀ S b u w, ccTensorModel]
  rw [show ccTensorMultilinear (I := I) g₀ S b =
      (show Tensor0SSpace 0 I b →L[ℝ] Tensor0SSpace 2 I b from S.toSection b)
        (unitZeroSec (I := I) (M := M) b) from rfl]
  rw [unitModel]
  refine congrArg _ ?_
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma ccTensorBilin_domDomCongrSection_swap (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) b u w =
      smoothCcTensorBilinForm (I := I) g₀ T b w u := by
  rw [← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ _ b u w,
      ← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ T b w u]
  rw [domDomCongrSection_unitModel (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T b,
      ContinuousMultilinearMap.domDomCongr_apply]
  congr 1
  funext k
  fin_cases k <;> rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
lemma ccTensorBilin_add (g₀ : SmoothRiemannianMetric I M)
    (S T : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (S + T) b u w =
      smoothCcTensorBilinForm (I := I) g₀ S b u w + smoothCcTensorBilinForm (I := I) g₀ T b u
        w := by
  rw [← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ (S + T) b u w,
      ← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ S b u w,
      ← unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ T b u w]
  rw [DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add
    (I := I) (M := M) g₀ 2 S T b, add_apply]

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [T2Space M]
    [SigmaCompactSpace M] in
lemma ccTensorBilin_smul (g₀ : SmoothRiemannianMetric I M)
    (c : ℝ) (S : SmoothCcTensor g₀ 0 2) (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (c • S) b u w =
      c * smoothCcTensorBilinForm (I := I) g₀ S b u w := by
  rw [ccTensorBilin_apply, ccTensorBilin_apply, ccTensorModel_smul,
    smul_apply, smul_eq_mul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem smoothCcTensorBilinForm_ccTensor02Symm (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) b u w =
      ccTensorBilinSymm (I := I) g₀ T b u w := by
  rw [ccTensor02Symm, ccTensorBilin_smul, ccTensorBilin_add,
    ccTensorBilin_domDomCongrSection_swap (I := I) (M := M) g₀ T b u w,
    ccTensorBilinSymm_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_eq_self (g₀ : SmoothRiemannianMetric I M)
    (S : SmoothCcTensor g₀ 0 2)
    (hsymm : ∀ (x : M) (u w : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ S x u w = smoothCcTensorBilinForm (I := I) g₀ S x w u) :
    ccTensor02Symm (I := I) (M := M) g₀ S = S := by
  have hswap : domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S = S := by
    refine smoothCcTensor_ext_of_unitModel (I := I) (M := M) g₀ (fun x => ?_)
    rw [domDomCongrSection_unitModel]
    refine ContinuousMultilinearMap.ext (fun v => ?_)
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    have hv : ∀ u w : TangentSpace I x,
        unitModel (I := I) (M := M) g₀ 2 S x ![u, w] =
          unitModel (I := I) (M := M) g₀ 2 S x ![w, u] := by
      intro u w
      rw [unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ S x u w,
        unitModel_eq_ccTensorBilin (I := I) (M := M) g₀ S x w u]
      exact hsymm x u w
    have hveta : (fun i => v ((Equiv.swap (0 : Fin 2) 1) i)) = ![v 1, v 0] := by
      funext i
      fin_cases i <;> rfl
    have hveta' : v = ![v 0, v 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hveta]
    conv_rhs => rw [hveta']
    exact hv (v 1) (v 0)
  have htwo : S + S = (2 : ℝ) • S := (two_smul ℝ S).symm
  rw [ccTensor02Symm, hswap, htwo, smul_smul,
    show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub (g₀ g₁ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (b : M) (u w : TangentSpace I b) :
    smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) b u w =
      g₁.inner b u w - g₀.inner b u w := by
  rw [smoothCcTensorBilinForm_ccTensor02Symm (I := I) (M := M) g₀ T b u w, hg₁ b u w]
  ring

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_domDomCongrSection_swap_add (g₀ : SmoothRiemannianMetric I M)
    (T T' : SmoothCcTensor g₀ 0 2) (x : M) :
    unitModel (I := I) (M := M) g₀ 2
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) (T + T')) x =
      unitModel (I := I) (M := M) g₀ 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) x +
        unitModel (I := I) (M := M) g₀ 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T') x := by
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel, domDomCongrSection_unitModel,
    DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [ContinuousMultilinearMap.domDomCongr_apply, add_apply,
    add_apply, ContinuousMultilinearMap.domDomCongr_apply,
    ContinuousMultilinearMap.domDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private lemma unitModel_domDomCongrSection_swap_smul (g₀ : SmoothRiemannianMetric I M)
    (c : ℝ) (T : SmoothCcTensor g₀ 0 2) (x : M) :
    unitModel (I := I) (M := M) g₀ 2
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) (c • T)) x =
      c • unitModel (I := I) (M := M) g₀ 2
        (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) x := by
  rw [domDomCongrSection_unitModel, domDomCongrSection_unitModel]
  have hsmul : unitModel (I := I) (M := M) g₀ 2 (c • T) x =
      c • unitModel (I := I) (M := M) g₀ 2 T x := by
    simp only [unitModel]
    rw [SmoothCcTensor.toSection_smul, ContMDiffSection.coe_smul, Pi.smul_apply,
      smul_apply, Tensor0SSpace.toModel_smul]
  rw [hsmul]
  apply ContinuousMultilinearMap.ext
  intro m
  rw [ContinuousMultilinearMap.domDomCongr_apply, smul_apply,
    smul_apply, ContinuousMultilinearMap.domDomCongr_apply]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_add (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (T + T') =
      ccTensor02Symm (I := I) (M := M) g₀ T + ccTensor02Symm (I := I) (M := M) g₀ T' := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  simp only [ccTensor02Symm, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, unitModel_domDomCongrSection_swap_add]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_smul (g₀ : SmoothRiemannianMetric I M) (c : ℝ) (T : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (c • T) = c • ccTensor02Symm (I := I) (M := M) g₀ T := by
  apply smoothCcTensor_ext_of_unitModel
  intro x
  simp only [ccTensor02Symm, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, unitModel_domDomCongrSection_swap_smul]
  module

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_neg (g₀ : SmoothRiemannianMetric I M) (T : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (-T) = -ccTensor02Symm (I := I) (M := M) g₀ T := by
  have h := ccTensor02Symm_smul (I := I) (M := M) g₀ (-1 : ℝ) T
  rw [neg_one_smul, neg_one_smul] at h
  exact h

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem ccTensor02Symm_sub (g₀ : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2) :
    ccTensor02Symm (I := I) (M := M) g₀ (T - T') =
      ccTensor02Symm (I := I) (M := M) g₀ T - ccTensor02Symm (I := I) (M := M) g₀ T' := by
  rw [sub_eq_add_neg, ccTensor02Symm_add, ccTensor02Symm_neg, sub_eq_add_neg]

end NormedSpaceModel

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private def alignedPrincipalEndoCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : E →ₗ[ℝ] E where
  toFun := fun v => tangentSpaceModelContinuousLinearEquiv (I := I) x
    (inverseMetricSharpFib (I := I) gop x
      (dualToCotangent (I := I)
        (((cotangentCov (LeviCivita (I := I) g₀)).toFun
          (fun b => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v) :
          TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))
  map_add' := fun v v' => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (LeviCivita (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm (v + v')) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      e (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)))) +
        e (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))
    rw [map_add, map_add]
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x)) +
            ((A (e.symm v') : TangentSpace I x →L[ℝ] ℝ) :
              Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_addC, map_add, map_add]
  map_smul' := fun c v => by
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    let A := (cotangentCov (LeviCivita (I := I) g₀)).toFun
      (fun b => cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm (c • v)) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x)))) =
      c • e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))
    rw [map_smul, map_smul]
    change e (inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (c • ((A (e.symm v) : TangentSpace I x →L[ℝ] ℝ) :
            Module.Dual ℝ (TangentSpace I x))))) = _
    rw [dualToCotangent_smulC, map_smul, map_smul]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
@[simp] private lemma alignedPrincipalEndoCcross_apply (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
        (tangentSpaceModelContinuousLinearEquiv (I := I) x v) =
      tangentSpaceModelContinuousLinearEquiv (I := I) x
        (inverseMetricSharpFib (I := I) gop x
          (dualToCotangent (I := I)
            (((cotangentCov (LeviCivita (I := I) g₀)).toFun
              (fun b => cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
              TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) := by
  simp [alignedPrincipalEndoCrossMetric]

private def g1PrincipalVecCcross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) gop x
    (dualToCotangent (I := I)
      (((cotangentCov (LeviCivita (I := I) gop)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
        TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))

private def alignCorrectionVecCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    TangentSpace I x :=
  inverseMetricSharpFib (I := I) gop x
    (dualToCotangent (I := I)
      (-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (PDE.DeTurck.connectionDifference (I := I) gop g₀ x w v)
          map_add' := by
            intro w w'
            rw [show PDE.DeTurck.connectionDifference (I := I) gop g₀ x (w + w') v =
              PDE.DeTurck.connectionDifference (I := I) gop g₀ x w v +
                PDE.DeTurck.connectionDifference (I := I) gop g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show PDE.DeTurck.connectionDifference (I := I) gop g₀ x (c • w) v =
              c • PDE.DeTurck.connectionDifference (I := I) gop g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ)))

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private lemma g1Principal_splitCcross
    (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v : TangentSpace I x) :
    g1PrincipalVecCcross (I := I) (M := M) g₀ gop gcov Z Y x v =
      inverseMetricSharpFib (I := I) gop x
        (dualToCotangent (I := I)
          (((cotangentCov (LeviCivita (I := I) g₀)).toFun
            (fun b => cotangentToCLM (I := I)
              (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v :
            TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))
        + alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x v := by
  classical
  rw [g1PrincipalVecCcross, alignCorrectionVecCrossMetric]
  rw [← map_add]
  congr 1
  rw [← dualToCotangent_addC]
  congr 1
  ext w
  rw [LinearMap.add_apply]
  have hθ := koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M) g₀ gcov Z Y x
  have halign := cotangentCov_leviCivita_diff (I := I) (M := M) g₀ gop hθ v w
  rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.coe_coe]
  rw [show ((cotangentCov (LeviCivita (I := I) gop)).toFun
        (fun b => cotangentToCLM (I := I)
          (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v) w =
      ((cotangentCov (LeviCivita (I := I) g₀)).toFun
          (fun b => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x v) w
        - cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (PDE.DeTurck.connectionDifference (I := I) gop g₀ x w v) from by linarith [halign]]
  rw [show ((-(LinearMap.toContinuousLinearMap
        { toFun := fun w => cotangentToCLM (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
            (PDE.DeTurck.connectionDifference (I := I) gop g₀ x w v)
          map_add' := by
            intro w w'
            rw [show PDE.DeTurck.connectionDifference (I := I) gop g₀ x (w + w') v =
              PDE.DeTurck.connectionDifference (I := I) gop g₀ x w v +
                PDE.DeTurck.connectionDifference (I := I) gop g₀ x w' v from by rw [map_add]; rfl]
            rw [map_add]
          map_smul' := by
            intro c w
            rw [show PDE.DeTurck.connectionDifference (I := I) gop g₀ x (c • w) v =
              c • PDE.DeTurck.connectionDifference (I := I) gop g₀ x w v from by rw [map_smul]; rfl]
            rw [map_smul]; rfl } : TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)) w)
              =
      -(cotangentToCLM (I := I)
        (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y x)
        (PDE.DeTurck.connectionDifference (I := I) gop g₀ x w v)) from rfl]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private lemma alignedPrincipalEndoCcross_inner_secondKoszul
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (v ζ : TangentSpace I x) :
    gop.inner x
        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
          (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
            (tangentSpaceModelContinuousLinearEquiv (I := I) x v))) ζ =
      (1 / 2 : ℝ) *
          (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
              (iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
              ![v, Z x, Y x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
                ![v, Y x, Z x, ζ]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 4
                (iteratedCovGrad (I := I) g₀ 0 2 2 S') x)
                ![v, ζ, Z x, Y x])
        + (1 / 2 : ℝ) *
          (Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
              (covGrad (I := I) (M := M) g₀ 0 2 S') x)
              ![(LeviCivita (I := I) g₀).toFun (fun b => Z b) x v, Y x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![Z x, (LeviCivita (I := I) g₀).toFun (fun b => Y b) x v, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![(LeviCivita (I := I) g₀).toFun (fun b => Y b) x v, Z x, ζ]
            + Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![Y x, (LeviCivita (I := I) g₀).toFun (fun b => Z b) x v, ζ]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![ζ, (LeviCivita (I := I) g₀).toFun (fun b => Z b) x v, Y x]
            - Tensor0SSpace.eval (unitEvalSection (I := I) (M := M) g₀ 3
                (covGrad (I := I) (M := M) g₀ 0 2 S') x)
                ![ζ, Z x, (LeviCivita (I := I) g₀).toFun (fun b => Y b) x v]) := by
  classical
  let Xf : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x v, smoothExtensionTangent_contMDiff (I := I) x v⟩
  have hXfx : Xf x = v := smoothExtensionTangent_eq (I := I) x v
  rw [alignedPrincipalEndoCcross_apply]
  rw [ContinuousLinearEquiv.symm_apply_apply]
  rw [inverseMetricSharpFib_inner (I := I) gop x _ ζ, cotangentToDualLinear_apply]
  rw [← hXfx]
  have hbridge := koszulCovGradCovec_covDeriv_eq_secondCovGrad (I := I) (M := M) g₀ gcov S' hbil Xf
    Y Z x ζ
  rw [hXfx]
  rw [hXfx] at hbridge
  exact hbridge

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
private lemma alignedPrincipalEndoCcross_trace_eq
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    LinearMap.trace ℝ E (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ gop)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + secondKoszulFrameRemainder (I := I) (M := M) g₀ gop S' Z Y x := by
  classical
  let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
  rw [← trace_eq_cometricLmodel_pairing_sum (I := I) (M := M) gop x
    (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x)]
  have hcoord : (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)) =
      ![e (Z x), e (Y x)] := by
    funext i
    fin_cases i <;> rfl
  rw [hcoord]
  rw [covDerivConnectionDifference_tracedPrincipal_eq_operatorFieldApply (I := I) (M := M)
    g₀ gop S' x ![e (Z x), e (Y x)]]
  rw [secondKoszulFrameRemainder]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  let d := cometricLmodel (I := I) gop x
    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
      ((Module.finBasis ℝ E).cDualBasis k))
  let b := (Module.finBasis ℝ E) k
  have h := alignedPrincipalEndoCcross_inner_secondKoszul (I := I) (M := M)
    g₀ gop gcov S' hbil Z Y x (e.symm d) (e.symm b)
  convert h using 1
  all_goals with_unfolding_all rfl

def alignmentTraceRemainderCross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  ∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))) i

def palatiniTracedPrincipalRemainderCrossMetric (g₀ gop gcov : SmoothRiemannianMetric I M)
    (S' : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  secondKoszulFrameRemainder (I := I) (M := M) g₀ gop S' Z Y x
    + alignmentTraceRemainderCross (I := I) (M := M) g₀ gop gcov Z Y x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem palatini_tracedPrincipal_cross_eq_combinedTrace
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = gcov.inner b u w - g₀.inner b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (LeviCivita (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ gop)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M)
            g₀ gop gcov S' Z Y x := by
  classical
  have hsumeq : (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (LeviCivita (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov Z Y b)) x
                    ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                      ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      ∑ i : Fin (Module.finrank ℝ E),
        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
          + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (tangentSpaceModelContinuousLinearEquiv (I := I) x
                (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x
                  ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                    ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)))) i) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    have hsplit := g1Principal_splitCcross (I := I) (M := M) g₀ gop gcov Z Y x
      (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))
    unfold g1PrincipalVecCcross at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply]
    rw [← alignedPrincipalEndoCcross_apply]
    simp only [e, ContinuousLinearEquiv.apply_symm_apply]
  rw [hsumeq, Finset.sum_add_distrib]
  rw [trace_eq_basis_repr_sum
    (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov Z Y x)]
  rw [alignedPrincipalEndoCcross_trace_eq (I := I) (M := M) g₀ gop gcov S' hbil Z Y x]
  rw [palatiniTracedPrincipalRemainderCrossMetric, alignmentTraceRemainderCross]
  ring

def palatiniTracedPrincipalDiffRemainder (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  palatiniTracedPrincipalRemainder (I := I) (M := M) g₀ g₁ S Z Y x
    - palatiniTracedPrincipalRemainderCrossMetric (I := I) (M := M) g₀ g₁ g₁' S' Z Y x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem palatini_tracedPrincipalDiff_covector_eq_combinedTrace
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (hg₁' : ∀ (b : M) (u w : TangentSpace I b),
      g₁'.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T' b u w)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Z Y b)) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i)
      - (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
        + palatiniTracedPrincipalDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
            (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T') Z Y
              x := by
  classical
  have hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T) b u w =
        g₁.inner b u w - g₀.inner b u w :=
    smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub (I := I) (M := M) g₀ g₁ T hg₁
  have hbil' : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ (ccTensor02Symm (I := I) (M := M) g₀ T') b u w =
        g₁'.inner b u w - g₀.inner b u w :=
    smoothCcTensorBilinForm_ccTensor02Symm_eq_metric_sub (I := I) (M := M) g₀ g₁' T' hg₁'
  rw [palatini_tracedPrincipal_eq_combinedTrace (I := I) (M := M) g₀ g₁
        (ccTensor02Symm (I := I) (M := M) g₀ T) hbil Z Y x]
  rw [palatini_tracedPrincipal_cross_eq_combinedTrace (I := I) (M := M) g₀ g₁ g₁'
        (ccTensor02Symm (I := I) (M := M) g₀ T') hbil' Z Y x]
  rw [palatiniTracedPrincipalDiffRemainder]
  rw [ccTensor02Symm_sub (I := I) (M := M) g₀ T T']
  rw [iteratedCovGrad_sub (I := I) g₀ 0 2 2
        (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')]
  have hoperatorFieldApplication_sub : operatorFieldApply (I := I) (M := M) g₀ 4 2
    (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
        (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          - iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) =
      operatorFieldApply (I := I) (M := M) g₀ 4 2 (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T))
        - operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) := by
    rw [show (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          - iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) =
        iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          + (-1 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')
            from by
      rw [neg_one_smul]; abel]
    rw [operatorFieldApplication_add_right, operatorFieldApplication_smul_right, neg_one_smul]
    abel
  rw [hoperatorFieldApplication_sub]
  have hsub : ∀ (a b : SmoothCcTensor g₀ 0 2),
      unitModel (I := I) (M := M) g₀ 2 (a - b) x
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)) =
        unitModel (I := I) (M := M) g₀ 2 a x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i))
          - unitModel (I := I) (M := M) g₀ 2 b x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![Z x, Y x] i)) := by
    intro a b
    rw [show a - b = a + (-1 : ℝ) • b from by rw [neg_one_smul]; abel,
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul]
    rw [add_apply, smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [hsub]
  ring

def palatiniTracedPrincipalZRemainderCross (g₀ gop gcov : SmoothRiemannianMetric I M)
    (S' : SmoothCcTensor g₀ 0 2) (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩)
          W x (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
        - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i)
  + (∑ i : Fin (Module.finrank ℝ E),
    (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
      (tangentSpaceModelContinuousLinearEquiv (I := I) x
        (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov
          (⟨smoothExtensionTangent (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
            smoothExtensionTangent_contMDiff (I := I) x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩)
          W x (V x))) i)

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem palatini_tracedPrincipal_Zslot_cross_eq_combinedTrace
    (g₀ gop gcov : SmoothRiemannianMetric I M) (S' : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (LeviCivita (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ gop)
            (iteratedCovGrad (I := I) g₀ 0 2 2 S')) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
        + palatiniTracedPrincipalZRemainderCross (I := I) (M := M) g₀ gop gcov S' V W x := by
  classical
  rw [← alignedPrincipalEndoCZ_trace_eq (I := I) (M := M) g₀ gop S' V W x]
  rw [← trace_eq_basis_repr_sum (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x)]
  rw [palatiniTracedPrincipalZRemainderCross]
  have hsumeq : ∀ i : Fin (Module.finrank ℝ E),
      (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (inverseMetricSharpFib (I := I) gop x
            (dualToCotangent (I := I)
              (((cotangentCov (LeviCivita (I := I) gop)).toFun
                (fun b => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
          + ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov
                  (⟨smoothExtensionTangent (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                    smoothExtensionTangent_contMDiff (I := I) x
                      ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                        ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W x
                    (tangentSpaceModelContinuousLinearEquiv (I := I) x (V x))
                - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
            + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
                (tangentSpaceModelContinuousLinearEquiv (I := I) x
                  (alignCorrectionVecCrossMetric (I := I) (M := M) g₀ gop gcov
                    (⟨smoothExtensionTangent (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                      smoothExtensionTangent_contMDiff (I := I) x
                        ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                          ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W x (V x))) i) := by
    intro i
    let e := tangentSpaceModelContinuousLinearEquiv (I := I) x
    set ei : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
      ⟨smoothExtensionTangent (I := I) x (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
        smoothExtensionTangent_contMDiff (I := I) x (e.symm ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩ with hei
    have hsplit := g1Principal_splitCcross (I := I) (M := M) g₀ gop gcov ei W x (V x)
    unfold g1PrincipalVecCcross at hsplit
    have hsplitE := congrArg e hsplit
    rw [hsplitE]
    rw [map_add, map_add, Finsupp.add_apply, ← alignedPrincipalEndoCcross_apply]
    rw [show (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov ei W x (e (V x))) i =
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
            (alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i
          + (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
              (alignedPrincipalEndoCrossMetric (I := I) (M := M) g₀ gop gcov ei W x (e (V x))
                - alignedPrincipalEndoZSlot (I := I) (M := M) g₀ gop S' V W x
                  ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)) i from by
      rw [map_sub, Finsupp.sub_apply]
      ring]
    rw [add_assoc]
  rw [Finset.sum_congr rfl fun i _ => hsumeq i]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]

def palatiniTracedPrincipalZDiffRemainder (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (S S' : SmoothCcTensor g₀ 0 2) (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) : ℝ :=
  palatiniTracedPrincipalZRemainder (I := I) (M := M) g₀ g₁ S V W x
    - palatiniTracedPrincipalZRemainderCross (I := I) (M := M) g₀ g₁ g₁' S' V W x

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem palatini_tracedPrincipalDiff_Zslot_eq_combinedTrace
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (V W : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                      (⟨smoothExtensionTangent (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                        smoothExtensionTangent_contMDiff (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i)
      - (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E).repr
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                      (⟨smoothExtensionTangent (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i)),
                        smoothExtensionTangent_contMDiff (I := I) x
                          ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm
                            ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) i))⟩) W b)) x (V x) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x))))) i) =
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2
              (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
        + palatiniTracedPrincipalZDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
            (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')
              V W x := by
  classical
  rw [palatini_tracedPrincipal_Zslot_eq_combinedTrace (I := I) (M := M) g₀ g₁
        (ccTensor02Symm (I := I) (M := M) g₀ T) V W x]
  rw [palatini_tracedPrincipal_Zslot_cross_eq_combinedTrace (I := I) (M := M) g₀ g₁ g₁'
        (ccTensor02Symm (I := I) (M := M) g₀ T') V W x]
  rw [palatiniTracedPrincipalZDiffRemainder]
  rw [ccTensor02Symm_sub (I := I) (M := M) g₀ T T']
  rw [iteratedCovGrad_sub (I := I) g₀ 0 2 2
        (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')]
  have hoperatorFieldApplication_sub : operatorFieldApply (I := I) (M := M) g₀ 4 2
    (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
        (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          - iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) =
      operatorFieldApply (I := I) (M := M) g₀ 4 2
        (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T))
        - operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) := by
    rw [show (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          - iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')) =
        iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T)
          + (-1 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ T')
            from by
      rw [neg_one_smul]; abel]
    rw [operatorFieldApplication_add_right, operatorFieldApplication_smul_right, neg_one_smul]
    abel
  rw [hoperatorFieldApplication_sub]
  have hsub : ∀ (a b : SmoothCcTensor g₀ 0 2),
      unitModel (I := I) (M := M) g₀ 2 (a - b) x
          (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i)) =
        unitModel (I := I) (M := M) g₀ 2 a x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i))
          - unitModel (I := I) (M := M) g₀ 2 b x
            (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (![V x, W x] i)) := by
    intro a b
    rw [show a - b = a + (-1 : ℝ) • b from by rw [neg_one_smul]; abel,
        DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul]
    rw [add_apply, smul_apply]
    simp only [smul_eq_mul]
    ring
  rw [hsub]
  ring

end InnerProductSpaceModel

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

namespace DifferentialGeometry.Analysis.Spectral

export DifferentialGeometry.Analysis.Parabolic.TensorSpectral (ccTensor02Symm_eq_self)

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/SymmetrizedReindexedCoefficient.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Algebra/CoefficientReindexing.lean ======
section


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff

namespace DifferentialGeometry.Analysis.Parabolic.TensorSpectral

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Spectral (operatorFieldApply operatorFieldApplication_toSection)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def reindexCoefficientInputSlotsFiber (r s : ℕ) (σ' : Equiv.Perm (Fin r)) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x) :
    Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x :=
  A.comp
    ((tensor0SSpaceContinuousLinearEquiv (I := I) r
      x).symm.toContinuousLinearMap.comp
      (((ContinuousMultilinearMap.domDomCongrₗᵢ ℝ E ℝ
            σ').toContinuousLinearEquiv.toContinuousLinearMap).comp
        (tensor0SSpaceContinuousLinearEquiv (I := I) r x).toContinuousLinearMap))

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem reindexCoefficientInputSlotsFiber_apply (r s : ℕ) (σ' : Equiv.Perm (Fin r)) (x : M)
    (A : Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x)
    (D : Tensor0SSpace r I x) :
    reindexCoefficientInputSlotsFiber (I := I) r s σ' x A D =
      A (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr σ'
            (Tensor0SSpace.toModel D))) := by
  rw [reindexCoefficientInputSlotsFiber, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply]
  congr 1

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem reindexCoefficientInputSlotsFiber_contMDiff (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g₀ r s) (σ' : Equiv.Perm (Fin r)) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r s ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r s ℝ E)
        (E := fun z : M => TensorRSSpace r s I z) x
        (reindexCoefficientInputSlotsFiber (I := I) r s σ' x
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from
            R.toSection x))) := by
  classical
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SModel r ℝ E) (V₁ := fun x : M => Tensor0SSpace r I x)
    (F₂ := Tensor0SModel s ℝ E) (V₂ := fun x : M => Tensor0SSpace s I x)
    (φ := fun x => reindexCoefficientInputSlotsFiber (I := I) r s σ' x
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from R.toSection x))
  intro Y
  have hYσ : ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel r ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SModel r ℝ E)
        (E := fun z : M => Tensor0SSpace r I z) x
        (Tensor0SSpace.ofModel
          (ContinuousMultilinearMap.domDomCongr σ'
            (Tensor0SSpace.toModel (Y x))))) := by
    refine (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => (Tensor0SSpace.ofModel (𝕜 := ℝ) (I := I) (x := x)
          (ContinuousMultilinearMap.domDomCongr σ'
            (Tensor0SSpace.toModel (Y x))) : Tensor0SSpace r I x))).mpr ?_
    have hYcoord := (contMDiff_multilinearSection_iff_coord (𝕜 := ℝ) (F := E)
      (E := (TangentSpace I : M → Type _)) (IB := I) (n := (∞ : WithTop ℕ∞)) (Module.finBasis ℝ E)
      (fun x => Y x)).mp Y.contMDiff
    intro τ x₀
    refine (hYcoord (τ ∘ σ') x₀).congr_of_eventuallyEq ?_
    filter_upwards [Filter.univ_mem] with x _
    rw [continuousMultilinearMap_basis_repr, continuousMultilinearMap_basis_repr]
    change (ContinuousMultilinearMap.domDomCongr σ'
        (Tensor0SSpace.toModel (Y x)))
        (fun j => tangentSpaceModelContinuousLinearEquiv (I := I) x
          ((Bundle.Trivialization.symmL ℝ (trivializationAt E (TangentSpace I) x₀) x)
            ((Module.finBasis ℝ E) (τ j)))) = _
    rw [ContinuousMultilinearMap.domDomCongr_apply]
    rfl
  have hRY := ContMDiff.clm_bundle_apply (b := id) R.toSection.contMDiff hYσ
  refine hRY.congr (fun x => ?_)
  exact congrArg (fun t => TotalSpace.mk' (Tensor0SModel s ℝ E)
    (E := fun z : M => Tensor0SSpace s I z) x t)
    (reindexCoefficientInputSlotsFiber_apply (I := I) r s σ' x
      (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from R.toSection x) (Y x)).symm

noncomputable def reindexCoefficientInputSlots (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g₀ r s) (σ' : Equiv.Perm (Fin r)) :
    SmoothCcTensor g₀ r s where
  toSection :=
    { toFun := fun x : M =>
        (show TensorRSSpace r s I x from
          reindexCoefficientInputSlotsFiber (I := I) r s σ' x
            (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from R.toSection x))
      contMDiff_toFun := reindexCoefficientInputSlotsFiber_contMDiff (I := I) (M := M) g₀ r s R σ' }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
@[simp] theorem reindexCoefficientInputSlots_toSection (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g₀ r s) (σ' : Equiv.Perm (Fin r)) (x : M) :
    (reindexCoefficientInputSlots (I := I) (M := M) g₀ r s R σ').toSection x =
      (show TensorRSSpace r s I x from
        reindexCoefficientInputSlotsFiber (I := I) r s σ' x
          (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from R.toSection x)) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem unitModel_operatorFieldApply_reindexCoefficientInputSlots
    (g₀ : SmoothRiemannianMetric I M) (r s : ℕ)
    (R : SmoothCcTensor g₀ r s) (σ' : Equiv.Perm (Fin r))
    (W W' : SmoothCcTensor g₀ 0 r)
    (hWW' : ∀ x : M, unitModel (I := I) (M := M) g₀ r W' x =
      ContinuousMultilinearMap.domDomCongr σ' (unitModel (I := I) (M := M) g₀ r W x))
    (x : M) :
    unitModel (I := I) (M := M) g₀ s
        (operatorFieldApply (I := I) (M := M) g₀ r s
          (reindexCoefficientInputSlots (I := I) (M := M) g₀ r s R σ') W) x =
      unitModel (I := I) (M := M) g₀ s
        (operatorFieldApply (I := I) (M := M) g₀ r s R W') x := by
  rw [unitModel, unitModel, operatorFieldApplication_toSection,
    operatorFieldApplication_toSection, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, reindexCoefficientInputSlots_toSection]
  rw [reindexCoefficientInputSlotsFiber_apply (I := I) r s σ' x
    (show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace s I x from R.toSection x)
    ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
      W.toSection x) (unitTensor (I := I) (M := M) x))]
  have hWu : Tensor0SSpace.toModel
      ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
        W.toSection x) (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g₀ r W x := rfl
  have hW'u :
      (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
        W'.toSection x) (unitTensor (I := I) (M := M) x) =
      Tensor0SSpace.ofModel (unitModel (I := I) (M := M) g₀ r W' x) := by
    rw [show unitModel (I := I) (M := M) g₀ r W' x =
        Tensor0SSpace.toModel
          ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace r I x from
            W'.toSection x) (unitTensor (I := I) (M := M) x)) from rfl,
      Tensor0SSpace.ofModel_toModel]
  rw [hWu, ← hWW' x, hW'u]

end DifferentialGeometry.Analysis.Parabolic.TensorSpectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Algebra/CoefficientReindexing.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/ReindexingTermDecomposition.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator


noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators Matrix

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2

open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.Analysis.Sobolev
    DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.Analysis.Spectral.DeTurck

section NormedSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
private theorem iteratedCovGrad_smul (g : SmoothRiemannianMetric I M) (r s j : ℕ)
    (c : ℝ) (w : SmoothCcTensor g r s) :
    iteratedCovGrad (I := I) g r s j (c • w) = c • iteratedCovGrad (I := I) g r s j w := by
  induction j with
  | zero => simp only [iteratedCovGrad_zero]
  | succ j ih =>
    rw [iteratedCovGrad_succ, iteratedCovGrad_succ, ih, covGrad_smul]


omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem iteratedCovGrad_ccTensor02Symm_eq (g₀ : SmoothRiemannianMetric I M)
    (T : SmoothCcTensor g₀ 0 2) (k : ℕ) :
    iteratedCovGrad (I := I) g₀ 0 2 k (ccTensor02Symm (I := I) (M := M) g₀ T) =
      (1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 k T +
        (1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 k
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) T) := by
  rw [ccTensor02Symm, iteratedCovGrad_smul, iteratedCovGrad_add, smul_add]

end NormedSpaceModel

section InnerProductSpaceModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem symmAbsorbedPrincipalCoeff_operatorFieldApplication_eq
    (g₀ : SmoothRiemannianMetric I M) (S : SmoothCcTensor g₀ 0 2)
    (R₂ : SmoothCcTensor g₀ 4 2) :
    ∃ R₂' : SmoothCcTensor g₀ 4 2, ∀ (x : M) (v : Fin 2 → E),
      unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂'
            (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v =
        unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ S))) x v := by
  classical
  obtain ⟨σ', hσ'⟩ := exists_iteratedCovGrad_unitModel_domDomCongrSection (I := I) (M := M) g₀
    (Equiv.swap (0 : Fin 2) 1) S 2
  refine ⟨(1 / 2 : ℝ) • R₂ + (1 / 2 : ℝ) • reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 R₂ σ', fun x v => ?_⟩
  have hsymm : iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ S) =
      (1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 2 S +
        (1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S) := by
    rw [ccTensor02Symm, iteratedCovGrad_smul, iteratedCovGrad_add, smul_add]
  set uR : ℝ := unitModel (I := I) (M := M) g₀ 2
    (operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂ (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v with
      huR
  set uRein : ℝ := unitModel (I := I) (M := M) g₀ 2
    (operatorFieldApply (I := I) (M := M) g₀ 4 2 (reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 R₂ σ')
      (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v with huRein
  have hLHS : unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ 4 2
        ((1 / 2 : ℝ) • R₂ + (1 / 2 : ℝ) • reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 R₂ σ')
        (iteratedCovGrad (I := I) g₀ 0 2 2 S)) x v =
      (1 / 2 : ℝ) * uR + (1 / 2 : ℝ) * uRein := by
    rw [operatorFieldApplication_add_left, operatorFieldApplication_smul_left, operatorFieldApplication_smul_left, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, add_apply,
      smul_apply, smul_apply]
    rw [huR, huRein]
    simp only [smul_eq_mul]
  have hSwap : unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂
        (iteratedCovGrad (I := I) g₀ 0 2 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S))) x v = uRein := by
    rw [huRein]
    exact congrFun (congrArg _
      (unitModel_operatorFieldApply_reindexCoefficientInputSlots (I := I) (M := M) g₀ 4 2 R₂ σ'
        (iteratedCovGrad (I := I) g₀ 0 2 2 S)
        (iteratedCovGrad (I := I) g₀ 0 2 2
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S))
        hσ' x).symm) v
  have hRHS : unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂
        (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ S))) x v =
      (1 / 2 : ℝ) * uR + (1 / 2 : ℝ) * uRein := by
    rw [hsymm, operatorFieldApplication_add_right, operatorFieldApplication_smul_right, operatorFieldApplication_smul_right, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, add_apply,
      smul_apply, smul_apply]
    rw [huR, hSwap]
    simp only [smul_eq_mul]
  rw [hLHS, hRHS]

end InnerProductSpaceModel

section NormedSpaceReindexingModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem reindexCoefficientInputSlots_operatorFieldApplication_eq (g₀ : SmoothRiemannianMetric I M) (r : ℕ)
    (R : SmoothCcTensor g₀ r 2) (σ' : Equiv.Perm (Fin r))
    (W W' : SmoothCcTensor g₀ 0 r)
    (hWW' : ∀ x : M, unitModel (I := I) (M := M) g₀ r W' x =
      ContinuousMultilinearMap.domDomCongr σ' (unitModel (I := I) (M := M) g₀ r W x))
    (x : M) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ r 2 (reindexCoefficientInputSlots (I := I) (M := M) g₀ r 2 R σ')
          W) x =
      unitModel (I := I) (M := M) g₀ 2 (operatorFieldApply (I := I) (M := M) g₀ r 2 R W') x := by
  rw [unitModel, unitModel, operatorFieldApplication_toSection, operatorFieldApplication_toSection,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
  rw [reindexCoefficientInputSlots_toSection]
  rw [reindexCoefficientInputSlotsFiber_apply (I := I) r 2 σ' x
    (show Tensor0SBundle.Tensor0SSpace r I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
      R.toSection x)
    ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace r I x from
      W.toSection x) (unitTensor (I := I) (M := M) x))]
  have hWu : Tensor0SBundle.Tensor0SSpace.toModel
      ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace r I x from
        W.toSection x) (unitTensor (I := I) (M := M) x)) =
      unitModel (I := I) (M := M) g₀ r W x := rfl
  have hW'u : (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace r I x from
        W'.toSection x) (unitTensor (I := I) (M := M) x) =
      Tensor0SBundle.Tensor0SSpace.ofModel (unitModel (I := I) (M := M) g₀ r W' x) := by
    rw [show unitModel (I := I) (M := M) g₀ r W' x =
        Tensor0SBundle.Tensor0SSpace.toModel
          ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace r I x from
            W'.toSection x) (unitTensor (I := I) (M := M) x)) from rfl,
      Tensor0SBundle.Tensor0SSpace.ofModel_toModel]
  rw [hWu, ← hWW' x, hW'u]

end NormedSpaceReindexingModel

section NormedSpaceTensorCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifference_endpoint_cocycle (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (x : M)
    (w v : TangentSpace I x) :
    PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v
        - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x w v =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₁' x w v := by
  classical
  obtain ⟨σ, hσx⟩ := ContMDiffSection.exists_eq_at (I := I) (n := (⊤ : ℕ∞))
    (F := E) (V := (TangentSpace I : M → Type _)) x w
  have hσ : MDiffAt (T% fun y => σ y) x := σ.mdifferentiableAt
  have e₁ := PDE.DeTurck.connectionDifference_apply (I := I) g₁ g₁' (σ := fun y => σ y) hσ v
  have e₂ := PDE.DeTurck.connectionDifference_apply (I := I) g₁ g₀ (σ := fun y => σ y) hσ v
  have e₃ := PDE.DeTurck.connectionDifference_apply (I := I) g₁' g₀ (σ := fun y => σ y) hσ v
  rw [hσx] at e₁ e₂ e₃
  rw [e₁, e₂, e₃]
  abel

noncomputable def symmAbsorbedCoeff (g₀ : SmoothRiemannianMetric I M) (i : ℕ)
    (R : SmoothCcTensor g₀ (2 + i) 2)
    (σ' : Equiv.Perm (Fin (2 + i))) : SmoothCcTensor g₀ (2 + i) 2 :=
  (1 / 2 : ℝ) • R + (1 / 2 : ℝ) • reindexCoefficientInputSlots (I := I) (M := M) g₀ (2 + i) 2 R σ'


omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem symmAbsorbedCoeff_operatorFieldApplication_eq (g₀ : SmoothRiemannianMetric I M) (i : ℕ)
    (S : SmoothCcTensor g₀ 0 2) (R : SmoothCcTensor g₀ (2 + i) 2)
    (σ' : Equiv.Perm (Fin (2 + i)))
    (hσ' : ∀ x : M, unitModel (I := I) (M := M) g₀ (2 + i)
        (iteratedCovGrad (I := I) g₀ 0 2 i
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S)) x =
      ContinuousMultilinearMap.domDomCongr σ'
        (unitModel (I := I) (M := M) g₀ (2 + i)
          (iteratedCovGrad (I := I) g₀ 0 2 i S) x))
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ (2 + i) 2
          (symmAbsorbedCoeff (I := I) (M := M) g₀ i R σ')
          (iteratedCovGrad (I := I) g₀ 0 2 i S)) x v =
      unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ (2 + i) 2 R
          (iteratedCovGrad (I := I) g₀ 0 2 i (ccTensor02Symm (I := I) (M := M) g₀ S))) x v := by
  classical
  have hsymm : iteratedCovGrad (I := I) g₀ 0 2 i (ccTensor02Symm (I := I) (M := M) g₀ S) =
      (1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 i S +
        (1 / 2 : ℝ) • iteratedCovGrad (I := I) g₀ 0 2 i
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S) := by
    rw [ccTensor02Symm, iteratedCovGrad_smul, iteratedCovGrad_add, smul_add]
  set uR : ℝ := unitModel (I := I) (M := M) g₀ 2
    (operatorFieldApply (I := I) (M := M) g₀ (2 + i) 2 R (iteratedCovGrad (I := I) g₀ 0 2 i S)) x v
      with huR
  set uRein : ℝ := unitModel (I := I) (M := M) g₀ 2
    (operatorFieldApply (I := I) (M := M) g₀ (2 + i) 2
      (reindexCoefficientInputSlots (I := I) (M := M) g₀ (2 + i) 2 R σ')
      (iteratedCovGrad (I := I) g₀ 0 2 i S)) x v with huRein
  have hLHS : unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ (2 + i) 2
        ((1 / 2 : ℝ) • R + (1 / 2 : ℝ) • reindexCoefficientInputSlots (I := I) (M := M) g₀ (2 + i) 2 R σ')
        (iteratedCovGrad (I := I) g₀ 0 2 i S)) x v =
      (1 / 2 : ℝ) * uR + (1 / 2 : ℝ) * uRein := by
    rw [operatorFieldApplication_add_left, operatorFieldApplication_smul_left,
      operatorFieldApplication_smul_left,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, add_apply,
      smul_apply, smul_apply]
    rw [huR, huRein]
    simp only [smul_eq_mul]
  have hSwap : unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ (2 + i) 2 R
        (iteratedCovGrad (I := I) g₀ 0 2 i
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S))) x v = uRein := by
    rw [huRein]
    exact congrFun (congrArg _
      (reindexCoefficientInputSlots_operatorFieldApplication_eq (I := I) (M := M) g₀ (2 + i) R σ'
        (iteratedCovGrad (I := I) g₀ 0 2 i S)
        (iteratedCovGrad (I := I) g₀ 0 2 i
          (domDomCongrSection (I := I) g₀ (Equiv.swap (0 : Fin 2) 1) S))
        hσ' x).symm) v
  have hRHS : unitModel (I := I) (M := M) g₀ 2
      (operatorFieldApply (I := I) (M := M) g₀ (2 + i) 2 R
        (iteratedCovGrad (I := I) g₀ 0 2 i (ccTensor02Symm (I := I) (M := M) g₀ S))) x v =
      (1 / 2 : ℝ) * uR + (1 / 2 : ℝ) * uRein := by
    rw [hsymm, operatorFieldApplication_add_right, operatorFieldApplication_smul_right, operatorFieldApplication_smul_right, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add,
      DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul, add_apply,
      smul_apply, smul_apply]
    rw [huR, hSwap]
    simp only [smul_eq_mul]
  rw [symmAbsorbedCoeff, hLHS, hRHS]

end NormedSpaceTensorCoefficients

section InnerProductSpaceTensorCoefficients

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem inverseMetricSharpFib_sub_inner_g1
    (g₁ g₁' : SmoothRiemannianMetric I M) (x : M)
    (α : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    g₁.inner x
        (inverseMetricSharpFib (I := I) g₁ x α
          - inverseMetricSharpFib (I := I) g₁' x α) w =
      cotangentToDualLinear (I := I) (x := x) α w
        - g₁.inner x (inverseMetricSharpFib (I := I) g₁' x α) w := by
  rw [map_sub, sub_apply,
      inverseMetricSharpFib_inner (I := I) g₁ x α w]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
theorem inverseMetricSharpFib_sub_inner_g1_realize
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (hg₁' : ∀ (b : M) (u w : TangentSpace I b),
      g₁'.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T' b u w)
    (x : M) (α : Tensor0SSpace 1 I x) (w : TangentSpace I x) :
    g₁.inner x
        (inverseMetricSharpFib (I := I) g₁ x α
          - inverseMetricSharpFib (I := I) g₁' x α) w =
      - ccTensorBilinSymm (I := I) g₀ (T - T') x
          (inverseMetricSharpFib (I := I) g₁' x α) w := by
  rw [inverseMetricSharpFib_sub_inner_g1 (I := I) g₁ g₁' x α w]
  rw [← inverseMetricSharpFib_inner (I := I) g₁' x α w]
  set u : TangentSpace I x := inverseMetricSharpFib (I := I) g₁' x α with hu
  rw [hg₁' x u w, hg₁ x u w]
  have hbsub : ∀ (a c : TangentSpace I x),
      smoothCcTensorBilinForm (I := I) g₀ (T - T') x a c =
        smoothCcTensorBilinForm (I := I) g₀ T x a c - smoothCcTensorBilinForm (I := I) g₀ T' x a
          c := by
    intro a c
    rw [show T - T' = T + (-1 : ℝ) • T' from by rw [neg_one_smul]; abel,
      ccTensorBilin_add (I := I) (M := M) g₀ T ((-1 : ℝ) • T') x a c,
      ccTensorBilin_smul (I := I) (M := M) g₀ (-1 : ℝ) T' x a c]
    ring
  have hsub : ccTensorBilinSymm (I := I) g₀ (T - T') x u w =
      ccTensorBilinSymm (I := I) g₀ T x u w - ccTensorBilinSymm (I := I) g₀ T' x u w := by
    rw [ccTensorBilinSymm_apply, ccTensorBilinSymm_apply, ccTensorBilinSymm_apply,
      hbsub u w, hbsub w u]
    ring
  rw [hsub]; ring


omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem cotangentCov_leviCivita_diff_endpoint
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    {θ : Π b : M, TangentSpace I b →L[ℝ] ℝ} {x : M}
    (hθ : MDiffAtCotangent (I := I) θ x)
    (v w : TangentSpace I x) :
    ((cotangentCov (LeviCivita (I := I) g₁)).toFun θ x v) w -
        ((cotangentCov (LeviCivita (I := I) g₁')).toFun θ x v) w =
      -θ x (PDE.DeTurck.connectionDifference (I := I) g₁ g₁' x w v) := by
  have h1 := cotangentCov_leviCivita_diff (I := I) (M := M) g₀ g₁ hθ v w
  have h1' := cotangentCov_leviCivita_diff (I := I) (M := M) g₀ g₁' hθ v w
  have hcocycle : PDE.DeTurck.connectionDifference (I := I) g₁ g₁' x w v =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x w v
        - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x w v := by
    classical
    set Y : Π b : M, TangentSpace I b := smoothExtensionTangent (I := I) x w with hYdef
    have hY := smoothExtensionTangent_mdiff (I := I) x w x
    have hYx : Y x = w := smoothExtensionTangent_eq (I := I) x w
    have e1 := PDE.DeTurck.connectionDifference_apply (I := I) g₁ g₁' (σ := Y) hY v
    have e2 := PDE.DeTurck.connectionDifference_apply (I := I) g₁ g₀ (σ := Y) hY v
    have e3 := PDE.DeTurck.connectionDifference_apply (I := I) g₁' g₀ (σ := Y) hY v
    rw [hYx] at e1 e2 e3
    rw [e1, e2, e3]; abel
  rw [hcocycle, map_sub]
  linarith [h1, h1']


omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [T2Space M] [SigmaCompactSpace M] in
theorem oTerm_split (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (dir : TangentSpace I x) :
    inverseMetricSharpFib (I := I) g₁ x
          (dualToCotangent (I := I)
            ((cotangentCov (LeviCivita (I := I) g₁)).toFun
              (fun b : M => cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x dir))
        - inverseMetricSharpFib (I := I) g₁' x
            (dualToCotangent (I := I)
              ((cotangentCov (LeviCivita (I := I) g₁')).toFun
                (fun b : M => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x dir)) =
      (inverseMetricSharpFib (I := I) g₁ x
            (dualToCotangent (I := I)
              ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                (fun b : M => cotangentToCLM (I := I)
                  (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x dir))
          - inverseMetricSharpFib (I := I) g₁' x
              (dualToCotangent (I := I)
                ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b : M => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x dir)))
        + inverseMetricSharpFib (I := I) g₁' x
            (dualToCotangent (I := I)
                ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b : M => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x dir)
              - dualToCotangent (I := I)
                  ((cotangentCov (LeviCivita (I := I) g₁')).toFun
                    (fun b : M => cotangentToCLM (I := I)
                      (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x dir)) := by
  rw [map_sub]
  abel


omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem oTerm_leg_eq_connectionDifference (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (Z Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (dir : TangentSpace I x) :
    dualToCotangent (I := I)
          ((cotangentCov (LeviCivita (I := I) g₁)).toFun
            (fun b : M => cotangentToCLM (I := I)
              (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x dir)
        - dualToCotangent (I := I)
            ((cotangentCov (LeviCivita (I := I) g₁')).toFun
              (fun b : M => cotangentToCLM (I := I)
                (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y b)) x dir) =
      dualToCotangent (I := I)
        (-((cotangentToCLM (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Z Y x)).comp
            ((PDE.DeTurck.connectionDifference (I := I) g₁ g₁' x).flip dir)).toLinearMap) := by
  have hθ := koszulCovGradCovecCLM_mdiffAtCotangent (I := I) (M := M) g₀ g₁' Z Y x
  rw [← dualToCotangent_subC]
  congr 1
  ext w
  have hbridge := cotangentCov_leviCivita_diff_endpoint (I := I) (M := M) g₀ g₁ g₁' hθ dir w
  rw [LinearMap.sub_apply]
  simp only [LinearMap.neg_apply, ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.flip_apply, ContinuousLinearMap.coe_coe]
  exact hbridge


omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem connectionDifference_bilinear_diff_split (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (x : M)
    (a a' dir : TangentSpace I x) :
    PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x a dir
        - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x a' dir =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (a - a') dir
        + PDE.DeTurck.connectionDifference (I := I) g₁ g₁' x a' dir := by
  rw [← connectionDifference_endpoint_cocycle (I := I) g₀ g₁ g₁' x a' dir]
  rw [map_sub, sub_apply]
  abel


omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem quadTerm_split (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (x : M)
    (q q' dir : TangentSpace I x) :
    PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x q dir
        - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x q' dir =
      PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x (q - q') dir
        + PDE.DeTurck.connectionDifference (I := I) g₁ g₁' x q' dir := by
  rw [← connectionDifference_endpoint_cocycle (I := I) g₀ g₁ g₁' x q' dir]
  rw [map_sub, sub_apply]
  abel


omit [NeZero (Module.finrank ℝ E)] [SigmaCompactSpace M] in
theorem combinedLowerTerm_extension_free
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (T T' : SmoothCcTensor g₀ 0 2)
    (hg₁ : ∀ (b : M) (u w : TangentSpace I b),
      g₁.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T b u w)
    (hg₁' : ∀ (b : M) (u w : TangentSpace I b),
      g₁'.inner b u w = g₀.inner b u w + ccTensorBilinSymm (I := I) g₀ T' b u w) :
    ∃ R₂' : SmoothCcTensor g₀ 4 2,
      ∀ (x : M) (v : Fin 2 → TangentSpace I x),
      (
        ((∑ i : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
              (inverseMetricSharpFib (I := I) g₁ x
                  (dualToCotangent (I := I)
                    ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                      (fun b : M => cotangentToCLM (I := I)
                        (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                          (⟨smoothExtensionTangent (I := I) x (v 0),
                            smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                          (⟨smoothExtensionTangent (I := I) x (v 1),
                            smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) b)) x
                        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)))
                - inverseMetricSharpFib (I := I) g₁' x
                    (dualToCotangent (I := I)
                      ((cotangentCov (LeviCivita (I := I) g₁')).toFun
                        (fun b : M => cotangentToCLM (I := I)
                          (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                            (⟨smoothExtensionTangent (I := I) x (v 0),
                              smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                            (⟨smoothExtensionTangent (I := I) x (v 1),
                              smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) b)) x
                          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)))) i)
          - (∑ i : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
              (inverseMetricSharpFib (I := I) g₁ x
                  (dualToCotangent (I := I)
                    ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                      (fun b : M => cotangentToCLM (I := I)
                        (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                          (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                            smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩)
                          (⟨smoothExtensionTangent (I := I) x (v 1),
                            smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) b)) x (v 0)))
                - inverseMetricSharpFib (I := I) g₁' x
                    (dualToCotangent (I := I)
                      ((cotangentCov (LeviCivita (I := I) g₁')).toFun
                        (fun b : M => cotangentToCLM (I := I)
                          (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                            (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                              smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩)
                            (⟨smoothExtensionTangent (I := I) x (v 1),
                              smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) b)) x (v 0)))) i))
          ) + (
        (∑ i : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
                (-(PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                        (inverseMetricSharpFib (I := I) g₁ x
                          (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                            (⟨smoothExtensionTangent (I := I) x (v 0),
                              smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                            (⟨smoothExtensionTangent (I := I) x (v 1),
                              smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x))
                          (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                      - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                          (inverseMetricSharpFib (I := I) g₁' x
                            (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                              (⟨smoothExtensionTangent (I := I) x (v 0),
                                smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                              (⟨smoothExtensionTangent (I := I) x (v 1),
                                smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x))
                            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
                  - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                        (smoothExtensionTangent (I := I) x (v 1) x)
                        ((LeviCivita (I := I) g₀).toFun
                          (fun b => smoothExtensionTangent (I := I) x (v 0) b) x
                            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
                      - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                          (smoothExtensionTangent (I := I) x (v 1) x)
                          ((LeviCivita (I := I) g₀).toFun
                            (fun b => smoothExtensionTangent (I := I) x (v 0) b) x
                              (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)))
                  - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                        ((LeviCivita (I := I) g₀).toFun
                          (fun b => smoothExtensionTangent (I := I) x (v 1) b) x
                            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
                        (smoothExtensionTangent (I := I) x (v 0) x)
                      - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                          ((LeviCivita (I := I) g₀).toFun
                            (fun b => smoothExtensionTangent (I := I) x (v 1) b) x
                              (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
                          (smoothExtensionTangent (I := I) x (v 0) x))) i)
            - (∑ i : Fin (Module.finrank ℝ E),
              (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
                (-(PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                        (inverseMetricSharpFib (I := I) g₁ x
                          (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                            (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                              smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩)
                            (⟨smoothExtensionTangent (I := I) x (v 1),
                              smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x))
                          (smoothExtensionTangent (I := I) x (v 0) x)
                      - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                          (inverseMetricSharpFib (I := I) g₁' x
                            (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                              (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                                smoothExtensionTangent_contMDiff (I := I) x
                                  (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩)
                              (⟨smoothExtensionTangent (I := I) x (v 1),
                                smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x))
                            (smoothExtensionTangent (I := I) x (v 0) x))
                  - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                        (smoothExtensionTangent (I := I) x (v 1) x)
                        ((LeviCivita (I := I) g₀).toFun
                          (fun b => smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) b) x
                            (smoothExtensionTangent (I := I) x (v 0) x))
                      - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                          (smoothExtensionTangent (I := I) x (v 1) x)
                          ((LeviCivita (I := I) g₀).toFun
                            (fun b => smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) b) x
                              (smoothExtensionTangent (I := I) x (v 0) x)))
                  - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                        ((LeviCivita (I := I) g₀).toFun
                          (fun b => smoothExtensionTangent (I := I) x (v 1) b) x
                            (smoothExtensionTangent (I := I) x (v 0) x))
                        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                      - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                          ((LeviCivita (I := I) g₀).toFun
                            (fun b => smoothExtensionTangent (I := I) x (v 1) b) x
                              (smoothExtensionTangent (I := I) x (v 0) x))
                          (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))) i)
          ) + (
        ((∑ i : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
              (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁)
                    (smoothExtensionTangent (I := I) x (v 0))
                    (smoothExtensionTangent (I := I) x (v 1)) x)
                  (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁)
                    (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                    (smoothExtensionTangent (I := I) x (v 1)) x)
                  (smoothExtensionTangent (I := I) x (v 0) x)) i)
          - (∑ i : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
              (PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                  (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁')
                    (smoothExtensionTangent (I := I) x (v 0))
                    (smoothExtensionTangent (I := I) x (v 1)) x)
                  (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                  (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁')
                    (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                    (smoothExtensionTangent (I := I) x (v 1)) x)
                  (smoothExtensionTangent (I := I) x (v 0) x)) i))
        + (palatiniTracedPrincipalDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
              (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')
              (⟨smoothExtensionTangent (I := I) x (v 0),
                smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
              (⟨smoothExtensionTangent (I := I) x (v 1),
                smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x
            - palatiniTracedPrincipalZDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
                (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')
                (⟨smoothExtensionTangent (I := I) x (v 0),
                  smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                (⟨smoothExtensionTangent (I := I) x (v 1),
                  smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x)) =
        ricciTensor (I := I) g₁ x (v 0) (v 1) - ricciTensor (I := I) g₁' x (v 0) (v 1)
          - unitModel (I := I) (M := M) g₀ 2
              (operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂'
                (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x
              (fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)) := by
  classical
  obtain ⟨R₂', hR₂'⟩ := symmAbsorbedPrincipalCoeff_operatorFieldApplication_eq (I := I) (M := M) g₀ (T - T')
    (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
      - ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
  refine ⟨R₂', fun x v => ?_⟩
  set Zv : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (v 0), smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩
    with hZv
  set Yw : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (v 1), smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩
    with hYw
  have hZvx : Zv x = v 0 := smoothExtensionTangent_eq (I := I) x (v 0)
  have hYwx : Yw x = v 1 := smoothExtensionTangent_eq (I := I) x (v 1)
  have hcons : (![v 0, v 1] : Fin 2 → TangentSpace I x) = v := by
    funext k; fin_cases k <;> rfl
  have htel : ricciTensor (I := I) g₁ x (v 0) (v 1) - ricciTensor (I := I) g₁' x (v 0) (v 1) =
      (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
          ((covDerivConnectionDifference (I := I) g₀ g₁
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x (v 0))
                (smoothExtensionTangent (I := I) x (v 1)) x
              - covDerivConnectionDifference (I := I) g₀ g₁
                (smoothExtensionTangent (I := I) x (v 0))
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x (v 1)) x)
            + (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁)
                    (smoothExtensionTangent (I := I) x (v 0))
                    (smoothExtensionTangent (I := I) x (v 1)) x)
                  (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                  (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁)
                    (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                    (smoothExtensionTangent (I := I) x (v 1)) x)
                  (smoothExtensionTangent (I := I) x (v 0) x))) i)
        - (∑ i : Fin (Module.finrank ℝ E),
        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
          ((covDerivConnectionDifference (I := I) g₀ g₁'
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x (v 0))
                (smoothExtensionTangent (I := I) x (v 1)) x
              - covDerivConnectionDifference (I := I) g₀ g₁'
                (smoothExtensionTangent (I := I) x (v 0))
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                (smoothExtensionTangent (I := I) x (v 1)) x)
            + (PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                  (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁')
                    (smoothExtensionTangent (I := I) x (v 0))
                    (smoothExtensionTangent (I := I) x (v 1)) x)
                  (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                  (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁')
                    (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                    (smoothExtensionTangent (I := I) x (v 1)) x)
                  (smoothExtensionTangent (I := I) x (v 0) x))) i) := by
    have h₁ := ricciTensor_sub_eq_connectionDifference_palatini (I := I) g₀ g₁ x (v 0) (v 1)
    have h₁' := ricciTensor_sub_eq_connectionDifference_palatini (I := I) g₀ g₁' x (v 0) (v 1)
    rw [show ricciTensor (I := I) g₁ x (v 0) (v 1) - ricciTensor (I := I) g₁' x (v 0) (v 1) =
        (ricciTensor (I := I) g₁ x (v 0) (v 1) - ricciTensor (I := I) g₀ x (v 0) (v 1))
          - (ricciTensor (I := I) g₁' x (v 0) (v 1) - ricciTensor (I := I) g₀ x (v 0) (v 1)) from by
      ring]
    rw [h₁, h₁']
  have hgradX : ∀ i : Fin (Module.finrank ℝ E),
      covDerivConnectionDifference (I := I) g₀ g₁ (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
            (smoothExtensionTangent (I := I) x (v 0)) (smoothExtensionTangent (I := I) x (v 1)) x =
      _ + covDerivConnectionDifference (I := I) g₀ g₁'
            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
            (smoothExtensionTangent (I := I) x (v 0)) (smoothExtensionTangent (I := I) x (v 1)) x :=
    fun i => eq_add_of_sub_eq
      (covDerivConnectionDifference_diff_endpoint_graded (I := I) (M := M) g₀ g₁ g₁'
        ⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
          smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩ Yw Zv x)
  have hgradZ : ∀ i : Fin (Module.finrank ℝ E),
      covDerivConnectionDifference (I := I) g₀ g₁ (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
            (smoothExtensionTangent (I := I) x (v 1)) x =
      _ + covDerivConnectionDifference (I := I) g₀ g₁' (smoothExtensionTangent (I := I) x (v 0))
            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
            (smoothExtensionTangent (I := I) x (v 1)) x :=
    fun i => eq_add_of_sub_eq
      (covDerivConnectionDifference_diff_endpoint_graded (I := I) (M := M) g₀ g₁ g₁' Zv Yw
        ⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
          smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩ x)
  have hregroup :
      ricciTensor (I := I) g₁ x (v 0) (v 1) - ricciTensor (I := I) g₁' x (v 0) (v 1) =
      (
      ((∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
                (dualToCotangent (I := I)
                  ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                    (fun b : M => cotangentToCLM (I := I)
                      (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                        (⟨smoothExtensionTangent (I := I) x (v 0),
                          smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                        (⟨smoothExtensionTangent (I := I) x (v 1),
                          smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) b)) x
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)))
              - inverseMetricSharpFib (I := I) g₁' x
                  (dualToCotangent (I := I)
                    ((cotangentCov (LeviCivita (I := I) g₁')).toFun
                      (fun b : M => cotangentToCLM (I := I)
                        (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                          (⟨smoothExtensionTangent (I := I) x (v 0),
                            smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                          (⟨smoothExtensionTangent (I := I) x (v 1),
                            smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) b)) x
                        (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)))) i)
        - (∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
                (dualToCotangent (I := I)
                  ((cotangentCov (LeviCivita (I := I) g₁)).toFun
                    (fun b : M => cotangentToCLM (I := I)
                      (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                        (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                          smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩)
                        (⟨smoothExtensionTangent (I := I) x (v 1),
                          smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) b)) x (v 0)))
              - inverseMetricSharpFib (I := I) g₁' x
                  (dualToCotangent (I := I)
                    ((cotangentCov (LeviCivita (I := I) g₁')).toFun
                      (fun b : M => cotangentToCLM (I := I)
                        (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                          (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                            smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩)
                          (⟨smoothExtensionTangent (I := I) x (v 1),
                            smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) b)) x (v 0)))) i))
        ) + (
      (∑ i : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
              (-(PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                      (inverseMetricSharpFib (I := I) g₁ x
                        (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                          (⟨smoothExtensionTangent (I := I) x (v 0),
                            smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                          (⟨smoothExtensionTangent (I := I) x (v 1),
                            smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x))
                        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                    - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                        (inverseMetricSharpFib (I := I) g₁' x
                          (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                            (⟨smoothExtensionTangent (I := I) x (v 0),
                              smoothExtensionTangent_contMDiff (I := I) x (v 0)⟩)
                            (⟨smoothExtensionTangent (I := I) x (v 1),
                              smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x))
                          (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
                - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                      (smoothExtensionTangent (I := I) x (v 1) x)
                      ((LeviCivita (I := I) g₀).toFun
                        (fun b => smoothExtensionTangent (I := I) x (v 0) b) x
                          (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
                    - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                        (smoothExtensionTangent (I := I) x (v 1) x)
                        ((LeviCivita (I := I) g₀).toFun
                          (fun b => smoothExtensionTangent (I := I) x (v 0) b) x
                            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)))
                - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                      ((LeviCivita (I := I) g₀).toFun
                        (fun b => smoothExtensionTangent (I := I) x (v 1) b) x
                          (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
                      (smoothExtensionTangent (I := I) x (v 0) x)
                    - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                        ((LeviCivita (I := I) g₀).toFun
                          (fun b => smoothExtensionTangent (I := I) x (v 1) b) x
                            (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))
                        (smoothExtensionTangent (I := I) x (v 0) x))) i)
          - (∑ i : Fin (Module.finrank ℝ E),
            (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
              (-(PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                      (inverseMetricSharpFib (I := I) g₁ x
                        (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                          (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                            smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩)
                          (⟨smoothExtensionTangent (I := I) x (v 1),
                            smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x))
                        (smoothExtensionTangent (I := I) x (v 0) x)
                    - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                        (inverseMetricSharpFib (I := I) g₁' x
                          (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                            (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                              smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩)
                            (⟨smoothExtensionTangent (I := I) x (v 1),
                              smoothExtensionTangent_contMDiff (I := I) x (v 1)⟩) x))
                          (smoothExtensionTangent (I := I) x (v 0) x))
                - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                      (smoothExtensionTangent (I := I) x (v 1) x)
                      ((LeviCivita (I := I) g₀).toFun
                        (fun b => smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) b) x
                          (smoothExtensionTangent (I := I) x (v 0) x))
                    - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                        (smoothExtensionTangent (I := I) x (v 1) x)
                        ((LeviCivita (I := I) g₀).toFun
                          (fun b => smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) b) x
                            (smoothExtensionTangent (I := I) x (v 0) x)))
                - (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                      ((LeviCivita (I := I) g₀).toFun
                        (fun b => smoothExtensionTangent (I := I) x (v 1) b) x
                          (smoothExtensionTangent (I := I) x (v 0) x))
                      (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
                    - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                        ((LeviCivita (I := I) g₀).toFun
                          (fun b => smoothExtensionTangent (I := I) x (v 1) b) x
                            (smoothExtensionTangent (I := I) x (v 0) x))
                        (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x))) i)
        ) + (
      ((∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁)
                  (smoothExtensionTangent (I := I) x (v 0))
                  (smoothExtensionTangent (I := I) x (v 1)) x)
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
              - PDE.DeTurck.connectionDifference (I := I) g₁ g₀ x
                (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁)
                  (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                  (smoothExtensionTangent (I := I) x (v 1)) x)
                (smoothExtensionTangent (I := I) x (v 0) x)) i)
        - (∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁')
                  (smoothExtensionTangent (I := I) x (v 0))
                  (smoothExtensionTangent (I := I) x (v 1)) x)
                (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) x)
              - PDE.DeTurck.connectionDifference (I := I) g₁' g₀ x
                (diffSec (LeviCivita (I := I) g₀) (LeviCivita (I := I) g₁')
                  (smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i))
                  (smoothExtensionTangent (I := I) x (v 1)) x)
                (smoothExtensionTangent (I := I) x (v 0) x)) i))
        ) + (
      ((∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Zv Yw b)) x
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) i)
        - (∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Zv Yw b)) x
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) i))
      - ((∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                      (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                        smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩) Yw b))
                          x
                        (v 0) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) i)
        - (∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                      (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                        smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩) Yw b))
                          x
                        (v 0) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) i))
        ) := by
    rw [htel]
    simp only [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [← Finsupp.sub_apply, ← Finsupp.add_apply, ← map_sub, ← map_add]
    refine congrArg (fun t => (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr t i) ?_
    rw [hgradX i, hgradZ i]
    simp only [hZv, hYw, ContMDiffSection.coeFn_mk, smoothExtensionTangent_eq]
    simp only [map_sub]
    abel_nf
  have hPX := palatini_tracedPrincipalDiff_covector_eq_combinedTrace
    (I := I) (M := M) g₀ g₁ g₁' T T' hg₁ hg₁' Zv Yw x
  have hPZ := palatini_tracedPrincipalDiff_Zslot_eq_combinedTrace
    (I := I) (M := M) g₀ g₁ g₁' T T' Zv Yw x
  let vE : Fin 2 → E := fun i => tangentSpaceModelContinuousLinearEquiv (I := I) x (v i)
  have hR₂'v := hR₂' x vE
  rw [hZvx, hYwx, hcons] at hPX hPZ
  simp only [DifferentialGeometry.Tensor.Coordinates.tangent_model_equiv_symm_chart_basis,
    ← DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply, ← DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis_repr] at hPX hPZ
  simp only [DifferentialGeometry.Tensor.Coordinates.centeredChartTangentEquiv_apply] at hPX hPZ
  have huXZ : unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁)
          (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x vE
      - unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x vE
              =
        unitModel (I := I) (M := M) g₀ 2
          (operatorFieldApply (I := I) (M := M) g₀ 4 2
            (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
              - ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
            (iteratedCovGrad (I := I) g₀ 0 2 2 (ccTensor02Symm (I := I) (M := M) g₀ (T - T')))) x
              vE := by
    rw [show ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          - ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁ =
        ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
          + (-1 : ℝ) • ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁ from by
      rw [neg_one_smul]; abel]
    rw [operatorFieldApplication_add_left, operatorFieldApplication_smul_left, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul,
      add_apply, smul_apply]
    simp only [smul_eq_mul]
    ring
  have hP :
      ((∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁ Zv Yw b)) x
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) i)
        - (∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁' Zv Yw b)) x
                      (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) i))
      - ((∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁
                      (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                        smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩) Yw b))
                          x
                        (v 0) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) i)
        - (∑ i : Fin (Module.finrank ℝ E),
          (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x).repr
            (inverseMetricSharpFib (I := I) g₁ x
              (dualToCotangent (I := I)
                (((cotangentCov (LeviCivita (I := I) g₁)).toFun
                  (fun b => cotangentToCLM (I := I)
                    (koszulCovGradCovec (I := I) (M := M) g₀ g₁'
                      (⟨smoothExtensionTangent (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i),
                        smoothExtensionTangent_contMDiff (I := I) x (DifferentialGeometry.Tensor.Coordinates.centeredChartTangentBasis (I := I) x i)⟩) Yw b))
                          x
                        (v 0) :
                  TangentSpace I x →L[ℝ] ℝ) : Module.Dual ℝ (TangentSpace I x)))) i)) =
        unitModel (I := I) (M := M) g₀ 2
            (operatorFieldApply (I := I) (M := M) g₀ 4 2 R₂'
              (iteratedCovGrad (I := I) g₀ 0 2 2 (T - T'))) x vE
          + (palatiniTracedPrincipalDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
                (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T') Zv
                  Yw x
              - palatiniTracedPrincipalZDiffRemainder (I := I) (M := M) g₀ g₁ g₁'
                  (ccTensor02Symm (I := I) (M := M) g₀ T) (ccTensor02Symm (I := I) (M := M) g₀ T')
                    Zv Yw x) := by
    rw [hPX, hPZ, hR₂'v]
    linarith [huXZ]
  rw [hregroup]
  simp only [← hZv, ← hYw]
  linarith [hP]


def lowerFlatCLM (g₁' : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] Tensor0SSpace 1 I x :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => dualToCotangent (I := I) (x := x) (g₁'.inner x v).toLinearMap
      map_add' := fun v v' => by
        have h : ((g₁'.inner x (v + v')).toLinearMap : Module.Dual ℝ (TangentSpace I x))
            = (g₁'.inner x v).toLinearMap + (g₁'.inner x v').toLinearMap := by
          ext w; simp [map_add]
        rw [h, dualToCotangent_addC]
      map_smul' := fun c v => by
        have h : ((g₁'.inner x (c • v)).toLinearMap : Module.Dual ℝ (TangentSpace I x))
            = c • (g₁'.inner x v).toLinearMap := by
          ext w; simp [map_smul]
        rw [h, dualToCotangent_smulC]; rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma lowerFlatCLM_apply (g₁' : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    lowerFlatCLM (I := I) g₁' x v =
      dualToCotangent (I := I) (x := x) (g₁'.inner x v).toLinearMap := by
  rw [lowerFlatCLM, LinearMap.coe_toContinuousLinearMap']; rfl


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma cotangentToDual_lowerFlatCLM (g₁' : SmoothRiemannianMetric I M) (x : M)
    (v w : TangentSpace I x) :
    cotangentToDual (I := I) (x := x) (lowerFlatCLM (I := I) g₁' x v) w = g₁'.inner x v w := by
  rw [lowerFlatCLM_apply, cotangentToDual_dualToCotangent]; rfl


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma inverseMetricSharpFib_lowerFlatCLM (g₁' : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    inverseMetricSharpFib (I := I) g₁' x (lowerFlatCLM (I := I) g₁' x v) = v := by
  have hkey : (g₁'.inner x (inverseMetricSharpFib (I := I) g₁' x (lowerFlatCLM (I := I) g₁' x v)) :
        TangentSpace I x →L[ℝ] ℝ) = g₁'.inner x v := by
    ext w
    rw [inverseMetricSharpFib_inner, cotangentToDualLinear_apply, cotangentToDual_lowerFlatCLM]
  have hinj : Function.Injective
      (fun u : TangentSpace I x => (g₁'.inner x u : TangentSpace I x →L[ℝ] ℝ)) := by
    intro a b hab
    have hval : ∀ w, g₁'.inner x a w = g₁'.inner x b w := fun w => by
      have := congrArg (fun (φ : TangentSpace I x →L[ℝ] ℝ) => φ w) hab
      simpa using this
    by_contra hne
    have hsub : a - b ≠ 0 := sub_ne_zero.mpr hne
    have hpos := g₁'.pos x (a - b) hsub
    have hzero : g₁'.inner x (a - b) (a - b) = 0 := by
      have hsymm₁ : g₁'.inner x (a - b) (a - b)
          = g₁'.inner x (a - b) a - g₁'.inner x (a - b) b := by rw [← map_sub]
      rw [hsymm₁, g₁'.symm x (a - b) a, g₁'.symm x (a - b) b]
      have e1 : g₁'.inner x a (a - b) = g₁'.inner x b (a - b) := hval (a - b)
      rw [e1]; ring
    exact absurd hzero (ne_of_gt hpos)
  exact hinj hkey


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma inverseMetricSharpFib_lowerFlatCLM_eq_metricSharp
    (g₁ g₁' : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    inverseMetricSharpFib (I := I) g₁ x (lowerFlatCLM (I := I) g₁' x v) =
      DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₁ x
        (g₁'.inner x v).toLinearMap := by
  rw [inverseMetricSharpFib_apply, lowerFlatCLM_apply]
  rw [show cotangentToDualLinear (I := I)
        (dualToCotangent (I := I) (g₁'.inner x v).toLinearMap)
        = (g₁'.inner x v).toLinearMap from by
    rw [cotangentToDualLinear_apply, cotangentToDual_dualToCotangent]]

def combinedLowerRaisedEndo0 (g₁ g₁' : SmoothRiemannianMetric I M) (x : M) :
    TangentSpace I x →L[ℝ] TangentSpace I x :=
  (inverseMetricSharpFib (I := I) g₁ x).comp (lowerFlatCLM (I := I) g₁' x)
    - ContinuousLinearMap.id ℝ (TangentSpace I x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma combinedLowerRaisedEndo0_apply (g₁ g₁' : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    combinedLowerRaisedEndo0 (I := I) g₁ g₁' x v =
      inverseMetricSharpFib (I := I) g₁ x (lowerFlatCLM (I := I) g₁' x v) - v := by
  rw [combinedLowerRaisedEndo0, sub_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma combinedLowerRaisedEndo0_self (g₁' : SmoothRiemannianMetric I M) (x : M)
    (v : TangentSpace I x) :
    combinedLowerRaisedEndo0 (I := I) g₁' g₁' x v = 0 := by
  rw [combinedLowerRaisedEndo0_apply, inverseMetricSharpFib_lowerFlatCLM, sub_self]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma combinedLowerRaisedEndo0_eq_metricSharp_flatDiff
    (g₁ g₁' : SmoothRiemannianMetric I M) (x : M) (v : TangentSpace I x) :
    combinedLowerRaisedEndo0 (I := I) g₁ g₁' x v =
      DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₁ x
        ((g₁'.inner x v).toLinearMap - (g₁.inner x v).toLinearMap) := by
  rw [combinedLowerRaisedEndo0_apply, inverseMetricSharpFib_lowerFlatCLM_eq_metricSharp]
  have hv : DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₁ x
        (g₁.inner x v).toLinearMap = v := by
    rw [← inverseMetricSharpFib_lowerFlatCLM_eq_metricSharp (I := I) g₁ g₁ x v]
    exact inverseMetricSharpFib_lowerFlatCLM (I := I) g₁ x v
  have hsharp_sub : DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₁ x
        ((g₁'.inner x v).toLinearMap - (g₁.inner x v).toLinearMap) =
      DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₁ x
          (g₁'.inner x v).toLinearMap
        - DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₁ x
          (g₁.inner x v).toLinearMap := by
    rw [DifferentialGeometry.Geometry.Operator.metricSharp_def,
      DifferentialGeometry.Geometry.Operator.metricSharp_def,
      DifferentialGeometry.Geometry.Operator.metricSharp_def, map_sub]
  rw [hsharp_sub, hv]


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem metricFlat_chartComponent_contMDiffOn_local (g : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (γ : M) (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => (g.inner b (Y b)).toLinearMap
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) γ j b))
      (chartAt H γ).source := by
  have h_total : ContMDiffOn I (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun b : M => (⟨b, g.inner b (Y b)
          (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) γ j b)⟩ :
        TotalSpace ℝ (Bundle.Trivial M ℝ)))
      (trivializationAt E (TangentSpace I) γ).baseSet :=
    ContMDiffOn.clm_bundle_apply₂ (F₁ := E) (F₂ := E) (F₃ := ℝ) (b := id)
      g.contMDiff.contMDiffOn Y.contMDiff.contMDiffOn
      (DifferentialGeometry.Tensor.Coordinates.chartBasisVec_contMDiffOn (I := I) γ j)
  have hbase_eq :
      (trivializationAt E (TangentSpace I) γ).baseSet = (chartAt H γ).source :=
    DifferentialGeometry.Integral.Measure.trivializationAt_baseSet_eq_chartAt_source (I := I) γ
  rw [hbase_eq] at h_total
  intro b hb
  have hpb := h_total b hb
  rw [Bundle.contMDiffWithinAt_totalSpace] at hpb
  exact hpb.2


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem metricFlatDiff_chartComponent_contMDiffOn_local (g₁ g₁' : SmoothRiemannianMetric I M)
    (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯)
    (γ : M) (j : Fin (Module.finrank ℝ E)) :
    ContMDiffOn I 𝓘(ℝ) ∞
      (fun b : M => ((g₁'.inner b (Y b)).toLinearMap - (g₁.inner b (Y b)).toLinearMap)
        (DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) γ j b))
      (chartAt H γ).source := by
  have h0 := metricFlat_chartComponent_contMDiffOn_local (I := I) g₁' Y γ j
  have h1 := metricFlat_chartComponent_contMDiffOn_local (I := I) g₁ Y γ j
  refine (h0.sub h1).congr ?_
  intro b hb
  rw [LinearMap.sub_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
omit [I.Boundaryless] in
theorem combinedLowerRaisedEndo0_contMDiff (g₁ g₁' : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TangentSpace I z) x
        (combinedLowerRaisedEndo0 (I := I) g₁ g₁' x)) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
    (F₂ := E) (V₂ := fun z : M => TangentSpace I z)
    (φ := fun x => combinedLowerRaisedEndo0 (I := I) g₁ g₁' x)
  intro Y
  have hsharpY : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
      (fun b : M => TotalSpace.mk' E
        (E := fun z : M => TangentSpace I z) b
        (DifferentialGeometry.Geometry.Operator.metricSharp (I := I) g₁ b
          ((g₁'.inner b (Y b)).toLinearMap - (g₁.inner b (Y b)).toLinearMap))) := by
    apply DifferentialGeometry.Geometry.Operator.metricSharp_contMDiff_total (I := I) g₁
    intro γ j
    exact metricFlatDiff_chartComponent_contMDiffOn_local (I := I) g₁ g₁' Y γ j
  refine hsharpY.congr (fun x => ?_)
  rw [combinedLowerRaisedEndo0_eq_metricSharp_flatDiff (I := I) g₁ g₁' x (Y x)]

def lowerSlotInsert0Fib (x : M) (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  haveI : FiniteDimensional ℝ (Tensor0SSpace 2 I x) := inferInstance
  LinearMap.toContinuousLinearMap
    { toFun := fun A => Tensor0SSpace.ofModel
        ((Tensor0SSpace.toModel A).compContinuousLinearMap
          (fun i : Fin 2 => if i = 0 then
            (tangentSpaceModelContinuousLinearEquiv (I := I) x).toContinuousLinearMap.comp
              (Λ.comp
                (tangentSpaceModelContinuousLinearEquiv
                  (I := I) x).symm.toContinuousLinearMap)
          else ContinuousLinearMap.id ℝ E))
      map_add' := fun A A' => by
        apply Tensor0SSpace.toModel_injective (I := I)
        simp only [Tensor0SSpace.toModel_ofModel, Tensor0SSpace.toModel_add]
        ext m
        simp
      map_smul' := fun c A => by
        apply Tensor0SSpace.toModel_injective (I := I)
        simp only [Tensor0SSpace.toModel_ofModel, Tensor0SSpace.toModel_smul,
          RingHom.id_apply]
        ext m
        simp }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma lowerSlotInsert0Fib_apply_eval (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (A : Tensor0SSpace 2 I x) (m : Fin 2 → E) :
    Tensor0SSpace.toModel (lowerSlotInsert0Fib (I := I) (M := M) x Λ A) m =
      Tensor0SSpace.toModel A (Function.update m 0
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Λ ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))))) := by
  rw [lowerSlotInsert0Fib, LinearMap.coe_toContinuousLinearMap']
  change (Tensor0SSpace.toModel ((Tensor0SSpace.ofModel
      ((Tensor0SSpace.toModel A).compContinuousLinearMap
        (fun i : Fin 2 => if i = 0 then
          (tangentSpaceModelContinuousLinearEquiv (I := I) x).toContinuousLinearMap.comp
            (Λ.comp
              (tangentSpaceModelContinuousLinearEquiv
                (I := I) x).symm.toContinuousLinearMap)
        else ContinuousLinearMap.id ℝ E))) :
      Tensor0SSpace 2 I x)) m = _
  rw [Tensor0SSpace.toModel_ofModel]
  have hfam : (fun i : Fin 2 =>
      (if i = 0 then
        (tangentSpaceModelContinuousLinearEquiv (I := I) x).toContinuousLinearMap.comp
          (Λ.comp
            (tangentSpaceModelContinuousLinearEquiv
              (I := I) x).symm.toContinuousLinearMap)
      else ContinuousLinearMap.id ℝ E) (m i)) =
      Function.update m 0
        (tangentSpaceModelContinuousLinearEquiv (I := I) x
          (Λ ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0)))) := by
    funext i
    by_cases h : i = 0
    · subst h; simp
    · rw [ite_eq_right h, Function.update_of_ne h]; rfl
  exact congrArg (fun t => Tensor0SSpace.toModel A t) hfam

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma lowerSlotInsert0Fib_curry (x : M)
    (Λ : TangentSpace I x →L[ℝ] TangentSpace I x) (A : Tensor0SSpace 2 I x) :
    lowerSlotInsert0Fib (I := I) (M := M) x Λ A =
      (Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x).symm
        (((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) A).comp Λ) := by
  have hcurry : Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x
      (lowerSlotInsert0Fib (I := I) (M := M) x Λ A) =
      ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) A).comp Λ := by
    apply ContinuousLinearMap.ext
    intro v0
    apply Tensor0SSpace.toModel_injective (I := I)
    ext vt
    rw [TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M),
      lowerSlotInsert0Fib_apply_eval, ContinuousLinearMap.comp_apply,
      TensorMultilinear.tensor0S_curry_toModel_apply_tangent (I := I) (M := M)]
    congr 1
    rw [Fin.cons_zero, Fin.update_cons_zero]
    simp only [ContinuousLinearEquiv.symm_apply_apply]
  rw [← hcurry, ContinuousLinearEquiv.symm_apply_apply]

def combinedLowerCoeff0Fib (g₁ g₁' : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x :=
  lowerSlotInsert0Fib (I := I) (M := M) x (combinedLowerRaisedEndo0 (I := I) g₁ g₁' x)


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma combinedLowerCoeff0Fib_apply_eval (g₁ g₁' : SmoothRiemannianMetric I M) (x : M)
    (A : Tensor0SSpace 2 I x) (m : Fin 2 → E) :
    Tensor0SSpace.toModel (combinedLowerCoeff0Fib (I := I) g₁ g₁' x A) m =
      Tensor0SSpace.toModel A
        (Function.update m 0
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (combinedLowerRaisedEndo0 (I := I) g₁ g₁' x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (m 0))))) := by
  rw [combinedLowerCoeff0Fib, lowerSlotInsert0Fib_apply_eval]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [BoundarylessManifold I M]
    [I.Boundaryless] [SigmaCompactSpace M] in
theorem combinedLowerCoeff0Fib_contMDiff (g₁ g₁' : SmoothRiemannianMetric I M) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 2 I z) x
        (Tensor0SBundle.TensorRSSpace.ofCLM (combinedLowerCoeff0Fib (I := I) g₁ g₁' x))) := by
  set φ : Π x : M, TangentSpace I x →L[ℝ] TangentSpace I x :=
    fun x => combinedLowerRaisedEndo0 (I := I) g₁ g₁' x with hφdef
  have hφ := combinedLowerRaisedEndo0_contMDiff (I := I) g₁ g₁'
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (F₁ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₁ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (F₂ := Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z)
    (φ := fun x => combinedLowerCoeff0Fib (I := I) g₁ g₁' x)
  intro Y
  have heq : (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x
      (combinedLowerCoeff0Fib (I := I) g₁ g₁' x (Y x))) =
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 2 ℝ E)
      (E := fun z : M => Tensor0SBundle.Tensor0SSpace 2 I z) x
      ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x).symm
        (((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) (Y x)).comp (φ x)))) := by
    funext x
    rw [combinedLowerCoeff0Fib, lowerSlotInsert0Fib_curry]
  rw [heq]
  have hcurriedY : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SBundle.Tensor0SSpace 1 I z) x
        ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) (Y x))) :=
    fun x => TensorMultilinear.contMDiffAt_curriedSection_of_contMDiffAt_section (I := I) (M := M)
      (fun y : M => Y y) x (Y.contMDiff x)
  have hG : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] Tensor0SBundle.Tensor0SModel 1 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] Tensor0SBundle.Tensor0SSpace 1 I z) x
        (((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) (Y x)).comp (φ x))) := by
    apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
      (F₁ := E) (V₁ := fun z : M => TangentSpace I z)
      (F₂ := Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (V₂ := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z)
      (φ := fun x => ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) (Y x)).comp
        (φ x))
    intro Z
    have heqZ : (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) x
        ((((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) (Y x)).comp (φ x)) (Z x)))
          =
        (fun x : M => TotalSpace.mk' (Tensor0SBundle.Tensor0SModel 1 ℝ E)
        (E := fun z : M => Tensor0SBundle.Tensor0SSpace 1 I z) x
        ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) (Y x) (φ x (Z x)))) := by
      funext x; rfl
    rw [heqZ]
    have hinner : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞
        (fun x : M => TotalSpace.mk' E
          (E := fun z : M => TangentSpace I z) x (φ x (Z x))) :=
      ContMDiff.clm_bundle_apply (b := id) hφ Z.contMDiff
    exact ContMDiff.clm_bundle_apply (b := id) hcurriedY hinner
  exact contMDiff_uncurriedSection_of_contMDiff_homSection (I := I) (M := M)
    (fun x : M => ((Tensor0SBundle.tensor0SCurry (I := I) (M := M) (𝕜 := ℝ) 1 x) (Y x)).comp (φ x))
      hG

noncomputable def combinedLowerCoeff0 (g₀ g₁ g₁' : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 2 2 I x from combinedLowerCoeff0Fib (I := I) g₁ g₁' x)
      contMDiff_toFun := combinedLowerCoeff0Fib_contMDiff (I := I) g₁ g₁' }
  hasCompactSupport := HasCompactSupport.of_compactSpace _


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
@[simp] theorem combinedLowerCoeff0_toSection (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (x : M) :
    (combinedLowerCoeff0 (I := I) (M := M) g₀ g₁ g₁').toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 2 I x from combinedLowerCoeff0Fib (I := I) g₁ g₁' x) :=
        rfl


omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem combinedLowerCoeff0_operatorFieldApplication_eq
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 2 2
          (combinedLowerCoeff0 (I := I) (M := M) g₀ g₁ g₁') W) x v =
      unitModel (I := I) (M := M) g₀ 2 W x
        (Function.update v 0
          (tangentSpaceModelContinuousLinearEquiv (I := I) x
            (combinedLowerRaisedEndo0 (I := I) g₁ g₁' x
              ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))))) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (combinedLowerCoeff0 (I := I) (M := M) g₀ g₁ g₁').toSection x).comp
        (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          W.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SSpace 2 I x →L[ℝ] Tensor0SSpace 2 I x from
        (combinedLowerCoeff0 (I := I) (M := M) g₀ g₁ g₁').toSection x)
        ((show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [combinedLowerCoeff0_toSection]
  rw [combinedLowerCoeff0Fib_apply_eval]
  rfl


omit [CompactSpace M] [I.Boundaryless] in
omit [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_three_metrics_order_split (g₀ g₁ g₁' : SmoothRiemannianMetric I M)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) :
    PDE.DeTurck.connectionDifference (I := I) g₁ g₁' x (Y x) (X x) =
      (inverseMetricSharpFib (I := I) g₁ x
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x)
          - inverseMetricSharpFib (I := I) g₁' x
              (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x))
        + inverseMetricSharpFib (I := I) g₁' x
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x
              - koszulCovGradCovec (I := I) (M := M) g₀ g₁' X Y x) := by
  rw [← connectionDifference_endpoint_cocycle (I := I) g₀ g₁ g₁' x (Y x) (X x)]
  rw [connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁ X Y x,
      connectionDifference_eq_operatorFieldApplication_invGram_covGrad (I := I) (M := M) g₀ g₁' X Y x]
  rw [map_sub (inverseMetricSharpFib (I := I) g₁' x)]
  abel


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [SigmaCompactSpace M] in
theorem order1CocycleLeg_flat_eq_explicit
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (S S' : SmoothCcTensor g₀ 0 2)
    (hbil : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S b u w = g₁.inner b u w - g₀.inner b u w)
    (hbil' : ∀ (b : M) (u w : TangentSpace I b),
      smoothCcTensorBilinForm (I := I) g₀ S' b u w = g₁'.inner b u w - g₀.inner b u w)
    (X Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯) (x : M) (ζ : TangentSpace I x) :
    g₁'.inner x
        (inverseMetricSharpFib (I := I) g₁' x
          (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x
            - koszulCovGradCovec (I := I) (M := M) g₀ g₁' X Y x)) ζ =
      (1 / 2 : ℝ) *
        (covGradEval (I := I) (M := M) g₀ (S - S')
            (⟨smoothExtensionTangent (I := I) x (X x), smoothExtensionTangent_contMDiff (I := I) x
              (X x)⟩)
            (⟨smoothExtensionTangent (I := I) x (Y x), smoothExtensionTangent_contMDiff (I := I) x
              (Y x)⟩)
            (⟨smoothExtensionTangent (I := I) x ζ, smoothExtensionTangent_contMDiff (I := I) x ζ⟩) x
          + covGradEval (I := I) (M := M) g₀ (S - S')
              (⟨smoothExtensionTangent (I := I) x (Y x), smoothExtensionTangent_contMDiff (I := I) x
                (Y x)⟩)
              (⟨smoothExtensionTangent (I := I) x (X x), smoothExtensionTangent_contMDiff (I := I) x
                (X x)⟩)
              (⟨smoothExtensionTangent (I := I) x ζ, smoothExtensionTangent_contMDiff (I := I) x ζ⟩)
                x
          - covGradEval (I := I) (M := M) g₀ (S - S')
              (⟨smoothExtensionTangent (I := I) x ζ, smoothExtensionTangent_contMDiff (I := I) x ζ⟩)
              (⟨smoothExtensionTangent (I := I) x (X x), smoothExtensionTangent_contMDiff (I := I) x
                (X x)⟩)
              (⟨smoothExtensionTangent (I := I) x (Y x), smoothExtensionTangent_contMDiff (I := I) x
                (Y x)⟩)
              x) := by
  classical
  set Xe : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (X x), smoothExtensionTangent_contMDiff (I := I) x (X x)⟩
      with hXe
  set Ye : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x (Y x), smoothExtensionTangent_contMDiff (I := I) x (Y x)⟩
      with hYe
  set Ze : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯ :=
    ⟨smoothExtensionTangent (I := I) x ζ, smoothExtensionTangent_contMDiff (I := I) x ζ⟩ with hZe
  have hXex : Xe x = X x := smoothExtensionTangent_eq (I := I) x (X x)
  have hYex : Ye x = Y x := smoothExtensionTangent_eq (I := I) x (Y x)
  have hZex : Ze x = ζ := smoothExtensionTangent_eq (I := I) x ζ
  rw [inverseMetricSharpFib_inner (I := I) g₁' x
        (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x
          - koszulCovGradCovec (I := I) (M := M) g₀ g₁' X Y x) ζ,
      cotangentToDualLinear_apply,
      show cotangentToDual (I := I)
            (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x
              - koszulCovGradCovec (I := I) (M := M) g₀ g₁' X Y x) ζ =
          cotangentToDual (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁ X Y x) ζ
            - cotangentToDual (I := I) (koszulCovGradCovec (I := I) (M := M) g₀ g₁' X Y x) ζ from by
        rw [← cotangentToDualLinear_apply, ← cotangentToDualLinear_apply,
            ← cotangentToDualLinear_apply, map_sub, LinearMap.sub_apply]]
  rw [show ζ = Ze x from hZex.symm]
  rw [koszulCovGradCovec_dual_apply_covGrad (I := I) (M := M) g₀ g₁ S hbil X Y Ze x,
      koszulCovGradCovec_dual_apply_covGrad (I := I) (M := M) g₀ g₁' S' hbil' X Y Ze x]
  have hcg : ∀ (P Q R : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      covGradEval (I := I) (M := M) g₀ S P Q R x
          - covGradEval (I := I) (M := M) g₀ S' P Q R x =
        covGradEval (I := I) (M := M) g₀ (S - S') P Q R x := by
    intro P Q R
    simp only [covGradEval]
    rw [covGrad_sub (I := I) (M := M) g₀ 0 2 S S', SmoothCcTensor.toSection_sub]
    rw [ContMDiffSection.coe_sub, Pi.sub_apply, sub_apply, Tensor0SSpace.eval_sub]
  have hval : ∀ (W : SmoothCcTensor g₀ 0 2)
      (P₁ P₂ Q₁ Q₂ R₁ R₂ : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
      P₁ x = P₂ x → Q₁ x = Q₂ x → R₁ x = R₂ x →
        covGradEval (I := I) (M := M) g₀ W P₁ Q₁ R₁ x =
          covGradEval (I := I) (M := M) g₀ W P₂ Q₂ R₂ x := by
    intro W P₁ P₂ Q₁ Q₂ R₁ R₂ hP hQ hR
    simp only [covGradEval, hP, hQ, hR]
  have eXY := (hcg X Y Ze).trans (hval (S - S') X Xe Y Ye Ze Ze hXex.symm hYex.symm rfl)
  have eYX := (hcg Y X Ze).trans (hval (S - S') Y Ye X Xe Ze Ze hYex.symm hXex.symm rfl)
  have eZXY := (hcg Ze X Y).trans (hval (S - S') Ze Ze X Xe Y Ye rfl hXex.symm hYex.symm)
  linarith [eXY, eYX, eZXY]

noncomputable def ricciCovariantTermSubleadingCoeff (g₀ g₁ g₁' : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 4 2 :=
  (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁
      - ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁)
    - (ricciDeTurckPrincipalCoefficient (I := I) (M := M) g₀ g₁'
        - ricciDeTurckPrincipalCoefficientZSlot (I := I) (M := M) g₀ g₁')


omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem ricciCovariantTermSubleadingCoeff_operatorFieldApplication_eq
    (g₀ g₁ g₁' : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 4)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 4 2
          (ricciCovariantTermSubleadingCoeff (I := I) (M := M) g₀ g₁ g₁') W) x v =
      ((1 / 2 : ℝ) *
          ∑ k : Fin (Module.finrank ℝ E),
            (unitModel (I := I) (M := M) g₀ 4 W x
                (Fin.cons (cometricLmodel (I := I) g₁ x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ![v 0, v 1, (Module.finBasis ℝ E) k])
              + unitModel (I := I) (M := M) g₀ 4 W x
                  (Fin.cons (cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k)))
                    ![v 1, v 0, (Module.finBasis ℝ E) k])
              - unitModel (I := I) (M := M) g₀ 4 W x
                  (Fin.cons (cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k)))
                    (Fin.cons ((Module.finBasis ℝ E) k) v)))
        - (1 / 2 : ℝ) *
            ∑ k : Fin (Module.finrank ℝ E),
              (unitModel (I := I) (M := M) g₀ 4 W x
                  ![v 0, cometricLmodel (I := I) g₁ x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k)), v 1, (Module.finBasis ℝ E) k]
                + unitModel (I := I) (M := M) g₀ 4 W x
                    ![v 0, v 1, cometricLmodel (I := I) g₁ x
                        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                          ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k]
                - unitModel (I := I) (M := M) g₀ 4 W x
                    ![v 0, (Module.finBasis ℝ E) k, cometricLmodel (I := I) g₁ x
                        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                          ((Module.finBasis ℝ E).cDualBasis k)), v 1])) -
      ((1 / 2 : ℝ) *
          ∑ k : Fin (Module.finrank ℝ E),
            (unitModel (I := I) (M := M) g₀ 4 W x
                (Fin.cons (cometricLmodel (I := I) g₁' x
                    (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                      ((Module.finBasis ℝ E).cDualBasis k)))
                  ![v 0, v 1, (Module.finBasis ℝ E) k])
              + unitModel (I := I) (M := M) g₀ 4 W x
                  (Fin.cons (cometricLmodel (I := I) g₁' x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k)))
                    ![v 1, v 0, (Module.finBasis ℝ E) k])
              - unitModel (I := I) (M := M) g₀ 4 W x
                  (Fin.cons (cometricLmodel (I := I) g₁' x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k)))
                    (Fin.cons ((Module.finBasis ℝ E) k) v)))
        - (1 / 2 : ℝ) *
            ∑ k : Fin (Module.finrank ℝ E),
              (unitModel (I := I) (M := M) g₀ 4 W x
                  ![v 0, cometricLmodel (I := I) g₁' x
                      (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                        ((Module.finBasis ℝ E).cDualBasis k)), v 1, (Module.finBasis ℝ E) k]
                + unitModel (I := I) (M := M) g₀ 4 W x
                    ![v 0, v 1, cometricLmodel (I := I) g₁' x
                        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                          ((Module.finBasis ℝ E).cDualBasis k)), (Module.finBasis ℝ E) k]
                - unitModel (I := I) (M := M) g₀ 4 W x
                    ![v 0, (Module.finBasis ℝ E) k, cometricLmodel (I := I) g₁' x
                        (Tensor0SBundle.modelCovectorOfCLM (𝕜 := ℝ) (E := E)
                          ((Module.finBasis ℝ E).cDualBasis k)), v 1])) := by
  classical
  have hsub : ∀ (A B : SmoothCcTensor g₀ 4 2),
      unitModel (I := I) (M := M) g₀ 2 (operatorFieldApply (I := I) (M := M) g₀ 4 2 (A - B) W) x v =
        unitModel (I := I) (M := M) g₀ 2 (operatorFieldApply (I := I) (M := M) g₀ 4 2 A W) x v -
          unitModel (I := I) (M := M) g₀ 2 (operatorFieldApply (I := I) (M := M) g₀ 4 2 B W) x
            v := by
    intro A B
    rw [show A - B = A + (-1 : ℝ) • B from by rw [neg_one_smul]; abel,
      operatorFieldApplication_add_left, operatorFieldApplication_smul_left, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_add, DifferentialGeometry.Analysis.Parabolic.TensorSpectral.unitModel_smul,
      add_apply, smul_apply, neg_one_smul]
    rw [← sub_eq_add_neg]
  have hZ :=
    ricciDeTurckPrincipalCoefficientZ_operatorFieldApplication_eq_combinedTrace
      (I := I) (M := M) g₀ g₁ W x
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))
  have hZ' :=
    ricciDeTurckPrincipalCoefficientZ_operatorFieldApplication_eq_combinedTrace
      (I := I) (M := M) g₀ g₁' W x
        (fun i => (tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v i))
  simp only [ContinuousLinearEquiv.apply_symm_apply] at hZ hZ'
  rw [ricciCovariantTermSubleadingCoeff, hsub, hsub, hsub,
    ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace (I := I) (M := M) g₀ g₁ W x v,
    hZ,
    ricciDeTurckPrincipalCoefficient_operatorFieldApplication_eq_combinedTrace (I := I) (M := M) g₀ g₁' W x v,
    hZ']

end InnerProductSpaceTensorCoefficients

section NormedCurvatureCoeff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

noncomputable def ricciOrderZeroCurvCoeffFibSlot (g₁ : SmoothRiemannianMetric I M)
    (k : Fin 2) (x : M) :
    Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  slotInsertEndoFib (I := I) (M := M) 2 k x (ricEndoRaisedFib (I := I) g₁ x)

noncomputable def ricciOrderZeroCurvCoeffFib (g₁ : SmoothRiemannianMetric I M) (x : M) :
    Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x :=
  ricciOrderZeroCurvCoeffFibSlot (I := I) (M := M) g₁ 0 x +
    ricciOrderZeroCurvCoeffFibSlot (I := I) (M := M) g₁ 1 x


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem ricciOrderZeroCurvCoeffFibSlot_toModel (g₁ : SmoothRiemannianMetric I M)
    (k : Fin 2) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel
        (ricciOrderZeroCurvCoeffFibSlot (I := I) g₁ k x D) v =
      Tensor0SBundle.Tensor0SSpace.toModel D
        (Function.update v k
          (tangentLinearMapToModel (ricEndoRaisedFib (I := I) g₁ x) (v k))) := by
  rw [ricciOrderZeroCurvCoeffFibSlot]
  exact slotInsertEndoFib_apply_eval (I := I) (M := M) 2 k x
    (ricEndoRaisedFib (I := I) g₁ x) D v


omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
@[simp] theorem ricciOrderZeroCurvCoeffFib_toModel (g₁ : SmoothRiemannianMetric I M) (x : M)
    (D : Tensor0SBundle.Tensor0SSpace 2 I x) (v : Fin 2 → E) :
    Tensor0SBundle.Tensor0SSpace.toModel (ricciOrderZeroCurvCoeffFib (I := I) g₁ x D) v =
      Tensor0SBundle.Tensor0SSpace.toModel D
          (Function.update v 0
            (tangentLinearMapToModel (ricEndoRaisedFib (I := I) g₁ x) (v 0))) +
        Tensor0SBundle.Tensor0SSpace.toModel D
          (Function.update v 1
            (tangentLinearMapToModel (ricEndoRaisedFib (I := I) g₁ x) (v 1))) := by
  rw [ricciOrderZeroCurvCoeffFib, add_apply,
    Tensor0SBundle.Tensor0SSpace.toModel_add, add_apply,
    ricciOrderZeroCurvCoeffFibSlot_toModel, ricciOrderZeroCurvCoeffFibSlot_toModel]

omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciOrderZeroCurvCoeffFibSlot_contMDiff (g₁ : SmoothRiemannianMetric I M) (k : Fin 2) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SBundle.TensorRSModel 2 2 ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (Tensor0SBundle.TensorRSModel 2 2 ℝ E)
        (E := fun z : M => Tensor0SBundle.TensorRSSpace 2 2 I z) x
        (TensorRSSpace.ofCLM (ricciOrderZeroCurvCoeffFibSlot (I := I) g₁ k x))) := by
  exact slotInsertEndoFib_contMDiff (I := I) (M := M) g₁ 2 k
    (fun x : M => ricEndoRaisedFib (I := I) g₁ x)
    (ricEndoRaisedFib_contMDiff (I := I) g₁)

noncomputable def ricciOrderZeroCurvCoeffSlot (g₀ g₁ : SmoothRiemannianMetric I M) (k : Fin 2) :
    SmoothCcTensor g₀ 2 2 where
  toSection :=
    { toFun := fun x : M =>
        (show Tensor0SBundle.TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (ricciOrderZeroCurvCoeffFibSlot (I := I) g₁ k x))
      contMDiff_toFun := ricciOrderZeroCurvCoeffFibSlot_contMDiff (I := I) g₁ k }
  hasCompactSupport := HasCompactSupport.of_compactSpace _


omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem ricciOrderZeroCurvCoeffSlot_toSection (g₀ g₁ : SmoothRiemannianMetric I M)
    (k : Fin 2) (x : M) :
    (ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ k).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (ricciOrderZeroCurvCoeffFibSlot (I := I) g₁ k x)) := rfl

noncomputable def ricciOrderZeroCurvCoeff (g₀ g₁ : SmoothRiemannianMetric I M) :
    SmoothCcTensor g₀ 2 2 :=
  ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 0 +
    ricciOrderZeroCurvCoeffSlot (I := I) (M := M) g₀ g₁ 1


omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
@[simp] theorem ricciOrderZeroCurvCoeff_toSection (g₀ g₁ : SmoothRiemannianMetric I M) (x : M) :
    (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁).toSection x =
      (show Tensor0SBundle.TensorRSSpace 2 2 I x from
        TensorRSSpace.ofCLM (ricciOrderZeroCurvCoeffFib (I := I) g₁ x)) := by
  rw [ricciOrderZeroCurvCoeff, SmoothCcTensor.toSection_add, ContMDiffSection.coe_add,
    Pi.add_apply, ricciOrderZeroCurvCoeffSlot_toSection, ricciOrderZeroCurvCoeffSlot_toSection]
  rfl


omit [NeZero (Module.finrank ℝ E)] in
omit [I.Boundaryless] [SigmaCompactSpace M] in
theorem ricciOrderZeroCurvCoeff_operatorFieldApplication_eq_curvatureAction
    (g₀ g₁ : SmoothRiemannianMetric I M) (W : SmoothCcTensor g₀ 0 2)
    (x : M) (v : Fin 2 → E) :
    unitModel (I := I) (M := M) g₀ 2
        (operatorFieldApply (I := I) (M := M) g₀ 2 2
          (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁) W) x v =
      unitModel (I := I) (M := M) g₀ 2 W x
          (Function.update v 0
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (ricEndoRaisedFib (I := I) g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 0))))) +
        unitModel (I := I) (M := M) g₀ 2 W x
          (Function.update v 1
            (tangentSpaceModelContinuousLinearEquiv (I := I) x
              (ricEndoRaisedFib (I := I) g₁ x
                ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm (v 1))))) := by
  rw [unitModel, operatorFieldApplication_toSection]
  rw [show ((show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁).toSection x).comp
        (show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x)) (unitTensor (I := I) (M := M) x) =
      (show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (ricciOrderZeroCurvCoeff (I := I) (M := M) g₀ g₁).toSection x)
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [ricciOrderZeroCurvCoeff_toSection]
  rw [show (show Tensor0SBundle.Tensor0SSpace 2 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
        (show Tensor0SBundle.TensorRSSpace 2 2 I x from
          TensorRSSpace.ofCLM (ricciOrderZeroCurvCoeffFib (I := I) g₁ x)))
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) =
      ricciOrderZeroCurvCoeffFib (I := I) g₁ x
        ((show Tensor0SBundle.Tensor0SSpace 0 I x →L[ℝ] Tensor0SBundle.Tensor0SSpace 2 I x from
          W.toSection x) (unitTensor (I := I) (M := M) x)) from rfl]
  rw [ricciOrderZeroCurvCoeffFib_toModel]
  rfl

end NormedCurvatureCoeff

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/RicciDeTurck/SectionDifference/ReindexingTermDecomposition.lean ======
