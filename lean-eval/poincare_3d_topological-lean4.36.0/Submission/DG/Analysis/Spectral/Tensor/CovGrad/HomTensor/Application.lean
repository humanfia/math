-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/HomTensor/Defs.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/HomTensorRSFiberNorm.lean, DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/HomTensor/Application.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.TensorNabla.TensorRS.Basic
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Defs
import Mathlib.Topology.VectorBundle.Hom
import Mathlib.Topology.Order.Compact
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Bounds.SingleSlotFiberNorm
import Submission.DG.Analysis.Spectral.Tensor.ChartTensor.Inner.TensorRSContRiemannianBundle
import Submission.DG.Bundle.HomNorm
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.OperatorField.Calculus.TensorRS

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/HomTensor/Defs.lean ======
section

open DifferentialGeometry.Geometry.Curvature

noncomputable section


open Bundle Manifold Set IsManifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators


namespace DifferentialGeometry.Geometry.Connection

section ModelFiber

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]

def HomTensorRSModel (r a c : ℕ) (𝕜 : Type*) (E : Type*) [NontriviallyNormedField 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E] :=
  TensorRSModel r a 𝕜 E →L[𝕜] TensorRSModel r c 𝕜 E

private instance tensor0SModel_smulCommClass (s : ℕ) :
    SMulCommClass 𝕜 𝕜 (Tensor0SModel s 𝕜 E) := by
  unfold Tensor0SModel
  infer_instance

private instance tensorRSModel_smulCommClass (r c : ℕ) :
    SMulCommClass 𝕜 𝕜 (TensorRSModel r c 𝕜 E) := by
  let : NormedSpace 𝕜 (Tensor0SModel r 𝕜 E) := tensor0SModelNormedSpace r
  let : NormedSpace 𝕜 (Tensor0SModel c 𝕜 E) := tensor0SModelNormedSpace c
  unfold TensorRSModel
  infer_instance

instance homTensorRSModelNormedAddCommGroup (r a c : ℕ) :
    NormedAddCommGroup (HomTensorRSModel r a c 𝕜 E) := by
  unfold HomTensorRSModel
  letI nsU : NormedSpace 𝕜 (TensorRSModel r a 𝕜 E) := tensorRSModelNormedSpace r a
  letI nsV : NormedSpace 𝕜 (TensorRSModel r c 𝕜 E) := tensorRSModelNormedSpace r c
  exact @ContinuousLinearMap.toNormedAddCommGroup 𝕜 𝕜
    (TensorRSModel r a 𝕜 E) (TensorRSModel r c 𝕜 E) _ _ _ _ nsU nsV _ _

instance homTensorRSModelNormedSpace (r a c : ℕ) :
    NormedSpace 𝕜 (HomTensorRSModel r a c 𝕜 E) := by
  unfold HomTensorRSModel
  letI nsU : NormedSpace 𝕜 (TensorRSModel r a 𝕜 E) := tensorRSModelNormedSpace r a
  letI nsV : NormedSpace 𝕜 (TensorRSModel r c 𝕜 E) := tensorRSModelNormedSpace r c
  letI scc : SMulCommClass 𝕜 𝕜 (TensorRSModel r c 𝕜 E) := tensorRSModel_smulCommClass r c
  exact @ContinuousLinearMap.toNormedSpace 𝕜 𝕜
    (TensorRSModel r a 𝕜 E) (TensorRSModel r c 𝕜 E) _ _ _ _ _ _ _ _ 𝕜 _ nsV scc

noncomputable instance homTensorRSModel_finiteDimensional (r a c : ℕ) :
    @FiniteDimensional 𝕜 (HomTensorRSModel r a c 𝕜 E) _
      (homTensorRSModelNormedAddCommGroup r a c).toAddCommGroup
      (homTensorRSModelNormedSpace r a c).toModule := by
  let nsU : NormedSpace 𝕜 (TensorRSModel r a 𝕜 E) := tensorRSModelNormedSpace r a
  let nsV : NormedSpace 𝕜 (TensorRSModel r c 𝕜 E) := tensorRSModelNormedSpace r c
  have iUf : FiniteDimensional 𝕜 (TensorRSModel r a 𝕜 E) := tensorRSModel_finiteDimensional r a
  have iVf : FiniteDimensional 𝕜 (TensorRSModel r c 𝕜 E) := tensorRSModel_finiteDimensional r c
  unfold HomTensorRSModel
  exact ContinuousLinearMap.finiteDimensional

end ModelFiber

section SpaceFiber

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]

abbrev HomTensorRSSpace (r a c : ℕ) (I : ModelWithCorners 𝕜 E H) [IsManifold I 1 M] (x : M) : Type
    _ :=
  TensorRSSpace r a I x →L[𝕜] TensorRSSpace r c I x

noncomputable instance homTensorRSBundleTopology (r a c : ℕ) :
    TopologicalSpace (TotalSpace (HomTensorRSModel r a c 𝕜 E)
      (fun x : M => HomTensorRSSpace r a c I x)) :=
  Bundle.ContinuousLinearMap.topologicalSpaceTotalSpace (RingHom.id 𝕜)
    (TensorRSModel r a 𝕜 E) (fun x : M => TensorRSSpace r a I x)
    (TensorRSModel r c 𝕜 E) (fun x : M => TensorRSSpace r c I x)

noncomputable instance homTensorRSBundleFiber (r a c : ℕ) :
    @FiberBundle M (HomTensorRSModel r a c 𝕜 E) _ (by infer_instance : TopologicalSpace _)
      (fun x : M => HomTensorRSSpace r a c I x)
      (homTensorRSBundleTopology r a c) _ :=
  Bundle.ContinuousLinearMap.fiberBundle (RingHom.id 𝕜)
    (TensorRSModel r a 𝕜 E) (fun x : M => TensorRSSpace r a I x)
    (TensorRSModel r c 𝕜 E) (fun x : M => TensorRSSpace r c I x)

noncomputable instance homTensorRSBundle_vector (r a c : ℕ) :
    @VectorBundle 𝕜 M (HomTensorRSModel r a c 𝕜 E) (fun x : M => HomTensorRSSpace r a c I x) _
      (fun x => by infer_instance) (fun x => by infer_instance)
      (homTensorRSModelNormedAddCommGroup r a c) (homTensorRSModelNormedSpace r a c) _
      (homTensorRSBundleTopology r a c) _
      (homTensorRSBundleFiber r a c) :=
  Bundle.ContinuousLinearMap.vectorBundle (RingHom.id 𝕜)
    (TensorRSModel r a 𝕜 E) (fun x : M => TensorRSSpace r a I x)
    (TensorRSModel r c 𝕜 E) (fun x : M => TensorRSSpace r c I x)

noncomputable instance homTensorRSBundle_smooth (n : WithTop ℕ∞)
    [IsManifold I (n + 1) M] (r a c : ℕ) :
    @ContMDiffVectorBundle n 𝕜 M (HomTensorRSModel r a c 𝕜 E)
      (fun x : M => HomTensorRSSpace r a c I x)
      _ E _ _ H _ I _ _ _ _ _ _
      (homTensorRSBundleTopology r a c) _
      (homTensorRSBundleFiber r a c)
      (homTensorRSBundle_vector r a c) :=
  ContMDiffVectorBundle.continuousLinearMap

end SpaceFiber

section CovDeriv

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
variable (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]

open CovariantDerivative

noncomputable def homTensorRSCovariantDerivative (r a c : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    CovariantDerivative I (HomTensorRSModel r a c ℝ E)
      (fun x : M => HomTensorRSSpace r a c I x) :=
  HomConnection.homBundleCovariantDerivative I M
    (TensorRSModel r a ℝ E) (fun x : M => TensorRSSpace r a I x)
    (TensorRSModel r c ℝ E) (fun x : M => TensorRSSpace r c I x)
    (TensorRSNabla.tensorRSCovariantDerivative I M r a cov)
    (TensorRSNabla.tensorRSCovariantDerivative I M r c cov)

noncomputable instance homTensorRSCovariantDerivative_contMDiff (r a c : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivative (homTensorRSCovariantDerivative I M r a c cov) ∞ :=
  HomConnection.homBundleCovariantDerivative_contMDiff I M
    (TensorRSModel r a ℝ E) (fun x : M => TensorRSSpace r a I x)
    (TensorRSModel r c ℝ E) (fun x : M => TensorRSSpace r c I x)
    (TensorRSNabla.tensorRSCovariantDerivative I M r a cov)
    (TensorRSNabla.tensorRSCovariantDerivative I M r c cov)

omit [CompleteSpace E] in
theorem homTensorRSCovariantDerivative_contMDiffOn (r a c : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞] :
    ContMDiffCovariantDerivativeOn (HomTensorRSModel r a c ℝ E) ∞
      (homTensorRSCovariantDerivative I M r a c cov).toFun Set.univ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  exact (homTensorRSCovariantDerivative_contMDiff I M r a c cov).contMDiff

omit [CompleteSpace E] in
theorem homTensorRSCovariantDerivative_section_contMDiffOn (r a c : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (Ψ : Π x : M, HomTensorRSSpace r a c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, HomTensorRSModel r a c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (HomTensorRSModel r a c ℝ E)
        (E := fun z : M => HomTensorRSSpace r a c I z) x (Ψ x))) :
    ContMDiffOn I (I.prod 𝓘(ℝ, E →L[ℝ] HomTensorRSModel r a c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] HomTensorRSModel r a c ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] HomTensorRSSpace r a c I z) x
        ((homTensorRSCovariantDerivative I M r a c cov).toFun Ψ x)) Set.univ := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  have h_le : ((∞ : WithTop ℕ∞) + 1) ≤ (∞ : WithTop ℕ∞) := by rw [ENat.coe_top_add_one]
  exact (homTensorRSCovariantDerivative_contMDiffOn I M r a c cov).contMDiff
    (σ := Ψ) ((hΨ.of_le h_le).contMDiffOn)

omit [CompleteSpace E] in
theorem homTensorRSCovariantDerivative_apply (r a c : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (Ψ : Cₛ^∞⟮I; HomTensorRSModel r a c ℝ E, (fun x : M => HomTensorRSSpace r a c I x)⟯)
    (W : Cₛ^∞⟮I; TensorRSModel r a ℝ E, (fun x : M => TensorRSSpace r a I x)⟯)
    (x : M) (v : TangentSpace I x) :
    (show TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x from
        homTensorRSCovariantDerivative I M r a c cov Ψ x v) (W x) =
      TensorRSNabla.tensorRSCovariantDerivative I M r c cov
        (fun y =>
          (show TensorRSSpace r a I y →L[ℝ] TensorRSSpace r c I y from Ψ y) (W y)) x v -
      (show TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x from Ψ x)
        (TensorRSNabla.tensorRSCovariantDerivative I M r a cov W x v) :=
  HomConnection.homBundleCovariantDerivative_apply I M
    (TensorRSModel r a ℝ E) (fun x : M => TensorRSSpace r a I x)
    (TensorRSModel r c ℝ E) (fun x : M => TensorRSSpace r c I x)
    (TensorRSNabla.tensorRSCovariantDerivative I M r a cov)
    (TensorRSNabla.tensorRSCovariantDerivative I M r c cov)
    Ψ W x v

omit [CompleteSpace E] in
theorem homTensorRSCovariantDerivative_apply_of_mdifferentiableAt (r a c : ℕ)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    [ContMDiffCovariantDerivative cov ∞]
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (W : Π x : M, TensorRSSpace r a I x)
    (V_field : Π x : M, TangentSpace I x)
    {x : M}
    (hΨ : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) y (Ψ y)) x)
    (hW : MDifferentiableAt I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E))
      (fun y : M => TotalSpace.mk' (TensorRSModel r a ℝ E)
        (E := fun z : M => TensorRSSpace r a I z) y (W y)) x)
    (hV : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y : M => TotalSpace.mk' E
        (E := fun z : M => TangentSpace I z) y (V_field y)) x) :
    (show TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x from
        homTensorRSCovariantDerivative I M r a c cov Ψ x (V_field x)) (W x) =
      TensorRSNabla.tensorRSCovariantDerivative I M r c cov
        (fun y =>
          (show TensorRSSpace r a I y →L[ℝ] TensorRSSpace r c I y from Ψ y) (W y))
          x (V_field x) -
      (show TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x from Ψ x)
        (TensorRSNabla.tensorRSCovariantDerivative I M r a cov W x (V_field x)) :=
  HomConnection.homBundleCovariantDerivative_apply_of_mdifferentiableAt I M
    (TensorRSModel r a ℝ E) (fun y : M => TensorRSSpace r a I y)
    (TensorRSModel r c ℝ E) (fun y : M => TensorRSSpace r c I y)
    (TensorRSNabla.tensorRSCovariantDerivative I M r a cov)
    (TensorRSNabla.tensorRSCovariantDerivative I M r c cov)
    Ψ hΨ hV hW

end CovDeriv

end DifferentialGeometry.Geometry.Connection

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/HomTensor/Defs.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/HomTensorRSFiberNorm.lean ======
section


open DifferentialGeometry.TensorMetric (riemannianFiberNormSq riemannianFiberNormSq_nonneg)

open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Analysis.Spectral
open DifferentialGeometry.Analysis.Elliptic
open DifferentialGeometry.Geometry.Curvature


noncomputable section


open Bundle Manifold Set IsManifold DifferentialGeometry.Tensor0SBundle ContinuousLinearMap Filter
open scoped Manifold Topology ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Tensor.TensorRSRiemannianBundle

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]
variable [CompleteSpace E]

private local instance tensorRSRiemannianNormedAddCommGroup_local
    (r s : ℕ) [h : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r s I b)] (b : M) :
    NormedAddCommGroup (TensorRSSpace r s I b) :=
  (h.g.toCore b).toNormedAddCommGroupOfTopology
    (h.g.continuousAt b) (h.g.isVonNBounded b)

section GenericHomOpNorm

private lemma exists_one_lt_mul_sq_lt {c L : ℝ} (h : c < L) :
    ∃ r : ℝ, 1 < r ∧ c * r ^ 2 < L := by
  have htend : Tendsto (fun r : ℝ => c * r ^ 2) (𝓝 1) (𝓝 c) := by
    have h1 : Tendsto (fun r : ℝ => c * r ^ 2) (𝓝 1) (𝓝 (c * (1 : ℝ) ^ 2)) :=
      tendsto_const_nhds.mul ((continuous_pow 2).tendsto 1)
    simpa using h1
  have hev : ∀ᶠ r in 𝓝 (1 : ℝ), c * r ^ 2 < L := htend.eventually (Iio_mem_nhds h)
  have hev2 : ∀ᶠ r in 𝓝[>] (1 : ℝ), c * r ^ 2 < L := hev.filter_mono nhdsWithin_le_nhds
  rcases (hev2.and self_mem_nhdsWithin).exists with ⟨r, hr2, hr1⟩
  exact ⟨r, hr1, hr2⟩

private lemma continuous_homBundle_opNorm
    {B : Type*} [TopologicalSpace B]
    {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
    {E₁ : B → Type*} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ x, NormedAddCommGroup (E₁ x)]
      [∀ x, InnerProductSpace ℝ (E₁ x)]
      [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁] [IsContinuousRiemannianBundle F₁ E₁]
    {E₂ : B → Type*} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, NormedAddCommGroup (E₂ x)]
      [∀ x, InnerProductSpace ℝ (E₂ x)]
      [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂] [IsContinuousRiemannianBundle F₂ E₂]
    (Ψ : Π x : B, E₁ x →L[ℝ] E₂ x)
    (hΨ : Continuous (fun x : B => TotalSpace.mk' (F₁ →L[ℝ] F₂)
      (E := fun z : B => E₁ z →L[ℝ] E₂ z) x (Ψ x))) :
    Continuous (fun x : B => ‖Ψ x‖) := by
  rw [continuous_iff_continuousAt]
  intro x₀
  have hx₀a : x₀ ∈ (trivializationAt F₁ E₁ x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  have hx₀c : x₀ ∈ (trivializationAt F₂ E₂ x₀).baseSet :=
    FiberBundle.mem_baseSet_trivializationAt' x₀
  have hΦcont : ContinuousAt (fun y : B => ContinuousLinearMap.inCoordinates
      F₁ E₁ F₂ E₂ x₀ y x₀ y (Ψ y)) x₀ := by
    have hcont := hΨ.continuousAt (x := x₀)
    rw [continuousAt_hom_bundle] at hcont
    exact hcont.2
  set Ψtil : B → (E₁ x₀ →L[ℝ] E₂ x₀) := fun y =>
    (((trivializationAt F₂ E₂ x₀).symmL ℝ x₀).comp
        ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt ℝ y)).comp
      ((Ψ y).comp (((trivializationAt F₁ E₁ x₀).symmL ℝ y).comp
        ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀)))
    with hΨtil_def
  have hΨtilcont : ContinuousAt Ψtil x₀ := by
    rw [hΨtil_def]
    refine (ContinuousAt.clm_comp (g := fun _ : B => ((trivializationAt F₂ E₂ x₀).symmL ℝ x₀))
      (f := fun y : B => (((ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ y x₀ y (Ψ y))).comp
        ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀))) continuousAt_const
      (ContinuousAt.clm_comp
        (g := fun y : B => ContinuousLinearMap.inCoordinates F₁ E₁ F₂ E₂ x₀ y x₀ y (Ψ y))
        (f := fun _ : B => (trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀)
        hΦcont continuousAt_const)).congr ?_
    filter_upwards with y
    rw [ContinuousLinearMap.inCoordinates]
    simp only [ContinuousLinearMap.comp_assoc]
  have hnormtil : ContinuousAt (fun y => ‖Ψtil y‖) x₀ := hΨtilcont.norm
  have hΨtil_x0 : Ψtil x₀ = Ψ x₀ := by
    rw [hΨtil_def]
    ext v
    simp only [ContinuousLinearMap.comp_apply]
    rw [(trivializationAt F₁ E₁ x₀).symmL_continuousLinearMapAt hx₀a,
      (trivializationAt F₂ E₂ x₀).symmL_continuousLinearMapAt hx₀c]
  have hnormtil_lim : Tendsto (fun y => ‖Ψtil y‖) (𝓝 x₀) (𝓝 ‖Ψ x₀‖) := by
    have h0 : Tendsto (fun y => ‖Ψtil y‖) (𝓝 x₀) (𝓝 ‖Ψtil x₀‖) := hnormtil
    rwa [hΨtil_x0] at h0
  have hbasea : ∀ᶠ y in 𝓝 x₀, y ∈ (trivializationAt F₁ E₁ x₀).baseSet :=
    (trivializationAt F₁ E₁ x₀).open_baseSet.mem_nhds hx₀a
  have hbasec : ∀ᶠ y in 𝓝 x₀, y ∈ (trivializationAt F₂ E₂ x₀).baseSet :=
    (trivializationAt F₂ E₂ x₀).open_baseSet.mem_nhds hx₀c
  have hfwd : ∀ {r : ℝ}, 1 < r → ∀ᶠ y in 𝓝 x₀, ‖Ψtil y‖ ≤ r ^ 2 * ‖Ψ y‖ := by
    intro r hr
    have hSc := eventually_norm_symmL_trivializationAt_self_comp_lt F₂ E₂ x₀ hr
    have hSa' := eventually_norm_symmL_trivializationAt_comp_self_lt F₁ E₁ x₀ hr
    filter_upwards [hSc, hSa'] with y hyc hya
    rw [hΨtil_def]
    calc ‖(((trivializationAt F₂ E₂ x₀).symmL ℝ x₀).comp
              ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt ℝ y)).comp
            ((Ψ y).comp (((trivializationAt F₁ E₁ x₀).symmL ℝ y).comp
              ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀)))‖
        ≤ ‖((trivializationAt F₂ E₂ x₀).symmL ℝ x₀).comp
              ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt ℝ y)‖ *
            ‖(Ψ y).comp (((trivializationAt F₁ E₁ x₀).symmL ℝ y).comp
              ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖((trivializationAt F₂ E₂ x₀).symmL ℝ x₀).comp
              ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt ℝ y)‖ *
            (‖Ψ y‖ * ‖((trivializationAt F₁ E₁ x₀).symmL ℝ y).comp
              ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ x₀)‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ r * (‖Ψ y‖ * r) := by gcongr
      _ = r ^ 2 * ‖Ψ y‖ := by ring
  have hrev : ∀ {r : ℝ}, 1 < r → ∀ᶠ y in 𝓝 x₀, ‖Ψ y‖ ≤ r ^ 2 * ‖Ψtil y‖ := by
    intro r hr
    have hSc' := eventually_norm_symmL_trivializationAt_comp_self_lt F₂ E₂ x₀ hr
    have hSa := eventually_norm_symmL_trivializationAt_self_comp_lt F₁ E₁ x₀ hr
    filter_upwards [hSc', hSa, hbasea, hbasec] with y hyc hya hya_mem hyc_mem
    have hid : Ψ y =
        (((trivializationAt F₂ E₂ x₀).symmL ℝ y).comp
            ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt ℝ x₀)).comp
          ((Ψtil y).comp (((trivializationAt F₁ E₁ x₀).symmL ℝ x₀).comp
            ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ y))) := by
      rw [hΨtil_def]
      ext v
      simp only [ContinuousLinearMap.comp_apply]
      rw [(trivializationAt F₁ E₁ x₀).continuousLinearMapAt_symmL hx₀a,
        (trivializationAt F₁ E₁ x₀).symmL_continuousLinearMapAt hya_mem,
        (trivializationAt F₂ E₂ x₀).continuousLinearMapAt_symmL hx₀c,
        (trivializationAt F₂ E₂ x₀).symmL_continuousLinearMapAt hyc_mem]
    rw [hid]
    calc ‖(((trivializationAt F₂ E₂ x₀).symmL ℝ y).comp
              ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt ℝ x₀)).comp
            ((Ψtil y).comp (((trivializationAt F₁ E₁ x₀).symmL ℝ x₀).comp
              ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ y)))‖
        ≤ ‖((trivializationAt F₂ E₂ x₀).symmL ℝ y).comp
              ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt ℝ x₀)‖ *
            ‖(Ψtil y).comp (((trivializationAt F₁ E₁ x₀).symmL ℝ x₀).comp
              ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ y))‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ ‖((trivializationAt F₂ E₂ x₀).symmL ℝ y).comp
              ((trivializationAt F₂ E₂ x₀).continuousLinearMapAt ℝ x₀)‖ *
            (‖Ψtil y‖ * ‖((trivializationAt F₁ E₁ x₀).symmL ℝ x₀).comp
              ((trivializationAt F₁ E₁ x₀).continuousLinearMapAt ℝ y)‖) := by
          gcongr
          exact ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ r * (‖Ψtil y‖ * r) := by gcongr
      _ = r ^ 2 * ‖Ψtil y‖ := by ring
  change Tendsto (fun y => ‖Ψ y‖) (𝓝 x₀) (𝓝 ‖Ψ x₀‖)
  rw [tendsto_order]
  refine ⟨?_, ?_⟩
  · intro c hc
    obtain ⟨r, hr1, hrlt⟩ := exists_one_lt_mul_sq_lt hc
    have hev1 : ∀ᶠ y in 𝓝 x₀, c * r ^ 2 < ‖Ψtil y‖ :=
      hnormtil_lim.eventually (lt_mem_nhds hrlt)
    filter_upwards [hev1, hfwd hr1] with y hy1 hy2
    have hr2pos : (0 : ℝ) < r ^ 2 := by positivity
    have hchain : c * r ^ 2 < ‖Ψ y‖ * r ^ 2 := by
      calc c * r ^ 2 < ‖Ψtil y‖ := hy1
        _ ≤ r ^ 2 * ‖Ψ y‖ := hy2
        _ = ‖Ψ y‖ * r ^ 2 := by ring
    exact lt_of_mul_lt_mul_right hchain (le_of_lt hr2pos)
  · intro c hc
    obtain ⟨r, hr1, hrlt⟩ := exists_one_lt_mul_sq_lt hc
    have hlim2 : Tendsto (fun y => r ^ 2 * ‖Ψtil y‖) (𝓝 x₀) (𝓝 (r ^ 2 * ‖Ψ x₀‖)) :=
      hnormtil_lim.const_mul _
    have hlt2 : r ^ 2 * ‖Ψ x₀‖ < c := by rw [mul_comm]; exact hrlt
    have hev1 : ∀ᶠ y in 𝓝 x₀, r ^ 2 * ‖Ψtil y‖ < c :=
      hlim2.eventually (Iio_mem_nhds hlt2)
    filter_upwards [hev1, hrev hr1] with y hy1 hy2
    exact lt_of_le_of_lt hy2 hy1

end GenericHomOpNorm

section FibrewiseBound

variable (g : SmoothRiemannianMetric I M) (r a c : ℕ) (x : M)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [CompleteSpace E] in
lemma homTensorRS_riemannianFiberNormSq_clm_apply_le
    (A : TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (v : TensorRSSpace r a I x) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r a I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r a
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r c I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r c
    riemannianFiberNormSq (I := I) (M := M) g r c x (A v) ≤
      ‖A‖ ^ 2 * riemannianFiberNormSq (I := I) (M := M) g r a x v := by
  let instA : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r a I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r a
  let instC : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r c I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r c
  rw [riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g r c x (A v),
    riemannianFiberNormSq_eq_bundle_norm_sq (I := I) (M := M) g r a x v]
  have hle : ‖A v‖ ≤ ‖A‖ * ‖v‖ := A.le_opNorm v
  calc ‖A v‖ ^ 2 ≤ (‖A‖ * ‖v‖) ^ 2 := by
        exact pow_le_pow_left₀ (norm_nonneg _) hle 2
    _ = ‖A‖ ^ 2 * ‖v‖ ^ 2 := by ring

end FibrewiseBound

section OpNormContinuity

variable (g : SmoothRiemannianMetric I M) (r a c : ℕ)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem continuous_homTensorRS_opNorm
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x))) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r a I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r a
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r c I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r c
    Continuous (fun x : M => ‖Ψ x‖) := by
  let instA : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r a I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r a
  let instC : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r c I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r c
  exact continuous_homBundle_opNorm
    (F₁ := TensorRSModel r a ℝ E) (F₂ := TensorRSModel r c ℝ E)
    (E₁ := fun z : M => TensorRSSpace r a I z) (E₂ := fun z : M => TensorRSSpace r c I z)
    Ψ hΨ.continuous

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_uniform_homTensorRS_opNorm_sq
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x))) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r a I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r a
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r c I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r c
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : M, ‖Ψ x‖ ^ 2 ≤ C := by
  let instA : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r a I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r a
  let instC : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r c I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r c
  have hcont : Continuous (fun x : M => ‖Ψ x‖) :=
    continuous_homTensorRS_opNorm (I := I) (M := M) g r a c Ψ hΨ
  have hcont_sq : Continuous (fun x : M => ‖Ψ x‖ ^ 2) := hcont.pow 2
  obtain ⟨C₀, hC₀⟩ := (isCompact_range hcont_sq).bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x => ?_⟩
  exact le_trans (hC₀ (Set.mem_range_self x)) (le_max_left _ _)

attribute [-instance] Tensor0SBundle.tensorRSSpaceNormedAddCommGroup
  Tensor0SBundle.tensorRSSpaceNormedSpace in
omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]
    [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_continuous_homTensorRS_opNorm_sq
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x))) :
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r a I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r a
    letI : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r c I b) :=
      Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r c
    ∃ N : M → ℝ, Continuous N ∧ (∀ x : M, 0 ≤ N x) ∧ ∀ x : M, ‖Ψ x‖ ^ 2 ≤ N x := by
  obtain ⟨C, hC_nonneg, hC_bound⟩ :=
    exists_uniform_homTensorRS_opNorm_sq (I := I) (M := M) g r a c Ψ hΨ
  exact ⟨fun _ => C, continuous_const, fun _ => hC_nonneg, hC_bound⟩

end OpNormContinuity

section Payoff

variable (g : SmoothRiemannianMetric I M) (r a c : ℕ)


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_continuous_riemannianFiberNormSq_homTensorRS_section_clm_le
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x))) :
    ∃ Cop : M → ℝ, Continuous Cop ∧ (∀ x : M, 0 ≤ Cop x) ∧
      ∀ (x : M) (v : TensorRSSpace r a I x),
        riemannianFiberNormSq (I := I) (M := M) g r c x (Ψ x v) ≤
          Cop x * riemannianFiberNormSq (I := I) (M := M) g r a x v := by
  let instA : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r a I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r a
  let instC : Bundle.RiemannianBundle (fun b : M => TensorRSSpace r c I b) :=
    Tensor0SBundle.tensorRSRiemannianBundle (I := I) (M := M) g r c
  obtain ⟨N, hN_cont, hN_nonneg, hN_bound⟩ :=
    exists_continuous_homTensorRS_opNorm_sq (I := I) (M := M) g r a c Ψ hΨ
  refine ⟨N, hN_cont, hN_nonneg, fun x v => ?_⟩
  refine le_trans (homTensorRS_riemannianFiberNormSq_clm_apply_le
    (I := I) (M := M) g r a c x (Ψ x) v) ?_
  exact mul_le_mul_of_nonneg_right (hN_bound x)
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g r a x v)


omit [I.Boundaryless] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
omit [CompleteSpace E] in
omit [NeZero (Module.finrank ℝ E)] in
theorem exists_uniform_riemannianFiberNormSq_homTensorRS_section_clm_le
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x))) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : M) (v : TensorRSSpace r a I x),
      riemannianFiberNormSq (I := I) (M := M) g r c x (Ψ x v) ≤
        C * riemannianFiberNormSq (I := I) (M := M) g r a x v := by
  obtain ⟨Cop, hCop_cont, hCop_nn, hCop_bound⟩ :=
    exists_continuous_riemannianFiberNormSq_homTensorRS_section_clm_le
      (I := I) (M := M) g r a c Ψ hΨ
  have hCpt := (isCompact_univ (X := M)).image hCop_cont
  obtain ⟨C₀, hC₀⟩ := hCpt.bddAbove
  refine ⟨max C₀ 0, le_max_right _ _, fun x v => ?_⟩
  have hCop_le : Cop x ≤ max C₀ 0 :=
    le_trans (hC₀ ⟨x, Set.mem_univ _, rfl⟩) (le_max_left _ _)
  refine le_trans (hCop_bound x v) ?_
  exact mul_le_mul_of_nonneg_right hCop_le
    (riemannianFiberNormSq_nonneg (I := I) (M := M) g r a x v)

end Payoff

end DifferentialGeometry.Analysis.Spectral
end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/OperatorField/Bounds/HomTensorRSFiberNorm.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/HomTensor/Application.lean ======
section

open DifferentialGeometry.Geometry.Connection.Realization
open DifferentialGeometry.Geometry.Curvature


noncomputable section

open Bundle Manifold MeasureTheory Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff ENNReal BigOperators


namespace DifferentialGeometry
namespace Geometry
namespace Connection

open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] [IsManifold I ∞ M] in
private theorem homTensorTangentSpaceFiniteDimensional {x : M} :
    FiniteDimensional ℝ (TangentSpace I x) :=
  Tensor0SBundle.tangentSpace_finiteDimensional x

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem homTensorRSSpaceFiniteDimensional {r t : ℕ} {x : M} :
    FiniteDimensional ℝ (TensorRSSpace r t I x) :=
  Tensor0SBundle.tensorRSSpace_finiteDimensional r t x

omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem homTensorRSSpaceT2 {r t : ℕ} {x : M} :
    T2Space (TensorRSSpace r t I x) := by
  unfold TensorRSSpace
  exact ContinuousLinearMap.instT2Space

def homTensorRSApplyFib (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (W : SmoothCcTensor g r a) (x : M) :
    TensorRSSpace r c I x :=
  Ψ x (W.toSection x)

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem homTensorRSApplyFib_contMDiff (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x)))
    (W : SmoothCcTensor g r a) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r c I z) x
        (homTensorRSApplyFib (I := I) (M := M) g r a c Ψ W x)) :=
  ContMDiff.clm_bundle_apply (b := id) hΨ W.toSection.contMDiff

def homTensorRSApply (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x)))
    (W : SmoothCcTensor g r a) : SmoothCcTensor g r c where
  toSection :=
    { toFun := fun x : M => homTensorRSApplyFib (I := I) (M := M) g r a c Ψ W x
      contMDiff_toFun := homTensorRSApplyFib_contMDiff (I := I) (M := M) g r a c Ψ hΨ W }
  hasCompactSupport := HasCompactSupport.of_compactSpace _

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
@[simp] lemma homTensorRSApply_toSection (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x)))
    (W : SmoothCcTensor g r a) (x : M) :
    (homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W).toSection x = Ψ x (W.toSection x) := rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem homTensorRSApply_add_right (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x)))
    (W₁ W₂ : SmoothCcTensor g r a) :
    homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ (W₁ + W₂) =
      homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W₁ + homTensorRSApply (I := I) (M := M) g r a
        c Ψ hΨ W₂ := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W₁ +
        homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W₂).toSection x) =
      (homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W₁).toSection x +
        (homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W₂).toSection x from rfl]
  rw [homTensorRSApply_toSection, homTensorRSApply_toSection, homTensorRSApply_toSection]
  rw [show ((W₁ + W₂).toSection x : TensorRSSpace r a I x) = W₁.toSection x + W₂.toSection x from by
    rw [SmoothCcTensor.toSection_add]; rfl]
  rw [map_add (Ψ x)]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem homTensorRSApply_smul_right (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (k : ℝ) (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x)))
    (W : SmoothCcTensor g r a) :
    homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ (k • W) =
      k • homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W := by
  apply SmoothCcTensor.ext
  apply ContMDiffSection.ext
  intro x
  rw [show ((k • homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W).toSection x) =
      k • (homTensorRSApply (I := I) (M := M) g r a c Ψ hΨ W).toSection x from rfl]
  rw [homTensorRSApply_toSection, homTensorRSApply_toSection]
  rw [show ((k • W).toSection x : TensorRSSpace r a I x) = k • W.toSection x from by
    rw [SmoothCcTensor.toSection_smul]; rfl]
  rw [map_smul (Ψ x)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem homTensorRSApplyFib_add_left (g : SmoothRiemannianMetric I M) (r a c : ℕ)
    (Ψ₁ Ψ₂ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (W : SmoothCcTensor g r a) (x : M) :
    homTensorRSApplyFib (I := I) (M := M) g r a c (fun y => Ψ₁ y + Ψ₂ y) W x =
      homTensorRSApplyFib (I := I) (M := M) g r a c Ψ₁ W x +
        homTensorRSApplyFib (I := I) (M := M) g r a c Ψ₂ W x := by
  rw [homTensorRSApplyFib, homTensorRSApplyFib, homTensorRSApplyFib, add_apply]

noncomputable def slotInsertHomTensorRSFib (r a c : ℕ) (x : M)
    (A : TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x) :
    TensorRSSpace r (a + 1) I x →L[ℝ] TensorRSSpace r (c + 1) I x :=
  haveI : FiniteDimensional ℝ (TensorRSSpace r (a + 1) I x) :=
    homTensorRSSpaceFiniteDimensional (I := I) (M := M)
  haveI : T2Space (TensorRSSpace r (a + 1) I x) :=
    homTensorRSSpaceT2 (I := I) (M := M)
  LinearMap.toContinuousLinearMap
    { toFun := fun D =>
        covGradBundleEquiv (I := I) (M := M) r c x
          (A.comp ((covGradBundleEquiv (I := I) (M := M) r a x).symm D))
      map_add' := fun D₁ D₂ => by
        rw [map_add (covGradBundleEquiv (I := I) (M := M) r a x).symm,
          ContinuousLinearMap.comp_add, map_add (covGradBundleEquiv (I := I) (M := M) r c x)]
      map_smul' := fun k D => by
        rw [map_smul (covGradBundleEquiv (I := I) (M := M) r a x).symm,
          ContinuousLinearMap.comp_smul, map_smul (covGradBundleEquiv (I := I) (M := M) r c x)]
        rfl }

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
@[simp] lemma slotInsertHomTensorRSFib_apply (r a c : ℕ) (x : M)
    (A : TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x) (D : TensorRSSpace r (a + 1) I x) :
    slotInsertHomTensorRSFib (I := I) (M := M) r a c x A D =
      covGradBundleEquiv (I := I) (M := M) r c x
        (A.comp ((covGradBundleEquiv (I := I) (M := M) r a x).symm D)) :=
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma slotInsertHomTensorRSFib_apply_eval (r a c : ℕ) (x : M)
    (A : TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x) (D : TensorRSSpace r (a + 1) I x)
    (Dlow : Tensor0SSpace r I x) (v0 : TangentSpace I x) (vs : Fin c → TangentSpace I x) :
    Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (c + 1) I x from
          slotInsertHomTensorRSFib (I := I) (M := M) r a c x A D) Dlow) (Fin.cons v0 vs) =
      Tensor0SSpace.eval
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace c I x from
          A ((covGradBundleEquiv (I := I) (M := M) r a x).symm D v0)) Dlow) vs := by
  rw [slotInsertHomTensorRSFib_apply (I := I) (M := M) r a c x A D]
  rw [covGradBundleEquiv_apply_eval (I := I) (M := M) r c x
    (A.comp ((covGradBundleEquiv (I := I) (M := M) r a x).symm D)) Dlow (Fin.cons v0 vs)]
  have htail : Matrix.vecTail (Fin.cons v0 vs : Fin (c + 1) → TangentSpace I x) = vs := by
    funext j; simp [Matrix.vecTail, Fin.cons_succ]
  have hhead : (Fin.cons v0 vs : Fin (c + 1) → TangentSpace I x) 0 = v0 := by simp [Fin.cons_zero]
  rw [htail, hhead, ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
lemma slotInsertHomTensorRSFib_apply_toModel (r a c : ℕ) (x : M)
    (A : TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x) (D : TensorRSSpace r (a + 1) I x)
    (Dlow : Tensor0SSpace r I x) (v0 : E) (vs : Fin c → E) :
    Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace (c + 1) I x from
          slotInsertHomTensorRSFib (I := I) (M := M) r a c x A D) Dlow) (Fin.cons v0 vs) =
      Tensor0SSpace.toModel
        ((show Tensor0SSpace r I x →L[ℝ] Tensor0SSpace c I x from
          A ((covGradBundleEquiv (I := I) (M := M) r a x).symm D
            ((tangentSpaceModelContinuousLinearEquiv (I := I) x).symm v0))) Dlow) vs := by
  rw [slotInsertHomTensorRSFib_apply (I := I) (M := M) r a c x A D]
  rw [covGradBundleEquiv_apply_toModel (I := I) (M := M) r c x
    (A.comp ((covGradBundleEquiv (I := I) (M := M) r a x).symm D)) Dlow (Fin.cons v0 vs)]
  have htail : Matrix.vecTail (Fin.cons v0 vs : Fin (c + 1) → E) = vs := by
    funext j
    simp [Matrix.vecTail, Fin.cons_succ]
  have hhead : (Fin.cons v0 vs : Fin (c + 1) → E) 0 = v0 := by
    simp [Fin.cons_zero]
  rw [htail, hhead, ContinuousLinearMap.comp_apply]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
private theorem slotInsertHomTensorRSFib_apply_apply_contMDiff (r a c : ℕ)
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x))) :
    letI : NormedAddCommGroup (TensorRSModel r (a + 1) ℝ E) :=
      tensorRSModelNormedAddCommGroup r (a + 1)
    letI : NormedSpace ℝ (TensorRSModel r (a + 1) ℝ E) :=
      tensorRSModelNormedSpace r (a + 1)
    letI := tensorRSBundleTopology (I := I) (M := M) r (a + 1)
    letI := tensorRSBundleFiber (I := I) (M := M) r (a + 1)
    letI := tensorRSBundle_vector (I := I) (M := M) r (a + 1)
    letI := tensorRSBundle_smooth (I := I) (M := M) ∞ r (a + 1)
    ∀ (D : Cₛ^∞⟮I; TensorRSModel r (a + 1) ℝ E,
        (fun z : M => TensorRSSpace r (a + 1) I z)⟯)
      (Y : Cₛ^∞⟮I; E, (TangentSpace I : M → Type _)⟯),
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r c I z) x
        ((Ψ x) ((covGradBundleEquiv (I := I) (M := M) r a x).symm (D x) (Y x)))) := by
  let : NormedAddCommGroup (TensorRSModel r (a + 1) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (a + 1)
  let : NormedSpace ℝ (TensorRSModel r (a + 1) ℝ E) :=
    tensorRSModelNormedSpace r (a + 1)
  let := tensorRSBundleTopology (I := I) (M := M) r (a + 1)
  let := tensorRSBundleFiber (I := I) (M := M) r (a + 1)
  let := tensorRSBundle_vector (I := I) (M := M) r (a + 1)
  let := tensorRSBundle_smooth (I := I) (M := M) ∞ r (a + 1)
  intro D Y
  have hH :=
    (covGradBundleEquiv_symm_contMDiff_totalSpace (I := I) (M := M) r a).comp D.contMDiff
  have hstep1 := ContMDiff.clm_bundle_apply (b := id) hH Y.contMDiff
  have hstep2 := ContMDiff.clm_bundle_apply (b := id) hΨ hstep1
  refine hstep2.congr ?_
  intro x
  rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
private theorem slotInsertHomTensorRSFib_apply_contMDiff (r a c : ℕ)
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x))) :
    letI : NormedAddCommGroup (TensorRSModel r (a + 1) ℝ E) :=
      tensorRSModelNormedAddCommGroup r (a + 1)
    letI : NormedSpace ℝ (TensorRSModel r (a + 1) ℝ E) :=
      tensorRSModelNormedSpace r (a + 1)
    letI := tensorRSBundleTopology (I := I) (M := M) r (a + 1)
    letI := tensorRSBundleFiber (I := I) (M := M) r (a + 1)
    letI := tensorRSBundle_vector (I := I) (M := M) r (a + 1)
    letI := tensorRSBundle_smooth (I := I) (M := M) ∞ r (a + 1)
    ∀ (D : Cₛ^∞⟮I; TensorRSModel r (a + 1) ℝ E,
      (fun z : M => TensorRSSpace r (a + 1) I z)⟯),
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TensorRSSpace r c I z) x
        ((Ψ x).comp ((covGradBundleEquiv (I := I) (M := M) r a x).symm (D x)))) := by
  let : NormedAddCommGroup (TensorRSModel r (a + 1) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (a + 1)
  let : NormedSpace ℝ (TensorRSModel r (a + 1) ℝ E) :=
    tensorRSModelNormedSpace r (a + 1)
  let := tensorRSBundleTopology (I := I) (M := M) r (a + 1)
  let := tensorRSBundleFiber (I := I) (M := M) r (a + 1)
  let := tensorRSBundle_vector (I := I) (M := M) r (a + 1)
  let := tensorRSBundle_smooth (I := I) (M := M) ∞ r (a + 1)
  intro D
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₁ := TangentSpace I) (V₂ := fun z : M => TensorRSSpace r c I z)
    (φ := fun x => (Ψ x).comp ((covGradBundleEquiv (I := I) (M := M) r a x).symm (D x)))
  intro Y
  exact slotInsertHomTensorRSFib_apply_apply_contMDiff (I := I) (M := M) r a c Ψ hΨ D Y

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
theorem covGradBundleEquiv_section_contMDiff (r c : ℕ)
    (G : Π x : M, TangentSpace I x →L[ℝ] TensorRSSpace r c I x)
    (hG : ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TangentSpace I z →L[ℝ] TensorRSSpace r c I z) x (G x))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (c + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (c + 1) ℝ E)
        (E := fun z : M => TensorRSSpace r (c + 1) I z) x
        (covGradBundleEquiv (I := I) (M := M) r c x (G x))) := by
  let : NormedAddCommGroup (TensorRSModel r (c + 1) ℝ E) :=
    tensorRSModelNormedAddCommGroup r (c + 1)
  let : NormedSpace ℝ (TensorRSModel r (c + 1) ℝ E) :=
    tensorRSModelNormedSpace r (c + 1)
  let := tensorRSBundleTopology (I := I) (M := M) r (c + 1)
  let := tensorRSBundleFiber (I := I) (M := M) r (c + 1)
  let := tensorRSBundle_vector (I := I) (M := M) r (c + 1)
  let := tensorRSBundle_smooth (I := I) (M := M) ∞ r (c + 1)
  have hcomp :=
    (covGradBundleSmoothEquiv (I := I) (M := M) r c).toDiffeomorph.contMDiff.comp hG
  refine hcomp.congr ?_
  intro x
  rw [Function.comp_apply,
    covGradBundleSmoothEquiv_toDiffeomorph_apply (I := I) (M := M) r c x (G x)]

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [SigmaCompactSpace M] in
theorem slotInsertHomTensorRSFib_contMDiff (r a c : ℕ)
    (Ψ : Π x : M, TensorRSSpace r a I x →L[ℝ] TensorRSSpace r c I x)
    (hΨ : ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r a ℝ E →L[ℝ] TensorRSModel r c ℝ E)
        (E := fun z : M => TensorRSSpace r a I z →L[ℝ] TensorRSSpace r c I z) x (Ψ x))) :
    ContMDiff I (I.prod 𝓘(ℝ, TensorRSModel r (a + 1) ℝ E →L[ℝ] TensorRSModel r (c + 1) ℝ E)) ∞
      (fun x : M => TotalSpace.mk' (TensorRSModel r (a + 1) ℝ E →L[ℝ] TensorRSModel r (c + 1) ℝ E)
        (E := fun z : M => TensorRSSpace r (a + 1) I z →L[ℝ] TensorRSSpace r (c + 1) I z) x
        (slotInsertHomTensorRSFib (I := I) (M := M) r a c x (Ψ x))) := by
  apply contMDiff_clm_section_of_pointwise (I := I) (M := M)
    (V₁ := fun z : M => TensorRSSpace r (a + 1) I z)
    (V₂ := fun z : M => TensorRSSpace r (c + 1) I z)
    (φ := fun x => slotInsertHomTensorRSFib (I := I) (M := M) r a c x (Ψ x))
  intro D
  have hG := slotInsertHomTensorRSFib_apply_contMDiff (I := I) (M := M) r a c Ψ hΨ D
  have hcov := covGradBundleEquiv_section_contMDiff (I := I) (M := M) r c
    (fun x => (Ψ x).comp ((covGradBundleEquiv (I := I) (M := M) r a x).symm (D x))) hG
  refine hcov.congr ?_
  intro x
  rfl

end Connection
end Geometry
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Tensor/CovGrad/HomTensor/Application.lean ======
