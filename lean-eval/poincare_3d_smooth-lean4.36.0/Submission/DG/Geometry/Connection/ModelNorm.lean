-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/BundleModelNorm.lean, DifferentialGeometry/Geometry/Metric/HomModelNorm.lean, DifferentialGeometry/Geometry/Connection/ModelNorm.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.VectorBundle.MDifferentiable
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Submission.DG.Geometry.Metric.MetricFiberData.Topology
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/BundleModelNorm.lean ======
section


noncomputable section

open DifferentialGeometry.Tensor0SBundle (MetricFiberData)
open scoped Manifold ContDiff

namespace Bundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

section VectorBundle

variable {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [oldVector : VectorBundle ℝ F V]

theorem vector_bundle_model_metric (D : MetricFiberData F) :
    letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ F :=
      @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
        _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                let : NormedSpace ℝ F := oldSpace
                infer_instance) _ _ D
    VectorBundle ℝ F V := by
  let newNorm : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := newNorm.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ F :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  refine ⟨?_, ?_⟩
  · exact oldVector.trivialization_linear'
  · exact oldVector.continuousOn_coordChange'

theorem contMDiffVectorBundle_model_metric {n : ℕ∞ω}
    [oldSmooth : ContMDiffVectorBundle n F V IB] (D : MetricFiberData F) :
    letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ F :=
      @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
        _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                let : NormedSpace ℝ F := oldSpace
                infer_instance) _ _ D
    letI : VectorBundle ℝ F V :=
      @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
    ContMDiffVectorBundle n F V IB := by
  let endNorm₀ : NormedAddCommGroup (F →L[ℝ] F) := inferInstance
  let endSpace₀ : NormedSpace ℝ (F →L[ℝ] F) := inferInstance
  let newNorm : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := newNorm.toSeminormedAddCommGroup
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  let : VectorBundle ℝ F V :=
    @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
  let endNorm₁ : NormedAddCommGroup (F →L[ℝ] F) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ F F
      newNorm newNorm _ _ newInner.toNormedSpace newInner.toNormedSpace _ _
  let : SeminormedAddCommGroup (F →L[ℝ] F) := endNorm₁.toSeminormedAddCommGroup
  let endSpace₁ : NormedSpace ℝ (F →L[ℝ] F) := inferInstance
  refine ⟨?_⟩
  intro e e' _ _
  have hend := @ContinuousLinearMap.contMDiff ℝ _
    (F →L[ℝ] F) endNorm₀ endSpace₀ (F →L[ℝ] F) endNorm₁ endSpace₁ n
    (ContinuousLinearMap.id ℝ (F →L[ℝ] F))
  exact @ContMDiff.comp_contMDiffOn ℝ _ EB _ _ HB _ IB B _
    (F →L[ℝ] F) endNorm₀ endSpace₀ (F →L[ℝ] F) _ _ (F →L[ℝ] F) _
    (F →L[ℝ] F) endNorm₁ endSpace₁ (F →L[ℝ] F) _ _ (F →L[ℝ] F) _
    _ _ _ n _ _ _ hend (oldSmooth.contMDiffOn_coordChangeL e e')

end VectorBundle

theorem contMDiffWithinAt_model_metric_iff (D : MetricFiberData F)
    {n : ℕ∞ω} {f : B → F} {s : Set B} {x : B} :
    (letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology;
      letI : InnerProductSpace ℝ F :=
        @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
          _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                  let : NormedSpace ℝ F := oldSpace
                  infer_instance) _ _ D;
      ContMDiffWithinAt IB 𝓘(ℝ, F) n f s x) ↔
    ContMDiffWithinAt IB 𝓘(ℝ, F) n f s x := by
  let newNorm := D.toNormedAddCommGroupOfTopology
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  have hfwd := @ContinuousLinearMap.contMDiff ℝ _ F oldNorm oldSpace F newNorm
    newInner.toNormedSpace n (ContinuousLinearMap.id ℝ F)
  have hbwd := @ContinuousLinearMap.contMDiff ℝ _ F newNorm newInner.toNormedSpace F oldNorm
    oldSpace n (ContinuousLinearMap.id ℝ F)
  constructor
  · intro hf
    exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EB _ _ HB _ IB B _
      F newNorm newInner.toNormedSpace F _ _ F _ F oldNorm oldSpace F _ _ F _
      _ _ _ f s n _ x (hbwd (f x)) hf
  · intro hf
    exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EB _ _ HB _ IB B _
      F oldNorm oldSpace F _ _ F _ F newNorm newInner.toNormedSpace F _ _ F _
      _ _ _ f s n _ x (hfwd (f x)) hf

theorem mdifferentiableAt_model_metric_iff (D : MetricFiberData F)
    {f : B → F} {x : B} :
    (letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology;
      letI : InnerProductSpace ℝ F :=
        @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
          _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                  let : NormedSpace ℝ F := oldSpace
                  infer_instance) _ _ D;
      MDifferentiableAt IB 𝓘(ℝ, F) f x) ↔
    MDifferentiableAt IB 𝓘(ℝ, F) f x := by
  let newNorm := D.toNormedAddCommGroupOfTopology
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  have hfwd := @ContinuousLinearMap.mdifferentiableAt ℝ _ F oldNorm oldSpace F newNorm
    newInner.toNormedSpace (ContinuousLinearMap.id ℝ F) (f x)
  have hbwd := @ContinuousLinearMap.mdifferentiableAt ℝ _ F newNorm newInner.toNormedSpace F oldNorm
    oldSpace (ContinuousLinearMap.id ℝ F) (f x)
  constructor
  · intro hf
    exact @MDifferentiableAt.comp ℝ _ EB _ _ HB _ IB B _ _
      F newNorm newInner.toNormedSpace F _ _ F _ _ F oldNorm oldSpace F _ _ F _ _
      f x _ hbwd hf
  · intro hf
    exact @MDifferentiableAt.comp ℝ _ EB _ _ HB _ IB B _ _
      F oldNorm oldSpace F _ _ F _ _ F newNorm newInner.toNormedSpace F _ _ F _ _
      f x _ hfwd hf

section TotalSpace

variable {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, TopologicalSpace (V x)] [FiberBundle F V]

theorem contMDiffWithinAt_totalSpace_model_metric_iff (D : MetricFiberData F)
    {n : ℕ∞ω} {f : A → TotalSpace F V} {s : Set A} {x : A} :
    (letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology;
      letI : InnerProductSpace ℝ F :=
        @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
          _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                  let : NormedSpace ℝ F := oldSpace
                  infer_instance) _ _ D;
      ContMDiffWithinAt IA (IB.prod 𝓘(ℝ, F)) n f s x) ↔
    ContMDiffWithinAt IA (IB.prod 𝓘(ℝ, F)) n f s x := by
  let newNorm := D.toNormedAddCommGroupOfTopology
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  rw [@contMDiffWithinAt_totalSpace n ℝ B F A V _ newNorm newInner.toNormedSpace
      _ _ EB _ _ HB _ IB EA _ _ HA _ IA _ _ _ _ _ f s x,
    @contMDiffWithinAt_totalSpace n ℝ B F A V _ oldNorm oldSpace
      _ _ EB _ _ HB _ IB EA _ _ HA _ IA _ _ _ _ _ f s x]
  exact and_congr_right fun _ => @contMDiffWithinAt_model_metric_iff EA _ _ HA _ IA A _ _
    F oldNorm oldSpace _ D n _ s x

theorem mdifferentiableAt_totalSpace_model_metric_iff (D : MetricFiberData F)
    {f : A → TotalSpace F V} {x : A} :
    (letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology;
      letI : InnerProductSpace ℝ F :=
        @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
          _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                  let : NormedSpace ℝ F := oldSpace
                  infer_instance) _ _ D;
      MDifferentiableAt IA (IB.prod 𝓘(ℝ, F)) f x) ↔
    MDifferentiableAt IA (IB.prod 𝓘(ℝ, F)) f x := by
  let newNorm := D.toNormedAddCommGroupOfTopology
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  rw [@mdifferentiableAt_totalSpace ℝ B F A V _ newNorm newInner.toNormedSpace
      _ _ EB _ _ HB _ IB EA _ _ HA _ IA _ _ _ _ _ f x,
    @mdifferentiableAt_totalSpace ℝ B F A V _ oldNorm oldSpace
      _ _ EB _ _ HB _ IB EA _ _ HA _ IA _ _ _ _ _ f x]
  exact and_congr_right fun _ => @mdifferentiableAt_model_metric_iff EA _ _ HA _ IA A _ _
    F oldNorm oldSpace _ D _ x

end TotalSpace

variable {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [oldVector : VectorBundle ℝ F V]

theorem isContMDiffRiemannianBundle_model_metric (D : MetricFiberData F)
    {n : ℕ∞ω} [hc : IsContMDiffRiemannianBundle IB n F V] :
    letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ F :=
      @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
        _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                let : NormedSpace ℝ F := oldSpace
                infer_instance) _ _ D
    letI : VectorBundle ℝ F V :=
      @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
    IsContMDiffRiemannianBundle IB n F V := by
  obtain ⟨g, hg, hinner⟩ := hc.exists_contMDiff
  let norm₀ : Unit → NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := fun _ => inferInstance
  let space₀ : Unit → @NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) _ (norm₀ ()).toSeminormedAddCommGroup :=
    fun _ => inferInstance
  have hOld := fun x => (@contMDiffWithinAt_totalSpace n ℝ B (F →L[ℝ] F →L[ℝ] ℝ) B
    (fun x => V x →L[ℝ] V x →L[ℝ] ℝ) _ (norm₀ ()) (space₀ ()) _ _
    EB _ _ HB _ IB EB _ _ HB _ IB _ _ _ _ _ _ Set.univ x).mp
    ((hg x).contMDiffWithinAt (s := Set.univ))
  let newNorm := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := newNorm.toSeminormedAddCommGroup
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  let : VectorBundle ℝ F V :=
    @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
  let norm₁ : NormedAddCommGroup (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
  let space₁ : NormedSpace ℝ (F →L[ℝ] F →L[ℝ] ℝ) := inferInstance
  refine ⟨g, ?_, hinner⟩
  intro x
  rw [← contMDiffWithinAt_univ]
  apply (@contMDiffWithinAt_totalSpace n ℝ B (F →L[ℝ] F →L[ℝ] ℝ) B
    (fun x => V x →L[ℝ] V x →L[ℝ] ℝ) _ norm₁ space₁ _ _
    EB _ _ HB _ IB EB _ _ HB _ IB _ _ _ _ _ _ Set.univ x).mpr
  refine ⟨(hOld x).1, ?_⟩
  have hid := @ContinuousLinearMap.contMDiff ℝ _ (F →L[ℝ] F →L[ℝ] ℝ) (norm₀ ()) (space₀ ())
    (F →L[ℝ] F →L[ℝ] ℝ) norm₁ space₁ n (ContinuousLinearMap.id ℝ (F →L[ℝ] F →L[ℝ] ℝ))
  exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EB _ _ HB _ IB B _
    (F →L[ℝ] F →L[ℝ] ℝ) (norm₀ ()) (space₀ ()) (F →L[ℝ] F →L[ℝ] ℝ) _ _ (F →L[ℝ] F →L[ℝ] ℝ) _
    (F →L[ℝ] F →L[ℝ] ℝ) norm₁ space₁ (F →L[ℝ] F →L[ℝ] ℝ) _ _ (F →L[ℝ] F →L[ℝ] ℝ) _
    _ _ _ _ Set.univ n _ x (hid _) (hOld x).2

end Bundle
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/BundleModelNorm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/HomModelNorm.lean ======
section


noncomputable section

open DifferentialGeometry.Tensor0SBundle (MetricFiberData)
open scoped Manifold ContDiff

namespace Bundle

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA]
  {HA : Type*} [TopologicalSpace HA] {IA : ModelWithCorners ℝ EA HA}
  {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [oldVector : VectorBundle ℝ F V]
  {G : Type*} [gNorm : NormedAddCommGroup G] [gSpace : NormedSpace ℝ G]
  {W : B → Type*} [TopologicalSpace (TotalSpace G W)]
  [∀ x, NormedAddCommGroup (W x)] [∀ x, NormedSpace ℝ (W x)]
  [FiberBundle G W] [gVector : VectorBundle ℝ G W]

theorem contMDiffWithinAt_hom_totalSpace_model_metric_iff (D : MetricFiberData F)
    {n : ℕ∞ω} {f : A → TotalSpace (G →L[ℝ] F) (fun x => W x →L[ℝ] V x)}
    {s : Set A} {x : A} :
    (letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology;
      letI : InnerProductSpace ℝ F :=
        @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
          _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                  let : NormedSpace ℝ F := oldSpace
                  infer_instance) _ _ D;
      letI : VectorBundle ℝ F V :=
        @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D;
      ContMDiffWithinAt IA (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n f s x) ↔
    ContMDiffWithinAt IA (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n f s x := by
  let homNorm₀ : NormedAddCommGroup (G →L[ℝ] F) := inferInstance
  let homSpace₀ : NormedSpace ℝ (G →L[ℝ] F) := inferInstance
  have hOld := @contMDiffWithinAt_totalSpace n ℝ B (G →L[ℝ] F) A
    (fun x => W x →L[ℝ] V x) _ homNorm₀ homSpace₀ _ _ EB _ _ HB _ IB EA _ _ HA _ IA
    _ _ _ _ _ f s x
  let newNorm := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := newNorm.toSeminormedAddCommGroup
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  let : VectorBundle ℝ F V :=
    @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
  let homNorm₁ : NormedAddCommGroup (G →L[ℝ] F) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ G F _ newNorm _ _ _ newInner.toNormedSpace _ _
  let : SeminormedAddCommGroup (G →L[ℝ] F) := homNorm₁.toSeminormedAddCommGroup
  let homSpace₁ : NormedSpace ℝ (G →L[ℝ] F) := inferInstance
  rw [@contMDiffWithinAt_totalSpace n ℝ B (G →L[ℝ] F) A (fun x => W x →L[ℝ] V x)
      _ homNorm₁ homSpace₁ _ _ EB _ _ HB _ IB EA _ _ HA _ IA _ _ _ _ _ f s x,
    hOld]
  apply and_congr_right
  intro _
  have hfwd := @ContinuousLinearMap.contMDiff ℝ _ (G →L[ℝ] F) homNorm₀ homSpace₀
    (G →L[ℝ] F) homNorm₁ homSpace₁ n (ContinuousLinearMap.id ℝ (G →L[ℝ] F))
  have hbwd := @ContinuousLinearMap.contMDiff ℝ _ (G →L[ℝ] F) homNorm₁ homSpace₁
    (G →L[ℝ] F) homNorm₀ homSpace₀ n (ContinuousLinearMap.id ℝ (G →L[ℝ] F))
  constructor
  · intro hf
    exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EA _ _ HA _ IA A _
      (G →L[ℝ] F) homNorm₁ homSpace₁ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      (G →L[ℝ] F) homNorm₀ homSpace₀ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      _ _ _ _ s n _ x (hbwd _) hf
  · intro hf
    exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EA _ _ HA _ IA A _
      (G →L[ℝ] F) homNorm₀ homSpace₀ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      (G →L[ℝ] F) homNorm₁ homSpace₁ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      _ _ _ _ s n _ x (hfwd _) hf

theorem contMDiffWithinAt_hom_totalSpace_model_metric_both_iff [FiniteDimensional ℝ G]
    (D : MetricFiberData F) (Dg : MetricFiberData G)
    {n : ℕ∞ω} {f : A → TotalSpace (G →L[ℝ] F) (fun x => W x →L[ℝ] V x)}
    {s : Set A} {x : A} :
    (letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology;
      letI : InnerProductSpace ℝ F :=
        @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
          _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                  let : NormedSpace ℝ F := oldSpace
                  infer_instance) _ _ D;
      letI : VectorBundle ℝ F V :=
        @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D;
      letI : NormedAddCommGroup G := Dg.toNormedAddCommGroupOfTopology;
      letI : InnerProductSpace ℝ G :=
        @MetricFiberData.toInnerProductSpaceOfTopology G gNorm.toAddCommGroup gSpace.toModule
          _ _ (by let : SeminormedAddCommGroup G := gNorm.toSeminormedAddCommGroup
                  let : NormedSpace ℝ G := gSpace
                  infer_instance) _ _ Dg;
      letI : VectorBundle ℝ G W :=
        @vector_bundle_model_metric B _ G gNorm gSpace _ W _ _ _ _ gVector Dg;
      ContMDiffWithinAt IA (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n f s x) ↔
    ContMDiffWithinAt IA (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n f s x := by
  let norm₀ : Unit → NormedAddCommGroup (G →L[ℝ] F) := fun _ => inferInstance
  let space₀ : Unit → @NormedSpace ℝ (G →L[ℝ] F) _ (norm₀ ()).toSeminormedAddCommGroup :=
    fun _ => inferInstance
  have hOld := @contMDiffWithinAt_totalSpace n ℝ B (G →L[ℝ] F) A
    (fun x => W x →L[ℝ] V x) _ (norm₀ ()) (space₀ ()) _ _ EB _ _ HB _ IB EA _ _ HA _ IA
    _ _ _ _ _ f s x
  let newNorm := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := newNorm.toSeminormedAddCommGroup
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  let : VectorBundle ℝ F V :=
    @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
  let newGNorm := Dg.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup G := newGNorm.toSeminormedAddCommGroup
  let newGInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology G gNorm.toAddCommGroup gSpace.toModule
      _ _ (by let : SeminormedAddCommGroup G := gNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ G := gSpace
              infer_instance) _ _ Dg
  let : VectorBundle ℝ G W :=
    @vector_bundle_model_metric B _ G gNorm gSpace _ W _ _ _ _ gVector Dg
  let norm₁ : NormedAddCommGroup (G →L[ℝ] F) := inferInstance
  let space₁ : NormedSpace ℝ (G →L[ℝ] F) := inferInstance
  rw [@contMDiffWithinAt_totalSpace n ℝ B (G →L[ℝ] F) A (fun x => W x →L[ℝ] V x)
      _ norm₁ space₁ _ _ EB _ _ HB _ IB EA _ _ HA _ IA _ _ _ _ _ f s x, hOld]
  apply and_congr_right
  intro _
  have hfwd := @ContinuousLinearMap.contMDiff ℝ _ (G →L[ℝ] F) (norm₀ ()) (space₀ ())
    (G →L[ℝ] F) norm₁ space₁ n (ContinuousLinearMap.id ℝ (G →L[ℝ] F))
  have hbwd := @ContinuousLinearMap.contMDiff ℝ _ (G →L[ℝ] F) norm₁ space₁
    (G →L[ℝ] F) (norm₀ ()) (space₀ ()) n (ContinuousLinearMap.id ℝ (G →L[ℝ] F))
  constructor
  · intro hf
    exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EA _ _ HA _ IA A _
      (G →L[ℝ] F) norm₁ space₁ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      (G →L[ℝ] F) (norm₀ ()) (space₀ ()) (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      _ _ _ _ s n _ x (hbwd _) hf
  · intro hf
    exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EA _ _ HA _ IA A _
      (G →L[ℝ] F) (norm₀ ()) (space₀ ()) (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      (G →L[ℝ] F) norm₁ space₁ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      _ _ _ _ s n _ x (hfwd _) hf

omit [FiniteDimensional ℝ F] in
theorem contMDiffWithinAt_hom_totalSpace_domain_model_metric_iff [FiniteDimensional ℝ G]
    (D : MetricFiberData G)
    {n : ℕ∞ω} {f : A → TotalSpace (G →L[ℝ] F) (fun x => W x →L[ℝ] V x)}
    {s : Set A} {x : A} :
    (letI : NormedAddCommGroup G := D.toNormedAddCommGroupOfTopology;
      letI : InnerProductSpace ℝ G :=
        @MetricFiberData.toInnerProductSpaceOfTopology G gNorm.toAddCommGroup gSpace.toModule
          _ _ (by let : SeminormedAddCommGroup G := gNorm.toSeminormedAddCommGroup
                  let : NormedSpace ℝ G := gSpace
                  infer_instance) _ _ D;
      letI : VectorBundle ℝ G W :=
        @vector_bundle_model_metric B _ G gNorm gSpace _ W _ _ _ _ gVector D;
      ContMDiffWithinAt IA (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n f s x) ↔
    ContMDiffWithinAt IA (IB.prod 𝓘(ℝ, G →L[ℝ] F)) n f s x := by
  let homNorm₀ : NormedAddCommGroup (G →L[ℝ] F) := inferInstance
  let homSpace₀ : NormedSpace ℝ (G →L[ℝ] F) := inferInstance
  have hOld := @contMDiffWithinAt_totalSpace n ℝ B (G →L[ℝ] F) A
    (fun x => W x →L[ℝ] V x) _ homNorm₀ homSpace₀ _ _ EB _ _ HB _ IB EA _ _ HA _ IA
    _ _ _ _ _ f s x
  let newNorm := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup G := newNorm.toSeminormedAddCommGroup
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology G gNorm.toAddCommGroup gSpace.toModule
      _ _ (by let : SeminormedAddCommGroup G := gNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ G := gSpace
              infer_instance) _ _ D
  let : VectorBundle ℝ G W :=
    @vector_bundle_model_metric B _ G gNorm gSpace _ W _ _ _ _ gVector D
  let homNorm₁ : NormedAddCommGroup (G →L[ℝ] F) :=
    @ContinuousLinearMap.toNormedAddCommGroup ℝ ℝ G F newNorm _ _ _ newInner.toNormedSpace _ _ _
  let : SeminormedAddCommGroup (G →L[ℝ] F) := homNorm₁.toSeminormedAddCommGroup
  let homSpace₁ : NormedSpace ℝ (G →L[ℝ] F) := inferInstance
  rw [@contMDiffWithinAt_totalSpace n ℝ B (G →L[ℝ] F) A (fun x => W x →L[ℝ] V x)
      _ homNorm₁ homSpace₁ _ _ EB _ _ HB _ IB EA _ _ HA _ IA _ _ _ _ _ f s x,
    hOld]
  apply and_congr_right
  intro _
  have hfwd := @ContinuousLinearMap.contMDiff ℝ _ (G →L[ℝ] F) homNorm₀ homSpace₀
    (G →L[ℝ] F) homNorm₁ homSpace₁ n (ContinuousLinearMap.id ℝ (G →L[ℝ] F))
  have hbwd := @ContinuousLinearMap.contMDiff ℝ _ (G →L[ℝ] F) homNorm₁ homSpace₁
    (G →L[ℝ] F) homNorm₀ homSpace₀ n (ContinuousLinearMap.id ℝ (G →L[ℝ] F))
  constructor
  · intro hf
    exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EA _ _ HA _ IA A _
      (G →L[ℝ] F) homNorm₁ homSpace₁ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      (G →L[ℝ] F) homNorm₀ homSpace₀ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      _ _ _ _ s n _ x (hbwd _) hf
  · intro hf
    exact @ContMDiffAt.comp_contMDiffWithinAt ℝ _ EA _ _ HA _ IA A _
      (G →L[ℝ] F) homNorm₀ homSpace₀ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      (G →L[ℝ] F) homNorm₁ homSpace₁ (G →L[ℝ] F) _ _ (G →L[ℝ] F) _
      _ _ _ _ s n _ x (hfwd _) hf

end Bundle
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/HomModelNorm.lean ======

-- ====== begin DifferentialGeometry/Geometry/Connection/ModelNorm.lean ======
section


noncomputable section

open Bundle
open DifferentialGeometry.Tensor0SBundle (MetricFiberData)
open scoped Manifold ContDiff

namespace CovariantDerivative

variable {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
  [FiniteDimensional ℝ F]

section NormedFibers

variable {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)] [FiberBundle F V]

def withModelMetric (D : MetricFiberData F) (c : CovariantDerivative IB F V) :
    letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ F :=
      @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
        _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                let : NormedSpace ℝ F := oldSpace
                infer_instance) _ _ D
    CovariantDerivative IB F V := by
  let cfun := c.toFun
  have hc := c.isCovariantDerivativeOnUniv
  let newNorm := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := newNorm.toSeminormedAddCommGroup
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  refine ⟨cfun, ?_⟩
  constructor
  · intro σ τ x hσ hτ hx
    exact @IsCovariantDerivativeOn.add ℝ _ EB _ _ HB _ IB B _ _ F oldNorm oldSpace
      V _ _ _ _ _ _ _ _ _ hc σ τ x
      ((@mdifferentiableAt_totalSpace_model_metric_iff EB _ _ HB _ IB B _ _
      EB _ _ HB _ IB B _ _
        F oldNorm oldSpace _ V _ _ _ D _ x).mp hσ)
      ((@mdifferentiableAt_totalSpace_model_metric_iff EB _ _ HB _ IB B _ _
      EB _ _ HB _ IB B _ _
        F oldNorm oldSpace _ V _ _ _ D _ x).mp hτ) hx
  · intro σ f x hσ hf hx
    exact @IsCovariantDerivativeOn.leibniz ℝ _ EB _ _ HB _ IB B _ _ F oldNorm oldSpace
      V _ _ _ _ _ _ _ _ _ hc σ f x
      ((@mdifferentiableAt_totalSpace_model_metric_iff EB _ _ HB _ IB B _ _
      EB _ _ HB _ IB B _ _
        F oldNorm oldSpace _ V _ _ _ D _ x).mp hσ) hf hx

theorem withModelMetric_apply (D : MetricFiberData F)
    (c : CovariantDerivative IB F V) (σ : ∀ x, V x) (x : B) :
    withModelMetric D c σ x = c σ x := rfl

theorem withModelMetric_contMDiff [IsManifold IB 1 B] [oldVector : VectorBundle ℝ F V]
    (D : MetricFiberData F) (c : CovariantDerivative IB F V)
    {n : ℕ∞ω} [hc : ContMDiffCovariantDerivative c n] :
    letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ F :=
      @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
        _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                let : NormedSpace ℝ F := oldSpace
                infer_instance) _ _ D
    letI : VectorBundle ℝ F V :=
      @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
    ContMDiffCovariantDerivative
      (@withModelMetric EB _ _ HB _ IB B _ _ F oldNorm oldSpace _ V _ _ _ _ D c) n := by
  have hsmooth := @ContMDiffCovariantDerivativeOn.contMDiff ℝ _ EB _ _ HB _ IB B _ _
    F oldNorm oldSpace V _ _ _ _ _ _ _ _ _ n c.toFun Set.univ hc.contMDiff
  let newNorm := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := newNorm.toSeminormedAddCommGroup
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  let : VectorBundle ℝ F V :=
    @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
  constructor
  constructor
  intro σ hσ
  have hσold := fun y hy =>
    (@contMDiffWithinAt_totalSpace_model_metric_iff EB _ _ HB _ IB B _ _
      EB _ _ HB _ IB B _ _
      F oldNorm oldSpace _ V _ _ _ D (n + 1) _ Set.univ y).mp (hσ y hy)
  have hcovσ := hsmooth hσold
  intro x hx
  let : ∀ y : B, NormedAddCommGroup (TangentSpace IB y) := fun y =>
    { toNorm := inferInstanceAs (Norm EB)
      toAddCommGroup := instAddCommGroupTangentSpace IB y
      toMetricSpace :=
        let m : MetricSpace (TangentSpace IB y) := inferInstanceAs (MetricSpace EB)
        m.replaceTopology (by rfl)
      dist_eq := by
        intro v w
        unfold TangentSpace at v w ⊢
        exact NormedAddCommGroup.dist_eq v w }
  let : ∀ y : B, NormedSpace ℝ (TangentSpace IB y) := fun y =>
    { toModule := instModuleTangentSpace IB y
      norm_smul_le := by
        intro c v
        unfold TangentSpace at v ⊢
        exact norm_smul_le c v }
  let : FiberBundle EB (TangentSpace IB : B → Type _) := TangentSpace.fiberBundle
  exact (@contMDiffWithinAt_hom_totalSpace_model_metric_iff EB _ _ HB _ IB B _ _
      EB _ _ HB _ IB B _ _
    F oldNorm oldSpace _ V _ _ _ _ oldVector EB _ _ (TangentSpace IB : B → Type _) _ _ _ _ _
    D n _ Set.univ x).mpr (hcovσ x hx)

end NormedFibers

variable {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [oldVector : VectorBundle ℝ F V]

theorem withModelMetric_isMetricCompatible [IsManifold IB 1 B]
    [oldSmooth : ContMDiffVectorBundle 1 F V IB]
    [oldMetric : IsContMDiffRiemannianBundle IB 1 F V]
    (D : MetricFiberData F) (c : CovariantDerivative IB F V) (hc : c.IsMetricCompatible) :
    letI : NormedAddCommGroup F := D.toNormedAddCommGroupOfTopology
    letI : InnerProductSpace ℝ F :=
      @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
        _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
                let : NormedSpace ℝ F := oldSpace
                infer_instance) _ _ D
    letI : VectorBundle ℝ F V :=
      @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
    letI : ContMDiffVectorBundle 1 F V IB :=
      @contMDiffVectorBundle_model_metric EB _ _ HB _ IB B _ _
        F oldNorm oldSpace _ V _ _ _ _ oldVector 1 oldSmooth D
    letI : IsContMDiffRiemannianBundle IB 1 F V :=
      @isContMDiffRiemannianBundle_model_metric EB _ _ HB _ IB B _ _
        F oldNorm oldSpace _ V _ _ _ _ oldVector D 1 oldMetric
    (@withModelMetric EB _ _ HB _ IB B _ _ F oldNorm oldSpace _ V _ _ _ _ D c).IsMetricCompatible := by
  have hcompat := fun (x : B) (X : ∀ y, TangentSpace IB y) (σ τ : ∀ y, V y) =>
    (isMetricCompatible_iff c).mp hc (x := x) (X := X) (σ := σ) (τ := τ)
  let vb := @vector_bundle_model_metric B _ F oldNorm oldSpace _ V _ _ _ _ oldVector D
  let svb := @contMDiffVectorBundle_model_metric EB _ _ HB _ IB B _ _
    F oldNorm oldSpace _ V _ _ _ _ oldVector 1 oldSmooth D
  let smetric := @isContMDiffRiemannianBundle_model_metric EB _ _ HB _ IB B _ _
    F oldNorm oldSpace _ V _ _ _ _ oldVector D 1 oldMetric
  let c' := withModelMetric D c
  let newNorm := D.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup F := newNorm.toSeminormedAddCommGroup
  let newInner :=
    @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ D
  let : VectorBundle ℝ F V := vb
  let : ContMDiffVectorBundle 1 F V IB := svb
  let : IsContMDiffRiemannianBundle IB 1 F V := smetric
  apply (isMetricCompatible_iff c').mpr
  intro x X σ τ hX hσ hτ
  exact hcompat x X σ τ hX
    ((@mdifferentiableAt_totalSpace_model_metric_iff EB _ _ HB _ IB B _ _
      EB _ _ HB _ IB B _ _
      F oldNorm oldSpace _ V _ _ _ D _ x).mp hσ)
    ((@mdifferentiableAt_totalSpace_model_metric_iff EB _ _ HB _ IB B _ _
      EB _ _ HB _ IB B _ _
      F oldNorm oldSpace _ V _ _ _ D _ x).mp hτ)

end CovariantDerivative
end
end
-- ====== end DifferentialGeometry/Geometry/Connection/ModelNorm.lean ======
