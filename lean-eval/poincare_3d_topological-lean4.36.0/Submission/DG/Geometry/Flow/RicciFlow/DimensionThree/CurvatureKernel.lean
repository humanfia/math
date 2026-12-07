-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorParallel.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureKernel.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorSectionEvolution
import Submission.DG.Analysis.Parabolic.CurvatureOperatorRank
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorRank
import Submission.DG.Geometry.Curvature.CurvatureOperator.ExteriorPositivity
import Submission.DG.Geometry.Connection.ParallelTransport.SubbundleInvariance
import Submission.DG.Geometry.Connection.ParallelTransport.Kernel
import Submission.DG.Geometry.Connection.MetricCompatibility.ExteriorSubmodule
import Submission.DG.Geometry.Flow.RicciFlow.Estimates.Uhlenbeck.CurvatureOperatorEvolution
import Submission.DG.Geometry.Curvature.DimensionThree.ExteriorKernel
import Submission.DG.Geometry.Flow.RicciFlow.DimensionThree.CurvatureRank
import Submission.DG.Geometry.Curvature.CurvatureOperator.Smoothness
import Submission.DG.Bundle.SmoothSubbundle.Kernel
import Submission.DG.Geometry.Metric.BundleMultilinear
import Submission.DG.Geometry.Connection.ModelNorm

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorParallel.lean ======
section


noncomputable section

namespace DifferentialGeometry.PDE.RicciFlow

open Bundle CovariantDerivative Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Geometry.Operator
open scoped Manifold ContDiff Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [IsContMDiffRiemannianBundle I ∞ F V]

theorem traceNormalizedCurvatureEndomorphism_pullback_kernel_covariantly_invariant_of_constant_rank
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    (ι : ℝ → ∀ x, V x ≃L[ℝ] TangentSpace I x)
    {a b : ℝ} (hreg : Ioo a b ⊆ D.regular)
    (hι : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun p : ℝ × M => TotalSpace.mk' (F →L[ℝ] E) p.2
        (E := fun y => V y →L[ℝ] TangentSpace I y)
        (ι p.1 p.2).toContinuousLinearMap) (Ioo a b ×ˢ (univ : Set M)))
    (hmetric : ∀ t ∈ Ioo a b, ∀ x v w,
      (S.family.metric t).inner x (ι t x v) (ι t x w) = ⟪v, w⟫)
    (hode : ∀ t ∈ Ioo a b, ∀ x v, HasDerivWithinAt (fun s => ι s x v)
      (ricciSharp (S.family.metric t) x (ι t x v)) (Ioo a b) t)
    (hR : ∀ t ∈ Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ t ∈ Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) = q)
    {t : ℝ} (ht : t ∈ Ioo a b) :
    letI : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
    letI := Bundle.ExteriorPower.totalSpaceTopology F V 2
    letI := Bundle.ExteriorPower.fiberBundle F V 2
    letI := Bundle.ExteriorPower.vector_bundle F V 2
    letI := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
    let hιt : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι t y).toContinuousLinearMap) :=
      hι.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨ht, mem_univ y⟩)
    let cov := CovariantDerivative.pullbackFiberwiseLinearEquiv
      (fun y => (ι t y).toLinearEquiv)
      (hιt.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
      (LeviCivita (S.family.metric t))
    let R := fun r y => exteriorPower.traceNormalizedCurvatureEndomorphism
      ((S.base.rm04 r y).compContinuousLinearMap (fun _ => (ι r y).toContinuousLinearMap))
      ((mem_algebraicCurvatureTensorSubmodule.mp
        (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric r) y)).compContinuousLinearMap
          (ι r y).toContinuousLinearMap)
    IsCovariantlyInvariantSubmoduleFamily (cov.exteriorPower 2)
      (fun y => (R t y).ker) := by
  dsimp only
  classical
  let _ : ∀ y, FiniteDimensional ℝ (V y) := fun y => VectorBundle.finiteDimensional ℝ F V y
  let _ := Bundle.ExteriorPower.totalSpaceTopology F V 2
  let _ := Bundle.ExteriorPower.fiberBundle F V 2
  let _ := Bundle.ExteriorPower.vector_bundle F V 2
  let _ := Bundle.ExteriorPower.contMDiffVectorBundle (IB := I) (n := ∞) F V 2
  let _ := Bundle.ExteriorPower.isContMDiffRiemannianBundle (IB := I) (n := ∞) F V 2
  let R := fun r y => exteriorPower.traceNormalizedCurvatureEndomorphism
    ((S.base.rm04 r y).compContinuousLinearMap (fun _ => (ι r y).toContinuousLinearMap))
    ((mem_algebraicCurvatureTensorSubmodule.mp
      (metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.base.metric r) y)).compContinuousLinearMap
        (ι r y).toContinuousLinearMap)
  obtain ⟨A, hA, -, hAspace, -⟩ :=
    exists_traceNormalizedCurvatureEndomorphism_pullback_sections (F := F) S hS ι hreg hι
  have hslice (r : ℝ) (hr : r ∈ Ioo a b) :
      ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
        (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι r y).toContinuousLinearMap) :=
    hι.comp_contMDiff (contMDiff_const.prodMk contMDiff_id) (fun y => ⟨hr, mem_univ y⟩)
  let pull (r : ℝ) (hr : r ∈ Ioo a b) := CovariantDerivative.pullbackFiberwiseLinearEquiv
    (fun y => (ι r y).toLinearEquiv)
    ((hslice r hr).of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)).clm_bundle_map
    (LeviCivita (S.family.metric r))
  have hp (r : ℝ) (hr : r ∈ Ioo a b) :=
    traceNormalizedCurvatureEndomorphism_pullback_section_hasDerivWithinAt_of_ricci_ode
      (F := F) S hS ι hreg hr (hslice r hr) (hmetric r hr) hdim (hode r hr)
  let cov := fun r => if hr : r ∈ Ioo a b then (pull r hr).exteriorPower 2
    else (pull t ht).exteriorPower 2
  have hcovsmooth : ∀ r, ContMDiffCovariantDerivative (cov r) ∞ := by
    intro r
    dsimp only [cov]
    split_ifs with hr
    · exact (hp r hr).1
    · exact (hp t ht).1
  let _ := hcovsmooth
  have hcovmetric : ∀ r, (cov r).IsMetricCompatible := by
    intro r
    dsimp only [cov]
    split_ifs with hr
    · exact (hp r hr).2.1
    · exact (hp t ht).2.1
  have hevol : ∀ r ∈ Ioo a b, ∀ y, HasDerivAt (fun u => A u y)
      (rawBundleEndomorphismConnLap (S.family.metric r) (cov r) (fun z => A r z) y +
        HomConnectionGen.homBundleCovariantDerivativeGen I M
          (⋀[ℝ]^2 F) (fun z => ⋀[ℝ]^2 (V z)) (⋀[ℝ]^2 F) (fun z => ⋀[ℝ]^2 (V z))
          (cov r) (cov r) (fun z => A r z) y 0 +
        (curvatureOperatorReactionEndomorphism3 (A r y).toLinearMap).toContinuousLinearMap) r := by
    intro r hr y
    simpa only [cov, dite_eq_left hr, map_zero, add_zero] using
      ((hp r hr).2.2 A hA y).hasDerivAt (isOpen_Ioo.mem_nhds hr)
  have hArank : ∀ r ∈ Ioo a b, ∀ y, Module.finrank ℝ (A r y).range = q := by
    intro r hr y
    rw [hA r hr y]
    exact (traceNormalizedCurvatureEndomorphism_pullback_finrank_range
      ((VectorBundle.finrank_eq ℝ F V y).trans hdim) (S.family.metric r) y
      ⟨metricRm04At (S.family.metric r) y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) y⟩
      (ι r y) (hmetric r hr y)).trans (hrank r hr y)
  have hApos : ∀ r ∈ Ioo a b, ∀ y, (A r y).IsPositive := by
    intro r hr y
    rw [hA r hr y]
    exact traceNormalizedCurvatureEndomorphism_pullback_isPositive_of_mem_nonnegativeCone
      ⟨metricRm04At (S.family.metric r) y,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) y⟩
      (hR r hr y) (ι r y).toContinuousLinearMap
  have hinv :=
    (DifferentialGeometry.Analysis.Parabolic.curvatureOperator_kernel_parallel_and_reaction_annihilated_of_constant_rank
      S.family.metric cov hcovmetric A hAspace q hArank hApos (fun _ _ => 0) hevol).1 t ht
  have heq : (fun y => (A t y).ker) = fun y => (R t y).ker := by
    funext y
    rw [hA t ht y]
  rw [heq] at hinv
  simpa only [cov, dite_eq_left ht, pull, hslice] using hinv

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Estimates/Uhlenbeck/CurvatureOperatorParallel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureKernel.lean ======
section


noncomputable section

open Bundle
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle (MetricFiberData)
open scoped Manifold ContDiff RealInnerProductSpace

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [oldNorm : NormedAddCommGroup F] [oldSpace : NormedSpace ℝ F]
  [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private theorem curvature_kernel_covariantly_invariant_metric
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    {T : ℝ} (hT : 0 < T) (hreg : Set.Icc 0 T ⊆ D.regular)
    (h : ContMDiffRiemannianMetric I ∞ F V)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric 0).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w)
    (hR : ∀ t ∈ Set.Icc 0 T, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ t ∈ Set.Ioc 0 T,
      IsCovariantlyInvariantSubmoduleFamily
        (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2)
        (fun x => curvatureOperatorKernelAt (S.family.metric t) x
          ⟨metricRm04At (S.family.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y, NormedAddCommGroup (V y) := sourceNorm
  let : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let : IsContMDiffRiemannianBundle I ∞ F V := ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  let m := MetricFiberData.ofFiniteDimensional F
  have hιwithin := fun y =>
    (contMDiffWithinAt_hom_totalSpace_domain_model_metric_iff
      (IA := I) (IB := I) (F := E) (V := TangentSpace I) (W := V) m
      (n := ∞) (f := fun z => TotalSpace.mk' (F →L[ℝ] E) z (ι₀ z).toContinuousLinearMap)
      (s := Set.univ) (x := y)).mpr ((hι₀ y).contMDiffWithinAt (s := Set.univ))
  let vb := vector_bundle_model_metric (V := V) m
  let svb := contMDiffVectorBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let rm := isContMDiffRiemannianBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let : NormedAddCommGroup F := m.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ F := @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ m
  let : VectorBundle ℝ F V := vb
  let : ContMDiffVectorBundle ∞ F V I := svb
  let : IsContMDiffRiemannianBundle I ∞ F V := rm
  have hιnew : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap) :=
    fun y => contMDiffWithinAt_univ.mp (hιwithin y)
  have hex := exists_uhlenbeck_isometry_with_curvatureOperator_rank_and_kernel
    (F := F) (V := V) S hS hdim hT hreg ι₀ hιnew h₀ hR
  rcases hex with ⟨ι, -, -, -, -, hm, hh⟩
  intro t ht
  rcases hh.2.2.2.2.2 t ht with ⟨hιt, hK⟩
  have hD := CovariantDerivative.isMetricCompatible_pullback_leviCivita
    (S.family.metric t) (ι t) (hιt.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) (hm t ⟨ht.1.le, ht.2⟩)
  have htransfer := isCovariantlyInvariantSubmoduleFamily_musical_pullback
    (LeviCivita (S.family.metric t)) (ι t) hιt 2 _ hD hK
  convert htransfer using 1
  funext x
  exact (map_traceNormalizedCurvatureEndomorphism_ker
    ((VectorBundle.finrank_eq ℝ F V x).trans hdim) (S.family.metric t) x
    ⟨metricRm04At (S.family.metric t) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩
    (ι t x) (hm t ⟨ht.1.le, ht.2⟩ x)).symm

private theorem curvature_kernel_covariantly_invariant_on_nonnegative_interval
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {T : ℝ} (hreg : Set.Icc 0 T ⊆ D.regular)
    (hR : ∀ t ∈ Set.Icc 0 T, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∀ t ∈ Set.Ioc 0 T,
      IsCovariantlyInvariantSubmoduleFamily
        (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2)
        (fun x => curvatureOperatorKernelAt (S.family.metric t) x
          ⟨metricRm04At (S.family.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) := by
  intro t ht
  apply curvature_kernel_covariantly_invariant_metric (F := E) (V := TangentSpace I)
    S hS hdim (ht.1.trans_le ht.2) hreg (S.family.metric 0)
    (fun x => ContinuousLinearEquiv.refl ℝ (TangentSpace I x))
    (show ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) from
      (contMDiff_id : ContMDiff I I ∞ (fun x : M => x)).clm_bundle_id)
    (fun _ _ _ => rfl) hR t ht

theorem curvatureOperatorKernelAt_covariantly_invariant_at_later_time
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {s t : ℝ} (hst : s < t) (hreg : Set.Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Set.Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    IsCovariantlyInvariantSubmoduleFamily
      (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2)
      (fun x => curvatureOperatorKernelAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) := by
  have hreg' : Set.Icc 0 (t - s) ⊆ (D.timeShift s).regular := by
    intro r hr
    exact hreg ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hR' : ∀ r ∈ Set.Icc 0 (t - s), ∀ x,
      (⟨metricRm04At ((S.timeShift s).family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule ((S.timeShift s).family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M) := by
    intro r hr x
    exact hR (r + s) ⟨by linarith [hr.1], by linarith [hr.2]⟩ x
  let P (r : ℝ) := IsCovariantlyInvariantSubmoduleFamily
    (CovariantDerivative.alternating (LeviCivita (S.family.metric r)) 2)
    (fun x => curvatureOperatorKernelAt (S.family.metric r) x
      ⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩)
  have h : P (t - s + s) :=
    curvature_kernel_covariantly_invariant_on_nonnegative_interval
      (S.timeShift s) (isSolutionOn_timeShift hS s) hdim hreg' hR'
      (t - s) ⟨sub_pos.mpr hst, le_rfl⟩
  simpa only [sub_add_cancel] using h

theorem exists_covariantly_invariant_curvatureOperatorKernelSubbundle_at_later_time
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {s t : ℝ} (hst : s < t) (hreg : Set.Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Set.Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃ K : ContMDiffVectorSubbundle (I := I) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
        (V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n := ∞),
      (∀ x, K.fiber x = curvatureOperatorKernelAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) ∧
      IsCovariantlyInvariantSubmoduleFamily
        (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2) K.fiber := by
  let g := S.family.metric t
  let A := curvatureOperatorEndomorphismField g (metricRm04 g)
    (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  let : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2) (Module.finBasis ℝ E)).finiteDimensional_of_finite
  let : ∀ x : M, FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) := fun x =>
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  let x₀ : M := Classical.choice (inferInstance : Nonempty M)
  have hdim₂ (x : M) : Module.finrank ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) = 3 := by
    rw [ContinuousAlternatingMap.finrank_continuousAlternatingMap]
    change (Module.finrank ℝ E).choose 2 = 3
    rw [hdim]
    norm_num
  have hker : ∀ x, Module.finrank ℝ (A x).ker = Module.finrank ℝ (A x₀).ker := by
    intro x
    have hx := (A x).toLinearMap.finrank_range_add_finrank_ker
    have h₀ := (A x₀).toLinearMap.finrank_range_add_finrank_ker
    rw [hdim₂ x] at hx
    rw [hdim₂ x₀] at h₀
    have hr : Module.finrank ℝ (A x).range = Module.finrank ℝ (A x₀).range :=
      curvatureOperatorImageAt_finrank_eq_at_later_time S hS hdim hst hreg hR x x₀
    omega
  obtain ⟨K, -, hK⟩ := ContMDiffVectorSubbundle.exists_smooth_kernel A
    (curvatureOperatorEndomorphismField_contMDiff g (metricRm04 g)
      (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule g x))
    (Module.finrank ℝ (A x₀).ker) hker
  have hKeq (x : M) : K.fiber x = curvatureOperatorKernelAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ :=
    (hK x).trans (curvatureOperatorEndomorphismAt_ker g x _)
  refine ⟨K, hKeq, ?_⟩
  have hinv := curvatureOperatorKernelAt_covariantly_invariant_at_later_time S hS hdim hst hreg hR
  have hfun : K.fiber = fun x => curvatureOperatorKernelAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ := funext hKeq
  rw [hfun]
  exact hinv

private instance twoFormModelFiniteDimensional : FiniteDimensional ℝ (E [⋀^Fin 2]→L[ℝ] ℝ) :=
  (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2) (Module.finBasis ℝ E)).finiteDimensional_of_finite

theorem exists_parallel_curvatureOperatorKernelSubbundle_at_later_time
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {s t : ℝ} (hst : s < t) (hreg : Set.Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Set.Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    ∃ K : ContMDiffVectorSubbundle (I := I) (F := E [⋀^Fin 2]→L[ℝ] ℝ)
        (V := fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (n := ∞),
      (∀ x, K.fiber x = curvatureOperatorKernelAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) ∧
      IsCovariantlyInvariantSubmoduleFamily
        (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2) K.fiber ∧
      (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2).IsParallelSet
        {p : TotalSpace (E [⋀^Fin 2]→L[ℝ] ℝ)
          (fun x : M => TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) | p.2 ∈ K.fiber p.1} := by
  obtain ⟨K, hK, hcov⟩ :=
    exists_covariantly_invariant_curvatureOperatorKernelSubbundle_at_later_time
      S hS hdim hst hreg hR
  refine ⟨K, hK, hcov, ?_⟩
  exact K.isParallelSet_of_covariantly_invariant
    (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2) hcov inferInstance

theorem curvatureOperatorKernelAt_parallel_at_later_time
    [ConnectedSpace M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {s t : ℝ} (hst : s < t) (hreg : Set.Icc s t ⊆ D.regular)
    (hR : ∀ r ∈ Set.Icc s t, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M)) :
    IsParallelContinuousAlternatingSubmoduleFamily (S.family.metric t)
      (fun x => curvatureOperatorKernelAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) := by
  obtain ⟨K, hK, hcov⟩ := exists_covariantly_invariant_curvatureOperatorKernelSubbundle_at_later_time
    S hS hdim hst hreg hR
  have h := K.isParallelContinuousAlternatingSubmoduleFamily_of_covariantly_invariant
    (S.family.metric t) hcov
  have heq : K.fiber = fun x => curvatureOperatorKernelAt (S.family.metric t) x
      ⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ := funext hK
  rw [heq] at h
  exact h

private theorem curvature_kernel_covariantly_invariant_metric_of_constant_rank
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ F = 3)
    {a b t : ℝ} (ht : t ∈ Set.Ioo a b) (hreg : Set.Ioo a b ⊆ D.regular)
    (h : ContMDiffRiemannianMetric I ∞ F V)
    (ι₀ : ∀ x, V x ≃L[ℝ] TangentSpace I x)
    (hι₀ : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun x => TotalSpace.mk' (F →L[ℝ] E) x (ι₀ x).toContinuousLinearMap))
    (h₀ : ∀ x v w, (S.family.metric t).inner x (ι₀ x v) (ι₀ x w) = h.inner x v w)
    (hR : ∀ t ∈ Set.Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric t) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (k : ℕ) (hrank : ∀ r ∈ Set.Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩) = k) :
      IsCovariantlyInvariantSubmoduleFamily
        (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2)
        (fun x => curvatureOperatorKernelAt (S.family.metric t) x
          ⟨metricRm04At (S.family.metric t) x,
            metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) := by
  let : ∀ x, FiniteDimensional ℝ (V x) := fun x => VectorBundle.finiteDimensional ℝ F V x
  let : RiemannianBundle V := ⟨h.toRiemannianMetric⟩
  let sourceNorm : ∀ y, NormedAddCommGroup (V y) := fun y =>
    Bundle.instNormedAddCommGroupOfRiemannianBundleOfIsTopologicalAddGroupOfContinuousConstSMulReal y
  let : ∀ y, NormedAddCommGroup (V y) := sourceNorm
  let : ∀ y, SeminormedAddCommGroup (V y) := fun y => (sourceNorm y).toSeminormedAddCommGroup
  let : ∀ y, InnerProductSpace ℝ (V y) := fun y => Bundle.instInnerProductSpaceReal y
  let : IsContMDiffRiemannianBundle I ∞ F V := ⟨h.inner, h.contMDiff, fun _ _ _ => rfl⟩
  let m := MetricFiberData.ofFiniteDimensional F
  have hιwithin := fun y =>
    (contMDiffWithinAt_hom_totalSpace_domain_model_metric_iff
      (IA := I) (IB := I) (F := E) (V := TangentSpace I) (W := V) m
      (n := ∞) (f := fun z => TotalSpace.mk' (F →L[ℝ] E) z (ι₀ z).toContinuousLinearMap)
      (s := Set.univ) (x := y)).mpr ((hι₀ y).contMDiffWithinAt (s := Set.univ))
  let vb := vector_bundle_model_metric (V := V) m
  let svb := contMDiffVectorBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let rm := isContMDiffRiemannianBundle_model_metric (IB := I) (V := V) (n := ∞) m
  let : NormedAddCommGroup F := m.toNormedAddCommGroupOfTopology
  let : InnerProductSpace ℝ F := @MetricFiberData.toInnerProductSpaceOfTopology F oldNorm.toAddCommGroup oldSpace.toModule
      _ _ (by let : SeminormedAddCommGroup F := oldNorm.toSeminormedAddCommGroup
              let : NormedSpace ℝ F := oldSpace
              infer_instance) _ _ m
  let : VectorBundle ℝ F V := vb
  let : ContMDiffVectorBundle ∞ F V I := svb
  let : IsContMDiffRiemannianBundle I ∞ F V := rm
  have hιnew : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] E)) ∞
      (fun y => TotalSpace.mk' (F →L[ℝ] E) y (ι₀ y).toContinuousLinearMap) :=
    fun y => contMDiffWithinAt_univ.mp (hιwithin y)
  obtain ⟨ι, -, hι, -, hode, hm, -⟩ :=
    exists_uhlenbeck_isometry_with_traceNormalizedCurvatureEndomorphism_evolution
      (F := F) (V := V) S hS hdim Set.ordConnected_Ioo ht hreg ι₀ hιnew h₀
  have hιt := hι.comp_contMDiff (contMDiff_const.prodMk contMDiff_id)
    (fun y => ⟨ht, Set.mem_univ y⟩)
  have hK := traceNormalizedCurvatureEndomorphism_pullback_kernel_covariantly_invariant_of_constant_rank
    (F := F) S hS hdim ι hreg hι hm (fun r hr x v => hode x v r hr) hR k hrank ht
  have hD := CovariantDerivative.isMetricCompatible_pullback_leviCivita
    (S.family.metric t) (ι t) (hιt.of_le (show (1 : ℕ∞ω) ≤ ∞ by simp)) (hm t ht)
  have htransfer := isCovariantlyInvariantSubmoduleFamily_musical_pullback
    (LeviCivita (S.family.metric t)) (ι t) hιt 2 _ hD hK
  convert htransfer using 1
  funext x
  exact (map_traceNormalizedCurvatureEndomorphism_ker
    ((VectorBundle.finrank_eq ℝ F V x).trans hdim) (S.family.metric t) x
    ⟨metricRm04At (S.family.metric t) x,
      metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩
    (ι t x) (hm t ht x)).symm

theorem curvatureOperatorKernelAt_covariantly_invariant_of_constant_rank
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {a b t : ℝ} (ht : t ∈ Set.Ioo a b) (hreg : Set.Ioo a b ⊆ D.regular)
    (hR : ∀ r ∈ Set.Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ r ∈ Set.Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩) = q) :
    IsCovariantlyInvariantSubmoduleFamily
      (CovariantDerivative.alternating (LeviCivita (S.family.metric t)) 2)
      (fun x => curvatureOperatorKernelAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) := by
  exact curvature_kernel_covariantly_invariant_metric_of_constant_rank
    (F := E) (V := TangentSpace I) S hS hdim ht hreg (S.family.metric t)
    (fun x => ContinuousLinearEquiv.refl ℝ (TangentSpace I x))
    (show ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E) x
        (ContinuousLinearMap.id ℝ (TangentSpace I x))) from
      (contMDiff_id : ContMDiff I I ∞ (fun x : M => x)).clm_bundle_id)
    (fun _ _ _ => rfl) hR q hrank

theorem curvatureOperatorKernelAt_parallel_of_constant_rank
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    (hdim : Module.finrank ℝ E = 3)
    {a b t : ℝ} (ht : t ∈ Set.Ioo a b) (hreg : Set.Ioo a b ⊆ D.regular)
    (hR : ∀ r ∈ Set.Ioo a b, ∀ x,
      (⟨metricRm04At (S.family.metric r) x,
        metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩ :
          algebraicCurvatureTensorSubmodule (I := I) (M := M) x) ∈
            algebraicCurvatureOperatorNonnegativeCone (I := I) (M := M))
    (q : ℕ) (hrank : ∀ r ∈ Set.Ioo a b, ∀ x,
      Module.finrank ℝ (curvatureOperatorImageAt (S.family.metric r) x
        ⟨metricRm04At (S.family.metric r) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric r) x⟩) = q) :
    IsParallelContinuousAlternatingSubmoduleFamily (S.family.metric t)
      (fun x => curvatureOperatorKernelAt (S.family.metric t) x
        ⟨metricRm04At (S.family.metric t) x,
          metricRm04At_mem_algebraicCurvatureTensorSubmodule (S.family.metric t) x⟩) := by
  let g := S.family.metric t
  let A := curvatureOperatorEndomorphismField g (metricRm04 g)
    (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)
  let : ∀ x : M, FiniteDimensional ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) := fun x =>
    (ContinuousAlternatingMap.elementaryCovectorBasis (k := 2)
      (Module.finBasis ℝ (TangentSpace I x))).finiteDimensional_of_finite
  have hdim₂ (x : M) : Module.finrank ℝ (TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) = 3 := by
    rw [ContinuousAlternatingMap.finrank_continuousAlternatingMap]
    change (Module.finrank ℝ E).choose 2 = 3
    rw [hdim]
    norm_num
  have hker : ∀ x, Module.finrank ℝ (A x).ker = 3 - q := by
    intro x
    have hx := (A x).toLinearMap.finrank_range_add_finrank_ker
    rw [hdim₂ x] at hx
    have hr : Module.finrank ℝ (A x).range = q := hrank t ht x
    omega
  obtain ⟨K, -, hK⟩ := ContMDiffVectorSubbundle.exists_smooth_kernel A
    (curvatureOperatorEndomorphismField_contMDiff g (metricRm04 g)
      (fun x => metricRm04At_mem_algebraicCurvatureTensorSubmodule g x)) (3 - q) hker
  have heq : K.fiber = fun x => curvatureOperatorKernelAt g x
      ⟨metricRm04At g x, metricRm04At_mem_algebraicCurvatureTensorSubmodule g x⟩ := by
    funext x
    exact (hK x).trans (curvatureOperatorEndomorphismAt_ker g x _)
  have hcov := curvatureOperatorKernelAt_covariantly_invariant_of_constant_rank
    S hS hdim ht hreg hR q hrank
  have hcovK : IsCovariantlyInvariantSubmoduleFamily
      (CovariantDerivative.alternating (LeviCivita g) 2) K.fiber := by
    rw [heq]
    exact hcov
  have h := K.isParallelContinuousAlternatingSubmoduleFamily_of_covariantly_invariant g hcovK
  rw [heq] at h
  exact h

end DifferentialGeometry.PDE.RicciFlow
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/DimensionThree/CurvatureKernel.lean ======
