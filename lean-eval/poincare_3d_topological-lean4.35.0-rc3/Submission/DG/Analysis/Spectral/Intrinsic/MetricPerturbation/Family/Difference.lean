-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Variation/ConnectionDifference.lean, DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Family/Difference.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Analysis.Parabolic.RicciLinearization.MetricPerturbationPath.Basic
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.RicciDeTurck.SectionDifference.ReindexingTermDecomposition
import Submission.DG.Analysis.Spectral.Intrinsic.DeTurckCoefficients.Chart.RemainderPolynomial
import Submission.DG.Analysis.Spectral.Tensor.CovGrad.Parametric.JetBounds
import Submission.DG.Analysis.Parabolic.RicciLinearization.ResidualCoefficient.Decomposition
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Reconstruction.TensorHilbertSobolev
import Submission.DG.Analysis.Spectral.Intrinsic.MetricRealization.Perturbation.GramDifference
import Submission.DG.Geometry.Metric.Family.Regularity.Pair
import Submission.DG.Geometry.Connection.MetricCompatibility.Tensor.Metric

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Variation/ConnectionDifference.lean ======
section

open DifferentialGeometry.Tensor.Multilinear
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator

noncomputable section


open Bundle Manifold Set Filter DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff BigOperators InnerProductSpace

namespace DifferentialGeometry
namespace Analysis
namespace Parabolic
namespace TensorSpectral


open DifferentialGeometry.Integral.DivergenceTheorem
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.PDE.DeTurck.RicciLinearization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
  [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private local instance connectionDifferenceJointTensorRSModelNormedAddCommGroup (r s : ℕ) :
    NormedAddCommGroup (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedAddCommGroup r s

private local instance connectionDifferenceJointTensorRSModelNormedSpace (r s : ℕ) :
    NormedSpace ℝ (TensorRSModel r s ℝ E) :=
  Tensor0SBundle.tensorRSModelNormedSpace r s

private local instance connectionDifferenceJointTensorRSTotalSpaceTopology (r s : ℕ) :
    TopologicalSpace
      (TotalSpace (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x)) :=
  Tensor0SBundle.tensorRSBundleTopology r s

private local instance connectionDifferenceJointTensorRSFiberBundle (r s : ℕ) :
    FiberBundle (TensorRSModel r s ℝ E) (fun x : M => TensorRSSpace r s I x) :=
  Tensor0SBundle.tensorRSBundleFiber r s

omit [CompactSpace M] [I.Boundaryless] [BoundarylessManifold I M]
    [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem const_gram_joint
    (q : SmoothRiemannianMetric I M) (α : M) {S : Set ℝ} :
    chartGramFamilyJointSmoothOn (I := I) (fun _ : ℝ => q) α S := by
  intro a b t₀ y₀ _ht hy
  have hsnd : ContDiffAt ℝ ∞ (Prod.snd : ℝ × E → E) (t₀, y₀) := contDiffAt_snd
  exact (((chartGramOnE_contDiffOn (I := I) q α a b).mono interior_subset).contDiffAt
    (isOpen_interior.mem_nhds hy)).comp (t₀, y₀) hsnd

omit [BoundarylessManifold I M] in
omit [CompactSpace M] [T2Space M] [SigmaCompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
private theorem christ_const_joint
    (q : SmoothRiemannianMetric I M) (α : M)
    (i j k : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        chartChristoffel (I := I) q α i j k (extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) := by
  classical
  have hG := const_gram_joint (I := I) q α (S := S)
  have hmove : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) ∞
      (fun p : M × ℝ => (p.2, extChartAt I α p.1))
      ((chartAt H α).source ×ˢ S) := by
    refine ContMDiffOn.prodMk contMDiffOn_snd ?_
    exact (contMDiffOn_extChartAt (I := I) (x := α)).comp contMDiffOn_fst
      (fun _p hp => hp.1)
  intro p hp
  obtain ⟨hx, ht⟩ := hp
  have hxsrc : p.1 ∈ (extChartAt I α).source := by
    rw [extChartAt_source (I := I)]
    exact hx
  have hy : extChartAt I α p.1 ∈ interior (extChartAt I α).target :=
    extChartAt_target_subset_interior_of_boundaryless (I := I) α
      ((extChartAt I α).map_source hxsrc)
  have hentry := chartChristoffel_joint_contDiffAt (I := I) (fun _ : ℝ => q) α hG i j k ht hy
  have hentryM : ContMDiffAt 𝓘(ℝ, ℝ × E) 𝓘(ℝ) ∞
      (fun r : ℝ × E => chartChristoffel (I := I) q α i j k r.2)
      (p.2, extChartAt I α p.1) := hentry.contMDiffAt
  have hmoveAt : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ × E) ∞
      (fun z : M × ℝ => (z.2, extChartAt I α z.1))
      ((chartAt H α).source ×ˢ S) p :=
    by
      have hm := hmove p ⟨hx, ht⟩
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hm
      exact hm
  exact (hentryM.comp_contMDiffWithinAt p hmoveAt).congr (fun _z _hz => rfl) rfl

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
    [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem covComp_joint
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, fun x : M => Tensor0SSpace 1 I x⟯)
    (α : M) (i : Fin (Module.finrank ℝ E)) {S : Set ℝ} :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        (om p.1) (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p.1))
      ((chartAt H α).source ×ˢ S) := by
  have hbase := cotangentSection_chartComponent_contMDiffOn (I := I) om α i
  have hcomp : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => Tensor0SSpace.toModel (om p.1)
        (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α i p.1))
      ((chartAt H α).source ×ˢ S) :=
    hbase.comp contMDiffOn_fst (fun _p hp => hp.1)
  refine hcomp.congr ?_
  intro p hp
  rfl

omit [BoundarylessManifold I M] in
omit [CompactSpace M] in
omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem conn_pair_joint
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, fun x : M => Tensor0SSpace 1 I x⟯)
    (α : M) (j k : Fin (Module.finrank ℝ E)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ =>
        ((show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
            connectionDifferenceFib (I := I) (g_fam p.2) q p.1) (om p.1))
          ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α j p.1,
            DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α k p.1])
      ((chartAt H α).source ×ˢ D.regular) := by
  classical
  have hsum : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
      (fun p : M × ℝ => ∑ a : Fin (Module.finrank ℝ E),
        (chartChristoffel (I := I) (g_fam p.2) α k j a (extChartAt I α p.1) -
          chartChristoffel (I := I) q α k j a (extChartAt I α p.1)) *
        (om p.1) (fun _ : Fin 1 => DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α a p.1))
      ((chartAt H α).source ×ˢ D.regular) := by
    refine contMDiffOn_finsetSum (fun a _ => ?_)
    exact ((MetricFamilySmoothOn.chartChristoffel_comp_extChartAt_jointContMDiffOn
      (I := I) g_fam hG α k j a).sub
      (christ_const_joint (I := I) q α k j a)).mul
        (covComp_joint (I := I) om α a)
  refine hsum.congr (fun p hp => ?_)
  obtain ⟨hx, _⟩ := hp
  have hxgood : p.1 ∈ chartLeviCivitaGoodSet (I := I) α := by
    rw [chartLeviCivitaGoodSet_eq_extChartAt_source (I := I) α,
      extChartAt_source (I := I)]
    exact hx
  rw [connectionDifferenceFib_apply_eval]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [DifferentialGeometry.PDE.DeTurck.connectionDifference_chartBasis_pair_eq_sum
    (I := I) (g_fam p.2) q α hxgood j k]
  set φ : TangentSpace I p.1 →L[ℝ] ℝ :=
    continuousMultilinearCurryFin1 ℝ (TangentSpace I p.1) ℝ
      (tensor0SSpaceFiberContinuousLinearEquiv (I := I) 1 p.1 (om p.1)) with hφ
  have hφapply : ∀ v : TangentSpace I p.1,
      (om p.1) (fun _ : Fin 1 => v) = φ v := by
    intro v
    change Tensor0SSpace.eval (om p.1) (fun _ : Fin 1 => v) = φ v
    rw [hφ, continuousMultilinearCurryFin1_apply]
    rfl
  rw [hφapply, map_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [map_smul, smul_eq_mul, hφapply]

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
private theorem connectionDifference_app_joint
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M)
    (om : Cₛ^∞⟮I; Tensor0SModel 1 ℝ E, fun x : M => Tensor0SSpace 1 I x⟯) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun x : M => Tensor0SSpace 2 I x) p.1
        ((show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
          (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1) (om p.1)))
      ((Set.univ : Set M) ×ˢ D.regular) := by
  classical
  let := tensor0SBundleTopology (𝕜 := ℝ) (E := E) (H := H) (I := I) (M := M) 2
  intro p₀ hp₀
  set α := p₀.1
  set e := trivializationAt (Tensor0SModel 2 ℝ E)
    (fun x : M => Tensor0SSpace 2 I x) α with he
  set Bcmm := continuousMultilinearMapBasis (𝕜 := ℝ) (F := E) (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) 2
  rw [Bundle.contMDiffWithinAt_totalSpace]
  refine ⟨contMDiffWithinAt_fst, ?_⟩
  have hαsource : α ∈ (chartAt H α).source := mem_chart_source H α
  have hαbase : α ∈ e.baseSet := by
    rw [he]
    exact mem_baseSet_trivializationAt _ _ α
  have hnhd : (chartAt H α).source ×ˢ D.regular ∈
      nhdsWithin p₀ ((Set.univ : Set M) ×ˢ D.regular) := by
    refine mem_nhdsWithin.mpr ⟨(chartAt H α).source ×ˢ D.regular,
      (chartAt H α).open_source.prod D.regular_isOpen,
      ⟨?_, hp₀.2⟩, fun z hz => hz.1⟩
    simpa only [α] using hαsource
  have hcoordEach : ∀ σ : Fin 2 → Fin (Module.finrank ℝ E),
      ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ) ∞
        (fun p : M × ℝ => Bcmm.repr
          (e ⟨p.1, (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
            (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1) (om p.1)⟩).2 σ)
        ((Set.univ : Set M) ×ˢ D.regular) p₀ := by
    intro σ
    have hscal := conn_pair_joint (I := I) g_fam hG q om α (σ 0) (σ 1)
    have hscalAt := (hscal p₀ ⟨by simpa only [α] using hαsource, hp₀.2⟩).mono_of_mem_nhdsWithin hnhd
    have hcoordinates : ∀ {z : M × ℝ}, z.1 ∈ e.baseSet →
        Bcmm.repr
            (e ⟨z.1, (show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
              (connectionDifferenceSection (I := I) (g_fam z.2) q).toSection z.1) (om z.1)⟩).2 σ =
          ((show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
              connectionDifferenceFib (I := I) (g_fam z.2) q z.1) (om z.1))
            ![DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 0) z.1,
              DifferentialGeometry.Tensor.Coordinates.chartBasisVecFiber (I := I) α (σ 1) z.1] := by
      intro z hzbase
      rw [continuousMultilinearMap_basis_repr]
      have hcoe :
          (e ⟨z.1, (show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
            (connectionDifferenceSection (I := I) (g_fam z.2) q).toSection z.1) (om z.1)⟩).2 =
            (e.linearMapAt ℝ z.1)
              ((show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
                (connectionDifferenceSection (I := I) (g_fam z.2) q).toSection z.1) (om z.1)) :=
        (congrFun (Trivialization.coe_linearMapAt_of_mem (R := ℝ) (e := e) hzbase) _).symm
      rw [hcoe]
      have happly := TensorMultilinear.tensor0SBundle_linearMapAt_apply_of_mem
        (I := I) α z.1 hzbase
        (Tensor0SSpace.toModel
          ((show Tensor0SSpace 1 I z.1 →L[ℝ] Tensor0SSpace 2 I z.1 from
            (connectionDifferenceSection (I := I) (g_fam z.2) q).toSection z.1) (om z.1)))
        (fun a => (DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ a))
      rw [Tensor0SSpace.toModel,
        (tensor0SSpaceContinuousLinearEquiv (I := I) 2 z.1).symm_apply_apply] at happly
      rw [happly]
      rw [connectionDifferenceSection_toSection]
      change Tensor0SSpace.eval
          ((connectionDifferenceFib (I := I) (g_fam z.2) q z.1) (om z.1))
            (fun a => (trivializationAt E (TangentSpace I) α).symmL ℝ z.1
              ((DifferentialGeometry.Tensor.Coordinates.chartModelBasis E) (σ a))) = _
      congr 1
      funext a
      fin_cases a <;> rfl
    refine hscalAt.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [hnhd] with z hz
      have hzbaseT : z.1 ∈ (trivializationAt E (TangentSpace I) α).baseSet := by
        rw [trivializationAt_baseSet_eq_chartAt_source (I := I)]
        exact hz.1
      have hzbase : z.1 ∈ e.baseSet := by
        rw [he]
        exact hzbaseT
      exact hcoordinates hzbase
    · exact hcoordinates hαbase
  have hcoordVec : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ))
      𝓘(ℝ, (Fin 2 → Fin (Module.finrank ℝ E)) → ℝ) ∞
      (fun p : M × ℝ => fun σ : Fin 2 → Fin (Module.finrank ℝ E) =>
        Bcmm.repr
          (e ⟨p.1, (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
            (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1) (om p.1)⟩).2 σ)
      ((Set.univ : Set M) ×ˢ D.regular) p₀ :=
    contMDiffWithinAt_pi_space.mpr (fun σ => hcoordEach σ)
  have hfinal : ContMDiffWithinAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, Tensor0SModel 2 ℝ E) ∞
      (fun p : M × ℝ =>
        (e ⟨p.1, (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
          (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1) (om p.1)⟩).2)
      ((Set.univ : Set M) ×ˢ D.regular) p₀ := by
    have hequiv :=
      (Bcmm.equivFun.symm.toContinuousLinearEquiv.toContinuousLinearMap.contMDiffAt
        (x := Bcmm.equivFun
          (e ⟨p₀.1, (show Tensor0SSpace 1 I p₀.1 →L[ℝ] Tensor0SSpace 2 I p₀.1 from
            (connectionDifferenceSection (I := I) (g_fam p₀.2) q).toSection p₀.1)
              (om p₀.1)⟩).2)).comp_contMDiffWithinAt
        p₀ hcoordVec
    refine hequiv.congr_of_eventuallyEq ?_ ?_
    · filter_upwards [self_mem_nhdsWithin] with z _
      exact (Bcmm.equivFun.symm_apply_apply _).symm
    · exact (Bcmm.equivFun.symm_apply_apply _).symm
  exact hfinal

omit [NeZero (Module.finrank ℝ E)] in
omit [SigmaCompactSpace M] in
theorem connectionDifference_joint
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, TensorRSModel 1 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 1 2 ℝ E)
        (E := fun x : M => TensorRSSpace 1 2 I x) p.1
        ((connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 1 ℝ E) (V₁ := fun x : M => Tensor0SSpace 1 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (show Tensor0SSpace 1 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
        (connectionDifferenceSection (I := I) (g_fam p.2) q).toSection p.1))
    (S := D.regular)
  intro om
  exact connectionDifference_app_joint (I := I) g_fam hG q om

end TensorSpectral
end Parabolic
end Analysis
end DifferentialGeometry

end
end
-- ====== end DifferentialGeometry/Analysis/Parabolic/RicciLinearization/Variation/ConnectionDifference.lean ======

-- ====== begin DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Family/Difference.lean ======
section

open DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Analysis.Sobolev.IntrinsicSobolev.SmoothCcTensorHs
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator

noncomputable section

open Bundle Manifold DifferentialGeometry.Tensor0SBundle
open scoped Manifold Topology ContDiff RealInnerProductSpace InnerProductSpace
namespace DifferentialGeometry.Analysis.Spectral

open DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.Spectral.MetricRealization
open DifferentialGeometry.PDE.DeTurck.RicciLinearization
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
private lemma metricDifference_apply (q h : SmoothRiemannianMetric I M)
    (x : M) (c : Tensor0SSpace 0 I x) :
    (show Tensor0SSpace 0 I x →L[ℝ] Tensor0SSpace 2 I x from
      (metricDifferenceCcTensor (I := I) (M := M) q h).toSection x) c =
      (tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x) c •
        (metricCcTensorFib (I := I) h x - metricCcTensorFib (I := I) q x) := by
  unfold metricDifferenceCcTensor
  change
    (MixedSection.eval₀ (F := E) (E := TangentSpace I) x c) •
          metricCcTensorFib (I := I) h x -
        (MixedSection.eval₀ (F := E) (E := TangentSpace I) x c) •
          metricCcTensorFib (I := I) q x =
      (tensor0SSpaceEvalScalar (𝕜 := ℝ) (I := I) (M := M) x) c •
        (metricCcTensorFib (I := I) h x - metricCcTensorFib (I := I) q x)
  rw [Tensor0SSpace.evalScalar_apply]
  have heval :
      (MixedSection.eval₀ (F := E) (E := TangentSpace I) x c) =
        c Fin.elim0 := by
    with_unfolding_all
      exact MixedSection.eval₀_apply (F := E) (E := TangentSpace I) x c
  rw [heval, ← smul_sub]
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem smoothCcTensorBilinForm_metricDifferenceCcTensor (q h : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h) x v w =
      h.inner x v w - q.inner x v w := by
  unfold metricDifferenceCcTensor
  rw [ccTensorBilin_sub, metricCcTensor_apply, metricCcTensor_apply]
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricDifference_unit (q h : SmoothRiemannianMetric I M)
    (x : M) (slots : Fin 2 → E) :
    unitModel (I := I) (M := M) q 2
        (metricDifferenceCcTensor (I := I) (M := M) q h) x slots =
      h.inner x (slots 0) (slots 1) - q.inner x (slots 0) (slots 1) := by
  have hslots : slots = ![slots 0, slots 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hslots]
  calc
    unitModel (I := I) (M := M) q 2
        (metricDifferenceCcTensor (I := I) (M := M) q h) x
          ![slots 0, slots 1] =
      smoothCcTensorBilinForm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h) x
          (show TangentSpace I x from slots 0)
          (show TangentSpace I x from slots 1) := by
        convert unitModel_eq_ccTensorBilin_local (I := I) (M := M) q
          (metricDifferenceCcTensor (I := I) (M := M) q h) x
          (show TangentSpace I x from slots 0)
          (show TangentSpace I x from slots 1) using 1
    _ = h.inner x (slots 0) (slots 1) - q.inner x (slots 0) (slots 1) := by
      convert smoothCcTensorBilinForm_metricDifferenceCcTensor (I := I) (M := M) q h x
        (show TangentSpace I x from slots 0)
        (show TangentSpace I x from slots 1) using 1
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricDifference_symm (q h : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    smoothCcTensorBilinForm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h) x v w =
      smoothCcTensorBilinForm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h) x w v := by
  rw [smoothCcTensorBilinForm_metricDifferenceCcTensor, smoothCcTensorBilinForm_metricDifferenceCcTensor, h.symm x v w, q.symm x v w]

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricDifference_symVal (q h : SmoothRiemannianMetric I M)
    (x : M) (v w : TangentSpace I x) :
    ccTensorBilinSymm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h) x v w =
      h.inner x v w - q.inner x v w := by
  rw [ccTensorBilinSymm_apply, smoothCcTensorBilinForm_metricDifferenceCcTensor, smoothCcTensorBilinForm_metricDifferenceCcTensor,
    h.symm x v w, q.symm x v w]
  ring
omit [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [CompactSpace M]
    [I.Boundaryless] [BoundarylessManifold I M] [T2Space M]
    [SigmaCompactSpace M] in
theorem metric_ext_inner
    {g h : SmoothRiemannianMetric I M}
    (heq : ∀ (x : M) (v w : TangentSpace I x),
      g.inner x v w = h.inner x v w) :
    g = h := by
  have hinner : g.inner = h.inner := by
    funext x
    ext v w
    exact heq x v w
  cases g with
  | mk gi gsymm gpos gvon gcont =>
    cases h with
    | mk hi hsymm hpos hvon hcont =>
      cases hinner
      rfl

omit [BoundarylessManifold I M] in
omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
omit [SigmaCompactSpace M] in
theorem realize_metricDifference (q h : SmoothRiemannianMetric I M)
    {δ : ℝ} (hδ_lt : δ < 1)
    (hδ : metricCauchySchwarzBound (I := I) (M := M) q
      (ccTensorBilinSymm (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h)) δ) :
    tensorSectionRealizeMetric (I := I) q
        (metricDifferenceCcTensor (I := I) (M := M) q h) hδ_lt hδ = h := by
  apply metric_ext_inner
  intro x v w
  rw [tensorSectionRealizeMetric_inner, metricDifference_symVal]
  ring

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] [I.Boundaryless]
  [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M] in
private theorem metricDifference_eval
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M)
    (Y Z : ContMDiffSection I E (∞ : WithTop ℕ∞)
      (TangentSpace I : M → Type _)) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ =>
        (g_fam p.2).inner p.1 (Y p.1) (Z p.1) -
          q.inner p.1 (Y p.1) (Z p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
  intro p hp
  have hpair := hG.pairSmoothAt (t := p.2) (x := p.1)
    (D.regular_isOpen.mem_nhds hp.2) (![Y, Z])
  have hswap : ContMDiffAt (I.prod 𝓘(ℝ, ℝ))
      (𝓘(ℝ, ℝ).prod I) ∞ (fun r : M × ℝ => (r.2, r.1)) p :=
    contMDiffAt_snd.prodMk contMDiffAt_fst
  have hmove : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun r : M × ℝ =>
        (g_fam r.2).inner r.1 (Y r.1) (Z r.1)) p :=
    hpair.comp p hswap
  have hfixedM :=
    DifferentialGeometry.Geometry.Operator.contMDiff_g_inner_of_smooth_sections
      (I := I) (M := M) q Y Z
  have hfixed : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun r : M × ℝ => q.inner r.1 (Y r.1) (Z r.1)) p :=
    hfixedM.contMDiffAt.comp p contMDiffAt_fst
  have hscalar := hmove.sub hfixed
  refine hscalar.contMDiffWithinAt.congr_of_eventuallyEq ?_ ?_
  · filter_upwards with r
    rfl
  · rfl

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricDifference_joint
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1
        ((metricDifferenceCcTensor (I := I) (M := M) q
          (g_fam p.2)).toSection p.1))
      ((Set.univ : Set M) ×ˢ D.regular) := by
  apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
    (F₁ := Tensor0SModel 0 ℝ E) (V₁ := fun x : M => Tensor0SSpace 0 I x)
    (F₂ := Tensor0SModel 2 ℝ E) (V₂ := fun x : M => Tensor0SSpace 2 I x)
    (φ := fun p : M × ℝ =>
      (show Tensor0SSpace 0 I p.1 →L[ℝ] Tensor0SSpace 2 I p.1 from
        (metricDifferenceCcTensor (I := I) (M := M) q
          (g_fam p.2)).toSection p.1))
  intro Y
  have hscalar : ContMDiff I 𝓘(ℝ, ℝ) ∞
      (Tensor0SNabla.scalarFn I M (fun x : M => Y x)) :=
    (Tensor0SNabla.contMDiff_scalarFn_iff_section I M
      (fun x : M => Y x)).mpr Y.contMDiff
  have hscalar' : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : M × ℝ =>
        Tensor0SNabla.scalarFn I M (fun x : M => Y x) p.1)
      ((Set.univ : Set M) ×ˢ D.regular) :=
    hscalar.comp_contMDiffOn contMDiffOn_fst
  have hbilin : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ)
        (E := fun x : M => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)
        p.1 ((Tensor0SNabla.scalarFn I M (fun x : M => Y x) p.1) •
          ((g_fam p.2).inner p.1 - q.inner p.1)))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
      (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
      (F₂ := E →L[ℝ] ℝ) (V₂ := fun x : M => TangentSpace I x →L[ℝ] ℝ)
      (φ := fun p : M × ℝ =>
        (Tensor0SNabla.scalarFn I M (fun x : M => Y x) p.1) •
          ((g_fam p.2).inner p.1 - q.inner p.1))
    intro Z
    apply contMDiffOn_clm_section_of_apply (I := I) (M := M)
      (F₁ := E) (V₁ := fun x : M => TangentSpace I x)
      (F₂ := ℝ) (V₂ := fun _ : M => ℝ)
      (φ := fun p : M × ℝ =>
        ((Tensor0SNabla.scalarFn I M (fun x : M => Y x) p.1) •
          ((g_fam p.2).inner p.1 - q.inner p.1)) (Z p.1))
    intro W p hp
    rw [Bundle.contMDiffWithinAt_totalSpace]
    refine ⟨contMDiffWithinAt_fst, ?_⟩
    have hprod :=
      (hscalar' p hp).mul
        (metricDifference_eval (I := I) (M := M) (D := D) g_fam hG q Z W p hp)
    simpa only [Bundle.Trivial.fiberBundle_trivializationAt',
      Bundle.Trivial.trivialization_apply, smul_apply, sub_apply, smul_eq_mul] using
        hprod.congr_of_eventuallyEq
          (f₁ := fun x : M × ℝ =>
            Tensor0SNabla.scalarFn I M (fun y : M => Y y) x.1 *
              (((g_fam x.2).inner x.1) (Z x.1) (W x.1) -
                (q.inner x.1) (Z x.1) (W x.1)))
          (Filter.Eventually.of_forall fun _ => rfl) rfl
  have hscaled : ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, Tensor0SModel 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (Tensor0SModel 2 ℝ E)
        (E := fun x : M => Tensor0SSpace 2 I x) p.1
        ((Tensor0SNabla.scalarFn I M (fun x : M => Y x) p.1) •
          (metricCcTensorFib (I := I) (g_fam p.2) p.1 -
            metricCcTensorFib (I := I) q p.1)))
      ((Set.univ : Set M) ×ˢ D.regular) := by
    refine (joint_to02 (I := I) (M := M)
      (fun p : M × ℝ =>
        (Tensor0SNabla.scalarFn I M (fun x : M => Y x) p.1) •
          ((g_fam p.2).inner p.1 - q.inner p.1)) hbilin).congr (fun p _ => ?_)
    congr 1
  refine hscaled.congr (fun p _ => ?_)
  refine congrArg (fun z : Tensor0SSpace 2 I p.1 =>
    TotalSpace.mk' (Tensor0SModel 2 ℝ E)
      (E := fun x : M => Tensor0SSpace 2 I x) p.1 z) ?_
  rw [metricDifference_apply (I := I) (M := M)]
  congr 1
  rw [Tensor0SNabla.scalarFn_eq_apply_zero, Tensor0SSpace.evalScalar_apply]
  exact congrArg (Y p.1) (Subsingleton.elim _ _)

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless]
    [BoundarylessManifold I M] [SigmaCompactSpace M] in
theorem metricDifference_shift
    {D : RealTimeInterval}
    (g_fam : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g_fam)
    (q : SmoothRiemannianMetric I M) (c : ℝ) {S : Set ℝ}
    (hmap : ∀ t ∈ S, c + t ∈ D.regular) :
    ContMDiffOn (I.prod 𝓘(ℝ, ℝ))
      (I.prod 𝓘(ℝ, TensorRSModel 0 2 ℝ E)) ∞
      (fun p : M × ℝ => TotalSpace.mk' (TensorRSModel 0 2 ℝ E)
        (E := fun x : M => TensorRSSpace 0 2 I x) p.1
        ((metricDifferenceCcTensor (I := I) (M := M) q
          (g_fam (c + p.2))).toSection p.1))
      ((Set.univ : Set M) ×ˢ S) := by
  have hshift : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : M × ℝ => (p.1, c + p.2)) ((Set.univ : Set M) ×ˢ S) :=
    (contMDiff_fst.prodMk (contMDiff_const.add contMDiff_snd)).contMDiffOn
  exact (metricDifference_joint (I := I) (M := M) g_fam hG q).comp hshift
    (fun p hp => ⟨Set.mem_univ p.1, hmap p.2 hp.2⟩)

end DifferentialGeometry.Analysis.Spectral

end
end
-- ====== end DifferentialGeometry/Analysis/Spectral/Intrinsic/MetricPerturbation/Family/Difference.lean ======
