-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/UniformExponential.lean, DifferentialGeometry/Topology/Compactness/DiagonalNeighborhood.lean, DifferentialGeometry/Geometry/Metric/MinimizingLog.lean, DifferentialGeometry/Geometry/Metric/SmoothLog.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.UniformFiberInjectivity
import Submission.DG.Geometry.Exponential.DiagonalExponential.LocalInverse
import Mathlib.Topology.EMetricSpace.Basic
import Mathlib.Topology.UniformSpace.Compact
import Submission.DG.Geometry.Exponential.MinimizingGeodesic

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/UniformExponential.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology Manifold ContDiff

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]



theorem exists_uniform_diagExp_injective (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) :
    ∃ ε : ℝ, 0 < ε ∧ InjOn (diagExp (I := I) g hg)
      {u : TangentBundle I M | Real.sqrt (g.inner u.proj u.2 u.2) ≤ ε} := by
  apply exists_uniform_fiber_injectivity g (diagExp (I := I) g hg)
  · intro u v huv
    exact congrArg Prod.fst huv
  · intro x
    let B := standardDiagonalInverseBranch (I := I) g hg x
    refine ⟨B.hom.source, B.hom.open_source, B.zero_mem, ?_⟩
    intro u hu v hv huv
    apply B.hom.injOn hu hv
    exact (B.hom_eq hu).trans (huv.trans (B.hom_eq hv).symm)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/UniformExponential.lean ======

-- ====== begin DifferentialGeometry/Topology/Compactness/DiagonalNeighborhood.lean ======
section




open Set Filter Uniformity UniformSpace
open scoped Topology NNReal ENNReal

namespace DifferentialGeometry.Analysis



theorem exists_uniform_diagonal_radius {M : Type*} [PseudoEMetricSpace M] [CompactSpace M]
    {U : Set (M × M)} (hU : IsOpen U) (hdiag : ∀ x, (x, x) ∈ U) :
    ∃ ρ : ℝ≥0, 0 < ρ ∧ ∀ x y, edist x y ≤ (ρ : ℝ≥0∞) → (x, y) ∈ U := by
  have hu : U ∈ 𝓤 M := by
    rw [compactSpace_uniformity]
    exact mem_iSup.mpr (fun x => hU.mem_nhds (hdiag x))
  obtain ⟨ρ, hρ, hρU⟩ := uniformity_basis_edist_nnreal_le.mem_iff.mp hu
  exact ⟨ρ, hρ, fun x y hxy => hρU hxy⟩

end DifferentialGeometry.Analysis
end
-- ====== end DifferentialGeometry/Topology/Compactness/DiagonalNeighborhood.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/MinimizingLog.lean ======
section




noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology Manifold ContDiff ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]



def minimizingLog (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm (I := I) (M := M) g)
    (x y : M) : TangentSpace I x :=
  if h : Manifold.riemannianEDist I x y ≠ ⊤ then
    (minExp_of_ne_top (I := I) g hg x y h).choose else 0


theorem minimizingLog_exp (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm (I := I) (M := M) g)
    {x y : M} (h : Manifold.riemannianEDist I x y ≠ ⊤) :
    expMapIntrinsic (I := I) g hg x (minimizingLog g hg x y) = y := by
  rw [minimizingLog, dite_eq_left h]
  exact (minExp_of_ne_top (I := I) g hg x y h).choose_spec.1


theorem minimizingLog_norm (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm (I := I) (M := M) g)
    {x y : M} (h : Manifold.riemannianEDist I x y ≠ ⊤) :
    Real.sqrt (g.inner x (minimizingLog g hg x y) (minimizingLog g hg x y)) =
      (Manifold.riemannianEDist I x y).toReal := by
  rw [minimizingLog, dite_eq_left h]
  exact (minExp_of_ne_top (I := I) g hg x y h).choose_spec.2


def minimizingDiagLog (g : SmoothRiemannianMetric I M) (hg : IsMetricNorm (I := I) (M := M) g)
    (p : M × M) : TangentBundle I M := TotalSpace.mk' E p.1 (minimizingLog g hg p.1 p.2)




theorem minimizingDiagLog_eventually_eq_branch (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) (p : M) :
    minimizingDiagLog g hg =ᶠ[𝓝 (p, p)]
      (standardDiagonalInverseBranch (I := I) g hg p).inv := by
  obtain ⟨ε, hε, hinj⟩ := exists_uniform_diagExp_injective g hg
  let B := standardDiagonalInverseBranch (I := I) g hg p
  have hBi : ContinuousAt B.inv (p, p) := by
    rw [show B.inv = diagExpInv (I := I) g hg p from
      standardDiagonalInverseBranch_inv g hg p]
    exact (diagExpInv_contMDiffAt (I := I) g hg p).continuousAt
  have hB0 : B.inv (p, p) = (TotalSpace.mk' E p 0 : TangentBundle I M) := by
    rw [show B.inv = diagExpInv (I := I) g hg p from
      standardDiagonalInverseBranch_inv g hg p]
    exact diagExpInv_center (I := I) g hg p
  have hN : ContinuousAt (fun y : M × M =>
      Real.sqrt (g.inner (B.inv y).proj (B.inv y).2 (B.inv y).2)) (p, p) :=
    (metricQuad_cont g).sqrt.continuousAt.comp hBi
  have hsmallB : ∀ᶠ y in 𝓝 (p, p),
      Real.sqrt (g.inner (B.inv y).proj (B.inv y).2 (B.inv y).2) < ε := by
    apply hN.eventually (gt_mem_nhds ?_)
    change Real.sqrt (g.inner (B.inv (p, p)).proj (B.inv (p, p)).2 (B.inv (p, p)).2) < ε
    rw [hB0]
    change Real.sqrt (g.inner p 0 0) < ε
    simpa only [map_zero, Real.sqrt_zero] using hε
  have hsmallD : ∀ᶠ y : M × M in 𝓝 (p, p), Manifold.riemannianEDist I y.1 y.2 < ENNReal.ofReal ε := by
    let : PseudoEMetricSpace M := .ofRiemannianMetric I M
    change ∀ᶠ y : M × M in 𝓝 (p, p), edist y.1 y.2 < ENNReal.ofReal ε
    exact (continuous_fst.edist continuous_snd).continuousAt (x := (p, p)) |>.eventually
      (gt_mem_nhds (show edist p p < ENNReal.ofReal ε by
        simpa only [edist_self] using ENNReal.ofReal_pos.mpr hε))
  filter_upwards [hsmallB, hsmallD, diagExp_diagExpInv (I := I) g hg p] with y hyB hyD hyinv
  have hfin : Manifold.riemannianEDist I y.1 y.2 ≠ ⊤ := ne_top_of_lt hyD
  apply hinj
  · change Real.sqrt (g.inner y.1 (minimizingLog g hg y.1 y.2) (minimizingLog g hg y.1 y.2)) ≤ ε
    rw [minimizingLog_norm g hg hfin]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hyD.le).trans_eq (ENNReal.toReal_ofReal hε.le)
  · exact hyB.le
  · have hlog : diagExp (I := I) g hg (minimizingDiagLog g hg y) = y := by
      change (y.1, expMapIntrinsic (I := I) g hg y.1 (minimizingLog g hg y.1 y.2)) = y
      rw [minimizingLog_exp g hg hfin]
    rw [hlog]
    exact hyinv.symm.trans (by rw [standardDiagonalInverseBranch_inv])

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/MinimizingLog.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/SmoothLog.lean ======
section




noncomputable section

open Bundle Manifold Set Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [T2Space (TangentBundle I M)]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

variable [RiemannianBundle (TangentSpace I : M → Type _)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (TangentSpace I : M → Type _)]



theorem exists_smooth_minimizingDiagLog_neighborhood (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) :
    ∃ U : Set (M × M), IsOpen U ∧ (∀ p : M, (p, p) ∈ U) ∧
      ContMDiffOn (I.prod I) I.tangent ∞ (minimizingDiagLog g hg) U := by
  have hlocal (p : M) : ∃ V : Set (M × M), IsOpen V ∧ (p, p) ∈ V ∧
      ContMDiffOn (I.prod I) I.tangent ∞ (minimizingDiagLog g hg) V := by
    let B := standardDiagonalInverseBranch (I := I) g hg p
    have hB0 : B.hom (TotalSpace.mk' E p 0) = (p, p) := by
      refine (B.hom_eq B.zero_mem).trans ?_
      change (p, expMapIntrinsic (I := I) g hg p 0) = (p, p)
      rw [expMapIntrinsic_zero]
    have hpB : (p, p) ∈ B.hom.target := hB0 ▸ B.hom.map_source B.zero_mem
    obtain ⟨V, hV, hVopen, hpV⟩ := mem_nhds_iff.mp
      (inter_mem (B.hom.open_target.mem_nhds hpB)
        (minimizingDiagLog_eventually_eq_branch g hg p))
    refine ⟨V, hVopen, hpV, ?_⟩
    apply (B.inv_contMDiffOn.mono (fun y hy => (hV hy).1)).congr
    intro y hy
    exact (hV hy).2
  choose V hV hpV hsV using hlocal
  refine ⟨⋃ p, V p, isOpen_iUnion hV, fun p => mem_iUnion.mpr ⟨p, hpV p⟩, ?_⟩
  intro y hy
  obtain ⟨p, hyp⟩ := mem_iUnion.mp hy
  exact ((hsV p y hyp).contMDiffAt ((hV p).mem_nhds hyp)).contMDiffWithinAt



theorem exists_uniform_smooth_minimizingDiagLog (g : SmoothRiemannianMetric I M)
    (hg : IsMetricNorm (I := I) (M := M) g) :
    ∃ (ρ : ℝ≥0) (U : Set (M × M)), 0 < ρ ∧ IsOpen U ∧
      (∀ x y, Manifold.riemannianEDist I x y ≤ (ρ : ℝ≥0∞) → (x, y) ∈ U) ∧
      ContMDiffOn (I.prod I) I.tangent ∞ (minimizingDiagLog g hg) U := by
  obtain ⟨U, hU, hdiag, hs⟩ := exists_smooth_minimizingDiagLog_neighborhood g hg
  obtain ⟨ρ, hρ, hρU⟩ : ∃ ρ : ℝ≥0, 0 < ρ ∧
      ∀ x y, Manifold.riemannianEDist I x y ≤ (ρ : ℝ≥0∞) → (x, y) ∈ U := by
    let : PseudoEMetricSpace M := .ofRiemannianMetric I M
    exact DifferentialGeometry.Analysis.exists_uniform_diagonal_radius hU hdiag
  exact ⟨ρ, U, hρ, hU, hρU, hs⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/SmoothLog.lean ======
