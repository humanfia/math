-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Curvature/DimensionThree/CurvatureOperator/Convergence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalCurvatureConvergence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Connection.ChartBridge.Scalar.Laplacian
import Submission.DG.Geometry.Curvature.DimensionThree.CurvatureOperator.Metric
import Submission.DG.Tensor.RSTensor.Coordinates.Expansion
import Submission.DG.Analysis.Convex.MatrixRayleigh
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.TerminalMetricCompactComparison
import Submission.DG.Geometry.Curvature.MetricDifference
import Submission.DG.Geometry.Curvature.OperatorNaturality

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Curvature/DimensionThree/CurvatureOperator/Convergence.lean ======
section



noncomputable section

open Bundle Manifold Filter Set
open DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Curvature.DimensionThree
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Analysis.Convex
open scoped Manifold ContDiff Topology BigOperators

namespace DifferentialGeometry.Geometry.Curvature.DimensionThree

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem tensor04_tendsto_apply {ι : Type*} {l : Filter ι} {x : M}
    {A : ι → Tensor04At (I := I) (M := M) x} {A₀ : Tensor04At (I := I) (M := M) x}
    (hA : ∀ v w u z, Tendsto (fun k => tensor04StandardAt (A k) v w u z) l
      (𝓝 (tensor04StandardAt A₀ v w u z)))
    {v : ι → Fin 4 → TangentSpace I x} {v₀ : Fin 4 → TangentSpace I x}
    (hv : ∀ j, Tendsto (fun k => v k j) l (𝓝 (v₀ j))) :
    Tendsto (fun k => A k (v k)) l (𝓝 (A₀ v₀)) := by
  classical
  let B := Module.finBasis ℝ (TangentSpace I x)
  simp only [tensor0S_apply_eq_sum B]
  apply tendsto_finsetSum
  intro slots hslots
  have hc : Tendsto (fun k => component0S B (A k) slots) l (𝓝 (component0S B A₀ slots)) := by
    have hh := hA (B (slots 0)) (B (slots 1)) (B (slots 2)) (B (slots 3))
    have heq : vec4 (B (slots 0)) (B (slots 1)) (B (slots 2)) (B (slots 3)) = fun j => B (slots j) := by
      ext j; fin_cases j <;> rfl
    simpa only [tensor04StandardAt, component0S, heq] using hh
  apply hc.mul
  apply tendsto_finsetProd
  intro j hj
  exact (B.coord (slots j)).continuous_of_finiteDimensional.continuousAt.tendsto.comp (hv j)

theorem leastCurvatureOperatorEigenvalueAt_tendsto_of_components
    (hdim : Module.finrank ℝ E = 3)
    {ι : Type*} {l : Filter ι} {g : ι → SmoothRiemannianMetric I M}
    (g₀ : SmoothRiemannianMetric I M) (x : M)
    {A : (k : ι) → algebraicCurvatureTensorSubmodule (I := I) (M := M) x}
    (A₀ : algebraicCurvatureTensorSubmodule (I := I) (M := M) x)
    (hg : ∀ v w : TangentSpace I x, Tendsto (fun k => (g k).inner x v w) l
      (𝓝 (g₀.inner x v w)))
    (hA : ∀ v w u z, Tendsto (fun k => tensor04StandardAt (A k).1 v w u z) l
      (𝓝 (tensor04StandardAt A₀.1 v w u z))) :
    Tendsto (fun k => leastCurvatureOperatorEigenvalueAt (g k) x (A k)) l
      (𝓝 (leastCurvatureOperatorEigenvalueAt g₀ x A₀)) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [hdim]; norm_num⟩
  let B (h : SmoothRiemannianMetric I M) : Module.Basis (Fin 3) ℝ (TangentSpace I x) :=
    (smoothOrthoFrameBasis h x).reindex (finCongr hdim)
  have hBeq (h : SmoothRiemannianMetric I M) (i : Fin 3) :
      B h i = chartFrameNorm h x ((finCongr hdim).symm i) x := by
    simp only [B, Module.Basis.reindex_apply, smoothOrthoFrameBasis_apply]
    exact smoothOrthoFrame_eq_on_neighborhood h x _ (mem_smoothOrthoFrameNeighborhood_self x)
  have horth (h : SmoothRiemannianMetric I M) : OrthonormalBasisAt h x (B h) := by
    intro i j
    rw [hBeq, hBeq]
    have hh := chartFrameNorm_orthonormal h x (mem_baseSet_trivializationAt E (TangentSpace I) x)
      ((finCongr hdim).symm i) ((finCongr hdim).symm j)
    simpa only [Equiv.apply_eq_iff_eq, delta3] using hh
  have hB (i : Fin 3) : Tendsto (fun k => B (g k) i) l (𝓝 (B g₀ i)) := by
    simp only [hBeq]
    exact chartFrameNorm_tendsto_of_inner_tendsto g₀ x hg _
  have hmatrix : Tendsto (fun k => curvatureOperatorMatrixAt x (B (g k)) (A k)) l
      (𝓝 (curvatureOperatorMatrixAt x (B g₀) A₀)) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply tendsto_pi_nhds.mpr
    intro j
    exact tensor04_tendsto_apply hA (by
      intro k
      fin_cases k
      · exact hB _
      · exact hB _
      · exact hB _
      · exact hB _)
  have hmin := continuous_minimumRayleighQuotient3.continuousAt.tendsto.comp hmatrix
  have heq (h : SmoothRiemannianMetric I M)
      (T : algebraicCurvatureTensorSubmodule (I := I) (M := M) x) :
      minimumRayleighQuotient3 (curvatureOperatorMatrixAt x (B h) T) =
        leastCurvatureOperatorEigenvalueAt h x T := by
    rw [leastCurvatureOperatorEigenvalueAt_eq_sectionalMin h x (B h) (horth h)]
    exact minimumRayleighQuotient3_eq_min_eigenvalue (curvatureOperatorMatrixAt_isHermitian x (B h) T)
  simpa only [Function.comp_def, heq] using hmin

end DifferentialGeometry.Geometry.Curvature.DimensionThree
end
end
-- ====== end DifferentialGeometry/Geometry/Curvature/DimensionThree/CurvatureOperator/Convergence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalCurvatureConvergence.lean ======
section



open Bundle Manifold Filter Set
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.tendsto_inner (L : G.TerminalLimitMetric)
    (x : G.terminalRegularOpen) (v w : TangentSpace ThreeModel x) :
    Tendsto (fun t => ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen).inner x v w)
      (𝓝[<] s) (𝓝 (L.metric.inner x v w)) := by
  let A := Real.sqrt (L.metric.inner x v v) * Real.sqrt (L.metric.inner x w w)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨d, hd, hbound⟩ := L.converges {x} isCompact_singleton 0 (ε / (A + 1))
    (div_pos hε (by linarith))
  filter_upwards [Ioo_mem_nhdsLT hd.2] with t ht
  have hdiff := metricDifference_abs_le
    ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric x v w
  have hb := (hbound t ht x (mem_singleton x)).le
  have hmul := mul_le_mul_of_nonneg_right hb hA
  have hh : ε / (A + 1) * A < ε := by
    have h := (div_mul_cancel₀ ε (by linarith : A + 1 ≠ 0))
    have hp : 0 < ε / (A + 1) := div_pos hε (by linarith)
    nlinarith
  rw [Real.dist_eq]
  exact hdiff.trans_lt (by simpa only [mul_assoc, A] using hmul.trans_lt hh)

theorem TerminalLimitMetric.tendsto_metricRm04StandardAt (L : G.TerminalLimitMetric)
    (x : G.terminalRegularOpen) (v w u z : TangentSpace ThreeModel x) :
    Tendsto (fun t => metricRm04StandardAt
      ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) x v w u z)
      (𝓝[<] s) (𝓝 (metricRm04StandardAt L.metric x v w u z)) := by
  let A := Real.sqrt (L.metric.inner x z z) *
      Real.sqrt (L.metric.inner x (riemannOp (cov := LeviCivita L.metric) x v w u)
        (riemannOp (cov := LeviCivita L.metric) x v w u)) +
      864 * Real.sqrt (L.metric.inner x v v) * Real.sqrt (L.metric.inner x w w) *
        Real.sqrt (L.metric.inner x u u) * Real.sqrt (L.metric.inner x z z)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  let δ := min (1 / 6) (ε / (A + 1))
  have hδ : 0 < δ := lt_min (by norm_num) (div_pos hε (by linarith))
  have hδ6 : δ ≤ 1 / 6 := min_le_left _ _
  have hδA : δ * A < ε := by
    have hb : δ ≤ ε / (A + 1) := min_le_right _ _
    have hm := (le_div_iff₀ (by linarith : 0 < A + 1)).mp hb
    nlinarith
  obtain ⟨d0, hd0, hb0⟩ := L.converges {x} isCompact_singleton 0 δ hδ
  obtain ⟨d1, hd1, hb1⟩ := L.converges {x} isCompact_singleton 1 δ hδ
  obtain ⟨d2, hd2, hb2⟩ := L.converges {x} isCompact_singleton 2 δ hδ
  filter_upwards [Ioo_mem_nhdsLT (max_lt hd0.2 (max_lt hd1.2 hd2.2))] with t ht
  have hjet : ∀ k ≤ 2, metricDerivNorm k
      ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) L.metric L.metric x ≤ δ := by
    intro k hk
    interval_cases k
    · exact (hb0 t ⟨(le_max_left _ _).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
    · exact (hb1 t ⟨((le_max_left _ _).trans (le_max_right _ _)).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
    · exact (hb2 t ⟨((le_max_right _ _).trans (le_max_right _ _)).trans_lt ht.1, ht.2⟩ x (mem_singleton x)).le
  have hn : (Module.finrank ℝ ThreeSpace : ℝ) * δ ≤ 1 / 2 := by
    simp only [ThreeSpace, finrank_euclideanSpace, Fintype.card_fin, Nat.cast_ofNat]
    linarith
  have hb := metricRm04_difference_le_of_metricDerivNorm_le L.metric
    ((G.flow.base.metric t).restrictOpen G.terminalRegularOpen) x hδ.le
    (by linarith) hn hjet v w u z
  rw [Real.dist_eq]
  exact hb.trans_lt hδA

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

open DifferentialGeometry.Geometry.Curvature.DimensionThree

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab

universe u
variable {P : OrientedThreeStage.{u}} {a s : ℝ} {G : P.IncomingSlab a s}

theorem TerminalLimitMetric.tendsto_leastCurvatureOperatorEigenvalueAt
    (L : G.TerminalLimitMetric) (x : G.terminalRegularOpen) :
    Tendsto (fun t => leastCurvatureOperatorEigenvalueAt (G.flow.base.metric t) x.1
      (metricAlgebraicCurvatureTensorAt (G.flow.base.metric t) x.1)) (𝓝[<] s)
      (𝓝 (leastCurvatureOperatorEigenvalueAt L.metric x (metricAlgebraicCurvatureTensorAt L.metric x))) := by
  let : SecondCountableTopology P.Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace P.Carrier
  let : LocallyCompactSpace G.terminalRegularOpen :=
    ChartedSpace.locallyCompactSpace ThreeSpace G.terminalRegularOpen
  let : SigmaCompactSpace G.terminalRegularOpen := inferInstance
  let g (t : ℝ) := (G.flow.base.metric t).restrictOpen G.terminalRegularOpen
  have hg : ∀ v w : TangentSpace ThreeModel x,
      Tendsto (fun t => (g t).inner x v w) (𝓝[<] s) (𝓝 (L.metric.inner x v w)) :=
    L.tendsto_inner x
  have hA : ∀ v w u z : TangentSpace ThreeModel x,
      Tendsto (fun t => tensor04StandardAt (metricAlgebraicCurvatureTensorAt (g t) x).1 v w u z)
        (𝓝[<] s) (𝓝 (tensor04StandardAt (metricAlgebraicCurvatureTensorAt L.metric x).1 v w u z)) :=
    L.tendsto_metricRm04StandardAt x
  have h := leastCurvatureOperatorEigenvalueAt_tendsto_of_components
    (I := ThreeModel) (g := g) (A := fun t => metricAlgebraicCurvatureTensorAt (g t) x)
    (by simp [ThreeSpace]) L.metric x (metricAlgebraicCurvatureTensorAt L.metric x) hg hA
  simpa only [g, leastCurvatureOperatorEigenvalueAt_restrictOpen] using h

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.OrientedThreeStage.IncomingSlab
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/TerminalCurvatureConvergence.lean ======
