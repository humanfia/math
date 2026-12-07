-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalJetLimits.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalChartJets.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Submission.DG.Geometry.Connection.LeviCivita.Smooth.Christoffel
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Basic
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.TerminalMetricTimeControl
import Submission.DG.Geometry.Metric.Convergence.Compactness.Precompactness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalJetLimits.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology ContDiff Manifold NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

section Calculus

variable {E F J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
  {l : Filter J} [NeBot l] {U : Set E}

theorem tendstoUniformlyOn_fderiv_of_uniformCauchySeqOn
    (hU : IsOpen U) (f : J → E → F) (f₀ : E → F)
    (hf : ∀ i, DifferentiableOn ℝ (f i) U)
    (hc : UniformCauchySeqOn (fun i => fderiv ℝ (f i)) l U)
    (hlim : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (f₀ x))) :
    TendstoUniformlyOn (fun i => fderiv ℝ (f i)) (fderiv ℝ f₀) l U := by
  let q : E → E →L[ℝ] F := fun x => limUnder l (fun i => fderiv ℝ (f i) x)
  have hq (x : E) (hx : x ∈ U) :
      Tendsto (fun i => fderiv ℝ (f i) x) l (𝓝 (q x)) :=
    (hc.cauchy_map hx).le_nhds_lim
  have hconv := hc.tendstoUniformlyOn_of_tendsto hq
  refine hconv.congr_right fun x hx => ?_
  exact (hasFDerivAt_of_tendstoUniformlyOn hU hconv
    (fun i y hy => ((hf i y hy).differentiableAt (hU.mem_nhds hy)).hasFDerivAt)
    hlim hx).fderiv.symm

theorem tendstoUniformlyOn_iteratedFDeriv_of_uniformCauchySeqOn
    (hU : IsOpen U) (f : J → E → F) (f₀ : E → F) (N : ℕ)
    (hf : ∀ i, ContDiffOn ℝ ∞ (f i) U)
    (hc : ∀ r ≤ N, UniformCauchySeqOn (fun i => iteratedFDeriv ℝ r (f i)) l U)
    (hlim : ∀ x ∈ U, Tendsto (fun i => f i x) l (𝓝 (f₀ x))) :
    ∀ r ≤ N, TendstoUniformlyOn (fun i => iteratedFDeriv ℝ r (f i))
      (iteratedFDeriv ℝ r f₀) l U := by
  intro r
  induction r with
  | zero =>
      intro hN
      refine (hc 0 hN).tendstoUniformlyOn_of_tendsto fun x hx => ?_
      simpa only [iteratedFDeriv_zero_eq_comp, Function.comp_def] using
        ((continuousMultilinearCurryFin0 ℝ E F).symm.continuous.tendsto (f₀ x)).comp
          (hlim x hx)
  | succ r ih =>
      intro hN
      let C := continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (r + 1) => E) F
      have hc' : UniformCauchySeqOn
          (fun i => fderiv ℝ (iteratedFDeriv ℝ r (f i))) l U := by
        simpa only [fderiv_iteratedFDeriv] using
          C.isometry.uniformContinuous.comp_uniformCauchySeqOn (hc (r + 1) hN)
      have hd := tendstoUniformlyOn_fderiv_of_uniformCauchySeqOn hU
        (fun i => iteratedFDeriv ℝ r (f i)) (iteratedFDeriv ℝ r f₀)
        (fun i x hx =>
          (((hf i x hx).contDiffAt (hU.mem_nhds hx)).differentiableAt_iteratedFDeriv
            (by exact_mod_cast (ENat.natCast_lt_top r))).differentiableWithinAt)
        hc' (fun x hx => (ih (Nat.le_of_succ_le hN)).tendsto_at hx)
      simpa only [iteratedFDeriv_succ_eq_comp_left] using
        C.symm.isometry.uniformContinuous.comp_tendstoUniformlyOn hd

end Calculus

section TimeControl

variable {X Y : Type*} [PseudoMetricSpace Y]

theorem uniformCauchySeqOn_nhdsLT_of_lipschitzOnWith
    {a b : ℝ} (hab : a < b) (f : ℝ → X → Y) (U : Set X) (C : ℝ≥0)
    (hC : ∀ x ∈ U, LipschitzOnWith C (fun s => f s x) (Set.Ioo a b)) :
    UniformCauchySeqOn f (𝓝[<] b) U := by
  intro V hV
  obtain ⟨eps, heps, hsub⟩ := Metric.mem_uniformity_dist.mp hV
  have htime : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝 b) := nhdsWithin_le_nhds
  have ht : Tendsto (fun p : ℝ × ℝ => (C : ℝ) * dist p.1 p.2)
      ((𝓝[<] b) ×ˢ (𝓝[<] b)) (𝓝 0) := by
    simpa only [dist_self, mul_zero, Function.comp_def] using
      (tendsto_const_nhds.mul
        ((htime.comp tendsto_fst).dist (htime.comp tendsto_snd)))
  have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Set.Ioo a b := Ioo_mem_nhdsLT hab
  filter_upwards [ht.eventually (gt_mem_nhds heps),
    hnear.prod_mk hnear] with p hp hmem
  intro x hx
  exact hsub ((hC x hx).dist_le_mul p.1 hmem.1 p.2 hmem.2 |>.trans_lt hp)

end TimeControl

section MetricCoordinates

open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M]

local instance terminalFiniteJetsC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem solution_metric_coordinate_jets_tendsto_terminal_of_uniformCauchy
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (hS : IsSolutionOn S) {a b : ℝ} (hab : a < b)
    (hslab : Set.Icc a b ⊆ D.carrier)
    (x₀ : M) (i j : CoordinateIdx (𝕜 := ℝ) E)
    {U : Set E} (hU : IsOpen U) (hchart : U ⊆ (extChartAt I x₀).target)
    (N : ℕ)
    (hc : ∀ r ≤ N, UniformCauchySeqOn (fun t => iteratedFDeriv ℝ r
      (metricFlatModelInChartComponent (I := I) (S.base.metric t) x₀ i j)) (𝓝[<] b) U) :
    ∀ r ≤ N, TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
      (metricFlatModelInChartComponent (I := I) (S.base.metric t) x₀ i j))
      (iteratedFDeriv ℝ r
        (metricFlatModelInChartComponent (I := I) (S.base.metric b) x₀ i j)) (𝓝[<] b) U := by
  refine tendstoUniformlyOn_iteratedFDeriv_of_uniformCauchySeqOn hU _ _ N ?_ hc ?_
  · intro t y hy
    have h := metricFlatModelInChart_component_contDiffWithinAt_of_mem
      (I := I) (S.base.metric t) x₀ (hchart hy) i j
    rw [ModelWithCorners.range_eq_univ (I := I)] at h
    exact (contDiffWithinAt_univ.mp h).contDiffWithinAt
  · intro y hy
    let p := (extChartAt I x₀).symm y
    let v := (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ p
      ((Module.finBasis ℝ E) i)
    let w := (trivializationAt E (TangentSpace I : M → Type _) x₀).symmL ℝ p
      ((Module.finBasis ℝ E) j)
    have heq (t : ℝ) :
        metricFlatModelInChartComponent (I := I) (S.base.metric t) x₀ i j y =
          (S.base.metric t).inner p v w :=
      metricFlatModelInChart_apply_of_target (I := I) (S.base.metric t) x₀
        (hchart hy) ((Module.finBasis ℝ E) i) ((Module.finBasis ℝ E) j)
    simp_rw [heq]
    have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Set.Ioo a b := Ioo_mem_nhdsLT hab
    have htime : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝[D.carrier] b) :=
      tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
        hnear.mono fun t ht => hslab ⟨ht.1.le, ht.2.le⟩⟩
    exact (hS.smoothMetric.coeff_cont p v w b (hslab ⟨hab.le, le_rfl⟩)).tendsto.comp htime

end MetricCoordinates

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalJetLimits.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalChartJets.lean ======
section


set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Manifold ContDiff BigOperators NNReal

namespace DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn

open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Tensor.Coordinates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M]

local instance terminalChartJetsC1 : IsManifold I 1 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)
local instance terminalChartJetsC2 : IsManifold I 2 M :=
  IsManifold.of_le (I := I) (M := M) (n := ∞) (by decide)

theorem solution_chartGram_jets_tendsto_terminal
    [NeZero (Module.finrank ℝ E)] [BoundarylessManifold I M]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b : ℝ} (hab : a < b) (hslab : Set.Icc a b ⊆ D.carrier)
    (hreg : Set.Ioo a b ⊆ D.regular) (p : M) :
    ∃ W : Set E, IsOpen W ∧ extChartAt I p p ∈ W ∧ W ⊆ (extChartAt I p).target ∧
      ∀ r : ℕ, ∀ i j : Fin (Module.finrank ℝ E),
        TendstoUniformlyOn (fun t => iteratedFDeriv ℝ r
          (chartGramOnE (I := I) (S.base.metric t) p i j))
          (iteratedFDeriv ℝ r (chartGramOnE (I := I) (S.base.metric b) p i j)) (𝓝[<] b) W := by
  classical
  have : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional I
  obtain ⟨V, c, L, hV, hpV, _hVc, _hac, hcb, hL, hlip⟩ :=
    exists_local_metric_time_lipschitz_before_terminal S hS hab hslab hreg p
  obtain ⟨K, hK, hpK, hKV⟩ := exists_compact_between isCompact_singleton
    (hV.inter (chartAt H p).open_source)
    (Set.singleton_subset_iff.mpr ⟨hpV, mem_chart_source H p⟩)
  have hKchart : K ⊆ (chartAt H p).source := fun x hx => (hKV hx).2
  let W : Set E := (extChartAt I p).target ∩ (extChartAt I p).symm ⁻¹' interior K
  have hW : IsOpen W := (continuousOn_extChartAt_symm (I := I) p).isOpen_inter_preimage
    (isOpen_extChartAt_target (I := I) p) isOpen_interior
  have hpW : extChartAt I p p ∈ W := by
    refine ⟨(extChartAt I p).map_source (mem_extChartAt_source p), ?_⟩
    change (extChartAt I p).symm (extChartAt I p p) ∈ interior K
    rw [(extChartAt I p).left_inv (mem_extChartAt_source p)]
    exact hpK (Set.mem_singleton p)
  refine ⟨W, hW, hpW, fun _ hx => hx.1, ?_⟩
  intro r i j
  have hcauchy (q : ℕ) : UniformCauchySeqOn (fun t => iteratedFDeriv ℝ q
      (chartGramOnE (I := I) (S.base.metric t) p i j)) (𝓝[<] b) W := by
    obtain ⟨C, hC, hchart⟩ := chartJet_sub_le (I := I) (S.base.metric c) p hK hKchart q
    let B : ℝ≥0 := ⟨C * ∑ k ∈ Finset.range (q + 1), L k,
      mul_nonneg hC (Finset.sum_nonneg fun k _ => hL k)⟩
    apply uniformCauchySeqOn_nhdsLT_of_lipschitzOnWith hcb _ W B
    intro y hy
    apply LipschitzOnWith.of_dist_le_mul
    intro s hs t ht
    let x := (extChartAt I p).symm y
    have hxK : x ∈ K := interior_subset hy.2
    have hxy : extChartAt I p x = y := (extChartAt I p).right_inv hy.1
    rw [dist_eq_norm, Real.dist_eq]
    have hsum : (∑ k ∈ Finset.range (q + 1),
        metricDerivNorm (I := I) k (S.base.metric s) (S.base.metric t) (S.base.metric c) x)
        ≤ (∑ k ∈ Finset.range (q + 1), L k) * |s - t| := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun k _ => hlip k s ⟨hs.1.le, hs.2⟩
        t ⟨ht.1.le, ht.2⟩ x (subset_closure (hKV hxK).1)
    have hh := (hchart (S.base.metric s) (S.base.metric t) x hxK i j).trans
      (mul_le_mul_of_nonneg_left hsum hC)
    change _ ≤ (C * ∑ k ∈ Finset.range (q + 1), L k) * |s - t|
    simpa only [hxy, mul_assoc] using hh
  apply tendstoUniformlyOn_iteratedFDeriv_of_uniformCauchySeqOn hW
    (fun t => chartGramOnE (I := I) (S.base.metric t) p i j)
    (chartGramOnE (I := I) (S.base.metric b) p i j) r
    (fun t => (chartGramOnE_contDiffOn (I := I) (S.base.metric t) p i j).mono
      (fun _ hy => hy.1)) (fun q _ => hcauchy q) ?_ r le_rfl
  intro y _hy
  have hnear : ∀ᶠ t in 𝓝[<] b, t ∈ Set.Ioo a b := Ioo_mem_nhdsLT hab
  have htime : Tendsto (fun t : ℝ => t) (𝓝[<] b) (𝓝[D.carrier] b) :=
    tendsto_nhdsWithin_iff.mpr ⟨nhdsWithin_le_nhds,
      hnear.mono fun t ht => hslab ⟨ht.1.le, ht.2.le⟩⟩
  simpa only [chartGramOnE, chartGramMatrix_apply, Function.comp_def, SolutionOn.family] using
    (hS.smoothMetric.coeff_cont ((extChartAt I p).symm y)
      (chartBasisVecFiber (I := I) p i ((extChartAt I p).symm y))
      (chartBasisVecFiber (I := I) p j ((extChartAt I p).symm y))
      b
      (hslab ⟨hab.le, le_rfl⟩)).tendsto.comp htime

end DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/CanonicalNeighborhood/TerminalChartJets.lean ======
