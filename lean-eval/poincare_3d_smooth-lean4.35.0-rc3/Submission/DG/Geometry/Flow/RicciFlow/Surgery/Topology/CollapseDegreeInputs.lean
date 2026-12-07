-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonMetric.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonLocalLength.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegree.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeInputs.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.CurveVariation.Comparison
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Comparison
import Submission.DG.Topology.Manifold.ImmersionDifferential
import Submission.DG.Topology.Manifold.OpenEmbedding
import Submission.DG.Geometry.Metric.DistancePullback
import Submission.DG.Topology.Homology.SphereGeneratorCriterion
import Submission.DG.Topology.Homology.SquareBoundaryDegree

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonMetric.lean ======
section




noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem riemannianCurveLength_le_of_quad (g h : SmoothRiemannianMetric I M) {c : ℝ}
    (hc : 0 < c) (hgh : ∀ x v, h.inner x v v ≤ c * g.inner x v v)
    (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveLength h γ a b ≤
      ENNReal.ofReal (Real.sqrt c) * riemannianCurveLength g γ a b := by
  exact DifferentialGeometry.Geometry.riemannianCurveVariation_le_of_quad g h hc hgh γ a b
theorem le_riemannianCurveLength_of_quad (g h : SmoothRiemannianMetric I M) {c : ℝ}
    (hc : 0 < c) (hl : ∀ x v, c * g.inner x v v ≤ h.inner x v v)
    (γ : ℝ → M) (a b : ℝ) :
    ENNReal.ofReal (Real.sqrt c) * riemannianCurveLength g γ a b ≤
      riemannianCurveLength h γ a b := by
  exact DifferentialGeometry.Geometry.le_riemannianCurveVariation_of_quad g h hc hl γ a b
theorem riemannianCurveLength_scaleMetric (c : ℝ) (hc : 0 < c)
    (g : SmoothRiemannianMetric I M) (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveLength (scaleMetric (I := I) c hc g) γ a b =
      ENNReal.ofReal (Real.sqrt c) * riemannianCurveLength g γ a b := by
  exact DifferentialGeometry.Geometry.riemannianCurveVariation_scaleMetric c hc g γ a b

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

def LocalLengthComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) : Prop :=
  ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
    (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
    Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
    ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region,
      ∃ U ∈ 𝓝 x, ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        riemannianCurveLength ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.base.metric s)
          (G.transition.childParent c)) γ a b ≠ ⊤ →
        riemannianCurveLength
          ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
        ENNReal.ofReal (ell s) * riemannianCurveLength
          ((H.stage i.castSucc).componentMetric
            ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) γ a b

theorem rfs_child_comparison_metric_of_local_length_comparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hlocal : G.LocalLengthComparison Kc) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, f c = (Kc c).canonicalWholeParentMap) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨s₀, hs₀, ell, hell, htend, hloc⟩ := hlocal
  refine ⟨fun c => (Kc c).canonicalWholeParentMap, fun c => rfl, s₀, hs₀, ell, hell, htend, ?_⟩
  intro c s hs x y
  let gs : SmoothRiemannianMetric ThreeModel (G.Parent c).Carrier :=
    (H.stage i.castSucc).componentMetric ((H.event i).incoming.flow.base.metric s)
      (G.transition.childParent c)
  let hc : SmoothRiemannianMetric ThreeModel (G.Child c).Carrier :=
    (H.stage i.succ).componentMetric (H.event i).outputMetric c
  have hL : (0 : ℝ) ≤ ell s := le_trans zero_le_one (hell s hs)
  have hlocFull : ∀ x : (G.Parent c).Carrier, ∃ U ∈ 𝓝 x,
      ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
        a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
        riemannianCurveLength gs γ a b ≠ ⊤ →
        riemannianCurveLength hc (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
          ENNReal.ofReal (ell s) * riemannianCurveLength gs γ a b := by
    intro x
    by_cases hx : x ∈ (Kc c).support.region
    · obtain ⟨U, hU, hU'⟩ := hloc c s hs x hx
      exact ⟨U, hU, hU'⟩
    · obtain ⟨U, hU, hconst⟩ := (Kc c).rfs_whole_parent_map_locallyConstant_of_notMem hx
      refine ⟨U, hU, fun a b γ hab hγ hmap hfin => ?_⟩
      have hone : ∀ t ∈ Icc a b, (fun t => (Kc c).canonicalWholeParentMap (γ t)) t =
          (Kc c).canonicalWholeParentMap x :=
        fun t ht => hconst (γ t) (hmap ht)
      have hzero := riemannianCurveLength_eq_zero_of_apply_eq_const (g := hc)
        (γ := fun t => (Kc c).canonicalWholeParentMap (γ t))
        (a := a) (b := b) (q := (Kc c).canonicalWholeParentMap x) hone
      rw [hzero]
      exact bot_le
  let : SecondCountableTopology (G.Parent c).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (G.Parent c).Carrier
  let : SecondCountableTopology (G.Child c).Carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact ThreeSpace (G.Child c).Carrier
  by_cases hfin : riemannianEDistOf gs x y = ⊤
  · rw [hfin, ENNReal.mul_top (ne_of_gt (ENNReal.ofReal_pos.mpr
      (lt_of_lt_of_le (zero_lt_one : (0 : ℝ) < 1) (hell s hs))))]
    exact le_top
  · have hlocCoe : ∀ x : (G.Parent c).Carrier, ∃ U ∈ 𝓝 x,
        ∀ (a b : ℝ) (γ : ℝ → (G.Parent c).Carrier),
          a ≤ b → ContinuousOn γ (Icc a b) → MapsTo γ (Icc a b) U →
          riemannianCurveLength gs γ a b ≠ ⊤ →
          riemannianCurveLength hc (fun t => (Kc c).canonicalWholeParentMap (γ t)) a b ≤
            ↑(NNReal.mk (ell s) hL) * riemannianCurveLength gs γ a b :=
      fun x => by
        obtain ⟨U, hU, hU'⟩ := hlocFull x
        exact ⟨U, hU, fun a b γ hab hγ hmap hfin => by
          simpa only [ENNReal.ofReal_eq_coe_nnreal hL] using hU' a b γ hab hγ hmap hfin⟩
    have h := rfs_local_to_global_length_of_ne_top gs hc
      ((Kc c).canonicalWholeParentMap) (NNReal.mk (ell s) hL) hlocCoe hfin
    rwa [ENNReal.ofReal_eq_coe_nnreal hL]

theorem rfs_child_comparison_metric_of_exists_local_length_comparison
    (h : ∃ Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c,
      G.LocalLengthComparison Kc) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y := by
  obtain ⟨Kc, hKc⟩ := h
  obtain ⟨f, hf, hrest⟩ := rfs_child_comparison_metric_of_local_length_comparison G Kc hKc
  exact ⟨f, fun c => ⟨Kc c, hf c⟩, hrest⟩

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonMetric.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonLocalLength.lean ======
section




noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H G : Type*} [TopologicalSpace H] [TopologicalSpace G]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F G}
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace H M] [ChartedSpace G N] [IsManifold I ∞ M] [IsManifold J ∞ N]

theorem riemannianCurveLength_comp_le_of_mapsTo
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → N)
    (U : Set M) {ell : ℝ}
    (hf : ∀ y ∈ U, ∀ z ∈ U, riemannianEDistOf h (f y) (f z) ≤
      ENNReal.ofReal ell * riemannianEDistOf g y z)
    (γ : ℝ → M) (a b : ℝ) (hγ : MapsTo γ (Icc a b) U) :
    riemannianCurveLength h (fun t => f (γ t)) a b ≤
      ENNReal.ofReal ell * riemannianCurveLength g γ a b := by
  exact DifferentialGeometry.Geometry.riemannianCurveVariation_comp_le_of_mapsTo g h f U hf γ a b hγ

theorem curveLengthComparison_scaleMetric
    (g : SmoothRiemannianMetric I M) {ell : ℝ} (hell : 1 ≤ ell) (γ : ℝ → M) (a b : ℝ) :
    riemannianCurveLength (scaleMetric (I := I) (ell ^ 2)
        (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g) γ a b ≤
      ENNReal.ofReal ell * riemannianCurveLength g γ a b := by
  rw [riemannianCurveLength_scaleMetric (ell ^ 2)
    (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g γ a b, Real.sqrt_sq (zero_le_one.trans hell)]

theorem edistComparison_scaleMetric
    (g : SmoothRiemannianMetric I M) {ell : ℝ} (hell : 1 ≤ ell) (y z : M) :
    riemannianEDistOf (scaleMetric (I := I) (ell ^ 2)
        (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g) y z =
      ENNReal.ofReal ell * riemannianEDistOf g y z := by
  rw [DifferentialGeometry.edistOf_scale (ell ^ 2)
    (pow_pos (lt_of_lt_of_le zero_lt_one hell) 2) g y z, Real.sqrt_sq (zero_le_one.trans hell)]

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

theorem inclusion_edist_le (c : ConnectedComponents (H.stage i.succ).Carrier)
    (b : G.ChildBoundary c) (u v : (G.static b.1).witness.Output) :
    riemannianEDistOf (H.event i).outputMetric
        ((G.static b.1).inclusion u) ((G.static b.1).inclusion v) ≤
      riemannianEDistOf (G.static b.1).witness.metric u v := by
  have hld : IsLocalDiffeomorph ThreeModel ThreeModel ∞
      ((G.static b.1).inclusion : (G.static b.1).witness.Output →
        (H.stage i.succ).Carrier) := by
    obtain ⟨Q, hQng, hQns, hQimm⟩ := (G.static b.1).inclusion_smooth.isImmersion
    refine DifferentialGeometry.Topology.Manifold.isLocalDiffeomorph_of_injective_mfderiv _
      (G.static b.1).inclusion_smooth.contMDiff (fun x => ?_) (by simp)
    exact DifferentialGeometry.Topology.Manifold.injective_mfderiv_of_isImmersionAt
      ThreeModel ThreeModel _ x ⟨Q, hQng, hQns, hQimm x⟩
  have h := DifferentialGeometry.Geometry.Metric.edistOf_le_of_quad_of_localDiffeomorph
    (G.static b.1).witness.metric
    (H.event i).outputMetric
    ((G.static b.1).inclusion : (G.static b.1).witness.Output →
      (H.stage i.succ).Carrier) hld
    (c := 1) one_pos (fun x v => by
      simpa only [one_mul] using ((G.static b.1).inclusion_metric x v v).ge) u v
  simpa using h

def LocalEDistComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) (ell : ℝ → ℝ) : Prop :=
  ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region,
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
        ((Kc c).canonicalWholeParentMap y) ((Kc c).canonicalWholeParentMap z) ≤
      ENNReal.ofReal (ell s) * riemannianEDistOf
        ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) y z

def LocalTerminalEDistComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) : Prop :=
  ∀ c, ∀ x ∈ (Kc c).support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    ∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
        ((Kc c).canonicalWholeParentMap y) ((Kc c).canonicalWholeParentMap z) ≤
      riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩

def LocalTerminalParentEDistComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (s₀ : ℝ) (ell : ℝ → ℝ) : Prop :=
  ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x ∈ (Kc c).support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    ∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
      riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩ ≤
      ENNReal.ofReal (ell s) * riemannianEDistOf
        ((H.stage i.castSucc).componentMetric
          ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) y z

theorem localEDistComparison_of_terminal_comparisons
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} {ell : ℝ → ℝ}
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hconvergence : G.LocalTerminalParentEDistComparison Kc s₀ ell) :
    G.LocalEDistComparison Kc s₀ ell := by
  intro c s hs x hx
  obtain ⟨U, hU, hterm, hU'⟩ := hcollapse c x hx
  obtain ⟨V, hV, hterm', hV'⟩ := hconvergence c s hs x hx
  exact ⟨U ∩ V, Filter.inter_mem hU hV, fun y hy z hz =>
    (hU' y hy.1 z hz.1 (hterm y hy.1) (hterm z hz.1)).trans
      (hV' y hy.2 z hz.2 (hterm' y hy.2) (hterm' z hz.2))⟩

theorem localLengthComparison_of_localEDistComparison
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ)) {ell : ℝ → ℝ}
    (hlocal : G.LocalEDistComparison Kc s₀ ell)
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1)) :
    G.LocalLengthComparison Kc := by
  refine ⟨s₀, hs₀, ell, hell, htend, ?_⟩
  intro c s hs x hx
  obtain ⟨U, hU, hU'⟩ := hlocal c s hs x hx
  exact ⟨U, hU, fun a b γ _ _ hmap _ =>
    riemannianCurveLength_comp_le_of_mapsTo _ _ _ U hU' γ a b hmap⟩

theorem localLengthComparison_of_terminal_comparisons
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    {s₀ : ℝ} (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ)) {ell : ℝ → ℝ}
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (hconvergence : G.LocalTerminalParentEDistComparison Kc s₀ ell)
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1)) :
    G.LocalLengthComparison Kc :=
  G.localLengthComparison_of_localEDistComparison Kc hs₀
    (G.localEDistComparison_of_terminal_comparisons Kc hcollapse hconvergence) hell htend

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonLocalLength.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegree.lean ======
section


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology

theorem eq_one_of_exists_linearMap_eq_one_of_eq_zsmul_of_pos
    {M : Type u} [AddCommGroup M] [Module ℤ M] {x y : M} {k : ℤ}
    (h : ∃ φ : M →ₗ[ℤ] ℤ, φ x = 1) (hxy : x = k • y) (hk : 0 < k) : k = 1 := by
  rcases Int.isUnit_iff.mp (isUnit_of_exists_linearMap_eq_one x h hxy) with h1 | h1
  · exact h1
  · omega

theorem not_exists_linearMap_eq_one_zero {M : Type u} [AddCommGroup M] [Module ℤ M] :
    ¬ ∃ φ : M →ₗ[ℤ] ℤ, φ (0 : M) = 1 := by
  rintro ⟨φ, hφ⟩
  rw [map_zero] at hφ
  exact zero_ne_one hφ

theorem exists_eq_zsmul_not_isUnit :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ ¬ IsUnit k :=
  ⟨0, 0, 0, by simp, by rw [Int.isUnit_iff]; norm_num⟩

theorem exists_eq_zsmul_of_exists_linearMap_eq_one_not_eq_one :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ (∃ φ : ℤ →ₗ[ℤ] ℤ, φ x = 1) ∧ k ≠ 1 :=
  ⟨-1, 1, -1, by norm_num, ⟨LinearMap.id, rfl⟩, by norm_num⟩

theorem exists_linearMap_eq_one_integralLiftedSphereGenerator :
    ∃ φ : integralSingularHomology 3 (liftedHomotopySphere.{u} 2) →ₗ[ℤ] ℤ,
      φ (integralLiftedSphereGenerator.{u} 2) = 1 :=
  (isSphereHomologyGenerator_iff_exists_functional 2
    (integralLiftedSphereGenerator.{u} 2)).mp (integralLiftedSphereGenerator_isGenerator 2)

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

namespace GeometricCutoffRecord

namespace ComparisonSupport

variable (K : G.ComparisonSupport c)

def LocalTerminalDistanceControl
    (f : C((G.Parent c).Carrier, (G.Child c).Carrier)) : Prop :=
  ∀ x ∈ K.support.region, ∃ U ∈ 𝓝 x,
    (∀ y ∈ U, y.1 ∈ (H.event i).incoming.terminalRegularRegion) ∧
    (∀ y ∈ U, ∀ z ∈ U,
      ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
      ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
        riemannianEDistOf (H.event i).outputMetric (f y).1 (f z).1 ≤
          riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩)

theorem rfs_whole_parent_map_localTerminalLengthControl_of_localTerminalDistanceControl
    (hlip : K.LocalTerminalDistanceControl K.canonicalWholeParentMap) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap := by
  intro x hx
  obtain ⟨U, hU, hterm, hdist⟩ := hlip x hx
  refine ⟨U, hU, hterm, hdist, ?_⟩
  intro γ hparent a b hab hγ hγU hlen
  unfold riemannianCurveLength
  refine iSup_le fun p => ?_
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (le_iSup (fun q : ℕ ×
    {u : ℕ → ℝ // Monotone u ∧ ∀ j, u j ∈ Icc a b} =>
      ∑ j ∈ Finset.range q.1, riemannianEDistOf (H.event i).terminal.metric
        (γ (q.2.1 (j + 1))) (γ (q.2.1 j))) p)
  exact hdist _ (hγU _ (p.2.2.2 (k + 1))) _ (hγU _ (p.2.2.2 k))
    (γ (p.2.1 (k + 1))).2 (γ (p.2.1 k)).2

theorem rfs_collapse_degree_of_localTerminalDistanceControl_and_class_generator
    (a : IntegralHomology (G.Parent c).Carrier 3) (b : IntegralHomology (G.Child c).Carrier 3)
    {k : ℤ} (hlip : K.LocalTerminalDistanceControl K.canonicalWholeParentMap)
    (hmap : integralHomologyMap 3 K.canonicalWholeParentMap a = k • b)
    (hgen : ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (integralHomologyMap 3 K.canonicalWholeParentMap a) = 1)
    (hk : 0 < k) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    integralHomologyMap 3 K.canonicalWholeParentMap a = b ∧
    Function.Surjective K.canonicalWholeParentMap := by
  have hclass : integralHomologyMap 3 K.canonicalWholeParentMap a = b := by
    have hone : k = 1 :=
      DifferentialGeometry.Topology.eq_one_of_exists_linearMap_eq_one_of_eq_zsmul_of_pos
        hgen hmap hk
    rw [hmap, hone, one_smul]
  exact ⟨K.rfs_whole_parent_map_localTerminalLengthControl_of_localTerminalDistanceControl hlip,
    fun _ hx => K.rfs_whole_parent_map_locallyConstant_of_notMem hx,
    fun x => K.rfs_whole_parent_map_childCore x, hclass,
    K.rfs_whole_parent_map_surjective_of_cover K.rfs_collapse_cover⟩

end ComparisonSupport

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegree.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeInputs.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology
universe u

namespace DifferentialGeometry.Topology

theorem exists_eq_zsmul_pos_ne_zero_not_exists_linearMap_eq_one :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ 0 < k ∧ x ≠ 0 ∧
      ¬ ∃ φ : ℤ →ₗ[ℤ] ℤ, φ x = 1 := by
  refine ⟨2, 2, 1, by norm_num, by norm_num, by norm_num, ?_⟩
  rintro ⟨φ, hφ⟩
  have h : φ 2 = 2 * φ 1 := by simpa using φ.map_smul (2 : ℤ) (1 : ℤ)
  rw [h] at hφ
  omega

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

namespace GeometricCutoffRecord.ComparisonSupport

theorem localTerminalDistanceControl_const (K : G.ComparisonSupport c)
    (q : (G.Child c).Carrier) :
    K.LocalTerminalDistanceControl (ContinuousMap.const (G.Parent c).Carrier q) := by
  intro x hx
  refine ⟨{y : (G.Parent c).Carrier | y.1 ∈ (H.event i).incoming.terminalRegularRegion},
    ((H.event i).incoming.terminalRegularRegion_isOpen.preimage continuous_subtype_val).mem_nhds
      (K.support_terminal x hx), fun _ hy => hy, ?_⟩
  intro y _ z _ hy hz
  simp [ContinuousMap.const_apply, riemannianEDistOf_self]

theorem localTerminalDistanceControl_of_localTerminalEDistComparison
    (Kc : (c' : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c')
    (h : G.LocalTerminalEDistComparison Kc) :
    (Kc c).LocalTerminalDistanceControl (Kc c).canonicalWholeParentMap := by
  intro x hx
  obtain ⟨U, hU, hterm, hmain⟩ := h c x hx
  refine ⟨U, hU, hterm, fun y hy z hz hy' hz' => ?_⟩
  exact (riemannianEDistOf_le_restrictOpen (H.event i).outputMetric
      ((H.stage i.succ).componentOpen c) _ _).trans (hmain y hy z hz hy' hz')

end GeometricCutoffRecord.ComparisonSupport

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeInputs.lean ======
