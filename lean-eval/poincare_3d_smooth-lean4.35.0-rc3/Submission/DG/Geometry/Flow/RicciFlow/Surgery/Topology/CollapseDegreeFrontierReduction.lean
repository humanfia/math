-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CanonicalStaticWitnessDistance.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonAssembly.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonClassDegreeData.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeFrontierReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.CollapseMapDistanceNormalized
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.StaticWitness
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.CollapseDegreeInputs
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.Topology.Comparison
import Submission.DG.Geometry.Metric.Restriction
import Submission.DG.Geometry.Measure.Area.ManifoldEuclidean

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CanonicalStaticWitnessDistance.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold
open DifferentialGeometry.Topology.Manifold.Attachment
open DifferentialGeometry.PDE.RicciFlow.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩
private local instance quotientChartedSpace {B : ℝ} {hB : 0 < B} :
    ChartedSpace E3 (InsertionQuotient hB) :=
  radialCapAttachmentChartedSpace transitionEnd_pos hB
private local instance quotientIsManifold {B : ℝ} {hB : 0 < B} :
    IsManifold (𝓡 3) ∞ (InsertionQuotient hB) :=
  radialCapAttachment_isManifold transitionEnd_pos hB
private local instance quotientT2Space {B : ℝ} {hB : 0 < B} :
    T2Space (InsertionQuotient hB) := radialCapAttachment_t2Space transitionEnd_pos hB

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

theorem canonicalStaticInsertionWitness_collapse_riemannianEDistOf_le
    {d : DifferentialGeometry.Geometry.Neck.normalizedDatum g x₀ δ k}
    {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}
    (w : CanonicalStaticInsertionWitness d A hA D m ε)
    (p q : d.oriented.controlledImage) :
    letI := radialCapAttachmentChartedSpace transitionEnd_pos (inv_pos.mpr d.precision_pos)
    riemannianEDistOf w.data.outMetric (w.data.collapse p) (w.data.collapse q) ≤
      riemannianEDistOf (g.restrictOpen d.oriented.controlledImage) p q := by
  rw [w.properties.collapse_eq, w.properties.outMetric_eq]
  exact DifferentialGeometry.Geometry.Neck.normalizedDatum.positiveSideQuotientCollapseMap_riemannianEDistOf_le
    d.oriented hA w.properties.cut_fit p q

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CanonicalStaticWitnessDistance.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonAssembly.lean ======
section


noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Topology

theorem exists_eq_zsmul_pos_generator_eq :
    ∃ (k : ℤ) (x y : ℤ), x = k • y ∧ 0 < k ∧
      (∃ φ : ℤ →ₗ[ℤ] ℤ, φ x = 1) ∧ x = y :=
  ⟨1, 1, 1, by norm_num, by norm_num, ⟨LinearMap.id, rfl⟩, rfl⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

namespace GeometricCutoffRecord

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  (G : GeometricCutoffRecord H i parameters)

structure ChildComparisonInputs
    (a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3)
    (b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3) where
  Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c
  collapse : G.LocalTerminalEDistComparison Kc
  convergenceTime : ℝ
  convergenceTime_mem : convergenceTime ∈ Ico (H.time i.castSucc) (H.time i.succ)
  scale : ℝ → ℝ
  scale_one : ∀ s ∈ Ioo convergenceTime (H.time i.succ), 1 ≤ scale s
  scale_tendsto : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1)
  convergence : G.LocalTerminalParentEDistComparison Kc convergenceTime scale
  multiplier : (c : ConnectedComponents (H.stage i.succ).Carrier) → ℤ
  map_eq : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
    integralHomologyMap 3 (Kc c).canonicalWholeParentMap (a c) = multiplier c • b c
  generator : ∀ c : ConnectedComponents (H.stage i.succ).Carrier,
    ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (integralHomologyMap 3 (Kc c).canonicalWholeParentMap (a c)) = 1
  positive : ∀ c : ConnectedComponents (H.stage i.succ).Carrier, 0 < multiplier c

variable {G}

theorem ChildComparisonInputs.localLengthComparison
    {a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3}
    {b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3}
    (h : G.ChildComparisonInputs a b) :
    G.LocalLengthComparison h.Kc :=
  G.localLengthComparison_of_terminal_comparisons h.Kc h.convergenceTime_mem
    h.collapse h.convergence h.scale_one h.scale_tendsto

theorem ChildComparisonInputs.integralHomologyMap_eq
    {a : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Parent c).Carrier 3}
    {b : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      IntegralHomology (G.Child c).Carrier 3}
    (h : G.ChildComparisonInputs a b)
    (c : ConnectedComponents (H.stage i.succ).Carrier) :
    integralHomologyMap 3 (h.Kc c).canonicalWholeParentMap (a c) = b c :=
  (ComparisonSupport.rfs_collapse_degree_of_localTerminalDistanceControl_and_class_generator
    (K := h.Kc c) (a c) (b c)
    (ComparisonSupport.localTerminalDistanceControl_of_localTerminalEDistComparison
      (c := c) h.Kc h.collapse)
    (h.map_eq c) (h.generator c) (h.positive c)).2.2.2.1

theorem rfs_child_comparison_of_data
    (h : G.ChildComparisonInputs
      (fun c => fundamentalClass (G.Parent c).orientation)
      (fun c => fundamentalClass (G.Child c).orientation)) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c)
          (fundamentalClass (G.Parent c).orientation) =
        fundamentalClass (G.Child c).orientation) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  rfs_child_comparison_of_local_length_comparison G h.Kc
    (fun c => h.integralHomologyMap_eq c) h.localLengthComparison

theorem rfs_child_comparison_of_nonempty_data
    (h : Nonempty (G.ChildComparisonInputs
      (fun c => fundamentalClass (G.Parent c).orientation)
      (fun c => fundamentalClass (G.Child c).orientation))) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c)
          (fundamentalClass (G.Parent c).orientation) =
        fundamentalClass (G.Child c).orientation) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  rfs_child_comparison_of_data h.some

theorem nonempty_comparisonSupport_of_simplyConnected
    [∀ p : ConnectedComponents (H.stage i.castSucc).Carrier,
      SimplyConnectedSpace ((H.stage i.castSucc).component p).Carrier] :
    Nonempty ((c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c) :=
  ⟨fun c => Classical.choice (G.rfs_comparison_support c)⟩

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ChildComparisonAssembly.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonClassDegreeData.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Bundle Manifold
open scoped Manifold ContDiff Topology

universe u

namespace DifferentialGeometry.Topology

theorem eq_of_pos_zsmul_and_linearMap_eq_one {A : Type*} [AddCommGroup A] [Module ℤ A]
    {x y : A}
    (h : ∃ (k : ℤ) (φ : A →ₗ[ℤ] ℤ), x = k • y ∧ 0 < k ∧ φ x = 1) :
    x = y ∧ ∃ φ : A →ₗ[ℤ] ℤ, φ y = 1 := by
  obtain ⟨k, φ, hxy, hk, hφ⟩ := h
  have hmul : k * φ y = 1 := by
    have h2 : φ x = k * φ y := by
      rw [hxy, map_zsmul]
      rw [zsmul_eq_mul (φ y) k]
      simp only [Int.cast_id]
    rw [h2] at hφ
    exact hφ
  have hm : 1 ≤ φ y := by
    by_contra hcon
    have hle : φ y ≤ 0 := by omega
    nlinarith [hmul, hk]
  have hk1 : k = 1 := by nlinarith [hmul, hk, hm]
  have hxy' : x = y := by rw [hxy, hk1, one_zsmul]
  exact ⟨hxy', φ, by rw [← hxy']; exact hφ⟩

theorem exists_pos_zsmul_and_linearMap_eq_one_of_eq {A : Type*} [AddCommGroup A] [Module ℤ A]
    {x y : A} (hxy : x = y) (h : ∃ φ : A →ₗ[ℤ] ℤ, φ y = 1) :
    ∃ (k : ℤ) (φ : A →ₗ[ℤ] ℤ), x = k • y ∧ 0 < k ∧ φ x = 1 := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨1, φ, by rw [hxy, one_zsmul], one_pos, by rw [hxy, hφ]⟩

theorem exists_pos_zsmul_and_linearMap_eq_one_iff {A : Type*} [AddCommGroup A] [Module ℤ A]
    (x y : A) :
    (∃ (k : ℤ) (φ : A →ₗ[ℤ] ℤ), x = k • y ∧ 0 < k ∧ φ x = 1) ↔
      x = y ∧ ∃ φ : A →ₗ[ℤ] ℤ, φ y = 1 :=
  ⟨eq_of_pos_zsmul_and_linearMap_eq_one,
    fun h => exists_pos_zsmul_and_linearMap_eq_one_of_eq h.1 h.2⟩

theorem exists_not_exists_linearMap_eq_one :
    ∃ (A : Type) (_ : AddCommGroup A) (_ : Module ℤ A) (y : A),
      ¬ ∃ φ : A →ₗ[ℤ] ℤ, φ y = 1 :=
  ⟨ℤ, inferInstance, inferInstance, 0, by
    rintro ⟨φ, hφ⟩
    exact absurd ((map_zero φ).symm.trans hφ) zero_ne_one⟩

end DifferentialGeometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}
  {G : GeometricCutoffRecord H i parameters}

namespace GeometricCutoffRecord.ComparisonSupport

def CollapseDegreeLipschitzInput {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c) : Prop :=
  ∀ (y z : (G.Parent c).Carrier),
    ∀ hy : y.1 ∈ (H.event i).incoming.terminalRegularRegion,
    ∀ hz : z.1 ∈ (H.event i).incoming.terminalRegularRegion,
    riemannianEDistOf (H.event i).outputMetric (K.canonicalWholeParentMap y).1
      (K.canonicalWholeParentMap z).1 ≤
    riemannianEDistOf (H.event i).terminal.metric ⟨y.1, hy⟩ ⟨z.1, hz⟩

def CollapseDegreeClassInput {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c) : Prop :=
  integralHomologyMap 3 K.canonicalWholeParentMap (fundamentalClass (G.Parent c).orientation) =
    fundamentalClass (G.Child c).orientation

def ClassDegreeData {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c) : Prop :=
  CollapseDegreeClassInput K ∧
    ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (fundamentalClass (G.Child c).orientation) = 1

theorem classDegreeData_iff_multiplierForm {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c) :
    ClassDegreeData K ↔
      ∃ (k : ℤ) (φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ),
        integralHomologyMap 3 K.canonicalWholeParentMap
            (fundamentalClass (G.Parent c).orientation) =
          k • fundamentalClass (G.Child c).orientation ∧
        0 < k ∧
        φ (integralHomologyMap 3 K.canonicalWholeParentMap
          (fundamentalClass (G.Parent c).orientation)) = 1 := by
  constructor
  · rintro ⟨hclass, φ, hφ⟩
    have hc : integralHomologyMap 3 K.canonicalWholeParentMap
        (fundamentalClass (G.Parent c).orientation) =
        fundamentalClass (G.Child c).orientation := hclass
    exact ⟨1, φ, by rw [hc, one_zsmul], one_pos, by rw [hc, hφ]⟩
  · rintro ⟨k, φ, hmul, hk, hφ⟩
    obtain ⟨hxy, φ', hφ'⟩ :=
      DifferentialGeometry.Topology.eq_of_pos_zsmul_and_linearMap_eq_one
        (A := IntegralHomology (G.Child c).Carrier 3) ⟨k, φ, hmul, hk, hφ⟩
    exact ⟨hxy, φ', hφ'⟩

theorem rfs_collapse_degree_of_namedInputs {c : ConnectedComponents (H.stage i.succ).Carrier}
    (K : G.ComparisonSupport c)
    (hlip : CollapseDegreeLipschitzInput K) (hclass : CollapseDegreeClassInput K) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    integralHomologyMap 3 K.canonicalWholeParentMap
      (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation ∧
    Function.Surjective K.canonicalWholeParentMap :=
  K.rfs_collapse_degree_of_lipschitz_and_degree hlip hclass

end GeometricCutoffRecord.ComparisonSupport

namespace GeometricCutoffRecord

theorem nonempty_childComparisonInputs_of_classDegreeData
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (t : ℝ) (ht : t ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (scale : ℝ → ℝ) (hscale : ∀ s ∈ Ioo t (H.time i.succ), 1 ≤ scale s)
    (htend : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hconv : G.LocalTerminalParentEDistComparison Kc t scale)
    (hclass : ∀ c, ComparisonSupport.CollapseDegreeClassInput (Kc c))
    (hgen : ∀ c, ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (fundamentalClass (G.Child c).orientation) = 1) :
    Nonempty (G.ChildComparisonInputs
      (fun c => fundamentalClass (G.Parent c).orientation)
      (fun c => fundamentalClass (G.Child c).orientation)) :=
  ⟨{ Kc := Kc
     collapse := hcollapse
     convergenceTime := t
     convergenceTime_mem := ht
     scale := scale
     scale_one := hscale
     scale_tendsto := htend
     convergence := hconv
     multiplier := fun _ => 1
     map_eq := fun c => by
       have hc : integralHomologyMap 3 (Kc c).canonicalWholeParentMap
           (fundamentalClass (G.Parent c).orientation) =
           fundamentalClass (G.Child c).orientation := hclass c
       rw [hc, one_zsmul]
     generator := fun c => by
       refine ⟨(hgen c).choose, ?_⟩
       have hc : integralHomologyMap 3 (Kc c).canonicalWholeParentMap
           (fundamentalClass (G.Parent c).orientation) =
           fundamentalClass (G.Child c).orientation := hclass c
       rw [hc]
       exact (hgen c).choose_spec
     positive := fun _ => one_pos }⟩

theorem rfs_child_comparison_of_classDegreeData
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (t : ℝ) (ht : t ∈ Ico (H.time i.castSucc) (H.time i.succ))
    (scale : ℝ → ℝ) (hscale : ∀ s ∈ Ioo t (H.time i.succ), 1 ≤ scale s)
    (htend : Filter.Tendsto scale (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hconv : G.LocalTerminalParentEDistComparison Kc t scale)
    (hclass : ∀ c, ComparisonSupport.CollapseDegreeClassInput (Kc c))
    (hgen : ∀ c, ∃ φ : IntegralHomology (G.Child c).Carrier 3 →ₗ[ℤ] ℤ,
      φ (fundamentalClass (G.Child c).orientation) = 1) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
      C((G.Parent c).Carrier, (G.Child c).Carrier),
    (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
    (∀ c, integralHomologyMap 3 (f c) (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation) ∧
    ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
        riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
          (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  G.rfs_child_comparison_of_nonempty_data
    (nonempty_childComparisonInputs_of_classDegreeData Kc hcollapse t ht scale hscale htend
      hconv hclass hgen)

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ComparisonClassDegreeData.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeFrontierReduction.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Bundle Manifold
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem edistOf_le_of_pointwise_le {g h : SmoothRiemannianMetric I M}
    (hle : ∀ x v, h.inner x v v ≤ g.inner x v v) (x y : M) :
    riemannianEDistOf h x y ≤ riemannianEDistOf g x y := by
  simpa using DifferentialGeometry.edistOf_le_of_quad g h one_pos
    (fun x v => by simpa using hle x v) x y

theorem edistOf_eq_of_pointwise_eq {g h : SmoothRiemannianMetric I M}
    (heq : ∀ x v, h.inner x v v = g.inner x v v) (x y : M) :
    riemannianEDistOf h x y = riemannianEDistOf g x y :=
  le_antisymm (edistOf_le_of_pointwise_le (fun x v => (heq x v).le) x y)
    (edistOf_le_of_pointwise_le (fun x v => (heq x v).ge) x y)

variable [FiniteDimensional ℝ E]

def RestrictedEDistLe (g : SmoothRiemannianMetric I M) (U : TopologicalSpace.Opens M)
    [T2Space U] (h : SmoothRiemannianMetric I U) : Prop :=
  ∀ x y : U, riemannianEDistOf (g.restrictOpen U) x y ≤ riemannianEDistOf h x y

theorem restrictedEDistLe_of_pointwise_le {g : SmoothRiemannianMetric I M}
    {U : TopologicalSpace.Opens M} [T2Space U] {h : SmoothRiemannianMetric I U}
    (hle : ∀ x v, (g.restrictOpen U).inner x v v ≤ h.inner x v v) :
    RestrictedEDistLe g U h :=
  fun x y => edistOf_le_of_pointwise_le hle x y

theorem restrictedEDistLe_refl (g : SmoothRiemannianMetric I M)
    (U : TopologicalSpace.Opens M) [T2Space U] :
    RestrictedEDistLe g U (g.restrictOpen U) :=
  fun _ _ => le_rfl

theorem not_restrictedEDistLe_standardEuclideanMetric_scaleMetric :
    ¬ RestrictedEDistLe (Geometry.standardEuclideanMetric ℝ) ⊤
      (scaleMetric (1 / 2) (by norm_num)
        ((Geometry.standardEuclideanMetric ℝ).restrictOpen (⊤ : TopologicalSpace.Opens ℝ))) := by
  intro h
  have hbase : riemannianEDistOf
      ((Geometry.standardEuclideanMetric ℝ).restrictOpen (⊤ : TopologicalSpace.Opens ℝ))
      (⟨0, trivial⟩ : ↥(⊤ : TopologicalSpace.Opens ℝ)) ⟨1, trivial⟩ = 1 := by
    rw [DifferentialGeometry.riemannianEDistOf_restrictOpen_of_isClosed _ _
      (show IsClosed (↑(⊤ : TopologicalSpace.Opens ℝ) : Set ℝ) from isClosed_univ)]
    rw [Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist]
    norm_num
  have hle := h (⟨0, trivial⟩ : ↥(⊤ : TopologicalSpace.Opens ℝ)) ⟨1, trivial⟩
  rw [DifferentialGeometry.edistOf_scale (1 / 2) (by norm_num)
      ((Geometry.standardEuclideanMetric ℝ).restrictOpen (⊤ : TopologicalSpace.Opens ℝ)) _ _,
    hbase, mul_one] at hle
  have hlt : ENNReal.ofReal (Real.sqrt (1 / 2)) < 1 := by
    rw [ENNReal.ofReal_lt_one]
    exact (Real.sqrt_lt' one_pos).mpr (by norm_num)
  exact absurd (lt_of_le_of_lt hle hlt) (lt_irrefl 1)

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.Geometry.Metric

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

def MapDistanceFactorOne
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ F H'}
    {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
    (g : SmoothRiemannianMetric I M) (h : SmoothRiemannianMetric J N) (f : M → N) : Prop :=
  ∀ x y : M, riemannianEDistOf h (f x) (f y) ≤ riemannianEDistOf g x y

theorem mapDistanceFactorOne_id {g : SmoothRiemannianMetric I M} :
    MapDistanceFactorOne g g id :=
  fun _ _ => le_rfl

theorem not_mapDistanceFactorOne_standardEuclideanMetric_scaleMetric :
    ¬ MapDistanceFactorOne (Geometry.standardEuclideanMetric ℝ)
      (scaleMetric 2 (by norm_num) (Geometry.standardEuclideanMetric ℝ)) id := by
  have hbase : riemannianEDistOf (Geometry.standardEuclideanMetric ℝ) (0 : ℝ) 1 = 1 := by
    rw [Geometry.riemannianEDistOf_standardEuclideanMetric, edist_dist, Real.dist_eq]
    norm_num
  have hscaled : riemannianEDistOf
      (scaleMetric 2 (by norm_num) (Geometry.standardEuclideanMetric ℝ)) (0 : ℝ) 1 =
      ENNReal.ofReal (Real.sqrt 2) := by
    rw [DifferentialGeometry.edistOf_scale, hbase, mul_one]
  intro h
  have h01 : riemannianEDistOf
      (scaleMetric 2 (by norm_num) (Geometry.standardEuclideanMetric ℝ)) (0 : ℝ) 1 ≤
      riemannianEDistOf (Geometry.standardEuclideanMetric ℝ) (0 : ℝ) 1 := h 0 1
  rw [hscaled, hbase] at h01
  have hgt : (1 : ENNReal) < ENNReal.ofReal (Real.sqrt 2) := by
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff (Real.sqrt_pos.mpr (by norm_num))]
    exact (Real.lt_sqrt zero_le_one).mpr (by norm_num)
  exact absurd (lt_of_lt_of_le hgt h01) (lt_irrefl 1)

end DifferentialGeometry.Geometry.Metric

namespace DifferentialGeometry.PDE.RicciFlow.StandardCap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 3)] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem canonicalStaticInsertionWitness_collapse_mapDistanceFactorOne
    {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}
    {d : DifferentialGeometry.Geometry.Neck.normalizedDatum g x₀ δ k}
    {A : ℝ} {hA : 0 < A} {D : ℝ} {m : ℕ} {ε : ℝ}
    (w : CanonicalStaticInsertionWitness d A hA D m ε) :
    letI := DifferentialGeometry.Topology.Manifold.Attachment.radialCapAttachmentChartedSpace
      DifferentialGeometry.PDE.RicciFlow.StandardCap.transitionEnd_pos
      (inv_pos.mpr d.precision_pos)
    letI := DifferentialGeometry.Topology.Manifold.Attachment.radialCapAttachment_isManifold
      DifferentialGeometry.PDE.RicciFlow.StandardCap.transitionEnd_pos
      (inv_pos.mpr d.precision_pos)
    DifferentialGeometry.Geometry.Metric.MapDistanceFactorOne
      (g.restrictOpen d.oriented.controlledImage) w.data.outMetric w.data.collapse :=
  fun p q => canonicalStaticInsertionWitness_collapse_riemannianEDistOf_le w p q

end DifferentialGeometry.PDE.RicciFlow.StandardCap

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ThreeSpace M]
  [IsManifold ThreeModel ∞ M]
  {h : SmoothRiemannianMetric ThreeModel M} {δ : ℝ} {k : ℕ}

def StaticCapWitness.CollapseDistanceFactorOne (neck : NormalizedNeck h δ k)
    (fixed : StaticCapScaffold) (D : ℝ) (m : ℕ) (ε : ℝ)
    (w : StaticCapWitness neck fixed D m ε) : Prop :=
  ∀ x y : neckCentralDomain δ,
    riemannianEDistOf w.metric (w.collapse x) (w.collapse y) ≤
      riemannianEDistOf h (neck.chart x.1) (neck.chart y.1)

theorem StaticCapWitness.collapse_locallyLipschitz_of_collapseDistanceFactorOne
    (neck : NormalizedNeck h δ k) (fixed : StaticCapScaffold) (D : ℝ) (m : ℕ) (ε : ℝ)
    (w : StaticCapWitness neck fixed D m ε)
    (h1 : CollapseDistanceFactorOne neck fixed D m ε w) :
    ∀ x : neckCentralDomain δ, ∃ U ∈ 𝓝 x, ∃ L : ℝ≥0, ∀ y ∈ U, ∀ z ∈ U,
      riemannianEDistOf w.metric (w.collapse y) (w.collapse z) ≤
        L * riemannianEDistOf h (neck.chart y.1) (neck.chart z.1) := by
  intro x
  refine ⟨univ, Filter.univ_mem, 1, fun y _ z _ => ?_⟩
  simpa using h1 y z

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

universe u

variable {H : ObservedHistory.{u}} {i : Fin H.eventCount} {parameters : CutoffParameters}

namespace GeometricCutoffRecord.ComparisonSupport

variable {G : GeometricCutoffRecord H i parameters}
  {c : ConnectedComponents (H.stage i.succ).Carrier}

theorem localTerminalDistanceControl_of_localTerminalLengthControl
    {K : G.ComparisonSupport c}
    {f : C((G.Parent c).Carrier, (G.Child c).Carrier)}
    (h : K.LocalTerminalLengthControl f) :
    K.LocalTerminalDistanceControl f := by
  intro x hx
  obtain ⟨U, hU, hterm, hdist, _hlen⟩ := h x hx
  exact ⟨U, hU, hterm, hdist⟩

theorem rfs_collapse_degree_of_localDistanceFrontier
    {K : G.ComparisonSupport c}
    (hlip : K.LocalTerminalDistanceControl K.canonicalWholeParentMap)
    (hclass : CollapseDegreeClassInput K) :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ∧
    (∀ x ∉ K.support.region, ∃ U ∈ 𝓝 x, ∀ y ∈ U,
      K.canonicalWholeParentMap y = K.canonicalWholeParentMap x) ∧
    (∀ x : G.transition.ChildCore c,
      K.canonicalWholeParentMap (G.transition.childCoreIntoParent c x) =
        G.transition.childCoreInclusion c x) ∧
    integralHomologyMap 3 K.canonicalWholeParentMap (fundamentalClass (G.Parent c).orientation) =
      fundamentalClass (G.Child c).orientation ∧
    Function.Surjective K.canonicalWholeParentMap :=
  ⟨K.rfs_whole_parent_map_localTerminalLengthControl_of_localTerminalDistanceControl hlip,
    fun _ hx => K.rfs_whole_parent_map_locallyConstant_of_notMem hx,
    fun x => K.rfs_whole_parent_map_childCore x, hclass,
    K.rfs_whole_parent_map_surjective_of_cover K.rfs_collapse_cover⟩

theorem localTerminalLengthControl_iff_localTerminalDistanceControl
    {K : G.ComparisonSupport c} :
    K.LocalTerminalLengthControl K.canonicalWholeParentMap ↔
      K.LocalTerminalDistanceControl K.canonicalWholeParentMap :=
  ⟨localTerminalDistanceControl_of_localTerminalLengthControl,
    K.rfs_whole_parent_map_localTerminalLengthControl_of_localTerminalDistanceControl⟩

end GeometricCutoffRecord.ComparisonSupport

namespace GeometricCutoffRecord

def CollapseDegreeMetricHalfFrontier (G : GeometricCutoffRecord H i parameters) : Prop :=
  ∃ Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c,
    G.LocalTerminalEDistComparison Kc ∧
    ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
      (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
      Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
      G.LocalTerminalParentEDistComparison Kc s₀ ell

theorem localLengthComparison_of_metricHalfFrontier (G : GeometricCutoffRecord H i parameters)
    (h : G.CollapseDegreeMetricHalfFrontier) :
    ∃ Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c,
      G.LocalLengthComparison Kc := by
  obtain ⟨Kc, hcollapse, s₀, hs₀, ell, hell, htend, hconv⟩ := h
  exact ⟨Kc, G.localLengthComparison_of_terminal_comparisons Kc hs₀ hcollapse hconv hell
    htend⟩

theorem rfs_child_comparison_metric_of_metricHalfFrontier
    (G : GeometricCutoffRecord H i parameters)
    (h : G.CollapseDegreeMetricHalfFrontier) :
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
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  G.rfs_child_comparison_metric_of_exists_local_length_comparison
    (G.localLengthComparison_of_metricHalfFrontier h)

theorem rfs_child_comparison_of_terminalFrontiers
    (G : GeometricCutoffRecord H i parameters)
    (Kc : (c : ConnectedComponents (H.stage i.succ).Carrier) → G.ComparisonSupport c)
    (hdegree : ∀ c, ComparisonSupport.CollapseDegreeClassInput (Kc c))
    (hcollapse : G.LocalTerminalEDistComparison Kc)
    (s₀ : ℝ) (hs₀ : s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ)) (ell : ℝ → ℝ)
    (hell : ∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s)
    (htend : Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1))
    (hconv : G.LocalTerminalParentEDistComparison Kc s₀ ell) :
    ∃ f : (c : ConnectedComponents (H.stage i.succ).Carrier) →
        C((G.Parent c).Carrier, (G.Child c).Carrier),
      (∀ c, ∃ K : G.ComparisonSupport c, f c = K.canonicalWholeParentMap) ∧
      (∀ c, integralHomologyMap 3 (f c) (fundamentalClass (G.Parent c).orientation) =
        fundamentalClass (G.Child c).orientation) ∧
      ∃ s₀ ∈ Ico (H.time i.castSucc) (H.time i.succ), ∃ ell : ℝ → ℝ,
        (∀ s ∈ Ioo s₀ (H.time i.succ), 1 ≤ ell s) ∧
        Filter.Tendsto ell (𝓝[<] (H.time i.succ)) (𝓝 1) ∧
        ∀ c, ∀ s ∈ Ioo s₀ (H.time i.succ), ∀ x y : (G.Parent c).Carrier,
          riemannianEDistOf ((H.stage i.succ).componentMetric (H.event i).outputMetric c)
            (f c x) (f c y) ≤ ENNReal.ofReal (ell s) *
            riemannianEDistOf ((H.stage i.castSucc).componentMetric
              ((H.event i).incoming.flow.base.metric s) (G.transition.childParent c)) x y :=
  G.rfs_child_comparison_of_local_length_comparison Kc hdegree
    (G.localLengthComparison_of_terminal_comparisons Kc hs₀ hcollapse hconv hell htend)

end GeometricCutoffRecord

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/CollapseDegreeFrontierReduction.lean ======
