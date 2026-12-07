-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Metric/LoopDistanceContinuity.lean, DifferentialGeometry/Geometry/Measure/Area/LeastAreaComponent.lean, DifferentialGeometry/Topology/LoopSpace/RegularContractible.lean, DifferentialGeometry/Geometry/Measure/Area/RegularLeastArea.lean, DifferentialGeometry/Geometry/Measure/Area/LeastAreaContinuity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/AreaBridge.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/AreaTransport.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Metric.LoopDistance
import Submission.DG.Geometry.Measure.Area.LeastAreaAnnulus
import Submission.DG.Geometry.Measure.Area.SpanningComponent
import Submission.DG.Topology.LoopSpace.Regular
import Submission.DG.Topology.LoopSpace.RegularDerivativeBounds
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.LeastArea
import Submission.DG.Geometry.Metric.ScalarCurveComparison
import Submission.DG.Geometry.Measure.Area.EuclideanDisk
import Submission.DG.Geometry.Metric.InfinitesimalDistance
import Submission.DG.Geometry.Measure.Area.LeastArea
import Submission.DG.Geometry.Metric.NeighborhoodRetraction
import Submission.DG.Geometry.Metric.PullbackCompleteness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Metric/LoopDistanceContinuity.lean ======
section




noncomputable section

open Bundle Manifold Set DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal Uniformity

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M] [PreconnectedSpace M]

omit [T3Space M] [PreconnectedSpace M] in
theorem riemannianLoopDistance_self (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M) :
    riemannianLoopDistance g γ γ = 0 := by
  simp [riemannianLoopDistance, riemannianEDistOf_self]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem continuous_riemannianLoopDistance {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {Γ Δ : X → freeLoop M}
    (hΓ : Continuous Γ) (hΔ : Continuous Δ) :
    Continuous (fun x => (riemannianLoopDistance g (Γ x) (Δ x) : ℝ)) := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  let : MetricSpace M := EMetricSpace.toMetricSpace DifferentialGeometry.Analysis.edist_ne_top_of_preconnected
  have hd (γ₀ γ₁ : freeLoop M) : (riemannianLoopDistance g γ₀ γ₁ : ℝ) = dist γ₀ γ₁ := by
    rw [riemannianLoopDistance_eq_iSup]
    change (⨆ θ, (edist (γ₀ θ) (γ₁ θ)).toReal) = dist γ₀ γ₁
    simpa only [edist_dist, ENNReal.toReal_ofReal dist_nonneg] using!
      (ContinuousMap.dist_eq_iSup (f := γ₀) (g := γ₁)).symm
  exact (hΓ.dist hΔ).congr (fun x => (hd (Γ x) (Δ x)).symm)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
omit [PreconnectedSpace M] in
theorem eventually_forall_riemannianEDist_lt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ₀ : freeLoop M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∀ᶠ γ : freeLoop M in 𝓝 γ₀, ∀ θ : loopCircle, riemannianEDistOf g (γ θ) (γ₀ θ) < ε := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace 𝓘(ℝ, E) : M → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩⟩
  let metricM : EMetricSpace M := .ofRiemannianMetric 𝓘(ℝ, E) M
  have hed : ∀ x y : M, edist x y = riemannianEDistOf g x y := fun _ _ => rfl
  have hV : {p : M × M | edist p.1 p.2 < ε} ∈ uniformity M :=
    (mem_uniformity_edist).mpr ⟨ε, hε, fun {_ _} h => h⟩
  have hE : {fg : freeLoop M × freeLoop M |
      ∀ x ∈ (univ : Set loopCircle),
        (fg.1 x, fg.2 x) ∈ {p : M × M | edist p.1 p.2 < ε}} ∈
      uniformity (freeLoop M) := by
    rw [ContinuousMap.mem_compactConvergence_entourage_iff]
    exact ⟨univ, {p : M × M | edist p.1 p.2 < ε}, isCompact_univ, hV, subset_rfl⟩
  filter_upwards [UniformSpace.ball_mem_nhds γ₀ hE] with γ hγ θ
  have h : riemannianEDistOf g (γ₀ θ) (γ θ) < ε := by
    simpa only [hed, Prod.fst_swap, Prod.snd_swap] using hγ θ (mem_univ θ)
  rwa [riemannianEDistOf_comm] at h

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Metric/LoopDistanceContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/LeastAreaComponent.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem riemannianCurveSpeed_subtypeVal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : TopologicalSpace.Opens M) (γ : ℝ → U) (t : ℝ) :
    riemannianCurveSpeed g (fun s => (γ s : M)) t =
      riemannianCurveSpeed (g.restrictOpen U) γ t := by
  unfold riemannianCurveSpeed
  rw [DifferentialGeometry.mfderiv_subtypeVal_comp (U := U) γ t,
    SmoothRiemannianMetric.restrictOpen_inner]
  rfl

theorem riemannianCurveELength_subtypeVal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : TopologicalSpace.Opens M) (γ : ℝ → U) (a b : ℝ) :
    riemannianCurveELength g (fun t => (γ t : M)) a b =
      riemannianCurveELength (g.restrictOpen U) γ a b := by
  unfold riemannianCurveELength
  apply lintegral_congr
  intro t
  rw [riemannianCurveSpeed_subtypeVal g U γ t]

theorem riemannianCurveLength_subtypeVal (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : TopologicalSpace.Opens M) (γ : ℝ → U) (a b : ℝ) :
    riemannianCurveLength g (fun t => (γ t : M)) a b =
      riemannianCurveLength (g.restrictOpen U) γ a b := by
  unfold riemannianCurveLength
  rw [riemannianCurveELength_subtypeVal g U γ a b]

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem nullhomotopic_subtype_mk (U : TopologicalSpace.Opens M)
    (hU : IsClosed (U : Set M)) {γ : freeLoop M} (hsub : ∀ θ, γ θ ∈ U)
    (hγ : γ.Nullhomotopic) :
    (⟨fun θ => ⟨γ θ, hsub θ⟩, γ.continuous.subtype_mk _⟩ : freeLoop ↥U).Nullhomotopic := by
  obtain ⟨q, ⟨H⟩⟩ := hγ
  have hcl : IsClopen (U : Set M) := ⟨hU, U.isOpen⟩
  have hcomp : connectedComponent (γ 0) ⊆ (U : Set M) :=
    hcl.connectedComponent_subset (hsub 0)
  have h0 : H.toContinuousMap (0, 0) = γ 0 := H.apply_zero 0
  have hHU : ∀ p : unitInterval × loopCircle, H.toContinuousMap p ∈ U := fun p =>
    hcomp (map_mem_connectedComponent H.toContinuousMap (0, 0) (γ 0)
      (by rw [h0]; exact mem_connectedComponent) p)
  have hq : q ∈ U := by
    have h1 : H.toContinuousMap (1, 0) = q := H.apply_one 0
    have := hHU (1, 0)
    rwa [h1] at this
  exact ⟨⟨q, hq⟩, ⟨ContinuousMap.Homotopy.mk
    ⟨fun p => ⟨H.toContinuousMap p, hHU p⟩, H.continuous.subtype_mk _⟩
    (fun θ => Subtype.ext (H.apply_zero θ)) (fun θ => Subtype.ext (H.apply_one θ))⟩⟩

omit [FiniteDimensional ℝ E] [T2Space M] in
theorem spanningDiskCompetitors_mapsTo_of_isClosed
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : TopologicalSpace.Opens M}
    (hU : IsClosed (U : Set M)) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : u ∈ spanningDiskCompetitors g γ) (hsub : ∀ θ, γ θ ∈ U) :
    ∀ z, u z ∈ U := by
  obtain ⟨htrace, _⟩ := hu
  have hcl : IsClopen (U : Set M) := ⟨hU, U.isOpen⟩
  have hcomp : connectedComponent (γ 0) ⊆ (U : Set M) :=
    hcl.connectedComponent_subset (hsub 0)
  intro z
  refine hcomp (map_mem_connectedComponent u (diskBoundary 0) (γ 0) ?_ z)
  have h := congrArg (fun η : freeLoop M => η 0) htrace
  change u (diskBoundary 0) = γ 0 at h
  rw [h]
  exact mem_connectedComponent

def lipschitzContractibleLoopInOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : TopologicalSpace.Opens M) (hU : IsClosed (U : Set M)) (γ : freeLoop M)
    (hγ : γ.Nullhomotopic) (hsub : ∀ θ, γ θ ∈ U) {L : ℝ≥0}
    (hLip : ∀ s t : loopCircle, riemannianEDistOf g (γ s) (γ t) ≤ (L : ℝ≥0∞) * edist s t) :
    lipschitzContractibleLoop (g.restrictOpen U) :=
  ⟨⟨⟨fun θ => ⟨γ θ, hsub θ⟩, γ.continuous.subtype_mk _⟩,
      nullhomotopic_subtype_mk (M := M) U hU hsub hγ⟩, L, fun s t => by
    rw [riemannianEDistOf_restrictOpen_of_isClosed g U hU]
    exact hLip s t⟩

@[simp] theorem lipschitzContractibleLoopInOpen_coe
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (U : TopologicalSpace.Opens M)
    (hU : IsClosed (U : Set M)) (γ : freeLoop M) (hγ : γ.Nullhomotopic)
    (hsub : ∀ θ, γ θ ∈ U) {L : ℝ≥0}
    (hLip : ∀ s t : loopCircle, riemannianEDistOf g (γ s) (γ t) ≤ (L : ℝ≥0∞) * edist s t)
    (θ : loopCircle) :
    ((lipschitzContractibleLoopInOpen g U hU γ hγ hsub hLip).val.val θ : M) = γ θ := rfl

theorem riemannianLoopDistance_restrictOpen (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {U : TopologicalSpace.Opens M} (hU : IsClosed (U : Set M)) (γ γ₀ : freeLoop ↥U) :
    riemannianLoopDistance (g.restrictOpen U) γ γ₀ =
      riemannianLoopDistance g
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp γ)
        ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp γ₀) := by
  unfold riemannianLoopDistance
  congr 1
  apply iSup_congr
  intro θ
  exact riemannianEDistOf_restrictOpen_of_isClosed g U hU (γ θ) (γ₀ θ)

theorem leastSpanningArea_eq_restrictOpen_of_isClosed [CompactSpace M] [T3Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : TopologicalSpace.Opens M}
    (hU : IsClosed (U : Set M)) [ConnectedSpace ↥U] [CompactSpace ↥U]
    (γ : freeLoop M) (hγ : γ.Nullhomotopic) (hsub : ∀ θ, γ θ ∈ U) {L : ℝ≥0}
    (hLip : ∀ s t : loopCircle, riemannianEDistOf g (γ s) (γ t) ≤ (L : ℝ≥0∞) * edist s t) :
    leastSpanningArea g ⟨⟨γ, hγ⟩, L, hLip⟩ =
      leastSpanningArea (g.restrictOpen U)
        (lipschitzContractibleLoopInOpen g U hU γ hγ hsub hLip) := by
  set γU := lipschitzContractibleLoopInOpen g U hU γ hγ hsub hLip with hγU
  have hcoe : ∀ θ : loopCircle, ((γU.val.val θ : ↥U) : M) = γ θ :=
    fun θ => lipschitzContractibleLoopInOpen_coe g U hU γ hγ hsub hLip θ
  apply le_antisymm
  · refine le_csInf ((spanningDiskCompetitors_nonempty (g.restrictOpen U)
      γU.property.choose_spec γU.val.property).image _) ?_
    rintro a ⟨v, hv, rfl⟩
    have hloop : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp γU.val.val = γ := by
      ext θ
      exact hcoe θ
    have hvM : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp v ∈
        spanningDiskCompetitors g γ := by
      have h := spanningDiskCompetitor_open_inclusion g U hv
      rwa [hloop] at h
    have hle := leastSpanningArea_le_competitor g ⟨⟨γ, hγ⟩, L, hLip⟩ hvM
    have harea : riemannianDiskArea g
        ⇑((⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp v) =
        riemannianDiskArea (g.restrictOpen U) v := by
      rw [riemannianDiskArea_restrictOpen g U v]
      congr 1
    change leastSpanningArea g ⟨⟨γ, hγ⟩, L, hLip⟩ ≤ riemannianDiskArea (g.restrictOpen U) v
    rw [← harea]
    exact hle
  · refine le_csInf ((spanningDiskCompetitors_nonempty_of_compact g hLip hγ).image _) ?_
    rintro a ⟨u, hu, rfl⟩
    obtain ⟨htrace, L', hL'⟩ := hu
    have him : ∀ z, u z ∈ U :=
      spanningDiskCompetitors_mapsTo_of_isClosed g hU ⟨htrace, L', hL'⟩ hsub
    let v : C(closedDisk, ↥U) := ⟨fun z => ⟨u z, him z⟩, u.continuous.subtype_mk _⟩
    have hv : v ∈ spanningDiskCompetitors (g.restrictOpen U) γU.val.val := by
      refine ⟨?_, L', ?_⟩
      · ext θ
        rw [hcoe θ]
        exact congrArg (fun η : freeLoop M => η θ) htrace
      · intro z w
        rw [riemannianEDistOf_restrictOpen_of_isClosed g U hU]
        exact hL' z w
    have hle := leastSpanningArea_le_competitor (g.restrictOpen U) γU hv
    have harea : riemannianDiskArea g ⇑u = riemannianDiskArea (g.restrictOpen U) v := by
      have hcomp : (Subtype.val ∘ ⇑v : closedDisk → M) = u := by
        funext z
        rfl
      rw [← hcomp, riemannianDiskArea_restrictOpen g U v]
    change leastSpanningArea (g.restrictOpen U) γU ≤ riemannianDiskArea g ⇑u
    rw [harea]
    exact hle

theorem exists_leastSpanningArea_annulus_bound_of_image_subset
    [CompactSpace M] [T3Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {U : TopologicalSpace.Opens M}
    (hU : IsClosed (U : Set M)) [ConnectedSpace ↥U] [CompactSpace ↥U] :
    ∃ ρ C : ℝ≥0, 0 < ρ ∧ 0 < C ∧
      ∀ (γ₀ γ₁ : lipschitzContractibleLoop g) (hsub₀ : ∀ θ, γ₀.val.val θ ∈ U)
        (hsub₁ : ∀ θ, γ₁.val.val θ ∈ U),
      riemannianLoopDistance (g.restrictOpen U)
          (lipschitzContractibleLoopInOpen g U hU γ₀.val.val γ₀.val.property hsub₀
            γ₀.property.choose_spec).val.val
          (lipschitzContractibleLoopInOpen g U hU γ₁.val.val γ₁.val.property hsub₁
            γ₁.property.choose_spec).val.val < ρ →
      |leastSpanningArea g γ₀ - leastSpanningArea g γ₁| ≤
        C * riemannianLoopDistance g γ₀.val.val γ₁.val.val *
          (riemannianCurveLength g (fun t => γ₀.val.val (t : loopCircle)) 0 1 +
            riemannianCurveLength g (fun t => γ₁.val.val (t : loopCircle)) 0 1) := by
  obtain ⟨ρ, C, hρ, hC, hann⟩ := exists_leastSpanningArea_annulus_bound (g.restrictOpen U)
  refine ⟨ρ, C, hρ, hC, ?_⟩
  intro γ₀ γ₁ hsub₀ hsub₁ hnearU
  set γ₀U := lipschitzContractibleLoopInOpen g U hU γ₀.val.val γ₀.val.property hsub₀
    γ₀.property.choose_spec with hγ₀U
  set γ₁U := lipschitzContractibleLoopInOpen g U hU γ₁.val.val γ₁.val.property hsub₁
    γ₁.property.choose_spec with hγ₁U
  have l₀ : ∀ θ : loopCircle, ((γ₀U.val.val θ : ↥U) : M) = γ₀.val.val θ := by
    intro θ
    rw [hγ₀U]
    exact lipschitzContractibleLoopInOpen_coe g U hU γ₀.val.val γ₀.val.property hsub₀
      γ₀.property.choose_spec θ
  have l₁ : ∀ θ : loopCircle, ((γ₁U.val.val θ : ↥U) : M) = γ₁.val.val θ := by
    intro θ
    rw [hγ₁U]
    exact lipschitzContractibleLoopInOpen_coe g U hU γ₁.val.val γ₁.val.property hsub₁
      γ₁.property.choose_spec θ
  have hL₀ : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp γ₀U.val.val = γ₀.val.val := by
    ext θ
    exact l₀ θ
  have hL₁ : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp γ₁U.val.val = γ₁.val.val := by
    ext θ
    exact l₁ θ
  have hγ₀ : γ₀ = ⟨⟨γ₀.val.val, γ₀.val.property⟩, γ₀.property.choose,
      γ₀.property.choose_spec⟩ := Subtype.ext rfl
  have hA₀ : leastSpanningArea g γ₀ = leastSpanningArea (g.restrictOpen U) γ₀U := by
    rw [hγ₀, hγ₀U]
    exact leastSpanningArea_eq_restrictOpen_of_isClosed g hU γ₀.val.val γ₀.val.property
      hsub₀ γ₀.property.choose_spec
  have hγ₁ : γ₁ = ⟨⟨γ₁.val.val, γ₁.val.property⟩, γ₁.property.choose,
      γ₁.property.choose_spec⟩ := Subtype.ext rfl
  have hA₁ : leastSpanningArea g γ₁ = leastSpanningArea (g.restrictOpen U) γ₁U := by
    rw [hγ₁, hγ₁U]
    exact leastSpanningArea_eq_restrictOpen_of_isClosed g hU γ₁.val.val γ₁.val.property
      hsub₁ γ₁.property.choose_spec
  have hlen₀ : riemannianCurveLength (g.restrictOpen U)
      (fun t : ℝ => γ₀U.val.val (t : loopCircle)) 0 1 =
      riemannianCurveLength g (fun t : ℝ => γ₀.val.val (t : loopCircle)) 0 1 := by
    rw [← riemannianCurveLength_subtypeVal g U (fun t : ℝ => γ₀U.val.val (t : loopCircle)) 0 1]
    exact congrArg (fun f : ℝ → M => riemannianCurveLength g f 0 1)
      (funext fun t => l₀ (t : loopCircle))
  have hlen₁ : riemannianCurveLength (g.restrictOpen U)
      (fun t : ℝ => γ₁U.val.val (t : loopCircle)) 0 1 =
      riemannianCurveLength g (fun t : ℝ => γ₁.val.val (t : loopCircle)) 0 1 := by
    rw [← riemannianCurveLength_subtypeVal g U (fun t : ℝ => γ₁U.val.val (t : loopCircle)) 0 1]
    exact congrArg (fun f : ℝ → M => riemannianCurveLength g f 0 1)
      (funext fun t => l₁ (t : loopCircle))
  have h := hann γ₀U γ₁U hnearU
  rw [hA₀, hA₁, ← hlen₀, ← hlen₁, ← hL₀, ← hL₁, ← riemannianLoopDistance_restrictOpen g hU]
  exact h

omit [T2Space M] in
theorem leastSpanningArea_nonneg_of_nullhomotopic [CompactSpace M] [T3Space M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : lipschitzContractibleLoop g) :
    0 ≤ leastSpanningArea g γ := by
  obtain ⟨L, hL⟩ := γ.property
  refine le_csInf ((spanningDiskCompetitors_nonempty_of_compact g hL γ.val.property).image _) ?_
  rintro _ ⟨u, _, rfl⟩
  exact riemannianDiskArea_nonneg g u

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/LeastAreaComponent.lean ======

-- ====== begin DifferentialGeometry/Topology/LoopSpace/RegularContractible.lean ======
section




noncomputable section

open Function ContinuousMap Manifold
open scoped Topology ContDiff

namespace DifferentialGeometry.Topology


abbrev regularContractibleLoop (E M : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace M] [ChartedSpace E M] :=
  {γ : regularLoop E M // γ.val.Nullhomotopic}

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M]


@[instance_reducible] def regularContractibleLoopTopology (e : M → F)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 e) : TopologicalSpace (regularContractibleLoop E M) :=
  TopologicalSpace.induced Subtype.val (regularLoopTopology e he)


def regularContractibleLoopInclusion (γ : regularContractibleLoop E M) : contractibleLoop M :=
  ⟨γ.val.val, γ.property⟩



theorem continuous_regularContractibleLoopInclusion (e : M → F)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 e) (hemb : _root_.Topology.IsEmbedding e) :
    Continuous[regularContractibleLoopTopology e he, inferInstance]
      (regularContractibleLoopInclusion (E := E) (M := M)) := by
  let : TopologicalSpace (regularLoop E M) := regularLoopTopology e he
  let : TopologicalSpace (regularContractibleLoop E M) := regularContractibleLoopTopology e he
  have hval : Continuous (fun γ : regularContractibleLoop E M => γ.val) := continuous_induced_dom
  exact ((continuous_regularLoop_inclusion e he hemb).comp hval).subtype_mk _



theorem continuous_regularContractibleLoop_iff {K : Type*} [TopologicalSpace K]
    (e : M → F) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 e)
    (Γ : K → regularContractibleLoop E M) :
    Continuous[inferInstance, regularContractibleLoopTopology e he] Γ ↔
      Continuous[inferInstance, regularLoopTopology e he] (fun k => (Γ k).val) :=
  continuous_induced_rng


def regularContractibleLoopConst (q : M) : regularContractibleLoop E M :=
  ⟨⟨.const loopCircle q, contMDiff_const⟩, nullhomotopic_of_constant q⟩


theorem continuous_regularContractibleLoopConst (e : M → F)
    (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) 1 e) :
    Continuous[inferInstance, regularContractibleLoopTopology e he]
      (regularContractibleLoopConst (E := E) (M := M)) := by
  apply (continuous_regularContractibleLoop_iff e he _).mpr
  apply (continuous_regularLoop_iff e he _).mpr
  constructor
  · exact he.continuous.comp continuous_fst
  · simp only [regularContractibleLoopConst, ContinuousMap.const_apply, deriv_const]
    exact continuous_const

end DifferentialGeometry.Topology
end
end
-- ====== end DifferentialGeometry/Topology/LoopSpace/RegularContractible.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/RegularLeastArea.lean ======
section




noncomputable section

open Manifold DifferentialGeometry
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [Nonempty M]



def regularContractibleToLipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : regularContractibleLoop E M) : lipschitzContractibleLoop g :=
  ⟨regularContractibleLoopInclusion γ, regularLoop_riemannian_lipschitz g γ.val⟩



def regularLeastArea (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : regularContractibleLoop E M) : ℝ :=
  leastSpanningArea g (regularContractibleToLipschitz g γ)

theorem regularLeastArea_nonneg
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : regularContractibleLoop E M) :
    0 ≤ regularLeastArea g γ :=
  leastSpanningArea_nonneg_of_nullhomotopic g (regularContractibleToLipschitz g γ)

theorem regularLeastArea_constant [PreconnectedSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M) :
    regularLeastArea g (regularContractibleLoopConst q) = 0 := by
  have heq : regularContractibleToLipschitz g (regularContractibleLoopConst q) =
      constantLipschitzContractibleLoop g q := by
    apply Subtype.ext
    apply Subtype.ext
    rfl
  rw [regularLeastArea, heq, leastSpanningArea_constant]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/RegularLeastArea.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/LeastAreaContinuity.lean ======
section









noncomputable section

open Set Function ContinuousMap Manifold DifferentialGeometry Filter
open DifferentialGeometry.Topology
open scoped Topology ContDiff Manifold ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [CompactSpace M] [T3Space M] [Nonempty M]



theorem continuous_regularLeastArea (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (e : M → F) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p)) :
    Continuous[regularContractibleLoopTopology e (he.of_le (by exact_mod_cast le_top)), inferInstance]
      (regularLeastArea g) := by
  let he₁ := he.of_le (show (1 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) by exact_mod_cast le_top)
  let : TopologicalSpace (regularLoop E M) := regularLoopTopology e he₁
  let : TopologicalSpace (regularContractibleLoop E M) := regularContractibleLoopTopology e he₁
  have hval : Continuous (fun γ : regularContractibleLoop E M => γ.val) := continuous_induced_dom
  have hjet : Continuous (fun γ : regularContractibleLoop E M => regularLoopJet e he₁ γ.val) :=
    continuous_induced_rng.mp hval
  have hΓ : Continuous (fun γ : regularContractibleLoop E M => γ.val.val) :=
    (continuous_regularLoop_inclusion e he₁ hemb).comp hval
  obtain ⟨Cr, hCr⟩ := exists_regular_loop_lipschitz_factor g e he hemb hi
  let B : regularContractibleLoop E M → ℝ := fun γ =>
    (Cr : ℝ) * ‖regularLoopDerivative e he₁ γ.val‖
  have hB : Continuous B := continuous_const.mul hjet.snd.norm
  have hlength (γ : regularContractibleLoop E M) :
      riemannianCurveLength g (fun t : ℝ => γ.val.val (t : loopCircle)) 0 1 ≤ B γ := by
    simpa only [B, NNReal.coe_mul, coe_nnnorm] using
      loop_arclength_le_of_riemannian_lipschitz g (hCr γ.val)
  apply continuous_iff_continuousAt.mpr
  intro γ₀
  set U : TopologicalSpace.Opens M := loopComponentOpen E γ₀.val.val with hUdef
  have hUclosed : IsClosed (U : Set M) := isClosed_loopComponent γ₀.val.val
  have hUconn : ConnectedSpace ↥U := loopComponentOpen_connectedSpace E γ₀.val.val
  have hUcomp : CompactSpace ↥U := loopComponentOpen_compactSpace E γ₀.val.val
  obtain ⟨ρ, C, hρ, hC, hann⟩ :=
    exists_leastSpanningArea_annulus_bound_of_image_subset (U := U) g hUclosed
  have hmem : ∀ θ : loopCircle, γ₀.val.val θ ∈ U := fun θ => loop_mem_component γ₀.val.val θ
  have hopen : IsOpen {f : C(loopCircle, M) | MapsTo f univ (U : Set M)} :=
    ContinuousMap.isOpen_setOfPred_mapsTo isCompact_univ U.isOpen
  have hnbhd : ∀ᶠ γ : regularContractibleLoop E M in 𝓝 γ₀,
      ∀ θ : loopCircle, γ.val.val θ ∈ U :=
    (hΓ.continuousAt.eventually (hopen.mem_nhds fun θ _ => hmem θ)).mono
      fun γ hγ θ => Set.mapsTo_univ_iff.mp hγ θ
  have hdt : Tendsto (fun γ : regularContractibleLoop E M =>
      (riemannianLoopDistance g γ.val.val γ₀.val.val : ℝ)) (𝓝 γ₀) (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro δ hδ
    have hε : 0 < (Real.toNNReal (δ / 2) : ℝ≥0∞) := by
      rw [ENNReal.coe_pos]
      exact Real.toNNReal_pos.mpr (by linarith)
    filter_upwards [hΓ.continuousAt.eventually
      (eventually_forall_riemannianEDist_lt g γ₀.val.val hε)] with γ hγ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity : (0 : ℝ) ≤ _)]
    have hsup : (⨆ θ : loopCircle, riemannianEDistOf g (γ.val.val θ) (γ₀.val.val θ)) ≤
        (Real.toNNReal (δ / 2) : ℝ≥0∞) := iSup_le fun θ => (hγ θ).le
    have h1 : riemannianLoopDistance g γ.val.val γ₀.val.val ≤ Real.toNNReal (δ / 2) := by
      rw [riemannianLoopDistance]
      exact ENNReal.toNNReal_mono ENNReal.coe_ne_top hsup
    have h3 : (riemannianLoopDistance g γ.val.val γ₀.val.val : ℝ) ≤ δ / 2 :=
      (NNReal.coe_le_coe.mpr h1).trans_eq (Real.coe_toNNReal _ (by linarith))
    linarith
  have hsmallR : ∀ᶠ γ : regularContractibleLoop E M in 𝓝 γ₀,
      (riemannianLoopDistance g γ.val.val γ₀.val.val : ℝ) < (ρ : ℝ) :=
    hdt.eventually_lt_const (by exact_mod_cast hρ : (0 : ℝ) < (ρ : ℝ))
  have hsmall : ∀ᶠ γ : regularContractibleLoop E M in 𝓝 γ₀,
      riemannianLoopDistance g γ.val.val γ₀.val.val < ρ :=
    hsmallR.mono fun _ h => by exact_mod_cast h
  have hBt : Tendsto (fun γ : regularContractibleLoop E M =>
      (C : ℝ) * (riemannianLoopDistance g γ.val.val γ₀.val.val : ℝ) * (B γ + B γ₀))
      (𝓝 γ₀) (𝓝 0) := by
    simpa only [mul_zero, zero_mul, Pi.add_apply] using!
      (tendsto_const_nhds.mul hdt).mul
        ((hB.continuousAt (x := γ₀)).add tendsto_const_nhds)
  apply tendsto_iff_dist_tendsto_zero.mpr
  apply squeeze_zero' (Eventually.of_forall (fun _ => dist_nonneg)) _ hBt
  filter_upwards [hsmall, hnbhd] with γ hnear hsub
  let γU := lipschitzContractibleLoopInOpen g U hUclosed γ.val.val γ.property hsub
    (regularLoop_riemannian_lipschitz g γ.val).choose_spec
  let γ₀U := lipschitzContractibleLoopInOpen g U hUclosed γ₀.val.val γ₀.property hmem
    (regularLoop_riemannian_lipschitz g γ₀.val).choose_spec
  have hlift : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp γU.val.val = γ.val.val := by
    ext θ
    exact lipschitzContractibleLoopInOpen_coe g U hUclosed γ.val.val γ.property hsub
      (regularLoop_riemannian_lipschitz g γ.val).choose_spec θ
  have hlift₀ : (⟨Subtype.val, continuous_subtype_val⟩ : C(↥U, M)).comp γ₀U.val.val = γ₀.val.val := by
    ext θ
    exact lipschitzContractibleLoopInOpen_coe g U hUclosed γ₀.val.val γ₀.property hmem
      (regularLoop_riemannian_lipschitz g γ₀.val).choose_spec θ
  have hnearU : riemannianLoopDistance (g.restrictOpen U) γU.val.val γ₀U.val.val < ρ := by
    rw [riemannianLoopDistance_restrictOpen g hUclosed, hlift, hlift₀]
    exact hnear
  have ha := hann (regularContractibleToLipschitz g γ) (regularContractibleToLipschitz g γ₀)
    hsub hmem hnearU
  rw [Real.dist_eq]
  refine ha.trans ?_
  exact mul_le_mul_of_nonneg_left (add_le_add (hlength γ) (hlength γ₀))
    (mul_nonneg C.coe_nonneg NNReal.zero_le_coe)


end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/LeastAreaContinuity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/AreaBridge.lean ======
section


noncomputable section
open Bundle Manifold Set MeasureTheory Topology
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem parametricJacobian_eq_riemannianAreaDensity (g : SmoothRiemannianMetric I Q)
    (U : ℂ → Q) (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    parametricJacobian g U (Metric.closedBall (0 : ℂ) 1) z =
      Geometry.riemannianAreaDensity g U z := by
  have hs : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  by_cases hd : MDifferentiableAt 𝓘(ℝ, ℂ) I U z
  · have hw : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) z :=
      hd.mdifferentiableWithinAt
    rw [parametricJacobian, ite_eq_left hw, mfderivWithin_of_mem_nhds (f := U) hs]
    have h0 : diskBasis (0 : Fin 2) = (1 : ℂ) := by simp [diskBasis]
    have h1 : diskBasis (1 : Fin 2) = Complex.I := by simp [diskBasis]
    refine congrArg Real.sqrt ?_
    rw [show (fun i j : Fin 2 => (g.inner (U z)) (mfderiv 𝓘(ℝ, ℂ) I U z (diskBasis i))
        (mfderiv 𝓘(ℝ, ℂ) I U z (diskBasis j))) = Matrix.of (fun i j : Fin 2 =>
          (g.inner (U z)) (mfderiv 𝓘(ℝ, ℂ) I U z (diskBasis i))
            (mfderiv 𝓘(ℝ, ℂ) I U z (diskBasis j))) from rfl, Matrix.det_fin_two]
    simp only [Matrix.of_apply]
    rw [h0, h1]
    rw [g.symm (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ))]
    ring
  · have hw : ¬ MDifferentiableWithinAt 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) z :=
      fun h => hd (h.mdifferentiableAt hs)
    rw [parametricJacobian, ite_eq_right hw,
      Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt g hd]

theorem diskArea_eq_riemannianDiskArea (g : SmoothRiemannianMetric I Q) (u : Disk → Q) :
    diskArea g u = Geometry.riemannianDiskArea g u := by
  simp only [diskArea, diskJacobian, Geometry.riemannianDiskArea, Geometry.riemannianArea]
  refine integral_congr_ae ?_
  filter_upwards [Geometry.ae_disk_interior] with z hz
  refine (parametricJacobian_congr_on (s := Metric.closedBall (0 : ℂ) 1) g ?_
    (Metric.ball_subset_closedBall hz)).trans
    (parametricJacobian_eq_riemannianAreaDensity g (Geometry.diskExtension u) z hz)
  intro w hw
  simp only [diskExtension, dite_eq_left hw, Geometry.diskExtension, Function.comp_apply]
  rw [Geometry.diskRetraction_coe ⟨w, hw⟩]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem parametricJacobian_eq_zero_of_subsingleton_model (I : ModelWithCorners ℝ E H)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [Subsingleton E]
    (g : SmoothRiemannianMetric I Q) (U : ℂ → Q) (s : Set ℂ) (z : ℂ) :
    parametricJacobian g U s z = 0 := by
  let : Subsingleton (TangentSpace I (U z)) := ‹Subsingleton E›
  have hzero : mfderivWithin 𝓘(ℝ, ℂ) I U s z = 0 := by
    ext v
    exact Subsingleton.elim _ _
  unfold parametricJacobian
  split_ifs with hd
  · rw [hzero]
    simp [Matrix.det_fin_two]
  · rfl

theorem eventuallyEq_const_of_subsingleton_model (I : ModelWithCorners ℝ E H)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q] [Subsingleton E]
    {X : Type*} [TopologicalSpace X] {u : X → Q} {x : X} (hu : ContinuousAt u x) :
    u =ᶠ[𝓝 x] (fun _ => u x) := by
  let _ : Subsingleton H := subsingleton_of_subsingleton_model I ‹Subsingleton E›
  filter_upwards [hu ((chartAt H (u x)).open_source.mem_nhds (mem_chart_source H (u x)))]
    with y hy
  exact (chartAt H (u x)).injOn hy (mem_chart_source H (u x)) (Subsingleton.elim _ _)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
set_option backward.isDefEq.respectTransparency false in
theorem parametricJacobian_eq_zero_of_eventuallyEq_const (I : ModelWithCorners ℝ E H)
    (Q : Type*) [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    (g : SmoothRiemannianMetric I Q)
    (U : ℂ → Q) {s : Set ℂ} {z : ℂ} (hs : s ∈ 𝓝 z)
    (hU : U =ᶠ[𝓝 z] fun _ => U z) : parametricJacobian g U s z = 0 := by
  have hd : MDifferentiableAt 𝓘(ℝ, ℂ) I U z :=
    hU.mdifferentiableAt_iff.mpr mdifferentiableAt_const
  have hderiv : mfderivWithin 𝓘(ℝ, ℂ) I U s z = 0 := by
    rw [mfderivWithin_of_mem_nhds (f := U) hs, hU.mfderiv_eq]
    simp
  unfold parametricJacobian
  rw [ite_eq_left hd.mdifferentiableWithinAt, hderiv]
  simp [Matrix.det_fin_two]



end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/AreaBridge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/AreaTransport.lean ======
section


noncomputable section
open Bundle Manifold Set MeasureTheory Topology ContinuousMap Function
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem diskBoundary_eq_topologicalDiskBoundary (θ : Surgery.Topology.Circle) :
    (DifferentialGeometry.Topology.diskBoundary θ : Disk) = diskBoundary θ := rfl

omit [FiniteDimensional ℝ E] in
theorem diskTrace_eq_iff (u : C(Disk, Q)) (γ : ContinuousFreeLoop Q) :
    DifferentialGeometry.Topology.diskTrace u = γ ↔
      ∀ θ : Surgery.Topology.Circle, u (diskBoundary θ) = γ θ := by
  constructor
  · intro h θ
    exact congrFun (congrArg DFunLike.coe h) θ
  · intro h
    exact ContinuousMap.ext h

omit [FiniteDimensional ℝ E] in
theorem mem_spanningDiskCompetitors_iff (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (u : C(Disk, Q)) :
    u ∈ Geometry.spanningDiskCompetitors g γ ↔
      (∀ θ : Surgery.Topology.Circle, u (diskBoundary θ) = γ θ) ∧
        ∃ L : ℝ≥0, ∀ z w : Disk,
          riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w := by
  rw [Geometry.spanningDiskCompetitors, Set.mem_ofPred_eq, diskTrace_eq_iff]

omit [FiniteDimensional ℝ E] in
def toLipschitzContractible (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    Geometry.lipschitzContractibleLoop g :=
  ⟨⟨γ, hctr⟩, hlip⟩

omit [FiniteDimensional ℝ E] in
theorem competitorAreas_eq_spanningDiskAreas (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    competitorAreas g γ = Geometry.spanningDiskAreas g (toLipschitzContractible g γ hctr hlip) := by
  ext a
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨u.1.map, ?_, (diskArea_eq_riemannianDiskArea g u.1.map).symm⟩
    rw [mem_spanningDiskCompetitors_iff]
    exact ⟨u.2, u.1.isLipschitz⟩
  · rintro ⟨u, hu, rfl⟩
    rw [mem_spanningDiskCompetitors_iff] at hu
    exact ⟨⟨⟨u, hu.2⟩, hu.1⟩, diskArea_eq_riemannianDiskArea g u⟩

omit [FiniteDimensional ℝ E] in
theorem leastArea_eq_leastSpanningArea (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ) :
    leastArea g γ hctr hlip =
      Geometry.leastSpanningArea g (toLipschitzContractible g γ hctr hlip) := by
  rw [leastArea, Geometry.leastSpanningArea,
    competitorAreas_eq_spanningDiskAreas g γ hctr hlip]

section Transport

variable [CompactSpace Q] [T3Space Q] [ConnectedSpace Q]

theorem rfs_weak_boundary_trace_riemannian (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (ψ : C(Surgery.Topology.Circle, Surgery.Topology.Circle))
    (hψ : IsWeaklyMonotoneCircleMap ψ)
    (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ)
    (hctr' : IsContractibleLoop (γ.comp ψ)) (hlip' : IsLipschitzLoop g (γ.comp ψ)) :
    leastArea g (γ.comp ψ) hctr' hlip' = leastArea g γ hctr hlip := by
  obtain ⟨φ, hc, hm, hp, hlift⟩ := hψ
  have hmain := Geometry.leastSpanningArea_comp_weak_boundary g
    (toLipschitzContractible g γ hctr hlip)
    (toLipschitzContractible g (γ.comp ψ) hctr' hlip')
    ψ (f := φ) hc hm hp hlift rfl
  calc leastArea g (γ.comp ψ) hctr' hlip'
      = Geometry.leastSpanningArea g (toLipschitzContractible g (γ.comp ψ) hctr' hlip') :=
        leastArea_eq_leastSpanningArea g (γ.comp ψ) hctr' hlip'
    _ = Geometry.leastSpanningArea g (toLipschitzContractible g γ hctr hlip) := hmain
    _ = leastArea g γ hctr hlip := (leastArea_eq_leastSpanningArea g γ hctr hlip).symm

theorem leastArea_circle_homeomorph_riemannian (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContinuousFreeLoop Q) (ψ : Surgery.Topology.Circle ≃ₜ Surgery.Topology.Circle)
    (hctr : IsContractibleLoop γ) (hlip : IsLipschitzLoop g γ)
    (hctr' : IsContractibleLoop (γ.comp ⟨ψ, ψ.continuous⟩))
    (hlip' : IsLipschitzLoop g (γ.comp ⟨ψ, ψ.continuous⟩)) :
    leastArea g (γ.comp ⟨ψ, ψ.continuous⟩) hctr' hlip' = leastArea g γ hctr hlip := by
  have hmain := Geometry.leastSpanningArea_comp_homeomorphism g
    (toLipschitzContractible g γ hctr hlip)
    (toLipschitzContractible g (γ.comp ⟨ψ, ψ.continuous⟩) hctr' hlip') ψ rfl
  calc leastArea g (γ.comp ⟨ψ, ψ.continuous⟩) hctr' hlip'
      = Geometry.leastSpanningArea g
          (toLipschitzContractible g (γ.comp ⟨ψ, ψ.continuous⟩) hctr' hlip') :=
        leastArea_eq_leastSpanningArea g (γ.comp ⟨ψ, ψ.continuous⟩) hctr' hlip'
    _ = Geometry.leastSpanningArea g (toLipschitzContractible g γ hctr hlip) := hmain
    _ = leastArea g γ hctr hlip := (leastArea_eq_leastSpanningArea g γ hctr hlip).symm

omit [T3Space Q] in
theorem smoothTubularRetraction_exists_riemannian {N : ℕ}
    (e : SmoothLoopEmbedding (I := 𝓘(ℝ, E)) (Q := Q) N) :
    Nonempty (SmoothTubularRetraction e) := by
  obtain ⟨r, U, hU, hrange, hr, hleft⟩ :=
    DifferentialGeometry.Geometry.exists_smooth_neighborhood_retraction
      (e := e.map) e.smooth e.isClosedEmbedding.isEmbedding e.injective_mfderiv
  exact ⟨⟨U, hU, hrange, r, hr, hleft⟩⟩

end Transport

section Composition

variable [T2Space Q] [CompactSpace Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {P : Type*} [TopologicalSpace P] [ChartedSpace F P] [IsManifold 𝓘(ℝ, F) ∞ P]
  [T2Space P] [CompactSpace P]

theorem diskArea_lipschitz_comp_riemannian (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (h : SmoothRiemannianMetric 𝓘(ℝ, F) P) (f : C(Q, P)) (L : ℝ≥0)
    (hf : ∀ x y, riemannianEDistOf h (f x) (f y) ≤
      (L : ℝ≥0∞) * riemannianEDistOf g x y) (u : LipschitzDisk g) :
    diskArea h ((f : Q → P) ∘ u.map) ≤ (L : ℝ) ^ 2 * diskArea g u.map := by
  obtain ⟨C, hu⟩ := u.isLipschitz
  rw [diskArea_eq_riemannianDiskArea h ((f : Q → P) ∘ u.map),
    diskArea_eq_riemannianDiskArea g u.map]
  exact Geometry.riemannianDiskArea_comp_le g h hu hf

end Composition

def regularLoopEquiv : RegularLoop 𝓘(ℝ, E) Q ≃ DifferentialGeometry.Topology.regularLoop E Q where
  toFun γ := ⟨γ.toContinuousLoop, γ.contMDiff_lift⟩
  invFun γ := ⟨γ.1, γ.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

def contractibleRegularLoopEquiv :
    ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q) ≃
      DifferentialGeometry.Topology.regularContractibleLoop E Q where
  toFun γ := ⟨regularLoopEquiv γ.1, γ.2⟩
  invFun γ := ⟨regularLoopEquiv.symm γ.1, γ.2⟩
  left_inv γ := by
    refine Subtype.ext ?_
    exact regularLoopEquiv.left_inv γ.1
  right_inv γ := by
    refine Subtype.ext ?_
    exact regularLoopEquiv.right_inv γ.1

section RegularContinuity

variable [CompactSpace Q] [T3Space Q] [Nonempty Q]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

theorem toLipschitzContractible_regularLoop (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q)) :
    toLipschitzContractible g γ.1.toContinuousLoop γ.2 (γ.1.isLipschitz g) =
      DifferentialGeometry.Geometry.regularContractibleToLipschitz g
        (contractibleRegularLoopEquiv γ) := by
  refine Subtype.ext ?_
  exact Subtype.ext rfl

theorem regularLeastArea_eq_geometry (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (γ : ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q)) :
    regularLeastArea g γ =
      DifferentialGeometry.Geometry.regularLeastArea g (contractibleRegularLoopEquiv γ) := by
  rw [regularLeastArea, DifferentialGeometry.Geometry.regularLeastArea,
    leastArea_eq_leastSpanningArea, toLipschitzContractible_regularLoop]

theorem continuous_regularLeastArea_of_topology (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (e : Q → F) (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, F) ∞ e)
    (hemb : _root_.Topology.IsEmbedding e)
    (hi : ∀ p, Injective (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) e p))
    (htop : (instTopologicalSpaceSubtype : TopologicalSpace (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))) =
      TopologicalSpace.induced contractibleRegularLoopEquiv
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e
          (he.of_le (by exact_mod_cast le_top)))) :
    Continuous (regularLeastArea g) := by
  have hgeo := DifferentialGeometry.Geometry.continuous_regularLeastArea g e he hemb hi
  have hcd : @Continuous (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))
      (DifferentialGeometry.Topology.regularContractibleLoop E Q)
      (TopologicalSpace.induced (⇑contractibleRegularLoopEquiv)
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e
          (he.of_le (by exact_mod_cast le_top))))
      (DifferentialGeometry.Topology.regularContractibleLoopTopology e
        (he.of_le (by exact_mod_cast le_top)))
      (⇑contractibleRegularLoopEquiv) :=
    continuous_induced_dom (f := ⇑contractibleRegularLoopEquiv)
      (t := DifferentialGeometry.Topology.regularContractibleLoopTopology e
        (he.of_le (by exact_mod_cast le_top)))
  have hcont : @Continuous (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q)) ℝ
      (TopologicalSpace.induced (⇑contractibleRegularLoopEquiv)
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e
          (he.of_le (by exact_mod_cast le_top)))) inferInstance
      (fun γ => DifferentialGeometry.Geometry.regularLeastArea g
        (contractibleRegularLoopEquiv γ)) :=
    @Continuous.comp (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))
      (DifferentialGeometry.Topology.regularContractibleLoop E Q) ℝ
      (TopologicalSpace.induced (⇑contractibleRegularLoopEquiv)
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e
          (he.of_le (by exact_mod_cast le_top))))
      (DifferentialGeometry.Topology.regularContractibleLoopTopology e
        (he.of_le (by exact_mod_cast le_top))) inferInstance
      (⇑contractibleRegularLoopEquiv) (DifferentialGeometry.Geometry.regularLeastArea g)
      hgeo hcd
  have heq : regularLeastArea g =
      fun γ : ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q) =>
        DifferentialGeometry.Geometry.regularLeastArea g (contractibleRegularLoopEquiv γ) :=
    funext (regularLeastArea_eq_geometry g)
  rw [heq]
  rw [htop]
  exact hcont

end RegularContinuity

def toTopologyLoop {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q]
    (γ : RegularLoop 𝓘(ℝ, E) Q) : DifferentialGeometry.Topology.regularLoop E Q :=
  ⟨γ.toContinuousLoop, γ.contMDiff_lift⟩

theorem regularLoopTopologicalSpace_eq_induced_regularLoopTopology
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    [CompactSpace Q] [Nonempty Q]
    {N : ℕ} (e : SmoothLoopEmbedding (I := 𝓘(ℝ, E)) (Q := Q) N) :
    regularLoopTopologicalSpace (I := 𝓘(ℝ, E)) (Q := Q) =
      TopologicalSpace.induced (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        DifferentialGeometry.Topology.regularLoopJet e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ)) inferInstance := by
  refine le_antisymm ?_ ?_
  · rw [← continuous_iff_le_induced]
    have hval : Continuous (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        DifferentialGeometry.Topology.regularLoopValue e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ)) :=
      (ContinuousMap.continuous_postcomp (⟨e.map, e.smooth.continuous⟩ : C(Q, EuclideanSpace ℝ (Fin N)))).comp
        (continuous_fst.comp RegularLoop.continuous_value_jet)
    have hder : Continuous (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        DifferentialGeometry.Topology.regularLoopDerivative e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ)) := by
      apply ContinuousMap.continuous_of_continuous_uncurry
      have hgper : ∀ k : RegularLoop 𝓘(ℝ, E) Q,
          Periodic (fun t : ℝ => deriv (fun r : ℝ =>
            e.map (k.toContinuousLoop (r : Surgery.Topology.Circle))) t) 1 := by
        intro k
        have h1 : Periodic (fun r : ℝ =>
            e.map (k.toContinuousLoop (r : Surgery.Topology.Circle))) 1 := by
          intro r
          exact congrArg (fun x => e.map (k.toContinuousLoop x)) (AddCircle.coe_add_period (1 : ℝ) r)
        simpa only [iteratedDeriv_one] using
          DifferentialGeometry.Topology.periodic_iteratedDeriv h1 1
      have hg : Continuous (fun p : RegularLoop 𝓘(ℝ, E) Q × ℝ => deriv (fun r : ℝ =>
          e.map (p.1.toContinuousLoop (r : Surgery.Topology.Circle))) p.2) := by
        refine DifferentialGeometry.Topology.continuous_of_continuousOn_Icc_of_add_one ?_ ?_
        · have hjet : Continuous (fun γ : RegularLoop 𝓘(ℝ, E) Q => embeddingFirstJet e γ) :=
            continuous_embeddingFirstJet e
          have hJ : Continuous (fun q : RegularLoop 𝓘(ℝ, E) Q × Icc (0 : ℝ) 1 =>
              (embeddingFirstJet e q.1) q.2) :=
            continuous_eval.comp ((hjet.comp continuous_fst).prodMk continuous_snd)
          have hρ : Continuous (fun p :
              (univ ×ˢ Icc (0 : ℝ) 1 : Set (RegularLoop 𝓘(ℝ, E) Q × ℝ)) =>
              ((p.1.1, ⟨p.1.2, (Set.mem_prod.mp p.2).2⟩) :
                RegularLoop 𝓘(ℝ, E) Q × Icc (0 : ℝ) 1)) :=
            (continuous_subtype_val.fst).prodMk
              ((continuous_subtype_val.snd).subtype_mk fun p => (Set.mem_prod.mp p.2).2)
          have hdom : Continuous (fun p :
              (univ ×ˢ Icc (0 : ℝ) 1 : Set (RegularLoop 𝓘(ℝ, E) Q × ℝ)) =>
              ((embeddingFirstJet e p.1.1)
                ⟨p.1.2, (Set.mem_prod.mp p.2).2⟩).2) :=
            (continuous_snd.comp hJ).comp hρ
          refine continuousOn_iff_continuous_domRestrict.mpr (hdom.congr fun p => ?_)
          exact rfl
        · intro k t
          exact hgper k t
      refine (DifferentialGeometry.Topology.continuous_periodic_family hg hgper).congr fun p => ?_
      exact rfl
    exact (hval.prodMk hder).congr fun γ => rfl
  · rw [regularLoop_topology_eq_embedding e]
    let : TopologicalSpace (RegularLoop 𝓘(ℝ, E) Q) :=
      TopologicalSpace.induced (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        DifferentialGeometry.Topology.regularLoopJet e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ)) inferInstance
    rw [← continuous_iff_le_induced]
    have hc : Continuous (fun q : (DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N)) ×
        DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N))) × Icc (0 : ℝ) 1 =>
        (((q.2 : Icc (0 : ℝ) 1) : ℝ) : Surgery.Topology.Circle)) :=
      (AddCircle.continuous_mk' (1 : ℝ)).comp
        ((continuous_subtype_val : Continuous fun q : Icc (0 : ℝ) 1 => (q : ℝ)).comp continuous_snd)
    let Res : C(DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N)) ×
        DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N)),
        C(Icc (0 : ℝ) 1, EuclideanSpace ℝ (Fin N) × EuclideanSpace ℝ (Fin N))) :=
      ContinuousMap.curry ⟨fun q : (DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N)) ×
          DifferentialGeometry.Topology.freeLoop (EuclideanSpace ℝ (Fin N))) × Icc (0 : ℝ) 1 =>
          (q.1.1 (q.2 : Surgery.Topology.Circle), q.1.2 (q.2 : Surgery.Topology.Circle)),
        ((continuous_eval.comp (((continuous_fst.comp continuous_fst).prodMk hc))).prodMk
          (continuous_eval.comp (((continuous_snd.comp continuous_fst).prodMk hc))))⟩
    have hme : (fun γ : RegularLoop 𝓘(ℝ, E) Q =>
        Res (DifferentialGeometry.Topology.regularLoopJet e.map
          (e.smooth.of_le (by exact_mod_cast le_top)) (toTopologyLoop γ))) = embeddingFirstJet e := by
      funext γ
      exact rfl
    exact hme ▸ (Res.continuous.comp continuous_induced_dom)

theorem regularContractibleLoopTopologicalSpace_eq_induced
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    [CompactSpace Q] [Nonempty Q]
    {N : ℕ} (e : SmoothLoopEmbedding (I := 𝓘(ℝ, E)) (Q := Q) N) :
    (instTopologicalSpaceSubtype :
        TopologicalSpace (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))) =
      TopologicalSpace.induced (contractibleRegularLoopEquiv (E := E) (Q := Q))
        (DifferentialGeometry.Topology.regularContractibleLoopTopology e.map
          (e.smooth.of_le (by exact_mod_cast le_top))) := by
  have hsub : (instTopologicalSpaceSubtype :
      TopologicalSpace (ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q))) =
      TopologicalSpace.induced
        (Subtype.val : ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := Q) →
          RegularLoop 𝓘(ℝ, E) Q)
        (regularLoopTopologicalSpace (I := 𝓘(ℝ, E)) (Q := Q)) := rfl
  rw [hsub, regularLoopTopologicalSpace_eq_induced_regularLoopTopology e,
    DifferentialGeometry.Topology.regularContractibleLoopTopology,
    DifferentialGeometry.Topology.regularLoopTopology]
  rw [induced_compose, induced_compose, induced_compose]
  rfl


theorem continuous_regularLeastArea_stdModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
    [CompactSpace Q] [T3Space Q] [Nonempty Q]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) :
    Continuous (regularLeastArea g) := by
  obtain ⟨N, e, he, hs, hd⟩ :=
    _root_.exists_embedding_euclidean_of_compact (I := 𝓘(ℝ, E)) (M := Q)
  exact continuous_regularLeastArea_of_topology g e he hs.isEmbedding hd
    (regularContractibleLoopTopologicalSpace_eq_induced ⟨e, he, hs, hd⟩)
private theorem areaDensity_pullbackDiffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (U : ℂ → A) (z : ℂ) :
    Geometry.riemannianAreaDensity (Diffeomorph.pullbackMetricCross g Ψ) U z =
      Geometry.riemannianAreaDensity g (fun w => Ψ (U w)) z := by
  by_cases hU : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z
  · have hd : mfderiv 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z =
        (mfderiv 𝓘(ℝ, E) I (Ψ : A → Q) (U z)).comp (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) :=
      mfderiv_comp z (Ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hU
    have hv (c : ℂ) : (mfderiv 𝓘(ℝ, E) I (Ψ : A → Q) (U z))
        ((mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U z) c) =
        (mfderiv 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z) c := by
      rw [hd]
      rfl
    simp only [Geometry.riemannianAreaDensity, Geometry.tangentTwoJacobian,
      Diffeomorph.pullbackMetricCross_inner, hv]
  · have hU' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w => Ψ (U w)) z := by
      intro h
      refine hU ?_
      have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun w => Ψ.symm (Ψ (U w))) z :=
        (Ψ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp z h
      have heq : (fun w => Ψ.symm (Ψ (U w))) = U :=
        funext fun w => Ψ.symm_apply_apply (U w)
      rwa [heq] at hcomp
    rw [Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU,
      Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU']

private theorem riemannianDiskArea_pullbackDiffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (u : Disk → A) :
    Geometry.riemannianDiskArea (Diffeomorph.pullbackMetricCross g Ψ) u =
      Geometry.riemannianDiskArea g (fun z => Ψ (u z)) := by
  rw [Geometry.riemannianDiskArea, Geometry.riemannianDiskArea]
  refine integral_congr_ae ?_
  filter_upwards [Geometry.ae_disk_interior] with z hz
  rw [areaDensity_pullbackDiffeo]
  refine Geometry.riemannianAreaDensity_congr g ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  simp only [Geometry.diskExtension, Function.comp_apply]

private theorem diskArea_pullbackDiffeoModel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (u : Disk → A) :
    diskArea (Diffeomorph.pullbackMetricCross g Ψ) u = diskArea g (fun z => Ψ (u z)) := by
  rw [diskArea_eq_riemannianDiskArea, diskArea_eq_riemannianDiskArea,
    riemannianDiskArea_pullbackDiffeo]




theorem competitorAreas_pullbackDiffeo
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
    (g : SmoothRiemannianMetric I Q) (Ψ : A ≃ₘ⟮𝓘(ℝ, E), I⟯ Q) (γ : ContinuousFreeLoop A) :
    competitorAreas (Diffeomorph.pullbackMetricCross g Ψ) γ =
      competitorAreas g ((⟨Ψ, Ψ.continuous⟩ : C(A, Q)).comp γ) := by
  classical
  ext a
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨⟨⟨⟨fun z => Ψ (u.1.map z), Ψ.continuous.comp u.1.map.continuous⟩,
      u.1.isLipschitz.choose, ?_⟩, ?_⟩, ?_⟩
    · intro z w
      have h := u.1.isLipschitz.choose_spec z w
      simp only [ContinuousMap.coe_mk] at h ⊢
      rw [← DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
      exact h
    · intro θ
      have h := u.2 θ
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h ⊢
      rw [h]
    · exact (diskArea_pullbackDiffeoModel g Ψ u.1.map).symm
  · rintro ⟨v, rfl⟩
    refine ⟨⟨⟨⟨fun z => Ψ.symm (v.1.map z), Ψ.symm.continuous.comp v.1.map.continuous⟩,
      v.1.isLipschitz.choose, ?_⟩, ?_⟩, ?_⟩
    · intro z w
      have h := v.1.isLipschitz.choose_spec z w
      simp only [ContinuousMap.coe_mk] at h ⊢
      rw [DifferentialGeometry.riemannianEDistOf_pullbackMetricCross]
      simpa only [Diffeomorph.apply_symm_apply] using h
    · intro θ
      have h := v.2 θ
      simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk] at h ⊢
      rw [h, Ψ.symm_apply_apply]
    · simp only [ContinuousMap.coe_mk]
      rw [diskArea_pullbackDiffeoModel]
      exact congrArg (diskArea g) (funext fun z => Ψ.apply_symm_apply (v.1.map z))

theorem continuous_regularLeastArea
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [I.Boundaryless] [T2Space Q] [CompactSpace Q] [Nonempty Q]
    (g : SmoothRiemannianMetric I Q) : Continuous (regularLeastArea g) := by
  classical
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let _ : Nonempty c.Q := ⟨c.equiv (Classical.choice (inferInstance : Nonempty Q))⟩
  have _ : T3Space c.Q := inferInstance
  let Ψ : c.Q ≃ₘ⟮𝓘(ℝ, E), I⟯ Q := c.equiv.symm
  let Φc : C(Q, c.Q) := ⟨c.equiv, c.equiv.continuous⟩
  let Ψc : C(c.Q, Q) := ⟨fun x => Ψ x, Ψ.continuous⟩
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q := Diffeomorph.pullbackMetricCross g Ψ
  have hcont' : Continuous (regularLeastArea g') := continuous_regularLeastArea_stdModel g'
  let T : ContractibleRegularLoop (I := I) (Q := Q) →
      ContractibleRegularLoop (I := 𝓘(ℝ, E)) (Q := c.Q) :=
    fun γ => ⟨RegularLoop.postcompose Φc c.equiv.contMDiff γ.1,
      γ.2.postcompose Φc⟩
  have hT : Continuous T := by
    apply Continuous.subtype_mk
    exact (continuous_regularLoop_postcompose Φc c.equiv.contMDiff).comp continuous_subtype_val
  have hcomp : ∀ γ' : ContinuousFreeLoop Q, Ψc.comp (Φc.comp γ') = γ' := by
    intro γ'
    exact ContinuousMap.ext fun θ => Ψ.apply_symm_apply (γ' θ)
  have hfun : regularLeastArea g = fun γ => regularLeastArea g' (T γ) := by
    funext γ
    simp only [regularLeastArea, leastArea]
    refine congrArg sInf ?_
    have h1 : competitorAreas g γ.1.toContinuousLoop =
        competitorAreas g' (Φc.comp γ.1.toContinuousLoop) := by
      rw [← hcomp γ.1.toContinuousLoop]
      exact (competitorAreas_pullbackDiffeo g Ψ (Φc.comp γ.1.toContinuousLoop)).symm
    exact h1
  rw [hfun]
  exact hcont'.comp hT

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/AreaTransport.lean ======
