-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Exponential/LocalAddition/Basic.lean, DifferentialGeometry/Geometry/Metric/ConnectedComponentDistance.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Exponential.DiagonalExponential.LocalInverse
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Submission.DG.Bundle.FiberBundleHausdorff
import Submission.DG.Topology.Manifold.ConnectedComponent
import Submission.DG.Geometry.Metric.Completeness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Exponential/LocalAddition/Basic.lean ======
section


open DifferentialGeometry.Geometry.Curvature

noncomputable section

open Bundle Manifold Set TopologicalSpace
open scoped Manifold Topology ContDiff ENNReal

namespace DifferentialGeometry
namespace Geometry
namespace Riemannian
namespace Exponential
namespace LocalAddition

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NeZero (Module.finrank ℝ E)]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] [CompactSpace M]

noncomputable def connectedComponentMetric
    (g : SmoothRiemannianMetric I M) (p : M) :
    SmoothRiemannianMetric I (connectedComponentOpen (I := I) p) := by
  letI : CompactSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_compactSpace (I := I) p
  exact g.restrictOpen (I := I) (connectedComponentOpen (I := I) p)

section

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

@[reducible] private noncomputable def connectedComponentRiemannianBundle
    (g : SmoothRiemannianMetric I M) (p : M) :
    RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
  ⟨(connectedComponentMetric (I := I) g p).toRiemannianMetric⟩

omit [NeZero (Module.finrank ℝ E)] [CompactSpace M] in
private theorem connectedComponentContinuousRiemannianBundle
    (g : SmoothRiemannianMetric I M) (p : M) :
    letI : RiemannianBundle
        (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
      connectedComponentRiemannianBundle (I := I) g p
    IsContinuousRiemannianBundle E
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) := by
  let : RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentRiemannianBundle (I := I) g p
  exact
    ⟨(connectedComponentMetric (I := I) g p).inner,
      (connectedComponentMetric (I := I) g p).contMDiff.continuous,
      fun _ _ _ => rfl⟩

@[reducible] private noncomputable def connectedComponentPseudoEMetricSpace
    (g : SmoothRiemannianMetric I M) (p : M) :
    letI : RiemannianBundle
        (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
      connectedComponentRiemannianBundle (I := I) g p
    PseudoEMetricSpace (connectedComponentOpen (I := I) p) := by
  letI : CompactSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_compactSpace (I := I) p
  letI : RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentRiemannianBundle (I := I) g p
  letI : IsContinuousRiemannianBundle E
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentContinuousRiemannianBundle (I := I) g p
  exact PseudoEMetricSpace.ofRiemannianMetric I (connectedComponentOpen (I := I) p)

omit [NeZero (Module.finrank ℝ E)] in
private theorem connectedComponentIsRiemannianManifold
    (g : SmoothRiemannianMetric I M) (p : M) :
    letI : RiemannianBundle
        (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
      connectedComponentRiemannianBundle (I := I) g p
    letI : PseudoEMetricSpace (connectedComponentOpen (I := I) p) :=
      connectedComponentPseudoEMetricSpace (I := I) g p
    IsRiemannianManifold I (connectedComponentOpen (I := I) p) := by
  let : RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentRiemannianBundle (I := I) g p
  let : PseudoEMetricSpace (connectedComponentOpen (I := I) p) :=
    connectedComponentPseudoEMetricSpace (I := I) g p
  exact ⟨fun _ _ => rfl⟩

omit [NeZero (Module.finrank ℝ E)] in
omit [CompactSpace M] in
private theorem connectedComponent_isMetricNorm
    (g : SmoothRiemannianMetric I M) (p : M) :
    letI : RiemannianBundle
        (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
      connectedComponentRiemannianBundle (I := I) g p
    IsMetricNorm (I := I) (M := connectedComponentOpen (I := I) p)
      (connectedComponentMetric (I := I) g p) := by
  let : RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentRiemannianBundle (I := I) g p
  intro x v
  rw [← ofReal_norm, norm_eq_sqrt_real_inner]
  rfl

noncomputable def connectedComponentDiagonalExponential
    (g : SmoothRiemannianMetric I M) (p : M) :
    TangentBundle I (connectedComponentOpen (I := I) p) →
      connectedComponentOpen (I := I) p × connectedComponentOpen (I := I) p := by
  letI : ConnectedSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_connectedSpace (I := I) p
  letI : CompactSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_compactSpace (I := I) p
  letI : RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentRiemannianBundle (I := I) g p
  letI : IsContinuousRiemannianBundle E
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentContinuousRiemannianBundle (I := I) g p
  letI : PseudoEMetricSpace (connectedComponentOpen (I := I) p) :=
    connectedComponentPseudoEMetricSpace (I := I) g p
  letI : IsRiemannianManifold I (connectedComponentOpen (I := I) p) :=
    connectedComponentIsRiemannianManifold (I := I) g p
  exact diagExp (I := I) (connectedComponentMetric (I := I) g p)
    (connectedComponent_isMetricNorm (I := I) g p)

end

noncomputable def localAdditionCoordinateMap
    (g : SmoothRiemannianMetric I M) (p : M) : E × E → E × E :=
  let z : TangentBundle I (connectedComponentOpen (I := I) p) :=
    (⟨connectedComponentPoint (I := I) p, (0 : E)⟩ :
      TangentBundle I (connectedComponentOpen (I := I) p))
  extChartAt (I.prod I) (connectedComponentDiagonalExponential (I := I) g p z) ∘
    connectedComponentDiagonalExponential (I := I) g p ∘
    (extChartAt I.tangent z).symm

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
@[simp] theorem connectedComponentDiagonalExponential_zero
    (g : SmoothRiemannianMetric I M) (p : M) :
    connectedComponentDiagonalExponential (I := I) g p
        (⟨connectedComponentPoint (I := I) p, (0 : E)⟩ :
          TangentBundle I (connectedComponentOpen (I := I) p)) =
      (connectedComponentPoint (I := I) p, connectedComponentPoint (I := I) p) := by
  classical
  let : ConnectedSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_connectedSpace (I := I) p
  let : CompactSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_compactSpace (I := I) p
  let : RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentRiemannianBundle (I := I) g p
  let : IsContinuousRiemannianBundle E
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentContinuousRiemannianBundle (I := I) g p
  let : PseudoEMetricSpace (connectedComponentOpen (I := I) p) :=
    connectedComponentPseudoEMetricSpace (I := I) g p
  let : IsRiemannianManifold I (connectedComponentOpen (I := I) p) :=
    connectedComponentIsRiemannianManifold (I := I) g p
  change diagExp (I := I) (connectedComponentMetric (I := I) g p)
      (connectedComponent_isMetricNorm (I := I) g p)
      (⟨connectedComponentPoint (I := I) p, (0 : E)⟩ :
        TangentBundle I (connectedComponentOpen (I := I) p)) = _
  rw [diagExp_apply]
  exact Prod.ext rfl
    (expMapIntrinsic_zero (I := I) (connectedComponentMetric (I := I) g p)
      (connectedComponent_isMetricNorm (I := I) g p) (connectedComponentPoint (I := I) p))

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem connectedComponentDiagonalExponential_contMDiffAt_zero
    (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) :
    ContMDiffAt I.tangent (I.prod I) (n : ℕ∞)
      (connectedComponentDiagonalExponential (I := I) g p)
      (⟨connectedComponentPoint (I := I) p, (0 : E)⟩ :
        TangentBundle I (connectedComponentOpen (I := I) p)) := by
  classical
  let : ConnectedSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_connectedSpace (I := I) p
  let : CompactSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_compactSpace (I := I) p
  let : RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentRiemannianBundle (I := I) g p
  let : IsContinuousRiemannianBundle E
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentContinuousRiemannianBundle (I := I) g p
  let : PseudoEMetricSpace (connectedComponentOpen (I := I) p) :=
    connectedComponentPseudoEMetricSpace (I := I) g p
  let : IsRiemannianManifold I (connectedComponentOpen (I := I) p) :=
    connectedComponentIsRiemannianManifold (I := I) g p
  change ContMDiffAt I.tangent (I.prod I) (n : ℕ∞)
    (diagExp (I := I) (connectedComponentMetric (I := I) g p)
      (connectedComponent_isMetricNorm (I := I) g p))
    (⟨connectedComponentPoint (I := I) p, (0 : E)⟩ :
      TangentBundle I (connectedComponentOpen (I := I) p))
  exact diagExp_contMDiffAt_zero (I := I)
    (connectedComponentMetric (I := I) g p) (connectedComponent_isMetricNorm (I := I) g p)
    (connectedComponentPoint (I := I) p) n

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem localAdditionCoordinateMap_hasFDerivAt
    (g : SmoothRiemannianMetric I M) (p : M) (n : ℕ) (hn : 1 ≤ n) :
    HasFDerivAt (localAdditionCoordinateMap (I := I) g p)
      (DifferentialGeometry.PhaseFlow.freeDiagCLE (E := E) : (E × E) →L[ℝ] (E × E))
      (extChartAt I.tangent
        (⟨connectedComponentPoint (I := I) p, (0 : E)⟩ :
          TangentBundle I (connectedComponentOpen (I := I) p))
        (⟨connectedComponentPoint (I := I) p, (0 : E)⟩ :
          TangentBundle I (connectedComponentOpen (I := I) p))) := by
  classical
  let : ConnectedSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_connectedSpace (I := I) p
  let : CompactSpace (connectedComponentOpen (I := I) p) := connectedComponentOpen_compactSpace (I := I) p
  let : RiemannianBundle
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentRiemannianBundle (I := I) g p
  let : IsContinuousRiemannianBundle E
      (fun x : connectedComponentOpen (I := I) p ↦ TangentSpace I x) :=
    connectedComponentContinuousRiemannianBundle (I := I) g p
  let : PseudoEMetricSpace (connectedComponentOpen (I := I) p) :=
    connectedComponentPseudoEMetricSpace (I := I) g p
  let : IsRiemannianManifold I (connectedComponentOpen (I := I) p) :=
    connectedComponentIsRiemannianManifold (I := I) g p
  have h := diagExp_hasFDerivAt_zero_linearEquiv (I := I)
    (connectedComponentMetric (I := I) g p) (connectedComponent_isMetricNorm (I := I) g p)
    (connectedComponentPoint (I := I) p) n hn
  exact h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)

end LocalAddition
end Exponential
end Riemannian
end Geometry
end DifferentialGeometry
end
end
-- ====== end DifferentialGeometry/Geometry/Exponential/LocalAddition/Basic.lean ======

-- ====== begin DifferentialGeometry/Geometry/Metric/ConnectedComponentDistance.lean ======
section


set_option autoImplicit false
noncomputable section

open Set Function Filter Bundle Manifold TopologicalSpace MeasureTheory
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff ENNReal Topology

namespace DifferentialGeometry.Geometry.Metric

private theorem component_range_subset
    {X : Type*} [TopologicalSpace X]
    {γ : ℝ → X} (hγ : Continuous γ) {p x : X}
    (hx : x ∈ connectedComponent p) (hγ0 : γ 0 = x) :
    ∀ t, γ t ∈ connectedComponent p := by
  have hsub : range γ ⊆ connectedComponent x :=
    (isPreconnected_range hγ).subset_connectedComponent ⟨0, hγ0⟩
  intro t
  rw [connectedComponent_eq hx]
  exact hsub ⟨t, rfl⟩

variable {E H M : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
private theorem component_codRestrict_c1
    (U : Opens M) {γ : ℝ → M}
    (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (hmem : ∀ t, γ t ∈ U) :
    ContMDiff 𝓘(ℝ) I 1 (fun t => (⟨γ t, hmem t⟩ : U)) := by
  intro t
  exact (ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff
    (P := ContDiffWithinAtProp 𝓘(ℝ) I 1)
    (fun s => (⟨γ s, hmem s⟩ : U)) univ t).mp (hγ t)

section ActualMetricNorm

variable [FiniteDimensional ℝ E] [T2Space M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem component_pathELength_subtypeVal
    (g : SmoothRiemannianMetric I M) (U : Opens M)
    {γ : ℝ → U} (hγ : ContMDiff 𝓘(ℝ) I 1 γ) (a b : ℝ) :
    letI : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    letI : RiemannianBundle (TangentSpace I : U → Type _) :=
      ⟨(g.restrictOpen U).toRiemannianMetric⟩
    pathELength I ((Subtype.val : U → M) ∘ γ) a b =
      pathELength I γ a b := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : U → Type _) :=
    ⟨(g.restrictOpen U).toRiemannianMetric⟩
  have hamb : ∀ (x : M) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt (g.inner x v v)) := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  have hsub : ∀ (x : U) (v : TangentSpace I x),
      ‖v‖ₑ = ENNReal.ofReal (Real.sqrt ((g.restrictOpen U).inner x v v)) := by
    intro x v
    rw [← ofReal_norm, norm_eq_sqrt_real_inner]
    rfl
  rw [pathELength_eq_lintegral_mfderiv_Icc,
    pathELength_eq_lintegral_mfderiv_Icc]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t _ht
  have hcomp :
      mfderiv 𝓘(ℝ) I ((Subtype.val : U → M) ∘ γ) t =
        (mfderiv I I (Subtype.val : U → M) (γ t)).comp
          (mfderiv 𝓘(ℝ) I γ t) :=
    mfderiv_comp t (hasMFDerivAt_subtype_val U (γ t)).mdifferentiableAt
      (hγ.mdifferentiableAt one_ne_zero)
  dsimp only
  rw [hamb, hsub, hcomp, ContinuousLinearMap.comp_apply,
    SmoothRiemannianMetric.restrictOpen_inner, mfderiv_subtype_val_apply]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem component_edistOf_ambient_le
    (g : SmoothRiemannianMetric I M) (U : Opens M) (x y : U) :
    riemannianEDistOf g (x : M) (y : M) ≤
      riemannianEDistOf (g.restrictOpen U) x y := by
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : RiemannianBundle (TangentSpace I : U → Type _) :=
    ⟨(g.restrictOpen U).toRiemannianMetric⟩
  change riemannianEDist I (x : M) (y : M) ≤ riemannianEDist I x y
  by_contra hnot
  obtain ⟨γ, hγ0, hγ1, hγ, hlen, _hflat0, _hflat1⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt
      (lt_of_not_ge hnot) (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hmap : ContMDiff 𝓘(ℝ) I 1 ((Subtype.val : U → M) ∘ γ) :=
    (contMDiff_subtype_val (I := I) (U := U) (n := 1)).comp hγ
  have hbound := riemannianEDist_le_pathELength
    (x := (x : M)) (y := (y : M)) hmap.contMDiffOn
    (by simp only [Function.comp_apply, hγ0])
    (by simp only [Function.comp_apply, hγ1]) zero_le_one
  rw [component_pathELength_subtypeVal g U hγ 0 1] at hbound
  exact (not_lt_of_ge hbound) hlen

variable [I.Boundaryless]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem edistOf_restrictOpen_connCompOpen
    (g : SmoothRiemannianMetric I M) (p : M)
    (x y : connectedComponentOpen (I := I) p) :
    riemannianEDistOf (g.restrictOpen (connectedComponentOpen (I := I) p)) x y =
      riemannianEDistOf g (x : M) (y : M) := by
  apply le_antisymm
  · let C := connectedComponentOpen (I := I) p
    let : RiemannianBundle (TangentSpace I : M → Type _) :=
      ⟨g.toRiemannianMetric⟩
    let : RiemannianBundle (TangentSpace I : C → Type _) :=
      ⟨(g.restrictOpen C).toRiemannianMetric⟩
    change riemannianEDist I x y ≤ riemannianEDist I (x : M) (y : M)
    by_contra hnot
    obtain ⟨γ, hγ0, hγ1, hγ, hlen, _hflat0, _hflat1⟩ :=
      exists_lt_locally_constant_of_riemannianEDist_lt
        (lt_of_not_ge hnot) (a := (0 : ℝ)) (b := 1) zero_lt_one
    have hmem : ∀ t, γ t ∈ C :=
      component_range_subset hγ.continuous x.property hγ0
    let γC : ℝ → C := fun t => ⟨γ t, hmem t⟩
    have hγC : ContMDiff 𝓘(ℝ) I 1 γC := component_codRestrict_c1 C hγ hmem
    have hγC0 : γC 0 = x := Subtype.ext hγ0
    have hγC1 : γC 1 = y := Subtype.ext hγ1
    have hbound := riemannianEDist_le_pathELength hγC.contMDiffOn
      hγC0 hγC1 zero_le_one
    have hlength : pathELength I γ 0 1 = pathELength I γC 0 1 := by
      simpa only [γC, Function.comp_def] using
        component_pathELength_subtypeVal g C hγC 0 1
    rw [← hlength] at hbound
    exact (not_lt_of_ge hbound) hlen
  · exact component_edistOf_ambient_le g (connectedComponentOpen (I := I) p) x y

omit [FiniteDimensional ℝ E] [T2Space M] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem edistOf_ball_subset_connCompOpen
    (g : SmoothRiemannianMetric I M) (p : M) (r : ℝ) :
    {y : M | riemannianEDistOf g p y < ENNReal.ofReal r} ⊆
      (connectedComponentOpen (I := I) p : Set M) := by
  intro y hy
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  change riemannianEDist I p y < ENNReal.ofReal r at hy
  obtain ⟨γ, hγ0, hγ1, hγ, _hlen, _hflat0, _hflat1⟩ :=
    exists_lt_locally_constant_of_riemannianEDist_lt hy
      (a := (0 : ℝ)) (b := 1) zero_lt_one
  have hyC := component_range_subset hγ.continuous
    (p := p) mem_connectedComponent hγ0 1
  change y ∈ connectedComponent p
  simpa only [hγ1] using hyC

variable [SigmaCompactSpace M]

omit [FiniteDimensional ℝ E] [T2Space M] [IsManifold I ∞ M] in
private local instance componentSigmaCompact (p : M) :
    SigmaCompactSpace (connectedComponentOpen (I := I) p) :=
  (isClosed_connectedComponent (x := p)).sigmaCompactSpace

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem riemannianMetricComplete_restrictOpen_connCompOpen
    (g : SmoothRiemannianMetric I M) (p : M)
    (hg : RiemannianMetricComplete g) :
    RiemannianMetricComplete (g.restrictOpen (connectedComponentOpen (I := I) p)) := by
  let C := connectedComponentOpen (I := I) p
  let gC : SmoothRiemannianMetric I C := g.restrictOpen C
  let : IsManifold I 1 C :=
    IsManifold.of_le (I := I) (M := C) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  let : MetrizableSpace C := Manifold.metrizableSpace I C
  let : T3Space C := inferInstance
  change RiemannianMetricComplete gC
  refine ⟨?_⟩
  let : RiemannianBundle (TangentSpace I : C → Type _) :=
    ⟨gC.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : C → Type _) :=
    ⟨gC.inner, gC.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace C := EMetricSpace.ofRiemannianMetric I C
  refine EMetric.complete_of_cauchySeq_tendsto (γ := C) fun u hu => ?_
  have huC : ∀ ε > (0 : ENNReal), ∃ N,
      ∀ m, N ≤ m → ∀ n, N ≤ n →
        riemannianEDistOf gC (u m) (u n) < ε := by
    intro ε hε
    obtain ⟨N, hN⟩ := EMetric.cauchySeq_iff.mp hu ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    change edist (u m) (u n) < ε
    exact hN m hm n hn
  change ∃ z : C, Tendsto u atTop (𝓝 z)
  let : IsManifold I 1 M :=
    IsManifold.of_le (I := I) (M := M) (n := ((⊤ : ℕ∞) : WithTop ℕ∞))
      (by decide : (1 : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞))
  let : MetrizableSpace M := Manifold.metrizableSpace I M
  let : T3Space M := inferInstance
  let : RiemannianBundle (TangentSpace I : M → Type _) :=
    ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩
  let : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  let : CompleteSpace M := hg.complete
  have huM : CauchySeq (fun n => (u n : M)) := EMetric.cauchySeq_iff.mpr (by
    intro ε hε
    obtain ⟨N, hN⟩ := huC ε hε
    refine ⟨N, fun m hm n hn => ?_⟩
    change riemannianEDistOf g (u m : M) (u n : M) < ε
    rw [← edistOf_restrictOpen_connCompOpen g p (u m) (u n)]
    exact hN m hm n hn)
  obtain ⟨z, hz⟩ := cauchySeq_tendsto_of_complete huM
  have hzC : z ∈ C := by
    change z ∈ connectedComponent p
    exact (isClosed_connectedComponent (x := p)).mem_of_tendsto hz
      (Eventually.of_forall fun n => (u n).property)
  exact ⟨⟨z, hzC⟩, tendsto_subtype_rng.mpr hz⟩

end ActualMetricNorm

end DifferentialGeometry.Geometry.Metric

end
end
-- ====== end DifferentialGeometry/Geometry/Metric/ConnectedComponentDistance.lean ======
