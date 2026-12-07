-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Measure/ProductLevel.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CollapseDomination.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/NormalizedCollapse.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Submission.DG.Geometry.Measure.ChartVolume
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.CollapseMap
import Submission.DG.Geometry.Flow.RicciFlow.Surgery.StandardCap.InsertionDomination
import Submission.DG.Geometry.Metric.WeakLength
import Submission.DG.Geometry.Metric.RoundCylinder
import Submission.DG.Geometry.Neck.InsertionChart
import Submission.DG.Geometry.Metric.DistancePullback

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Measure/ProductLevel.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Manifold Set MeasureTheory TopologicalSpace
open scoped Manifold Topology ContDiff ENNReal
namespace DifferentialGeometry.Geometry.Measure
open DifferentialGeometry DifferentialGeometry.Integral.Measure
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance : MeasurableSpace (E × ℝ) := borel (E × ℝ)
private local instance : BorelSpace (E × ℝ) := ⟨rfl⟩
private local instance (U : Opens (M × ℝ)) : MeasurableSpace U := borel U
private local instance (U : Opens (M × ℝ)) : BorelSpace U := ⟨rfl⟩

private theorem modelHaar_snd_fiber_eq_zero (c : ℝ) :
    modelHaar (E := E × ℝ) {x | x.2 = c} = 0 := by
  let K : Submodule ℝ (E × ℝ) := (LinearMap.snd ℝ E ℝ).ker
  have hproper : K ≠ ⊤ := by
    intro h
    have hm : ((0 : E), (1 : ℝ)) ∈ K := by rw [h]; trivial
    simp [K] at hm
  have hzero := MeasureTheory.Measure.addHaar_submodule (modelHaar (E := E × ℝ)) K hproper
  have hset : {x : E × ℝ | x.2 = c} =
      (fun x : E × ℝ => x + (0, -c)) ⁻¹' (K : Set (E × ℝ)) := by
    ext x
    simp [K, ← sub_eq_add_neg, sub_eq_zero]
  rw [hset, measure_preimage_add_right, hzero]

theorem riemannianVolumeMeasure_snd_fiber_eq_zero
    [T2Space M] (U : Opens (M × ℝ)) [SigmaCompactSpace U]
    (g : SmoothRiemannianMetric (I.prod 𝓘(ℝ)) U) (c : ℝ) :
    riemannianVolumeMeasure (I.prod 𝓘(ℝ)) U g {x | x.val.2 = c} = 0 := by
  apply riemannianVolumeMeasure_eq_zero_of_chart_preimages g
    ((isClosed_eq (continuous_snd.comp continuous_subtype_val) continuous_const).measurableSet)
  intro α
  apply measure_mono_null _ (modelHaar_snd_fiber_eq_zero (E := E) c)
  rintro u ⟨hu, ht⟩
  have heq := congrArg Prod.snd ((extChartAt (I.prod 𝓘(ℝ)) α).right_inv ht)
  change ((extChartAt (I.prod 𝓘(ℝ)) α).symm u).val.2 = u.2 at heq
  change u.2 = c
  exact heq.symm.trans hu
end DifferentialGeometry.Geometry.Measure
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/ProductLevel.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CollapseDomination.lean ======
section


set_option autoImplicit false
noncomputable section
open Bundle Set Manifold TopologicalSpace MeasureTheory Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Measure
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff InnerProductSpace Topology ENNReal NNReal
namespace DifferentialGeometry.PDE.RicciFlow.StandardCap
private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev S2 := Metric.sphere (0 : E3) 1
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private abbrev EC := EuclideanSpace ℝ (Fin 2) × ℝ
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

private local instance (O : Opens (S2 × ℝ)) : SigmaCompactSpace O :=
  isSigmaCompact_iff_sigmaCompactSpace.mp
    (DifferentialGeometry.Geometry.isSigmaCompact_of_isOpen IC O.isOpen)
private local instance (O : Opens (S2 × ℝ)) : MeasurableSpace O := borel O
private local instance (O : Opens (S2 × ℝ)) : BorelSpace O := ⟨rfl⟩

private theorem radial_metric_bound (y : S2) (r s z : ℝ) (hr : 0 < r)
    (hs : s ∈ Icc (0 : ℝ) 1) (v : TangentSpace IC (y, z)) :
    metric.inner (r • (y : E3))
      ((s * v.2) • (y : E3) + r • dIncl (n := 2) y v.1)
      ((s * v.2) • (y : E3) + r • dIncl (n := 2) y v.1) ≤
      (roundCylinderMetric (E := E3) (n := 2)).inner (y, z) v v := by
  rw [metric_inner_polar (norm_eq_of_mem_sphere y)
    (dIncl_orth y v.1) (dIncl_orth y v.1) hr, roundCylinderMetric_inner]
  have hi : 0 ≤ ⟪dIncl (n := 2) y v.1, dIncl (n := 2) y v.1⟫_ℝ := real_inner_self_nonneg
  have ha := warpingFunction_le_sqrt_two r
  have hp := (warpingFunction_pos hr).le
  have htwo : warpingFunction r ^ 2 ≤ 2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hsquare : s ^ 2 ≤ 1 := by nlinarith [hs.1, hs.2]
  nlinarith [mul_nonneg (sub_nonneg.mpr htwo) hi,
    mul_nonneg (sub_nonneg.mpr hsquare) (sq_nonneg v.2)]

private theorem collapseMap_deep_radius {A B : ℝ} (hA : 0 < A) (hAB : 2 * A < B)
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) (hq : q.val.2 ≤ -2 * A) :
    ‖(collapseMap hA hAB q : E3)‖ < conformalRadius (-7 * A / 4) := by
  change ‖collapseMapAmbient A q.val‖ < _
  rw [collapseMapAmbient_norm]
  apply max_lt
  · exact conformalRadius_pos _
  · calc
      collapseRadius A q.val.2 ≤ collapseRadius A (-2 * A) := monotone_collapseRadius A hq
      _ = conformalRadius (-2 * A) := collapseRadius_eq_conformalRadius le_rfl
      _ < conformalRadius (-7 * A / 4) := strictMono_conformalRadius (by linarith)

private theorem collapseMap_deep_inner_le {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B)
    (htip : collapseTip A < q.val.2) (hq : q.val.2 ≤ -2 * A)
    (v : TangentSpace IC q) :
    (insertedMetric hA hAB hη h).inner (collapseMap hA hAB q)
      (mfderiv IC (𝓡 3) (collapseMap hA hAB) q v)
      (mfderiv IC (𝓡 3) (collapseMap hA hAB) q v) ≤
      η * (roundCylinderMetric (E := E3) (n := 2)).inner q.val v v := by
  rw [insertedMetric_inner_of_inner hA hAB hη h _ (collapseMap_deep_radius hA hAB q hq)]
  rw [collapseMap_mfderiv_of_tip_lt hA hAB q htip,
    collapseMap_radial hA hAB q htip.le]
  exact mul_le_mul_of_nonneg_left
    (radial_metric_bound q.val.1 (collapseRadius A q.val.2)
      (deriv (collapseRadius A) q.val.2) q.val.2 (collapseRadius_pos_iff.mpr htip)
      (deriv_collapseRadius_mem_Icc A q.val.2) v) hη.le

private theorem collapseMap_collar_mfderiv {A B : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (q : insertionCylinder A B)
    (v : TangentSpace IC q) :
    mfderiv IC (𝓡 3) (collapseMap hA hAB)
      (Opens.inclusion (insertionCylinder_le_openCylinder hAB) q) v =
      mfderiv IC (𝓡 3) (insertionMap hA hAB) q v := by
  have htip := collapseTip_lt A
  have hL := transitionEnd_pos
  have hne : (Opens.inclusion (insertionCylinder_le_openCylinder hAB) q).val.2 ≠
      collapseTip A := by
    have hq := q.property.1
    change q.val.2 ≠ collapseTip A
    linarith
  have hcomp := congrArg (fun D => D v) (mfderiv_comp q
    ((contMDiffAt_collapseMap_of_height_ne hA hAB _ hne).mdifferentiableAt (by decide))
    ((contMDiff_inclusion (insertionCylinder_le_openCylinder hAB) (n := ∞)).mdifferentiable
      (by decide) q))
  have heq : collapseMap hA hAB ∘ Opens.inclusion (insertionCylinder_le_openCylinder hAB) =
      insertionMap hA hAB := funext (collapseMap_insertionMap hA hAB)
  rw [heq, mfderiv_opens_incl] at hcomp
  exact hcomp.symm

theorem collapseMap_inner_le_of_cylinder_lower {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (h : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (q : DifferentialGeometry.Geometry.Neck.openCylinder B) (hq : q.val.2 ≠ collapseTip A)
    (v : TangentSpace IC q)
    (hlower : η * (roundCylinderMetric (E := E3) (n := 2)).inner q.val v v ≤ h.inner q v v) :
    (insertedMetric hA hAB hη h).inner (collapseMap hA hAB q)
      (mfderiv IC (𝓡 3) (collapseMap hA hAB) q v)
      (mfderiv IC (𝓡 3) (collapseMap hA hAB) q v) ≤ h.inner q v v := by
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · rw [collapseMap_mfderiv_of_height_lt hA hAB q hlt]
    simpa using metric_inner_self_nonneg h q v
  · by_cases hdeep : q.val.2 ≤ -2 * A
    · exact (collapseMap_deep_inner_le hA hAB hη h q hgt hdeep v).trans hlower
    · let q' : insertionCylinder A B := ⟨q.val, not_le.mp hdeep, q.property.2⟩
      have hq' : Opens.inclusion (insertionCylinder_le_openCylinder hAB) q' = q := Subtype.ext rfl
      have heq := collapseMap_insertionMap hA hAB q'
      rw [hq'] at heq
      have hd : mfderiv IC (𝓡 3) (collapseMap hA hAB) q v =
          mfderiv IC (𝓡 3) (insertionMap hA hAB) q' v := by
        simpa only [hq'] using! collapseMap_collar_mfderiv hA hAB q' v
      erw [heq, hd]
      exact insertedMetric_inner_le_of_cylinder_lower hA hAB hη h q' v hlower

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem collapseMap_eVariationOn_le_of_cylinder_lower {A B η : ℝ}
    (hA : 0 < A) (hAB : 2 * A < B) (hη : 0 < η)
    (g : SmoothRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B))
    (hlower : ∀ q : DifferentialGeometry.Geometry.Neck.openCylinder B, ∀ v : TangentSpace IC q,
      η * (roundCylinderMetric (E := E3) (n := 2)).inner q.val v v ≤ g.inner q v v)
    (γ : ℝ → DifferentialGeometry.Geometry.Neck.openCylinder B) (a b : ℝ)
    (hγ : ContinuousOn γ (Icc a b)) :
    (let cg := g.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace IC : DifferentialGeometry.Geometry.Neck.openCylinder B → Type _) :=
       ⟨cg.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle EC
       (TangentSpace IC : DifferentialGeometry.Geometry.Neck.openCylinder B → Type _) :=
       inferInstance
     letI sourceMetric : PseudoEMetricSpace (DifferentialGeometry.Geometry.Neck.openCylinder B) :=
       .ofRiemannianMetric IC (DifferentialGeometry.Geometry.Neck.openCylinder B)
     letI : WeakPseudoEMetricSpace (DifferentialGeometry.Geometry.Neck.openCylinder B) :=
       @PseudoEMetricSpace.toWeakPseudoEMetricSpace
         (DifferentialGeometry.Geometry.Neck.openCylinder B) sourceMetric
     let k := insertedMetric hA hAB hη g
     let ck := k.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall B → Type _) :=
       ⟨ck.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E3 (TangentSpace (𝓡 3) : insertionBall B → Type _) :=
       inferInstance
     letI targetMetric : PseudoEMetricSpace (insertionBall B) :=
       .ofRiemannianMetric (𝓡 3) (insertionBall B)
     letI : WeakPseudoEMetricSpace (insertionBall B) :=
       @PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall B) targetMetric
     eVariationOn (collapseMap hA hAB ∘ γ) (Icc a b) ≤ eVariationOn γ (Icc a b)) := by
  have hdf : ∀ᵐ q ∂riemannianVolumeMeasure IC
      (DifferentialGeometry.Geometry.Neck.openCylinder B) g,
      MDifferentiableAt IC (𝓡 3) (collapseMap hA hAB) q → ∀ v : TangentSpace IC q,
        Real.sqrt ((insertedMetric hA hAB hη g).inner (collapseMap hA hAB q)
          (mfderiv IC (𝓡 3) (collapseMap hA hAB) q v)
          (mfderiv IC (𝓡 3) (collapseMap hA hAB) q v)) ≤ Real.sqrt (g.inner q v v) := by
    have hnull := riemannianVolumeMeasure_snd_fiber_eq_zero
      (DifferentialGeometry.Geometry.Neck.openCylinder B) g (collapseTip A)
    have hae : ∀ᵐ q ∂riemannianVolumeMeasure IC (DifferentialGeometry.Geometry.Neck.openCylinder B) g,
        q.val.2 ≠ collapseTip A := measure_eq_zero_iff_ae_notMem.mp hnull
    filter_upwards [hae] with q hq
    intro _hdiff v
    exact Real.sqrt_le_sqrt
      (collapseMap_inner_le_of_cylinder_lower hA hAB hη g q hq v (hlower q v))
  have hmain := eVariationOn_comp_le_of_ae_mfderiv (I := IC) (J := 𝓡 3)
    g (insertedMetric hA hAB hη g) (collapseMap hA hAB)
    (collapseMap_local_intrinsic_bound hA hAB g _) hdf γ a b hγ
  exact hmain

end DifferentialGeometry.PDE.RicciFlow.StandardCap
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/CollapseDomination.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/NormalizedCollapse.lean ======
section


set_option autoImplicit false
noncomputable section
open Set Function Bundle Manifold TopologicalSpace Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.PDE.RicciFlow.StandardCap
open scoped Manifold ContDiff Topology ENNReal NNReal
namespace DifferentialGeometry.Geometry.Neck.normalizedDatum

private abbrev E3 := EuclideanSpace ℝ (Fin 3)
private abbrev IC := (𝓡 2).prod 𝓘(ℝ)
private abbrev EC := EuclideanSpace ℝ (Fin 2) × ℝ
private local instance : Fact (Module.finrank ℝ E3 = 2 + 1) := ⟨by simp⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [Fact (Module.finrank ℝ E = 3)]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {g : SmoothRiemannianMetric I M} {x₀ : M} {δ : ℝ} {k : ℕ}

private local instance (d : normalizedDatum g x₀ δ k) : RegularSpace d.controlledImage :=
  d.controlledChart.symm.toHomeomorph.isEmbedding.isInducing.regularSpace

def positiveSideCollapseMetric (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    SmoothRiemannianMetric (𝓡 3) (insertionBall δ⁻¹) :=
  scaleMetric (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos)
    (insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric)

theorem positiveSideCollapseMetric_normalization (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    scaleMetric (metricScalarAt g x₀) d.scalar_pos (d.positiveSideCollapseMetric hA hAB) =
      insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric := by
  apply SmoothRiemannianMetric.ext_inner
  intro p v w
  simp only [positiveSideCollapseMetric, scaleMetric_inner]
  rw [← mul_assoc, mul_inv_cancel₀ d.scalar_pos.ne', one_mul]

def positiveSideCollapseMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) : d.controlledImage → insertionBall δ⁻¹ :=
  collapseMap hA hAB ∘ d.controlledChart.symm

theorem positiveSideCollapseMap_controlledMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹) :
    d.positiveSideCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ = collapseMap hA hAB q := by
  simp only [positiveSideCollapseMap, Function.comp_apply, controlledChart_symm_controlledMap]

theorem positiveSideCollapseMap_retained (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹) (hq : 0 ≤ q.val.2) :
    (d.positiveSideCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ : E3) =
        (transitionEnd + q.val.2) • (q.val.1 : E3) := by
  rw [positiveSideCollapseMap_controlledMap]
  exact collapseMap_retained hA hAB q hq

theorem positiveSideCollapseMap_collapsed (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹)
    (hq : q.val.2 ≤ collapseTip A) :
    (d.positiveSideCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ : E3) = 0 := by
  rw [positiveSideCollapseMap_controlledMap]
  exact collapseMap_collapsed hA hAB q hq

theorem positiveSideCollapseMap_radial (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (q : openCylinder δ⁻¹)
    (hq : collapseTip A ≤ q.val.2) :
    (d.positiveSideCollapseMap hA hAB
      ⟨d.controlledMap q, d.controlledMap_mem_controlledImage q⟩ : E3) =
        collapseRadius A q.val.2 • (q.val.1 : E3) := by
  rw [positiveSideCollapseMap_controlledMap]
  exact collapseMap_radial hA hAB q hq

theorem continuous_positiveSideCollapseMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) : Continuous (d.positiveSideCollapseMap hA hAB) :=
  (continuous_collapseMap hA hAB).comp d.controlledChart.symm.contMDiff.continuous

private theorem controlledChart_symm_edist (d : normalizedDatum g x₀ δ k)
    (p q : d.controlledImage) :
    riemannianEDistOf d.controlledMetric (d.controlledChart.symm p) (d.controlledChart.symm q) =
      ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)) *
        riemannianEDistOf (g.restrictOpen d.controlledImage) p q := by
  rw [controlledMetric_eq_pullback_controlledChart, edistOf_pullbackMetricCross,
    d.controlledChart.apply_symm_apply, d.controlledChart.apply_symm_apply, edistOf_scale]

theorem positiveSideCollapseMap_local_intrinsic_bound (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (p : d.controlledImage) :
    ∃ L : ℝ≥0, ∃ t ∈ 𝓝 p, ∀ x ∈ t, ∀ y ∈ t,
      riemannianEDistOf (d.positiveSideCollapseMetric hA hAB)
        (d.positiveSideCollapseMap hA hAB x) (d.positiveSideCollapseMap hA hAB y) ≤
          L * riemannianEDistOf (g.restrictOpen d.controlledImage) x y := by
  obtain ⟨L, t, ht, hL⟩ := collapseMap_local_intrinsic_bound hA hAB d.controlledMetric
    (d.positiveSideCollapseMetric hA hAB) (d.controlledChart.symm p)
  refine ⟨L * Real.toNNReal (Real.sqrt (metricScalarAt g x₀)), d.controlledChart.symm ⁻¹' t,
    d.controlledChart.symm.contMDiff.continuous.continuousAt.preimage_mem_nhds ht, ?_⟩
  intro x hx y hy
  have hb := hL (d.controlledChart.symm x) hx (d.controlledChart.symm y) hy
  rw [controlledChart_symm_edist] at hb
  simpa only [positiveSideCollapseMap, Function.comp_apply, ENNReal.coe_mul,
    ENNReal.ofReal, mul_assoc] using hb

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem locallyLipschitz_positiveSideCollapseMap (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) :
    (let s := g.restrictOpen d.controlledImage
     let cs := s.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace I : d.controlledImage → Type _) :=
       ⟨cs.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E (TangentSpace I : d.controlledImage → Type _) :=
       inferInstance
     letI : PseudoEMetricSpace d.controlledImage := .ofRiemannianMetric I d.controlledImage
     let h := d.positiveSideCollapseMetric hA hAB
     let ch := h.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       ⟨ch.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       inferInstance
     letI : PseudoEMetricSpace (insertionBall δ⁻¹) := .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
     LocallyLipschitz (d.positiveSideCollapseMap hA hAB)) :=
  (locallyLipschitz_iff_local_riemannianEDistOf_le (g.restrictOpen d.controlledImage)
    (d.positiveSideCollapseMetric hA hAB) (d.positiveSideCollapseMap hA hAB)).mpr
      (d.positiveSideCollapseMap_local_intrinsic_bound hA hAB)

private theorem eVariationOn_eq_mul_of_edist
    {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : ℝ → X) (h : ℝ → Y) (s : Set ℝ) (c : ℝ≥0∞)
    (he : ∀ t u, edist (f t) (f u) = c * edist (h t) (h u)) :
    eVariationOn f s = c * eVariationOn h s := by
  simp only [eVariationOn, he, ← Finset.mul_sum, ENNReal.mul_iSup]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem positiveSideCollapseMap_eVariationOn_le (d : normalizedDatum g x₀ δ k) {A : ℝ}
    (hA : 0 < A) (hAB : 2 * A < δ⁻¹) (γ : ℝ → d.controlledImage)
    (a b : ℝ) (hγ : ContinuousOn γ (Icc a b)) :
    (let s := g.restrictOpen d.controlledImage
     let cs := s.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace I : d.controlledImage → Type _) :=
       ⟨cs.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E (TangentSpace I : d.controlledImage → Type _) :=
       inferInstance
     letI sourceMetric : PseudoEMetricSpace d.controlledImage :=
       .ofRiemannianMetric I d.controlledImage
     letI : WeakPseudoEMetricSpace d.controlledImage :=
       @PseudoEMetricSpace.toWeakPseudoEMetricSpace d.controlledImage sourceMetric
     let h := d.positiveSideCollapseMetric hA hAB
     let ch := h.toContinuousRiemannianMetric
     letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       ⟨ch.toRiemannianMetric⟩
     letI : IsContinuousRiemannianBundle E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
       inferInstance
     letI targetMetric : PseudoEMetricSpace (insertionBall δ⁻¹) :=
       .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
     letI : WeakPseudoEMetricSpace (insertionBall δ⁻¹) :=
       @PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall δ⁻¹) targetMetric
     eVariationOn (d.positiveSideCollapseMap hA hAB ∘ γ) (Icc a b) ≤ eVariationOn γ (Icc a b)) := by
  let s := g.restrictOpen d.controlledImage
  let n := insertedMetric hA hAB d.controlledMetric_cylinder_lower.1 d.controlledMetric
  let h := d.positiveSideCollapseMetric hA hAB
  let mi : PseudoEMetricSpace d.controlledImage := by
    let cs := s.toContinuousRiemannianMetric
    letI : RiemannianBundle (TangentSpace I : d.controlledImage → Type _) :=
      ⟨cs.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E (TangentSpace I : d.controlledImage → Type _) :=
      inferInstance
    exact .ofRiemannianMetric I d.controlledImage
  let mc : PseudoEMetricSpace (openCylinder δ⁻¹) := by
    let cc := d.controlledMetric.toContinuousRiemannianMetric
    letI : RiemannianBundle (TangentSpace IC : openCylinder δ⁻¹ → Type _) :=
      ⟨cc.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle EC (TangentSpace IC : openCylinder δ⁻¹ → Type _) :=
      inferInstance
    exact .ofRiemannianMetric IC (openCylinder δ⁻¹)
  let mn : PseudoEMetricSpace (insertionBall δ⁻¹) := by
    let cn := n.toContinuousRiemannianMetric
    letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      ⟨cn.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      inferInstance
    exact .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
  let mh : PseudoEMetricSpace (insertionBall δ⁻¹) := by
    let ch := h.toContinuousRiemannianMetric
    letI : RiemannianBundle (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      ⟨ch.toRiemannianMetric⟩
    letI : IsContinuousRiemannianBundle E3 (TangentSpace (𝓡 3) : insertionBall δ⁻¹ → Type _) :=
      inferInstance
    exact .ofRiemannianMetric (𝓡 3) (insertionBall δ⁻¹)
  let α := ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀))
  let β := ENNReal.ofReal (Real.sqrt (metricScalarAt g x₀)⁻¹)
  let ζ := d.controlledChart.symm ∘ γ
  have hζ : ContinuousOn ζ (Icc a b) :=
    d.controlledChart.symm.contMDiff.continuous.comp_continuousOn hγ
  have hc := collapseMap_eVariationOn_le_of_cylinder_lower hA hAB
    d.controlledMetric_cylinder_lower.1 d.controlledMetric
    d.controlledMetric_cylinder_lower.2 ζ a b hζ
  change @eVariationOn ℝ _ (insertionBall δ⁻¹) mn.toUniformSpace.toTopologicalSpace
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall δ⁻¹) mn)
      (collapseMap hA hAB ∘ ζ) (Icc a b) ≤
    @eVariationOn ℝ _ (openCylinder δ⁻¹) mc.toUniformSpace.toTopologicalSpace
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (openCylinder δ⁻¹) mc) ζ (Icc a b) at hc
  have hs : @eVariationOn ℝ _ (openCylinder δ⁻¹) mc.toUniformSpace.toTopologicalSpace
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (openCylinder δ⁻¹) mc) ζ (Icc a b) =
      α * @eVariationOn ℝ _ d.controlledImage mi.toUniformSpace.toTopologicalSpace
        (@PseudoEMetricSpace.toWeakPseudoEMetricSpace d.controlledImage mi) γ (Icc a b) := by
    apply @eVariationOn_eq_mul_of_edist _ _ mc mi ζ γ (Icc a b) α
    intro t u
    exact controlledChart_symm_edist d (γ t) (γ u)
  have ht : @eVariationOn ℝ _ (insertionBall δ⁻¹) mh.toUniformSpace.toTopologicalSpace
      (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall δ⁻¹) mh)
      (d.positiveSideCollapseMap hA hAB ∘ γ) (Icc a b) =
      β * @eVariationOn ℝ _ (insertionBall δ⁻¹) mn.toUniformSpace.toTopologicalSpace
        (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall δ⁻¹) mn)
        (collapseMap hA hAB ∘ ζ) (Icc a b) := by
    apply @eVariationOn_eq_mul_of_edist _ _ mh mn
      (d.positiveSideCollapseMap hA hAB ∘ γ) (collapseMap hA hAB ∘ ζ) (Icc a b) β
    intro t u
    exact edistOf_scale (metricScalarAt g x₀)⁻¹ (inv_pos.mpr d.scalar_pos) n
      (collapseMap hA hAB (ζ t)) (collapseMap hA hAB (ζ u))
  have hscale : β * α = 1 := by
    dsimp only [α, β]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
      ← Real.sqrt_mul (inv_pos.mpr d.scalar_pos).le,
      inv_mul_cancel₀ d.scalar_pos.ne', Real.sqrt_one, ENNReal.ofReal_one]
  change @eVariationOn ℝ _ (insertionBall δ⁻¹) mh.toUniformSpace.toTopologicalSpace
    (@PseudoEMetricSpace.toWeakPseudoEMetricSpace (insertionBall δ⁻¹) mh)
    (d.positiveSideCollapseMap hA hAB ∘ γ) (Icc a b) ≤
      @eVariationOn ℝ _ d.controlledImage mi.toUniformSpace.toTopologicalSpace
        (@PseudoEMetricSpace.toWeakPseudoEMetricSpace d.controlledImage mi) γ (Icc a b)
  rw [ht]
  exact (mul_right_mono hc).trans_eq (by
    dsimp only
    rw [hs, ← mul_assoc, hscale, one_mul])

end DifferentialGeometry.Geometry.Neck.normalizedDatum
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/StandardCap/NormalizedCollapse.lean ======
