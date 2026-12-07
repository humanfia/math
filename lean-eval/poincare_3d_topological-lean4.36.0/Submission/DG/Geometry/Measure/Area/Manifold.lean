-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Measure/Area/ManifoldMeasurable.lean, DifferentialGeometry/Geometry/Measure/Area/Manifold.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Submission.DG.Geometry.Measure.Area.ManifoldDensity
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Submission.DG.Geometry.Measure.Area.EuclideanDisk

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/ManifoldMeasurable.lean ======
section










noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem continuousOn_tangentTwoJacobian {X : Type*} [TopologicalSpace X]
    (g : SmoothRiemannianMetric I M) {b : X → M}
    {v w : ∀ x, TangentSpace I (b x)} {s : Set X}
    (hv : ContinuousOn (fun x => TotalSpace.mk' E (b x) (v x)) s)
    (hw : ContinuousOn (fun x => TotalSpace.mk' E (b x) (w x)) s) :
    ContinuousOn (fun x => tangentTwoJacobian g (v x) (w x)) s := by
  let cg := g.toContinuousRiemannianMetric
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨cg.toRiemannianMetric⟩
  exact (((hv.inner_bundle hv).mul (hw.inner_bundle hw)).sub
    ((hv.inner_bundle hw).pow 2)).sqrt

section Chart

variable {N : Type*} [TopologicalSpace N] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ N]

set_option backward.isDefEq.respectTransparency false in
theorem continuousOn_chart_derivative_apply (p : N) (v : ℂ) :
    ContinuousOn (fun q : E × (ℂ →L[ℝ] E) =>
      (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, E) (chartAt E p).symm q.1 (q.2 v) :
        TotalSpace E (TangentSpace 𝓘(ℝ, E) : N → Type _)))
      (Prod.fst ⁻¹' (chartAt E p).target) := by
  have hs := (chartAt E p).open_target
  have ht := (contMDiffOn_chart_symm (I := 𝓘(ℝ, E)) (x := p) (n := ∞)).continuousOn_tangentMapWithin
    (by simp) hs.uniqueMDiffOn
  have hv : Continuous (fun q : E × (ℂ →L[ℝ] E) =>
      (TotalSpace.mk' E q.1 (q.2 v) : TangentBundle 𝓘(ℝ, E) E)) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, E)).symm.continuous.comp
      (continuous_fst.prodMk (continuous_snd.clm_apply continuous_const))
  have hcomp := ht.comp hv.continuousOn
    (fun q (hq : q ∈ Prod.fst ⁻¹' (chartAt E p).target) => hq)
  apply hcomp.congr
  intro q hq
  dsimp only [Function.comp_apply, tangentMapWithin]
  rw [mfderivWithin_of_mem_nhds (hs.mem_nhds hq)]

theorem continuousOn_chartAreaDensity (g : SmoothRiemannianMetric 𝓘(ℝ, E) N)
    (p : N) : ContinuousOn (fun q : E × (ℂ →L[ℝ] E) => chartAreaDensity g p q.1 q.2)
      (Prod.fst ⁻¹' (chartAt E p).target) :=
  continuousOn_tangentTwoJacobian g (continuousOn_chart_derivative_apply p 1)
    (continuousOn_chart_derivative_apply p Complex.I)

variable [FiniteDimensional ℝ E]

theorem measurable_riemannianAreaDensity_in_chart
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) {u : ℂ → N} (hu : Continuous u) (p : N) :
    Measurable (fun z : u ⁻¹' (chartAt E p).source => riemannianAreaDensity g u z) := by
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  have hc : ContinuousOn ((chartAt E p) ∘ u) (u ⁻¹' (chartAt E p).source) :=
    (chartAt E p).continuousOn.comp hu.continuousOn (fun _ hz => hz)
  have hm : Measurable (fun z : u ⁻¹' (chartAt E p).source =>
      ((chartAt E p) (u z), fderiv ℝ ((chartAt E p) ∘ u) z)) :=
    (continuousOn_iff_continuous_domRestrict.mp hc).measurable.prodMk
      ((measurable_fderiv ℝ ((chartAt E p) ∘ u)).comp measurable_subtype_coe)
  have hmt := hm.subtype_mk
    (p := fun q : E × (ℂ →L[ℝ] E) => q.1 ∈ (chartAt E p).target)
    (h := fun z => (chartAt E p).map_source z.property)
  have hd := (continuousOn_iff_continuous_domRestrict.mp
    (continuousOn_chartAreaDensity g p)).measurable.comp hmt
  convert hd using 1
  funext z
  exact riemannianAreaDensity_eq_chart g p hu.continuousAt z.property




theorem measurable_riemannianAreaDensity
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) N) {u : ℂ → N} (hu : Continuous u) :
    Measurable (riemannianAreaDensity g u) := by
  classical
  let U : ℂ → Set ℂ := fun z => u ⁻¹' (chartAt E (u z)).source
  have hU : ∀ z, IsOpen (U z) := fun z => (chartAt E (u z)).open_source.preimage hu
  have hcover : (univ : Set ℂ) ⊆ ⋃ z, U z := by
    intro z _
    exact mem_iUnion.mpr ⟨z, mem_chart_source E (u z)⟩
  obtain ⟨r, hr, hrc⟩ := isLindelof_univ.elim_countable_subcover U hU hcover
  let : Countable r := hr.to_subtype
  have hrcover : ⋃ z : r, U z = univ := by
    apply eq_univ_of_univ_subset
    intro z hz
    obtain ⟨w, hwr, hzw⟩ := mem_iUnion₂.mp (hrc hz)
    exact mem_iUnion.mpr ⟨⟨w, hwr⟩, hzw⟩
  let f : (z : r) → U z → ℝ := fun _ w => riemannianAreaDensity g u w
  have hf : ∀ z, Measurable (f z) := fun z =>
    measurable_riemannianAreaDensity_in_chart g hu (u z)
  have heq : ∀ (i j : r) (z : ℂ) (hi : z ∈ U i) (hj : z ∈ U j),
      f i ⟨z, hi⟩ = f j ⟨z, hj⟩ := fun _ _ _ _ _ => rfl
  have hm := measurable_liftCover (fun z : r => U z)
    (fun z => (hU z).measurableSet) f hf heq hrcover
  convert hm using 1
  funext z
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hrcover.symm ▸ mem_univ z)
  exact (liftCover_of_mem (S := fun z : r => U z) (f := f) hi).symm

end Chart

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/ManifoldMeasurable.lean ======

-- ====== begin DifferentialGeometry/Geometry/Measure/Area/Manifold.lean ======
section











noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


def riemannianArea (g : SmoothRiemannianMetric I M) (u : ℂ → M) (s : Set ℂ) : ℝ :=
  ∫ z in s, riemannianAreaDensity g u z

theorem riemannianArea_nonneg (g : SmoothRiemannianMetric I M)
    (u : ℂ → M) (s : Set ℂ) : 0 ≤ riemannianArea g u s :=
  integral_nonneg (fun z => riemannianAreaDensity_nonneg g u z)

@[simp] theorem riemannianArea_const (g : SmoothRiemannianMetric I M)
    (q : M) (s : Set ℂ) : riemannianArea g (fun _ => q) s = 0 := by
  simp [riemannianArea]

theorem riemannianArea_scaleMetric (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (u : ℂ → M) (s : Set ℂ) :
    riemannianArea (scaleMetric c hc g) u s = c * riemannianArea g u s := by
  simp only [riemannianArea, riemannianAreaDensity_scaleMetric, integral_const_mul]


def riemannianDiskArea (g : SmoothRiemannianMetric I M) (u : closedDisk → M) : ℝ :=
  riemannianArea g (diskExtension u) (Metric.closedBall 0 1)



theorem riemannianDiskArea_eq_of_extension (g : SmoothRiemannianMetric I M)
    (u : closedDisk → M) (U : ℂ → M) (hU : ∀ z : closedDisk, U z = u z) :
    riemannianDiskArea g u = riemannianArea g U (Metric.closedBall 0 1) := by
  apply integral_congr_ae
  filter_upwards [ae_disk_interior] with z hz
  apply riemannianAreaDensity_congr
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  have hw' := Metric.ball_subset_closedBall hw
  exact (diskExtension_coe u ⟨w, hw'⟩).trans (hU ⟨w, hw'⟩).symm

theorem riemannianDiskArea_nonneg (g : SmoothRiemannianMetric I M)
    (u : closedDisk → M) : 0 ≤ riemannianDiskArea g u := riemannianArea_nonneg _ _ _

@[simp] theorem riemannianDiskArea_const (g : SmoothRiemannianMetric I M)
    (q : M) : riemannianDiskArea g (fun _ => q) = 0 := riemannianArea_const _ _ _

theorem riemannianDiskArea_scaleMetric (g : SmoothRiemannianMetric I M)
    (c : ℝ) (hc : 0 < c) (u : closedDisk → M) :
    riemannianDiskArea (scaleMetric c hc g) u = c * riemannianDiskArea g u :=
  riemannianArea_scaleMetric _ _ _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem continuousOn_riemannianAreaDensity (g : SmoothRiemannianMetric I M)
    {u : ℂ → M} {s : Set ℂ} (hs : IsOpen s) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u s) :
    ContinuousOn (riemannianAreaDensity g u) s := by
  have ht := hu.continuousOn_tangentMapWithin le_rfl hs.uniqueMDiffOn
  have hv (v : ℂ) : ContinuousOn (fun z : ℂ =>
      TotalSpace.mk' E (u z) (mfderiv 𝓘(ℝ, ℂ) I u z v)) s := by
    have hinput : Continuous (fun z : ℂ =>
        (TotalSpace.mk' ℂ z v : TangentBundle 𝓘(ℝ, ℂ) ℂ)) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
        (continuous_id.prodMk continuous_const)
    have hc := ht.comp hinput.continuousOn (fun _ hz => hz)
    apply hc.congr
    intro z hz
    dsimp only [Function.comp_apply, tangentMapWithin]
    rw [mfderivWithin_of_mem_nhds (hs.mem_nhds hz)]
  exact continuousOn_tangentTwoJacobian g (hv 1) (hv Complex.I)



theorem integrableOn_riemannianAreaDensity_of_contMDiffOn
    (g : SmoothRiemannianMetric I M) {u : ℂ → M} {s K : Set ℂ}
    (hs : IsOpen s) (hu : ContMDiffOn 𝓘(ℝ, ℂ) I 1 u s)
    (hK : IsCompact K) (hKs : K ⊆ s) : IntegrableOn (riemannianAreaDensity g u) K :=
  ((continuousOn_riemannianAreaDensity g hs hu).mono hKs).integrableOn_compact hK


theorem riemannianArea_union (g : SmoothRiemannianMetric I M)
    (u : ℂ → M) {s t : Set ℂ} (hs : IntegrableOn (riemannianAreaDensity g u) s)
    (ht : IntegrableOn (riemannianAreaDensity g u) t)
    (hst : AEDisjoint volume s t) (htm : MeasurableSet t) :
    riemannianArea g u (s ∪ t) = riemannianArea g u s + riemannianArea g u t :=
  setIntegral_union₀ hst htm.nullMeasurableSet hs ht

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/Measure/Area/Manifold.lean ======
