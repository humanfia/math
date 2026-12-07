import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

open Bundle
open scoped ContDiff Manifold

namespace Submission.GeodesicODE

noncomputable abbrev MetricCoeff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :=
  (x : M) → TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ

noncomputable abbrev CoordMetric (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] ℝ

noncomputable abbrev CoordChristoffel (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E → E →L[ℝ] E →L[ℝ] E

noncomputable abbrev MetricDeriv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] E →L[ℝ] ℝ

noncomputable abbrev KoszulForm (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] :=
  E →L[ℝ] E →L[ℝ] StrongDual ℝ E

noncomputable local instance nestedContinuousLinearMapNormed₂
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] ℝ)) := by
  letI : NormedAddCommGroup (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
      (E := E) (F := ℝ) (σ₁₂ := RingHom.id ℝ)
  exact ContinuousLinearMap.toNormedAddCommGroup
    (E := E) (F := E →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ)

noncomputable local instance nestedContinuousLinearMapNormed₃
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedAddCommGroup (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))) :=
  ContinuousLinearMap.toNormedAddCommGroup
    (E := E) (F := E →L[ℝ] (E →L[ℝ] ℝ)) (σ₁₂ := RingHom.id ℝ)

noncomputable local instance nestedContinuousLinearMapSpace₂
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] (E →L[ℝ] ℝ)) :=
  ContinuousLinearMap.toNormedSpace
    (E := E) (F := E →L[ℝ] ℝ) (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable local instance nestedContinuousLinearMapSpace₃
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    NormedSpace ℝ (E →L[ℝ] (E →L[ℝ] (E →L[ℝ] ℝ))) :=
  ContinuousLinearMap.toNormedSpace
    (E := E) (F := E →L[ℝ] (E →L[ℝ] ℝ))
      (σ₁₂ := RingHom.id ℝ) (𝕜' := ℝ)

noncomputable abbrev CoordField (E : Type*) := E × E → E × E

noncomputable abbrev GeodesicSpray {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] :=
  (z : TangentBundle I M) → TangentSpace I.tangent z

noncomputable abbrev MetricFiber {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :=
  TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ

noncomputable def metricCoefficients
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    MetricCoeff I M :=
  Classical.choose
    (IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
      (E := fun x : M => TangentSpace I x))

theorem metricCoefficients_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun x => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (metricCoefficients I M x)) :=
  (Classical.choose_spec
    (IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
      (E := fun x : M => TangentSpace I x))).1

theorem inner_eq_metricCoefficients
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (x : M) (v w : TangentSpace I x) :
    inner ℝ v w = metricCoefficients I M x v w :=
  (Classical.choose_spec
    (IsContMDiffRiemannianBundle.exists_contMDiff (IB := I) (n := ∞) (F := E)
      (E := fun x : M => TangentSpace I x))).2 x v w

noncomputable def metricInCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p x : M) : E →L[ℝ] E →L[ℝ] ℝ :=
  (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (MetricFiber I) p
    ⟨x, metricCoefficients I M x⟩).2

theorem metricInCoordinates_contMDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (metricInCoordinates I M p) p := by
  have h := (metricCoefficients_contMDiff I M).contMDiffAt (x := p)
  rw [contMDiffAt_section] at h
  exact h

theorem metricInCoordinates_contMDiffAt_of_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p x : M)
    (hx : x ∈ (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (MetricFiber I) p).baseSet) :
    ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (metricInCoordinates I M p) x := by
  have h := (metricCoefficients_contMDiff I M).contMDiffAt (x := x)
  change ContMDiffAt I 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞
    (fun y => (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (MetricFiber I) p
      ⟨y, metricCoefficients I M y⟩).2) x
  exact ((Trivialization.contMDiffAt_section_iff
    (IB := I) (E := MetricFiber I) (s := metricCoefficients I M)
    (x₀ := x)
    (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (MetricFiber I) p) hx).mp h)

noncomputable def coordMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : CoordMetric E :=
  metricInCoordinates I M p ∘ (extChartAt I p).symm

theorem coordMetric_contMDiffWithinAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) :
    ContMDiffWithinAt 𝓘(ℝ, E) 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ) ∞ (coordMetric I M p)
      (Set.range I) (extChartAt I p p) :=
  contMDiffAt_iff_source.mp (metricInCoordinates_contMDiffAt I M p)

theorem coordMetric_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) :
    ContDiffAt ℝ ∞ (coordMetric I M p) (extChartAt I p p) := by
  have h := coordMetric_contMDiffWithinAt I M p
  rw [I.range_eq_univ, contMDiffWithinAt_univ] at h
  exact h.contDiffAt

set_option synthInstance.maxHeartbeats 100000 in
theorem coordMetric_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) :
    ContDiffOn ℝ ∞ (coordMetric I M p) (extChartAt I p).target := by
  intro u hu
  have hx : (extChartAt I p).symm u ∈ (chartAt H p).source := by
    simpa [extChartAt_source] using (extChartAt I p).map_target hu
  have hbase :
      (extChartAt I p).symm u ∈
        (trivializationAt (E →L[ℝ] E →L[ℝ] ℝ) (MetricFiber I) p).baseSet := by
    simpa using hx
  have hmetric := metricInCoordinates_contMDiffAt_of_mem I M p _ hbase
  have hchart := contMDiffWithinAt_extChartAt_symm_target (n := ∞) p hu
  exact (hmetric.comp_contMDiffWithinAt u hchart).contDiffWithinAt

noncomputable def modelToTangent
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p x : M) (v : E) : TangentSpace I x :=
  (trivializationAt E (TangentSpace I) p).symm x v

noncomputable def coordinateChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : M) : E → E :=
  extChartAt I q ∘ (extChartAt I p).symm

noncomputable def coordinateChangeSource
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : M) : Set E :=
  ((extChartAt I p).symm ≫ extChartAt I q).source

theorem isOpen_coordinateChangeSource
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : M) : IsOpen (coordinateChangeSource I p q) := by
  rw [isOpen_iff_mem_nhds]
  intro u hu
  change u ∈ (I.extendCoordChange (chartAt H p) (chartAt H q)).source at hu
  change (I.extendCoordChange (chartAt H p) (chartAt H q)).source ∈ nhds u
  have h := I.extendCoordChange_source_mem_nhdsWithin hu
  simpa only [I.range_eq_univ, nhdsWithin_univ] using h

noncomputable def tangentCoordinateChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : M) : E × E → E × E := fun z =>
  (coordinateChange I p q z.1, fderiv ℝ (coordinateChange I p q) z.1 z.2)

theorem coordinateChangeSource_fst
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) :
    u ∈ (extChartAt I p).target := by
  rw [coordinateChangeSource, PartialEquiv.trans_source'] at hu
  exact hu.1

theorem coordinateChangeSource_symm_mem
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) :
    (extChartAt I p).symm u ∈
      (extChartAt I p).source ∩ (extChartAt I q).source := by
  rw [coordinateChangeSource, PartialEquiv.trans_source'] at hu
  exact hu.2

theorem extChartAt_mem_coordinateChangeSource
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : M) {x : M} (hxp : x ∈ (extChartAt I p).source)
    (hxq : x ∈ (extChartAt I q).source) :
    extChartAt I p x ∈ coordinateChangeSource I p q := by
  rw [coordinateChangeSource, PartialEquiv.trans_source']
  constructor
  · exact (extChartAt I p).map_source hxp
  · change (extChartAt I p).symm (extChartAt I p x) ∈
      (extChartAt I p).source ∩ (extChartAt I q).source
    rw [(extChartAt I p).left_inv hxp]
    exact ⟨hxp, hxq⟩

theorem coordinateChange_mem_target
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) :
    coordinateChange I p q u ∈ (extChartAt I q).target := by
  change extChartAt I q ((extChartAt I p).symm u) ∈ (extChartAt I q).target
  exact (extChartAt I q).map_source (coordinateChangeSource_symm_mem I p q hu).2

theorem coordinateChange_contDiffAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) :
    ContDiffAt ℝ ∞ (coordinateChange I p q) u := by
  have h := contDiffWithinAt_ext_coord_change (I := I) (n := ∞) q p hu
  rw [I.range_eq_univ, contDiffWithinAt_univ] at h
  exact h

theorem fderiv_coordinateChange_eq_tangentCoordChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) :
    fderiv ℝ (coordinateChange I p q) u =
      tangentCoordChange I p q ((extChartAt I p).symm u) := by
  let x := (extChartAt I p).symm u
  have hsource := coordinateChangeSource_symm_mem I p q hu
  have hpu : extChartAt I p x = u :=
    (extChartAt I p).right_inv (coordinateChangeSource_fst I p q hu)
  have h := hasFDerivWithinAt_tangentCoordChange (I := I) hsource
  rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h
  have hd : fderiv ℝ (coordinateChange I p q) (extChartAt I p x) =
      tangentCoordChange I p q x := h.fderiv
  rw [hpu] at hd
  exact hd

theorem fderiv_coordinateChange_surjective
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) :
    Function.Surjective (fderiv ℝ (coordinateChange I p q) u) := by
  let x := (extChartAt I p).symm u
  have hsource := coordinateChangeSource_symm_mem I p q hu
  rw [fderiv_coordinateChange_eq_tangentCoordChange I p q hu]
  intro y
  refine ⟨tangentCoordChange I q p x y, ?_⟩
  calc
    tangentCoordChange I p q x (tangentCoordChange I q p x y) =
        tangentCoordChange I q q x y :=
      tangentCoordChange_comp (I := I)
        ⟨⟨hsource.2, hsource.1⟩, hsource.2⟩
    _ = y := tangentCoordChange_self hsource.2

theorem fderiv_tangentCoordinateChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (p q : M) {z : E × E} (hz : z.1 ∈ coordinateChangeSource I p q) (a b : E) :
    fderiv ℝ (tangentCoordinateChange I p q) z (a, b) =
      (fderiv ℝ (coordinateChange I p q) z.1 a,
        fderiv ℝ (coordinateChange I p q) z.1 b +
          fderiv ℝ (fderiv ℝ (coordinateChange I p q)) z.1 a z.2) := by
  let ψ := coordinateChange I p q
  have hψ : ContDiffAt ℝ 2 ψ z.1 :=
    (coordinateChange_contDiffAt I p q hz).of_le (by decide)
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ z.1) z.1 :=
    (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have hA' : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) z.1) z.1 :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hfirst := hψ'.comp z hasFDerivAt_fst
  have hsecond := (hA'.comp z hasFDerivAt_fst).clm_apply hasFDerivAt_snd
  have hderiv := congrArg (fun L : (E × E) →L[ℝ] E × E => L (a, b))
    (hfirst.prodMk hsecond).fderiv
  change fderiv ℝ
      (fun x : E × E =>
        (coordinateChange I p q x.1, fderiv ℝ (coordinateChange I p q) x.1 x.2))
      z (a, b) = _
  simpa [ψ] using hderiv

theorem modelToTangent_tangentCoordChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p q x : M) (hxp : x ∈ (extChartAt I p).source)
    (hxq : x ∈ (extChartAt I q).source) (v : E) :
    modelToTangent I q x (tangentCoordChange I p q x v) = modelToTangent I p x v := by
  have hxp' : x ∈ (chartAt H p).source := by
    simpa [extChartAt_source] using hxp
  have hxq' : x ∈ (chartAt H q).source := by
    simpa [extChartAt_source] using hxq
  rw [modelToTangent, modelToTangent,
    ← (trivializationAt E (TangentSpace I) q).symmL_apply (R := ℝ) hxq',
    ← (trivializationAt E (TangentSpace I) p).symmL_apply (R := ℝ) hxp',
    TangentBundle.symmL_trivializationAt_eq_core hxq',
    TangentBundle.symmL_trivializationAt_eq_core hxp']
  exact tangentCoordChange_comp
    (I := I) (v := v) ⟨⟨hxp, hxq⟩, mem_extChartAt_source x⟩

theorem coordMetric_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {u : E} (hu : u ∈ (extChartAt I p).target) (v w : E) :
    coordMetric I M p u v w =
      metricCoefficients I M ((extChartAt I p).symm u)
        (modelToTangent I p ((extChartAt I p).symm u) v)
        (modelToTangent I p ((extChartAt I p).symm u) w) := by
  have hx : (extChartAt I p).symm u ∈ (chartAt H p).source := by
    simpa [extChartAt_source] using (extChartAt I p).map_target hu
  simp only [coordMetric, metricInCoordinates, Function.comp_apply,
    hom_trivializationAt_apply]
  rw [inCoordinates_apply_eq₂ hx hx (by simp)]
  simp [modelToTangent]

theorem coordMetric_tangentCoordChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p q x : M) (hxp : x ∈ (extChartAt I p).source)
    (hxq : x ∈ (extChartAt I q).source) (v w : E) :
    coordMetric I M p (extChartAt I p x) v w =
      coordMetric I M q (extChartAt I q x)
        (tangentCoordChange I p q x v) (tangentCoordChange I p q x w) := by
  rw [coordMetric_apply I M p ((extChartAt I p).map_source hxp),
    coordMetric_apply I M q ((extChartAt I q).map_source hxq),
    (extChartAt I p).left_inv hxp, (extChartAt I q).left_inv hxq,
    modelToTangent_tangentCoordChange I p q x hxp hxq v,
    modelToTangent_tangentCoordChange I p q x hxp hxq w]

theorem coordMetric_coordinateChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) (v w : E) :
    coordMetric I M p u v w =
      coordMetric I M q (coordinateChange I p q u)
        (fderiv ℝ (coordinateChange I p q) u v)
        (fderiv ℝ (coordinateChange I p q) u w) := by
  let x := (extChartAt I p).symm u
  have hsource := coordinateChangeSource_symm_mem I p q hu
  have hpu : extChartAt I p x = u :=
    (extChartAt I p).right_inv (coordinateChangeSource_fst I p q hu)
  have hderiv : fderiv ℝ (coordinateChange I p q) u = tangentCoordChange I p q x := by
    rw [← hpu]
    have h := hasFDerivWithinAt_tangentCoordChange (I := I) hsource
    rw [I.range_eq_univ, hasFDerivWithinAt_univ] at h
    exact h.fderiv
  change coordMetric I M p u v w =
    coordMetric I M q (extChartAt I q x)
      (fderiv ℝ (coordinateChange I p q) u v)
      (fderiv ℝ (coordinateChange I p q) u w)
  rw [hderiv, ← hpu]
  exact coordMetric_tangentCoordChange I M p q x hsource.1 hsource.2 v w

theorem fderiv_pullbackMetric_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (ψ : E → E) (u a v w : E)
    (hg : DifferentiableAt ℝ g (ψ u)) (hψ : ContDiffAt ℝ 2 ψ u) :
    fderiv ℝ (fun y => g (ψ y) (fderiv ℝ ψ y v) (fderiv ℝ ψ y w)) u a =
      g (ψ u) (fderiv ℝ ψ u v) (fderiv ℝ (fderiv ℝ ψ) u a w) +
        (g (ψ u) (fderiv ℝ (fderiv ℝ ψ) u a v) (fderiv ℝ ψ u w) +
          fderiv ℝ g (ψ u) (fderiv ℝ ψ u a)
            (fderiv ℝ ψ u v) (fderiv ℝ ψ u w)) := by
  have hψ' : HasFDerivAt ψ (fderiv ℝ ψ u) u :=
    (hψ.differentiableAt (by norm_num)).hasFDerivAt
  have hA' : HasFDerivAt (fderiv ℝ ψ) (fderiv ℝ (fderiv ℝ ψ) u) u :=
    ((hψ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have hv' := hA'.clm_apply (hasFDerivAt_const v u)
  have hw' := hA'.clm_apply (hasFDerivAt_const w u)
  have hg' := hg.hasFDerivAt.comp u hψ'
  have hgv' := hg'.clm_apply hv'
  have hfinal := hgv'.clm_apply hw'
  have hderiv := congrArg (fun L => L a) hfinal.fderiv
  simpa only [Function.comp_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    zero_apply, map_zero, add_zero, zero_add] using hderiv

theorem fderiv_metric_apply_const
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (u a v w : E)
    (hg : DifferentiableAt ℝ g u) :
    fderiv ℝ (fun y => g y v w) u a = fderiv ℝ g u a v w := by
  have hv' := hg.hasFDerivAt.clm_apply (hasFDerivAt_const v u)
  have hw' := hv'.clm_apply (hasFDerivAt_const w u)
  have hderiv := congrArg (fun L => L a) hw'.fderiv
  simpa only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, zero_apply, map_zero, add_zero, zero_add] using hderiv

theorem fderiv_coordMetric_coordinateChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) (a v w : E) :
    fderiv ℝ (coordMetric I M p) u a v w =
      coordMetric I M q (coordinateChange I p q u)
          (fderiv ℝ (coordinateChange I p q) u v)
          (fderiv ℝ (fderiv ℝ (coordinateChange I p q)) u a w) +
        (coordMetric I M q (coordinateChange I p q u)
            (fderiv ℝ (fderiv ℝ (coordinateChange I p q)) u a v)
            (fderiv ℝ (coordinateChange I p q) u w) +
          fderiv ℝ (coordMetric I M q) (coordinateChange I p q u)
            (fderiv ℝ (coordinateChange I p q) u a)
            (fderiv ℝ (coordinateChange I p q) u v)
            (fderiv ℝ (coordinateChange I p q) u w)) := by
  have hp := coordinateChangeSource_fst I p q hu
  have hq := coordinateChange_mem_target I p q hu
  have hgp : DifferentiableAt ℝ (coordMetric I M p) u :=
    (((coordMetric_contDiffOn I M p) u hp).contDiffAt
      ((isOpen_extChartAt_target p).mem_nhds hp)).differentiableAt (by simp)
  have hgq : DifferentiableAt ℝ (coordMetric I M q) (coordinateChange I p q u) :=
    (((coordMetric_contDiffOn I M q) _ hq).contDiffAt
      ((isOpen_extChartAt_target q).mem_nhds hq)).differentiableAt (by simp)
  have hψ : ContDiffAt ℝ 2 (coordinateChange I p q) u :=
    (coordinateChange_contDiffAt I p q hu).of_le (by decide)
  have heq :
      (fun y => coordMetric I M p y v w) =ᶠ[nhds u]
        (fun y => coordMetric I M q (coordinateChange I p q y)
          (fderiv ℝ (coordinateChange I p q) y v)
          (fderiv ℝ (coordinateChange I p q) y w)) := by
    filter_upwards [(isOpen_coordinateChangeSource I p q).mem_nhds hu] with y hy
    exact coordMetric_coordinateChange I M p q hy v w
  calc
    fderiv ℝ (coordMetric I M p) u a v w =
        fderiv ℝ (fun y => coordMetric I M p y v w) u a :=
      (fderiv_metric_apply_const (coordMetric I M p) u a v w hgp).symm
    _ = fderiv ℝ (fun y => coordMetric I M q (coordinateChange I p q y)
          (fderiv ℝ (coordinateChange I p q) y v)
          (fderiv ℝ (coordinateChange I p q) y w)) u a := by
      exact congrArg (fun L : E →L[ℝ] ℝ => L a) (heq.fderiv_eq (𝕜 := ℝ))
    _ = _ := fderiv_pullbackMetric_apply (coordMetric I M q)
      (coordinateChange I p q) u a v w hgq hψ

theorem modelToTangent_ne_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (p x : M) (hx : x ∈ (chartAt H p).source) {v : E} (hv : v ≠ 0) :
    modelToTangent I p x v ≠ 0 := by
  intro hzero
  let e := trivializationAt E (TangentSpace I) p
  have hzero' : e.symmL ℝ x v = 0 := by
    simpa [e, modelToTangent, e.symmL_apply hx] using hzero
  have h := congrArg (e.continuousLinearMapAt ℝ x) hzero'
  exact hv (by simpa [e.continuousLinearMapAt_symmL hx] using h)

theorem metricCoefficients_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (x : M) (v w : TangentSpace I x) :
    metricCoefficients I M x v w = metricCoefficients I M x w v := by
  rw [← inner_eq_metricCoefficients, ← inner_eq_metricCoefficients]
  exact (real_inner_comm v w).symm

theorem metricCoefficients_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (x : M) (v : TangentSpace I x) (hv : v ≠ 0) :
    0 < metricCoefficients I M x v v := by
  rw [← inner_eq_metricCoefficients]
  exact real_inner_self_pos.mpr hv

theorem coordMetric_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {u : E} (hu : u ∈ (extChartAt I p).target) (v w : E) :
    coordMetric I M p u v w = coordMetric I M p u w v := by
  rw [coordMetric_apply I M p hu, coordMetric_apply I M p hu]
  exact metricCoefficients_symm I M _ _ _

theorem coordMetric_pos
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) {u : E} (hu : u ∈ (extChartAt I p).target) {v : E} (hv : v ≠ 0) :
    0 < coordMetric I M p u v v := by
  rw [coordMetric_apply I M p hu]
  apply metricCoefficients_pos I M
  apply modelToTangent_ne_zero I p
  · simpa [extChartAt_source] using (extChartAt I p).map_target hu
  · exact hv

noncomputable def coordMetricEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) :
    E ≃L[ℝ] StrongDual ℝ E := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  let A : E →L[ℝ] StrongDual ℝ E := coordMetric I M p u
  have hAinj : Function.Injective A := by
    intro v w hvw
    by_contra hvw_ne
    have hne : v - w ≠ 0 := sub_ne_zero.mpr hvw_ne
    have hpos := coordMetric_pos I M p hu hne
    have hzero : A (v - w) (v - w) = 0 := by
      have hmap : A (v - w) = 0 := by rw [map_sub, hvw, sub_self]
      exact congrArg (fun f : StrongDual ℝ E => f (v - w)) hmap
    exact (ne_of_gt hpos) hzero
  have hdim : Module.finrank ℝ E = Module.finrank ℝ (StrongDual ℝ E) := by
    calc
      Module.finrank ℝ E = Module.finrank ℝ (Module.Dual ℝ E) :=
        Subspace.dual_finrank_eq.symm
      _ = Module.finrank ℝ (StrongDual ℝ E) :=
        (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := ℝ)).finrank_eq
  have hAsurj : Function.Surjective A :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hAinj
  exact ContinuousLinearEquiv.ofBijective A
    (LinearMap.ker_eq_bot.mpr hAinj) (LinearMap.range_eq_top.mpr hAsurj)

@[simp]
theorem coordMetricEquiv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) (v w : E) :
    coordMetricEquiv I M p u hu v w = coordMetric I M p u v w := by
  simp [coordMetricEquiv]

noncomputable def inverseCoordMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) : StrongDual ℝ E →L[ℝ] E :=
  ContinuousLinearMap.inverse (coordMetric I M p u)

theorem inverseCoordMetric_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) :
    ContDiffOn ℝ ∞ (inverseCoordMetric I M p) (extChartAt I p).target := by
  letI : CompleteSpace E := FiniteDimensional.complete ℝ E
  intro u hu
  have hinv := contDiffAt_map_inverse (n := ∞) (coordMetricEquiv I M p u hu)
  have hmetric := coordMetric_contDiffOn I M p u hu
  exact hinv.comp_contDiffWithinAt u hmetric

theorem inverseCoordMetric_eq_coordMetricEquiv_symm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) :
    inverseCoordMetric I M p u = (coordMetricEquiv I M p u hu).symm := by
  have hcoe : (coordMetricEquiv I M p u hu : E →L[ℝ] StrongDual ℝ E) =
      coordMetric I M p u := by
    ext v w
    exact coordMetricEquiv_apply I M p u hu v w
  rw [inverseCoordMetric, ← hcoe]
  exact ContinuousLinearMap.inverse_equiv (coordMetricEquiv I M p u hu)

@[simp]
theorem inverseCoordMetric_apply_coordMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) (v : E) :
    inverseCoordMetric I M p u (coordMetric I M p u v) = v := by
  rw [inverseCoordMetric_eq_coordMetricEquiv_symm I M p u hu]
  change (coordMetricEquiv I M p u hu).symm (coordMetricEquiv I M p u hu v) = v
  exact (coordMetricEquiv I M p u hu).symm_apply_apply v

@[simp]
theorem coordMetric_apply_inverseCoordMetric
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) (v : StrongDual ℝ E) :
    coordMetric I M p u (inverseCoordMetric I M p u v) = v := by
  rw [inverseCoordMetric_eq_coordMetricEquiv_symm I M p u hu]
  change coordMetricEquiv I M p u hu
      ((coordMetricEquiv I M p u hu).symm v) = v
  exact (coordMetricEquiv I M p u hu).apply_symm_apply v

noncomputable def koszulAlgebraic
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (D : MetricDeriv E) : E →ₗ[ℝ] E →ₗ[ℝ] StrongDual ℝ E where
  toFun v :=
    { toFun := fun w => (2 : ℝ)⁻¹ •
        ((D v) w + (D w) v -
          (ContinuousLinearMap.apply ℝ ℝ w : StrongDual ℝ E →L[ℝ] ℝ).comp
            ((ContinuousLinearMap.apply ℝ (StrongDual ℝ E) v :
              (E →L[ℝ] StrongDual ℝ E) →L[ℝ] StrongDual ℝ E).comp D))
      map_add' := by
        intro w₁ w₂
        ext z
        simp
        ring
      map_smul' := by
        intro c w
        ext z
        simp
        ring }
  map_add' := by
    intro v₁ v₂
    ext w z
    simp
    ring
  map_smul' := by
    intro c v
    ext w z
    simp
    ring

noncomputable def continuousBilinearOfAlgebraic
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : E →ₗ[ℝ] E →ₗ[ℝ] F) : E →L[ℝ] E →L[ℝ] F :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := E) (F' := F)).toLinearMap.comp B)

noncomputable def koszulFromDeriv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : MetricDeriv E) : KoszulForm E :=
  continuousBilinearOfAlgebraic (koszulAlgebraic D)

@[simp]
theorem koszulFromDeriv_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : MetricDeriv E) (v w z : E) :
    koszulFromDeriv D v w z = (2 : ℝ)⁻¹ *
      (D v w z + D w v z - D z v w) := by
  simp only [koszulFromDeriv, continuousBilinearOfAlgebraic,
    LinearMap.coe_toContinuousLinearMap']
  rfl

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable def koszulOperatorLinear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    MetricDeriv E →ₗ[ℝ] KoszulForm E where
  toFun := koszulFromDeriv
  map_add' := by
    intro D₁ D₂
    ext v w z
    simp
    ring
  map_smul' := by
    intro c D
    ext v w z
    simp
    ring

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
noncomputable def koszulOperator
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
    MetricDeriv E →L[ℝ] KoszulForm E :=
  LinearMap.toContinuousLinearMap koszulOperatorLinear

@[simp]
theorem koszulOperator_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (D : MetricDeriv E) (v w z : E) :
    koszulOperator D v w z = (2 : ℝ)⁻¹ *
      (D v w z + D w v z - D z v w) := by
  change koszulFromDeriv D v w z = _
  exact koszulFromDeriv_apply D v w z

theorem koszulOperator_pullback
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (gq : E →L[ℝ] E →L[ℝ] ℝ) (Dp Dq : MetricDeriv E)
    (A : E →L[ℝ] E) (H : E →L[ℝ] E →L[ℝ] E)
    (hDp : ∀ a v w,
      Dp a v w = gq (A v) (H a w) +
        (gq (H a v) (A w) + Dq (A a) (A v) (A w)))
    (hgq : ∀ v w, gq v w = gq w v)
    (hH : ∀ v w, H v w = H w v) (v w z : E) :
    koszulOperator Dp v w z =
      koszulOperator Dq (A v) (A w) (A z) + gq (H v w) (A z) := by
  rw [koszulOperator_apply, koszulOperator_apply,
    hDp v w z, hDp w v z, hDp z v w,
    hH w v, hH z w, hH z v,
    hgq (A w) (H v z), hgq (A v) (H w z)]
  ring

noncomputable def christoffel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : CoordChristoffel E := fun u =>
  ((ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E)
    (inverseCoordMetric I M p u)).comp
    (koszulOperator (E := E) (fderiv ℝ (coordMetric I M p) u))

theorem coordMetric_christoffel
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u : E) (hu : u ∈ (extChartAt I p).target) (v w z : E) :
    coordMetric I M p u (christoffel I M p u v w) z =
      koszulOperator (fderiv ℝ (coordMetric I M p) u) v w z := by
  change coordMetric I M p u
      (inverseCoordMetric I M p u
        (koszulOperator (fderiv ℝ (coordMetric I M p) u) v w)) z = _
  rw [coordMetric_apply_inverseCoordMetric I M p u hu]

theorem christoffel_coordinateChange
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p q : M) {u : E} (hu : u ∈ coordinateChangeSource I p q) (v w : E) :
    fderiv ℝ (coordinateChange I p q) u (christoffel I M p u v w) =
      christoffel I M q (coordinateChange I p q u)
          (fderiv ℝ (coordinateChange I p q) u v)
          (fderiv ℝ (coordinateChange I p q) u w) +
        fderiv ℝ (fderiv ℝ (coordinateChange I p q)) u v w := by
  let ψ := coordinateChange I p q
  let A := fderiv ℝ ψ u
  let Hess := fderiv ℝ (fderiv ℝ ψ) u
  have hp := coordinateChangeSource_fst I p q hu
  have hq := coordinateChange_mem_target I p q hu
  have hψ : ContDiffAt ℝ 2 ψ u :=
    (coordinateChange_contDiffAt I p q hu).of_le (by decide)
  have hHess : ∀ a b, Hess a b = Hess b a :=
    hψ.isSymmSndFDerivAt (by simp)
  have hK (a b c : E) :
      koszulOperator (fderiv ℝ (coordMetric I M p) u) a b c =
        koszulOperator
            (fderiv ℝ (coordMetric I M q) (coordinateChange I p q u))
            (A a) (A b) (A c) +
          coordMetric I M q (coordinateChange I p q u) (Hess a b) (A c) := by
    apply koszulOperator_pullback
    · intro d e f
      exact fderiv_coordMetric_coordinateChange I M p q hu d e f
    · exact coordMetric_symm I M q hq
    · exact hHess
  apply (coordMetricEquiv I M q (coordinateChange I p q u) hq).injective
  ext y
  obtain ⟨z, rfl⟩ := fderiv_coordinateChange_surjective I p q hu y
  change coordMetric I M q (coordinateChange I p q u)
      (A (christoffel I M p u v w)) (A z) =
    coordMetric I M q (coordinateChange I p q u)
      (christoffel I M q (coordinateChange I p q u) (A v) (A w) + Hess v w) (A z)
  calc
    coordMetric I M q (coordinateChange I p q u)
        (A (christoffel I M p u v w)) (A z) =
      coordMetric I M p u (christoffel I M p u v w) z :=
        (coordMetric_coordinateChange I M p q hu _ _).symm
    _ = koszulOperator (fderiv ℝ (coordMetric I M p) u) v w z :=
      coordMetric_christoffel I M p u hp v w z
    _ = koszulOperator
          (fderiv ℝ (coordMetric I M q) (coordinateChange I p q u))
          (A v) (A w) (A z) +
        coordMetric I M q (coordinateChange I p q u) (Hess v w) (A z) := hK v w z
    _ = coordMetric I M q (coordinateChange I p q u)
        (christoffel I M q (coordinateChange I p q u) (A v) (A w) + Hess v w) (A z) := by
      rw [map_add, add_apply, coordMetric_christoffel I M q _ hq]

set_option maxHeartbeats 2000000 in
set_option synthInstance.maxHeartbeats 500000 in
theorem christoffel_contDiffOn_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : ContDiffOn ℝ ∞ (christoffel I M p) (extChartAt I p).target := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · letI := hE
    exact contDiffOn_of_subsingleton
  letI := hE
  letI dualGroup : NormedAddCommGroup (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI dualSpace : NormedSpace ℝ (E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  letI bilinearGroup : NormedAddCommGroup (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedAddCommGroup
  letI bilinearSpace : NormedSpace ℝ (E →L[ℝ] E →L[ℝ] ℝ) :=
    ContinuousLinearMap.toNormedSpace
  have hmetric := coordMetric_contDiffOn I M p
  have hderiv : ContDiffOn ℝ ∞ (fderiv ℝ (coordMetric I M p))
      (extChartAt I p).target :=
    hmetric.fderiv_of_isOpen (isOpen_extChartAt_target p) (by
      rw [ENat.coe_top_add_one])
  have hkoszul : ContDiffOn ℝ ∞
      (fun u => koszulOperator (E := E) (fderiv ℝ (coordMetric I M p) u))
      (extChartAt I p).target :=
    (koszulOperator (E := E)).contDiff.comp_contDiffOn hderiv
  have hpost : ContDiffOn ℝ ∞
      (fun u => (ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E)
        (inverseCoordMetric I M p u)) (extChartAt I p).target :=
    (ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E).contDiff.comp_contDiffOn
      (inverseCoordMetric_contDiffOn I M p)
  change ContDiffOn ℝ ∞
    (fun u => ((ContinuousLinearMap.compL ℝ E (StrongDual ℝ E) E)
      (inverseCoordMetric I M p u)).comp
        (koszulOperator (E := E) (fderiv ℝ (coordMetric I M p) u)))
    (extChartAt I p).target
  exact hpost.clm_comp hkoszul

theorem christoffel_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : ContDiffOn ℝ 1 (christoffel I M p) (extChartAt I p).target :=
  (christoffel_contDiffOn_top I M p).of_le (by simp)

noncomputable def coordinateField
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : CoordField E := fun z =>
  (z.2, -christoffel I M p z.1 z.2 z.2)

theorem coordinateField_compatible_fderiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p q : M) {z : E × E} (hz : z.1 ∈ coordinateChangeSource I p q) :
    fderiv ℝ (tangentCoordinateChange I p q) z (coordinateField I M p z) =
      coordinateField I M q (tangentCoordinateChange I p q z) := by
  let A := fderiv ℝ (coordinateChange I p q) z.1
  let Hess := fderiv ℝ (fderiv ℝ (coordinateChange I p q)) z.1
  change fderiv ℝ (tangentCoordinateChange I p q) z
      (z.2, -christoffel I M p z.1 z.2 z.2) =
    (A z.2,
      -christoffel I M q (coordinateChange I p q z.1) (A z.2) (A z.2))
  rw [fderiv_tangentCoordinateChange I p q hz z.2
    (-christoffel I M p z.1 z.2 z.2)]
  change (A z.2, A (-christoffel I M p z.1 z.2 z.2) + Hess z.2 z.2) =
    (A z.2,
      -christoffel I M q (coordinateChange I p q z.1) (A z.2) (A z.2))
  congr 1
  simp only [map_neg]
  rw [christoffel_coordinateChange I M p q hz z.2 z.2]
  abel

theorem coordinateField_compatible
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p q : M) {z : E × E} (hz : z.1 ∈ coordinateChangeSource I p q) :
    mfderiv 𝓘(ℝ, E × E) 𝓘(ℝ, E × E) (tangentCoordinateChange I p q) z
        (coordinateField I M p z) =
      coordinateField I M q (tangentCoordinateChange I p q z) := by
  rw [mfderiv_eq_fderiv]
  exact coordinateField_compatible_fderiv I M p q hz

noncomputable def centeredStateCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    (z : TangentBundle I M) : E × E :=
  (extChartAt I z.1 z.1, z.2)

theorem extChartAt_tangent_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (z w : TangentBundle I M) :
    extChartAt I.tangent z w =
      (extChartAt I z.1 w.1, tangentCoordChange I w.1 z.1 w.1 w.2) := by
  rfl

theorem coordinateChange_tangent_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (z z₀ : TangentBundle I M) {t : E × E}
    (ht : t ∈ coordinateChangeSource I.tangent z z₀) :
    coordinateChange I.tangent z z₀ t = tangentCoordinateChange I z.1 z₀.1 t := by
  let w := (extChartAt I.tangent z).symm t
  have hwsource := coordinateChangeSource_symm_mem I.tangent z z₀ ht
  have hzchart : w ∈ (chartAt (ModelProd H E) z).source := by
    rw [← extChartAt_source I.tangent]
    exact hwsource.1
  have hz₀chart : w ∈ (chartAt (ModelProd H E) z₀).source := by
    rw [← extChartAt_source I.tangent]
    exact hwsource.2
  have hzbase : w.1 ∈ (extChartAt I z.1).source := by
    simpa [extChartAt_source] using (TangentBundle.mem_chart_source_iff w z).mp hzchart
  have hz₀base : w.1 ∈ (extChartAt I z₀.1).source := by
    simpa [extChartAt_source] using (TangentBundle.mem_chart_source_iff w z₀).mp hz₀chart
  have htback : extChartAt I.tangent z w = t :=
    (extChartAt I.tangent z).right_inv
      (coordinateChangeSource_fst I.tangent z z₀ ht)
  have htbase : extChartAt I z.1 w.1 = t.1 := by
    have := congrArg Prod.fst htback
    simpa only [extChartAt_tangent_apply] using this
  have htvel : tangentCoordChange I w.1 z.1 w.1 w.2 = t.2 := by
    have := congrArg Prod.snd htback
    simpa only [extChartAt_tangent_apply] using this
  have htbaseSource : t.1 ∈ coordinateChangeSource I z.1 z₀.1 := by
    rw [coordinateChangeSource, PartialEquiv.trans_source']
    constructor
    · rw [← htbase]
      exact (extChartAt I z.1).map_source hzbase
    · change (extChartAt I z.1).symm t.1 ∈
        (extChartAt I z.1).source ∩ (extChartAt I z₀.1).source
      rw [← htbase, (extChartAt I z.1).left_inv hzbase]
      exact ⟨hzbase, hz₀base⟩
  change extChartAt I.tangent z₀ w = tangentCoordinateChange I z.1 z₀.1 t
  rw [extChartAt_tangent_apply]
  apply Prod.ext
  · change extChartAt I z₀.1 w.1 =
      coordinateChange I z.1 z₀.1 t.1
    rw [coordinateChange, Function.comp_apply, ← htbase,
      (extChartAt I z.1).left_inv hzbase]
  · change tangentCoordChange I w.1 z₀.1 w.1 w.2 =
      fderiv ℝ (coordinateChange I z.1 z₀.1) t.1 t.2
    rw [fderiv_coordinateChange_eq_tangentCoordChange I z.1 z₀.1 htbaseSource,
      ← htbase, (extChartAt I z.1).left_inv hzbase, ← htvel]
    exact (tangentCoordChange_comp (I := I)
      ⟨⟨mem_extChartAt_source w.1, hzbase⟩, hz₀base⟩).symm

theorem fderiv_coordinateChange_tangent_eq
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (z z₀ : TangentBundle I M) {t : E × E}
    (ht : t ∈ coordinateChangeSource I.tangent z z₀) :
    fderiv ℝ (coordinateChange I.tangent z z₀) t =
      fderiv ℝ (tangentCoordinateChange I z.1 z₀.1) t := by
  apply Filter.EventuallyEq.fderiv_eq
  filter_upwards [(isOpen_coordinateChangeSource I.tangent z z₀).mem_nhds ht] with y hy
  exact coordinateChange_tangent_eq I z z₀ hy

set_option backward.isDefEq.respectTransparency false in
theorem extChartAt_tangent_self
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
    (z : TangentBundle I M) :
    extChartAt I.tangent z z = centeredStateCoordinates I z := by
  rw [extChartAt_tangent_apply, centeredStateCoordinates,
    tangentCoordChange_self (mem_extChartAt_source z.1)]

noncomputable def geodesicSpray
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    GeodesicSpray I M := fun z =>
  coordinateField I M z.1 (centeredStateCoordinates I z)

theorem geodesicSpray_inCoordinates
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (z₀ z : TangentBundle I M) (hz : z.1 ∈ (extChartAt I z₀.1).source) :
    ((trivializationAt (E × E) (TangentSpace I.tangent) z₀)
        (⟨z, geodesicSpray I M z⟩ : TangentBundle I.tangent (TangentBundle I M))).2 =
      coordinateField I M z₀.1 (extChartAt I.tangent z₀ z) := by
  have hzchart : z ∈ (chartAt (ModelProd H E) z₀).source := by
    apply (TangentBundle.mem_chart_source_iff z z₀).mpr
    simpa [extChartAt_source] using hz
  have hztangent : z ∈ (extChartAt I.tangent z₀).source := by
    rw [extChartAt_source I.tangent]
    exact hzchart
  have hself : z ∈ (extChartAt I.tangent z).source := mem_extChartAt_source z
  have ht : centeredStateCoordinates I z ∈ coordinateChangeSource I.tangent z z₀ := by
    rw [← extChartAt_tangent_self I z]
    exact extChartAt_mem_coordinateChangeSource I.tangent z z₀ hself hztangent
  have hbase : (centeredStateCoordinates I z).1 ∈
      coordinateChangeSource I z.1 z₀.1 := by
    change extChartAt I z.1 z.1 ∈ coordinateChangeSource I z.1 z₀.1
    exact extChartAt_mem_coordinateChangeSource I z.1 z₀.1
      (mem_extChartAt_source z.1) hz
  have htransition :
      tangentCoordinateChange I z.1 z₀.1 (centeredStateCoordinates I z) =
        extChartAt I.tangent z₀ z := by
    rw [← coordinateChange_tangent_eq I z z₀ ht]
    change extChartAt I.tangent z₀
      ((extChartAt I.tangent z).symm (centeredStateCoordinates I z)) = _
    rw [← extChartAt_tangent_self I z,
      (extChartAt I.tangent z).left_inv hself]
  rw [TangentBundle.trivializationAt_apply]
  change fderivWithin ℝ (coordinateChange I.tangent z z₀)
      (Set.range I.tangent) (extChartAt I.tangent z z) (geodesicSpray I M z) = _
  rw [I.tangent.range_eq_univ, fderivWithin_univ,
    extChartAt_tangent_self I z,
    fderiv_coordinateChange_tangent_eq I z z₀ ht]
  change fderiv ℝ (tangentCoordinateChange I z.1 z₀.1)
      (centeredStateCoordinates I z)
      (coordinateField I M z.1 (centeredStateCoordinates I z)) = _
  rw [coordinateField_compatible_fderiv I M z.1 z₀.1 hbase, htransition]

theorem coordinateField_contDiffOn_top
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : ContDiffOn ℝ ∞ (coordinateField I M p)
      ((extChartAt I p).target ×ˢ Set.univ) := by
  let s : Set (E × E) := (extChartAt I p).target ×ˢ (Set.univ : Set E)
  have hchrist : ContDiffOn ℝ ∞ (fun z : E × E => christoffel I M p z.1) s := by
    exact (christoffel_contDiffOn_top I M p).comp contDiffOn_fst
      (fun _ hz => hz.1)
  have hvelocity : ContDiffOn ℝ ∞ (fun z : E × E => z.2) s := contDiffOn_snd
  have hacceleration : ContDiffOn ℝ ∞
      (fun z : E × E => christoffel I M p z.1 z.2 z.2) s :=
    (hchrist.clm_apply hvelocity).clm_apply hvelocity
  change ContDiffOn ℝ ∞
    (fun z : E × E => (z.2, -christoffel I M p z.1 z.2 z.2)) s
  exact hvelocity.prodMk hacceleration.neg

theorem coordinateField_fderiv_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : ContDiffOn ℝ 1 (fderiv ℝ (coordinateField I M p))
      ((extChartAt I p).target ×ˢ Set.univ) :=
  (coordinateField_contDiffOn_top I M p).fderiv_of_isOpen
    ((isOpen_extChartAt_target p).prod isOpen_univ) (by
      change ((2 : ℕ∞) : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω)
      exact WithTop.coe_le_coe.2 le_top)

theorem coordinateField_contDiffOn
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) : ContDiffOn ℝ 1 (coordinateField I M p)
      ((extChartAt I p).target ×ˢ Set.univ) :=
  (coordinateField_contDiffOn_top I M p).of_le (by simp)

theorem geodesicSpray_contMDiff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)] :
    CMDiff 1 (fun z : TangentBundle I M =>
      (⟨z, geodesicSpray I M z⟩ : TangentBundle I.tangent (TangentBundle I M))) := by
  intro z₀
  rw [Bundle.contMDiffAt_section z₀]
  have htarget : extChartAt I.tangent z₀ z₀ ∈
      (extChartAt I z₀.1).target ×ˢ (Set.univ : Set E) := by
    rw [extChartAt_tangent_self I z₀, centeredStateCoordinates]
    exact ⟨mem_extChartAt_target z₀.1, Set.mem_univ z₀.2⟩
  have hfield : ContDiffAt ℝ 1 (coordinateField I M z₀.1)
      (extChartAt I.tangent z₀ z₀) :=
    ((coordinateField_contDiffOn I M z₀.1) _ htarget).contDiffAt
      ((isOpen_extChartAt_target z₀.1).prod isOpen_univ |>.mem_nhds htarget)
  have hcomposition : ContMDiffAt I.tangent 𝓘(ℝ, E × E) 1
      (coordinateField I M z₀.1 ∘ extChartAt I.tangent z₀) z₀ :=
    hfield.comp_contMDiffAt contMDiffAt_extChartAt
  apply hcomposition.congr_of_eventuallyEq
  filter_upwards [extChartAt_source_mem_nhds (I := I.tangent) z₀] with z hz
  have hzchart : z ∈ (chartAt (ModelProd H E) z₀).source := by
    rw [← extChartAt_source I.tangent]
    exact hz
  have hzbaseChart := (TangentBundle.mem_chart_source_iff z z₀).mp hzchart
  have hzbase : z.1 ∈ (extChartAt I z₀.1).source := by
    rw [extChartAt_source]
    exact hzbaseChart
  exact geodesicSpray_inCoordinates I M z₀ z hzbase

theorem coordinateField_velocity_homogeneous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (p : M) (u v : E) (r : ℝ) :
    coordinateField I M p (u, r • v) =
      (r • v, r ^ 2 • (coordinateField I M p (u, v)).2) := by
  simp [coordinateField, smul_smul, pow_two]

theorem geodesicSpray_velocity_homogeneous
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (x : M) (v : TangentSpace I x) (r : ℝ) :
    geodesicSpray I M (⟨x, r • v⟩ : TangentBundle I M) =
      (r • v, r ^ 2 • (geodesicSpray I M (⟨x, v⟩ : TangentBundle I M)).2) := by
  exact coordinateField_velocity_homogeneous I M x (extChartAt I x x) v r

noncomputable def tangentToModelLinearEquiv
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M) :
    TangentSpace I x ≃ₗ[ℝ] E where
  toFun v := v
  invFun v := v
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def metricToDual
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    (x : M) :
    TangentSpace I x ≃L[ℝ] StrongDual ℝ (TangentSpace I x) :=
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    FiniteDimensional.of_injective (tangentToModelLinearEquiv I x).toLinearMap
      (tangentToModelLinearEquiv I x).injective
  letI : CompleteSpace (TangentSpace I x) := FiniteDimensional.complete ℝ _
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).toContinuousLinearEquiv

theorem metricToDual_apply
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
    [RiemannianBundle (fun x : M => TangentSpace I x)]
    [IsContMDiffRiemannianBundle I ∞ E (fun x : M => TangentSpace I x)]
    (x : M) (v w : TangentSpace I x) :
    metricToDual I M x v w = metricCoefficients I M x v w := by
  rw [← inner_eq_metricCoefficients]
  simp [metricToDual]

end Submission.GeodesicODE
