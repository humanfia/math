-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveFieldRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductSolutionCorrespondence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Product
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionReduction
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolutionLift

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveFieldRegularity.lean ======
section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve

variable (c : ProductCurve M)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem field_smoothOn_X {J : Set ℝ} (hc : c.SmoothOn (I := I) J) :
    (c.X (I := I)).SmoothOn (I := I) J := by
  have hcover_self : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => c.coverLift p.1 p.2) (univ ×ˢ J) :=
    fun p hp => (hc.1 p hp).prodMk (hc.2 p hp).contMDiffWithinAt
  have hcover : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun p : ℝ × ℝ => c.coverLift p.1 p.2) (univ ×ˢ J) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod] at hcover_self
    exact hcover_self
  have h := ContMDiffOn.time_mfderivWithin (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))
    (N := M × ℝ) (γ := fun x t => c.coverLift x t) (s := univ) (u := J)
    (n := ∞) (m := ∞) hcover uniqueDiffOn_univ le_rfl
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at h
  intro t ht x
  have hmem : (x, t) ∈ (univ : Set ℝ) ×ˢ J := ⟨mem_univ x, ht⟩
  have hz : ContMDiffWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ (fun z : ℝ => (z, t)) univ x := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffWithinAt_id.prodMk contMDiffWithinAt_const
  have hto : MapsTo (fun z : ℝ => (z, t)) univ ((univ : Set ℝ) ×ˢ J) :=
    fun z _ => ⟨mem_univ z, ht⟩
  have hslice := (h (x, t) hmem).comp x hz hto
  rw [contMDiffWithinAt_univ] at hslice
  refine hslice.congr_of_eventuallyEq (Eventually.of_forall (fun z => ?_))
  simp only [Function.comp_apply, mfderivWithin_univ]
  rw [show ((NormedSpace.fromTangentSpace (𝕜 := ℝ) z).symm (1 : ℝ) :
      TangentSpace 𝓘(ℝ, ℝ) z) = 1 from rfl]
  exact congrArg
    (fun v => (⟨c.coverLift z t, v⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ)))
    (ProductCurve.cover_spatial_derivative (I := I) c J hc z t ht).symm

omit [CompleteSpace E] in
theorem field_smoothOn_inner [T2Space M] {J : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (V W : c.Field (I := I))
    (hV : V.SmoothOn (I := I) J) (hW : W.SmoothOn (I := I) J) :
    ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun x => c.inner g lambda x t (V x t) (W x t)) := by
  intro t ht x
  have hb : ContMDiffWithinAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ => c.coverLift z t) univ x :=
    (Bundle.contMDiffAt_totalSpace.mp (hV t ht x)).1.contMDiffWithinAt
  have hψ : ContMDiffAt 𝓘(ℝ, ℝ)
      ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)) ∞
      (fun z : ℝ => (⟨c.coverLift z t,
        (coverProductMetric (g t) lambda hlambda).inner (c.coverLift z t)⟩ :
        TotalSpace (E × ℝ →L[ℝ] E × ℝ →L[ℝ] ℝ)
          (fun p : M × ℝ =>
            TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ]
              TangentSpace (I.prod 𝓘(ℝ, ℝ)) p →L[ℝ] ℝ))) x :=
    ((coverProductMetric (g t) lambda hlambda).contMDiff.contMDiffAt).comp_contMDiffWithinAt x hb
  have htotal := ContMDiffAt.clm_bundle_apply₂ (F₁ := E × ℝ) (F₂ := E × ℝ) (F₃ := ℝ)
    (E₁ := fun p : M × ℝ => TangentSpace (I.prod 𝓘(ℝ, ℝ)) p)
    (E₂ := fun p : M × ℝ => TangentSpace (I.prod 𝓘(ℝ, ℝ)) p)
    (E₃ := fun _ : M × ℝ => ℝ) hψ (hV t ht x) (hW t ht x)
  rw [contMDiffAt_totalSpace] at htotal
  have hinner : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun z : ℝ => (coverProductMetric (g t) lambda hlambda).inner
        (c.coverLift z t) (V z t) (W z t)) x := htotal.2
  refine hinner.congr_of_eventuallyEq (Eventually.of_forall (fun z => ?_))
  simp only [ProductCurve.inner]
  exact (coverProductMetric_inner (g t) lambda hlambda (c.coverLift z t)
    (V z t) (W z t)).symm


omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem field_smoothOn_const_smul {J : Set ℝ} (a : ℝ → ℝ → ℝ)
    (ha : ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x => a x t))
    (V : c.Field (I := I)) (hV : V.SmoothOn (I := I) J) :
    Field.SmoothOn (I := I) (fun x t => a x t • V x t) J := by
  intro t ht x
  let e := trivializationAt (E × ℝ) (TangentSpace (I.prod 𝓘(ℝ, ℝ))) (c.coverLift x t)
  have hbase : c.coverLift x t ∈ e.baseSet := FiberBundle.mem_baseSet_trivializationAt _ _ _
  have hV' : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun z : ℝ => (⟨c.coverLift z t, V z t⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) x := hV t ht x
  have hb' : ContMDiffAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ => c.coverLift z t) x :=
    (Bundle.contMDiffAt_totalSpace.mp hV').1
  have hVrep : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℝ) ∞
      (fun z : ℝ => (e (⟨c.coverLift z t, V z t⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))).2) x :=
    (Bundle.contMDiffAt_totalSpace.mp hV').2
  have hsm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E × ℝ) ∞
      (fun z : ℝ => a z t • (e (⟨c.coverLift z t, V z t⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))).2) x :=
    contMDiffAt_iff_contDiffAt.mpr
      ((contMDiffAt_iff_contDiffAt.mp (ha t ht x)).smul
        (contMDiffAt_iff_contDiffAt.mp hVrep))
  rw [Bundle.contMDiffAt_totalSpace]
  refine ⟨hb', ?_⟩
  refine hsm.congr_of_eventuallyEq ?_
  filter_upwards [hb'.continuousAt.preimage_mem_nhds (e.open_baseSet.mem_nhds hbase)] with z hz
  exact (e.linear ℝ hz).map_smul (a z t) (V z t)


omit [CompleteSpace E] in
theorem field_smoothOn_invSpeed [T2Space M] {J : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) :
    ∀ t ∈ J, ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x => (c.speed g lambda x t)⁻¹) := by
  intro t ht x
  have hX : (c.X (I := I)).SmoothOn (I := I) J := c.field_smoothOn_X (I := I) hc
  have hinner := c.field_smoothOn_inner (I := I) g lambda hlambda (c.X (I := I)) (c.X (I := I))
    hX hX t ht x
  have hmet : c.inner g lambda x t (c.X x t) (c.X x t) =
      (coverProductMetric (g t) lambda hlambda).inner (c.coverLift x t)
        (c.X x t) (c.X x t) :=
    (coverProductMetric_inner (g t) lambda hlambda (c.coverLift x t) (c.X x t) (c.X x t)).symm
  have hpos : 0 < c.inner g lambda x t (c.X x t) (c.X x t) := by
    rw [hmet]
    exact (coverProductMetric (g t) lambda hlambda).pos (c.coverLift x t) (c.X x t) (hi x t ht)
  have hs : ContDiffAt ℝ ∞ (fun x => c.speed g lambda x t) x := by
    change ContDiffAt ℝ ∞
      (fun x => Real.sqrt (c.inner g lambda x t (c.X x t) (c.X x t))) x
    exact (Real.contDiffAt_sqrt (ne_of_gt hpos)).comp
      (f := fun x => c.inner g lambda x t (c.X x t) (c.X x t)) x
      (contMDiffAt_iff_contDiffAt.mp hinner)
  exact contMDiffAt_iff_contDiffAt.mpr (hs.inv (ne_of_gt (Real.sqrt_pos.2 hpos)))

omit [CompleteSpace E] in
theorem field_smoothOn_unitTangent [T2Space M] {J : Set ℝ} (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (hc : c.SmoothOn (I := I) J)
    (hi : c.ImmersedOn (I := I) J) :
    (c.unitTangent g lambda).SmoothOn (I := I) J := by
  have hX : (c.X (I := I)).SmoothOn (I := I) J := c.field_smoothOn_X (I := I) hc
  have hinv := c.field_smoothOn_invSpeed (I := I) g lambda hlambda hc hi
  have hsm := c.field_smoothOn_const_smul (I := I) (fun x t => (c.speed g lambda x t)⁻¹)
    hinv (c.X (I := I)) hX
  change Field.SmoothOn (I := I) (fun x t => (c.speed g lambda x t)⁻¹ • c.X x t) J
  exact hsm


omit [CompleteSpace E] in
theorem map_isSolutionOn_of_interval_of_isSolutionOn (A : QuotientProductAtlas I M) [T2Space M]
    [I.Boundaryless] (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    {s u : ℝ} (hsu : s < u) {J : Set ℝ} (hJ : J = Ico s u ∨ J = Icc s u)
    (hc : c.IsSolutionOn g lambda J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (g t) lambda hlambda) J := by
  let := A.charts
  let := A.smoothManifold
  have hU : (c.unitTangent g lambda).SmoothOn (I := I) J :=
    c.field_smoothOn_unitTangent (I := I) g lambda hlambda hc.smooth hc.immersed
  exact c.map_isSolutionOn_of_isSolutionOn_of_interval A g lambda hlambda hsu hJ hc hU

end ProductCurve


omit [CompleteSpace E] in
theorem product_solution_lift_of_smoothBase_of_localLift (A : QuotientProductAtlas I M)
    [T2Space M] [I.Boundaryless] (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ)
    (hlambda : 0 < lambda) (c : CurveMap (M × Surgery.Topology.Circle)) {s u : ℝ} (hsu : s < u)
    {J : Set ℝ} (hJ : J = Ico s u ∨ J = Icc s u)
    (hbase : CurveMap.SmoothOn (I := I) (fun z t => (c z t).1) J)
    (hcircle : ∀ x t, ∃ localLift : ℝ × ℝ → ℝ,
      ContDiffWithinAt ℝ ∞ localLift (univ ×ˢ univ) (x, t) ∧
      ∀ᶠ p in 𝓝[univ ×ˢ univ] (x, t),
        (localLift p : Surgery.Topology.Circle) = (c (p.1 : Surgery.Topology.Circle) p.2).2)
    (hc : letI := A.charts
      letI := A.smoothManifold
      c.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
        (fun t => quotientProductMetric A (g t) lambda hlambda) J) :
    ∃ ĉ : ProductCurve M, ĉ.IsSolutionOn g lambda J ∧
      ∀ z t, t ∈ J → ĉ.map z t = c z t := by
  let := A.charts
  let := A.smoothManifold
  set f : ℝ × ℝ → Surgery.Topology.Circle :=
    fun p => (c (p.1 : Surgery.Topology.Circle) p.2).2 with hf
  have hper : ∀ p : ℝ × ℝ, f (p.1 + 1, p.2) = f p := by
    intro p
    have h1 : ((p.1 + 1 : ℝ) : Surgery.Topology.Circle) = (p.1 : Surgery.Topology.Circle) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    simp only [f]
    rw [h1]
  have hloc : ∀ q ∈ (univ : Set ℝ) ×ˢ (univ : Set ℝ), ∃ φ : ℝ × ℝ → ℝ,
      ContDiffWithinAt ℝ ∞ φ ((univ : Set ℝ) ×ˢ univ) q ∧
      (fun p => (φ p : Surgery.Topology.Circle)) =ᶠ[𝓝[(univ : Set ℝ) ×ˢ univ] q] f :=
    fun q _ => hcircle q.1 q.2
  obtain ⟨y, d, hy_smooth, hy_lift, hy_inc⟩ :=
    DifferentialGeometry.Topology.exists_contDiffOn_addCircle_lift_of_periodic
      convex_univ univ_nonempty f hper hloc
  let yfun : ℝ → ℝ → ℝ := fun x t => y (x, t)
  let ĉ : ProductCurve M :=
    { map := c, y := yfun, degree := d,
      lift_eq := fun x t => hy_lift (x, t) ⟨trivial, trivial⟩,
      increment := fun x t => hy_inc (x, t) ⟨trivial, trivial⟩ }
  have hĉsm : ĉ.SmoothOn (I := I) J := by
    refine ⟨?_, ?_⟩
    · change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => (c (p.1 : Surgery.Topology.Circle) p.2).1) (univ ×ˢ J)
      exact hbase
    · change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => yfun p.1 p.2) (univ ×ˢ J)
      exact hy_smooth.mono fun p _ => ⟨mem_univ p.1, mem_univ p.2⟩
  have huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t := by
    intro t ht
    rcases hJ with hJ | hJ
    · rw [hJ] at ht ⊢
      exact (uniqueDiffOn_Ico s u t ht).uniqueMDiffWithinAt
    · rw [hJ] at ht ⊢
      exact (uniqueDiffOn_Icc hsu t ht).uniqueMDiffWithinAt
  have himm : ĉ.ImmersedOn (I := I) J := by
    intro x t ht
    have hXeq := ĉ.map_X_eq (I := I) A hĉsm x t ht
    have hne : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
        (ĉ.coverLift x t) (ĉ.X (I := I) x t) ≠ 0 := by
      rw [← hXeq]
      exact hc.immersed x t ht
    exact fun hzero => hne (by rw [hzero]; exact map_zero _)
  have hU : (ĉ.unitTangent g lambda).SmoothOn (I := I) J :=
    ĉ.field_smoothOn_unitTangent (I := I) g lambda hlambda hĉsm himm
  have heq : ∀ x t, t ∈ J → ĉ.velocity (I := I) J x t = ĉ.curvatureVector g lambda x t := by
    intro x t ht
    have h1 : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
        (ĉ.coverLift x t) (ĉ.velocity (I := I) J x t) =
        ĉ.map.velocity (I := I.prod 𝓘(ℝ, ℝ)) J x t :=
      (ĉ.map_velocity_eq (I := I) A J hĉsm x t ht (huniq t ht)).symm
    have h2 : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M))
        (ĉ.coverLift x t) (ĉ.curvatureVector g lambda x t) =
        ĉ.map.velocity (I := I.prod 𝓘(ℝ, ℝ)) J x t :=
      (ĉ.map_curvatureVector_eq (I := I) A g lambda hlambda hĉsm hU x t ht).trans
        (hc.equation x t ht).symm
    exact (A.cover_derivative_bijective (ĉ.coverLift x t)).injective (h1.trans h2.symm)
  exact ⟨ĉ, ⟨hĉsm, himm, heq⟩, fun _ _ _ => rfl⟩

namespace CurveMap

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem X_eq_zero_of_lift_eq {c : CurveMap M} {x t : ℝ}
    (h : ∀ y : ℝ, c.lift y t = c.lift x t) : c.X (I := I) x t = 0 := by
  have hfun : (fun y : ℝ => c.lift y t) = fun _ : ℝ => c.lift x t := funext h
  rw [CurveMap.X, hfun, mfderiv_const]
  exact IsZeroApply.zero_apply _

omit [CompleteSpace E] in
theorem not_isSolutionOn_of_eq_const {c : CurveMap M} {p : M} (h : ∀ x t, c.lift x t = p)
    {J : Set ℝ} (hJ : J.Nonempty) (g : ℝ → SmoothRiemannianMetric I M) :
    ¬ c.IsSolutionOn (I := I) g J := by
  obtain ⟨t, ht⟩ := hJ
  exact fun hc => hc.immersed 0 t ht
    (X_eq_zero_of_lift_eq (I := I) fun y => (h y t).trans (h 0 t).symm)

end CurveMap


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductCurveFieldRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductSolutionCorrespondence.lean ======
section


noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem isInvertible_of_injective_realLine (f : ℝ →L[ℝ] ℝ)
    (hf : Function.Injective f) : f.IsInvertible := by
  have hf1 : f 1 ≠ 0 := by
    intro h
    refine one_ne_zero (hf ?_)
    rw [h, map_zero]
  refine ContinuousLinearMap.IsInvertible.of_inverse
    (g := (f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) ?_ ?_
  · refine ContinuousLinearMap.ext fun x => ?_
    have hx : ∀ y : ℝ, f y = y * f 1 := fun y => by
      simpa [smul_eq_mul] using f.map_smul y (1 : ℝ)
    have hgy : ∀ y : ℝ, ((f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) y = (f 1)⁻¹ * y :=
      fun y => rfl
    rw [ContinuousLinearMap.comp_apply, hgy, hx ((f 1)⁻¹ * x),
      ContinuousLinearMap.id_apply]
    field_simp
  · refine ContinuousLinearMap.ext fun x => ?_
    have hx : ∀ y : ℝ, f y = y * f 1 := fun y => by
      simpa [smul_eq_mul] using f.map_smul y (1 : ℝ)
    have hgy : ∀ y : ℝ, ((f 1)⁻¹ • ContinuousLinearMap.id ℝ ℝ) y = (f 1)⁻¹ * y :=
      fun y => rfl
    rw [ContinuousLinearMap.comp_apply, hx x, hgy, ContinuousLinearMap.id_apply]
    field_simp

private theorem isLocalDiffeomorphAt_addCircle_coe (t : ℝ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
      (fun s : ℝ => (s : AddCircle (1 : ℝ))) t := by
  have hinv : ∀ y ∈ (univ : Set ℝ),
      (fderiv ℝ
        (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) y
          (fun s : ℝ => (s : AddCircle (1 : ℝ))))
        (extChartAt 𝓘(ℝ, ℝ) y y)).IsInvertible := by
    intro y _
    have hmd : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)
        (fun s : ℝ => (s : AddCircle (1 : ℝ))) y :=
      AddCircle.contMDiff_coe.mdifferentiableAt (by decide : (∞ : ℕ∞ω) ≠ 0)
    have hderiv : fderiv ℝ
          (writtenInExtChartAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) y
            (fun s : ℝ => (s : AddCircle (1 : ℝ))))
          (extChartAt 𝓘(ℝ, ℝ) y y) =
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => (s : AddCircle (1 : ℝ))) y := by
      rw [hmd.mfderiv_abuse, ModelWithCorners.Boundaryless.range_eq_univ, fderivWithin_univ]
    rw [hderiv]
    exact isInvertible_of_injective_realLine _
      (AddCircle.bijective_mfderiv_coe y).1
  obtain ⟨Φ, htΦ, -, hEq⟩ :=
    DifferentialGeometry.Coordinates.exists_partialDiffeomorph_of_contMDiffOn_infty
      (I := 𝓘(ℝ, ℝ)) (J := 𝓘(ℝ, ℝ)) (M := ℝ) (N := AddCircle (1 : ℝ))
      (x := t) isOpen_univ (mem_univ t) AddCircle.contMDiff_coe.contMDiffOn hinv
  exact ⟨Φ, htΦ, hEq⟩

private theorem exists_contDiffWithinAt_addCircle_lift {U : Set (ℝ × ℝ)} {q : ℝ × ℝ}
    {f : ℝ × ℝ → AddCircle (1 : ℝ)}
    (hf : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ f U q) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiffWithinAt ℝ ∞ φ U q ∧
      (fun p => (φ p : AddCircle (1 : ℝ))) =ᶠ[𝓝[U] q] f := by
  let r₀ : ℝ := ((AddCircle.equivIco (1 : ℝ) 0 (f q) : Ico (0 : ℝ) (0 + 1)) : ℝ)
  have hr₀ : (r₀ : AddCircle (1 : ℝ)) = f q :=
    AddCircle.coe_equivIco (p := (1 : ℝ)) (a := (0 : ℝ))
  obtain ⟨Φ, hqΦ, hΦ⟩ := isLocalDiffeomorphAt_addCircle_coe r₀
  have hΦq : Φ (r₀) = f q := (hΦ hqΦ).symm.trans hr₀
  have hfq : f q ∈ Φ.target := by
    rw [← hΦq]
    exact Φ.toPartialEquiv.map_source hqΦ
  refine ⟨fun p => (Φ.symm : AddCircle (1 : ℝ) → ℝ) (f p), ?_, ?_⟩
  · have hsymm : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞
        (Φ.symm : AddCircle (1 : ℝ) → ℝ) (f q) :=
      Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hfq)
    exact contMDiffWithinAt_iff_contDiffWithinAt.mp
      (hsymm.contMDiffWithinAt.comp q hf (fun _ _ => mem_univ _))
  · filter_upwards [(hf.continuousWithinAt).preimage_mem_nhdsWithin (Φ.open_target.mem_nhds hfq)]
      with p hfp
    have h1 : Φ ((Φ.symm : AddCircle (1 : ℝ) → ℝ) (f p)) = f p :=
      Φ.toPartialEquiv.right_inv' hfp
    have h2 : (((Φ.symm : AddCircle (1 : ℝ) → ℝ) (f p)) : AddCircle (1 : ℝ)) =
        Φ ((Φ.symm : AddCircle (1 : ℝ) → ℝ) (f p)) :=
      hΦ (Φ.toPartialEquiv.map_target hfp)
    exact h2.trans h1

omit [CompleteSpace E] in
private theorem contMDiff_fst_quotientProductAtlas (A : QuotientProductAtlas I M) [I.Boundaryless] :
    letI := A.charts
    letI := A.smoothManifold
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) I ∞
      (Prod.fst : M × Surgery.Topology.Circle → M) := by
  let := A.charts
  let := A.smoothManifold
  intro z
  obtain ⟨w, hw⟩ := surjective_productCoverProjection (M := M) z
  obtain ⟨Φ, hwΦ, hEqΦ⟩ := isLocalDiffeomorph_productCoverProjection (I := I) (M := M) A w
  have hzΦ : z ∈ Φ.target := by
    rw [← hw, hEqΦ hwΦ]
    exact Φ.toPartialEquiv.map_source hwΦ
  have hsmooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞
      (Prod.fst : M × Surgery.Topology.Circle → M) Φ.target := by
    refine ((contMDiff_fst (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)).comp_contMDiffOn
      Φ.symm.contMDiffOn_toFun).congr (fun z' hz' => ?_)
    have h1 : Φ (Φ.symm z') = z' := Φ.toPartialEquiv.right_inv hz'
    have h2 : productCoverProjection (Φ.symm z') = Φ (Φ.symm z') :=
      hEqΦ (Φ.toPartialEquiv.map_target hz')
    change Prod.fst z' = Prod.fst ((Φ.symm : M × Surgery.Topology.Circle → M × ℝ) z')
    calc Prod.fst z' = Prod.fst (Φ (Φ.symm z')) := by rw [h1]
      _ = Prod.fst (productCoverProjection (Φ.symm z')) := by rw [h2]
      _ = Prod.fst (Φ.symm z') := rfl
  exact hsmooth.contMDiffAt (Φ.open_target.mem_nhds hzΦ)

omit [CompleteSpace E] in
private theorem contMDiff_snd_quotientProductAtlas (A : QuotientProductAtlas I M) [I.Boundaryless] :
    letI := A.charts
    letI := A.smoothManifold
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : M × Surgery.Topology.Circle → Surgery.Topology.Circle) := by
  let := A.charts
  let := A.smoothManifold
  intro z
  obtain ⟨w, hw⟩ := surjective_productCoverProjection (M := M) z
  obtain ⟨Φ, hwΦ, hEqΦ⟩ := isLocalDiffeomorph_productCoverProjection (I := I) (M := M) A w
  have hzΦ : z ∈ Φ.target := by
    rw [← hw, hEqΦ hwΦ]
    exact Φ.toPartialEquiv.map_source hwΦ
  have hsmooth : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (Prod.snd : M × Surgery.Topology.Circle → Surgery.Topology.Circle) Φ.target := by
    refine (AddCircle.contMDiff_coe.comp_contMDiffOn
      ((contMDiff_snd (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)).comp_contMDiffOn
        Φ.symm.contMDiffOn_toFun)).congr (fun z' hz' => ?_)
    have h1 : Φ (Φ.symm z') = z' := Φ.toPartialEquiv.right_inv hz'
    have h3 : productCoverProjection (Φ.symm z') = Φ (Φ.symm z') :=
      hEqΦ (Φ.toPartialEquiv.map_target hz')
    calc (Prod.snd : M × Surgery.Topology.Circle → Surgery.Topology.Circle) z'
        = Prod.snd (Φ (Φ.symm z')) := by rw [h1]
      _ = Prod.snd (productCoverProjection (Φ.symm z')) := by rw [h3]
      _ = (((Φ.symm : M × Surgery.Topology.Circle → M × ℝ) z').2 :
          Surgery.Topology.Circle) := rfl
  exact hsmooth.contMDiffAt (Φ.open_target.mem_nhds hzΦ)

variable (A : QuotientProductAtlas I M)

omit [CompleteSpace E] in
theorem product_solution_iff [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (c : ProductCurve M) {s u : ℝ} (hsu : s < u)
    (J : Set ℝ) (hJ : J = Ico s u ∨ J = Icc s u)
    (hylift : ContinuousOn (fun p : ℝ × ℝ => c.y p.1 p.2) (univ ×ˢ J)) :
    letI := A.charts
    letI := A.smoothManifold
    c.IsSolutionOn g lambda J ↔
      c.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
        (fun t => quotientProductMetric A (g t) lambda hlambda) J := by
  let := A.charts
  let := A.smoothManifold
  have huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t :=
    fun _ ht => uniqueMDiffWithinAt_of_mem_Ico_or_Icc hsu hJ ht
  constructor
  · intro hc
    exact c.map_isSolutionOn_of_interval_of_isSolutionOn A g lambda hlambda hsu hJ hc
  · intro hm
    have hsm : c.SmoothOn (I := I) J :=
      (c.coverSmoothLift_of_continuousOn_height A J hylift) hm.smooth
    have himm : c.ImmersedOn (I := I) J :=
      (c.map_immersedOn_iff A hsm).mp hm.immersed
    have hU : (c.unitTangent g lambda).SmoothOn (I := I) J :=
      c.field_smoothOn_unitTangent (I := I) g lambda hlambda hsm himm
    exact c.isSolutionOn_of_map_isSolutionOn_of_coverSmoothLift A g lambda hlambda
      hylift hU huniq hm

omit [CompleteSpace E] in
theorem product_solution_lift [T2Space M] [I.Boundaryless]
    (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (c : CurveMap (M × Surgery.Topology.Circle)) {s u : ℝ}
    (hsu : s < u)
    (J : Set ℝ) (hJ : J = Ico s u ∨ J = Icc s u)
    (hc : letI := A.charts
      letI := A.smoothManifold
      c.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (g t) lambda hlambda) J) :
    ∃ ĉ : ProductCurve M, ĉ.IsSolutionOn g lambda J ∧
      ∀ z t, t ∈ J → ĉ.map z t = c z t := by
  classical
  let := A.charts
  let := A.smoothManifold
  set f : ℝ × ℝ → Surgery.Topology.Circle :=
    fun p => (c (p.1 : Surgery.Topology.Circle) p.2).2 with hf
  have hconvJ : Convex ℝ J := by
    rcases hJ with rfl | rfl
    · exact convex_Ico s u
    · exact convex_Icc s u
  have hneJ : J.Nonempty := by
    rcases hJ with rfl | rfl
    · exact ⟨s, left_mem_Ico.mpr hsu⟩
    · exact ⟨s, left_mem_Icc.mpr hsu.le⟩
  have hper : ∀ p : ℝ × ℝ, f (p.1 + 1, p.2) = f p := by
    intro p
    have h1 : ((p.1 + 1 : ℝ) : Surgery.Topology.Circle) = (p.1 : Surgery.Topology.Circle) := by
      rw [AddCircle.coe_add, AddCircle.coe_period, add_zero]
    simp only [f]
    rw [h1]
  have hloc : ∀ q ∈ (univ : Set ℝ) ×ˢ J, ∃ φ : ℝ × ℝ → ℝ,
      ContDiffWithinAt ℝ ∞ φ ((univ : Set ℝ) ×ˢ J) q ∧
      (fun p => (φ p : Surgery.Topology.Circle)) =ᶠ[𝓝[(univ : Set ℝ) ×ˢ J] q] f := by
    intro q hq
    have hfcont : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ f
        ((univ : Set ℝ) ×ˢ J) q := by
      have h := ContMDiffWithinAt.comp q
        (contMDiff_snd_quotientProductAtlas (I := I) (M := M) A).contMDiffAt (hc.smooth q hq)
        (fun _ _ => mem_univ _)
      exact h
    exact exists_contDiffWithinAt_addCircle_lift hfcont
  obtain ⟨y, d, hy_smooth, hy_lift, hy_inc⟩ :=
    DifferentialGeometry.Topology.exists_contDiffOn_addCircle_lift_of_periodic
      hconvJ hneJ f hper hloc
  have hdclean : ∀ x : ℝ,
      (((d : ℝ) * (⌊x⌋ : ℝ) : ℝ) : Surgery.Topology.Circle) = 0 := by
    intro x
    have hcast : (d : ℝ) * (⌊x⌋ : ℝ) = ((d * ⌊x⌋ : ℤ) : ℝ) := by push_cast; ring
    rw [hcast, ← zsmul_one (d * ⌊x⌋), AddCircle.coe_zsmul (p := (1 : ℝ)) (x := (1 : ℝ)),
      AddCircle.coe_period, smul_zero]
  let yfun : ℝ → ℝ → ℝ :=
    fun x t => if t ∈ J then y (x, t) else (d : ℝ) * (⌊x⌋ : ℝ)
  let map : CurveMap (M × Surgery.Topology.Circle) :=
    fun z t => if t ∈ J then c z t else ((c 0 0).1, 0)
  have hyfun_on : ∀ x t, t ∈ J → yfun x t = y (x, t) := by
    intro x t ht
    change (if t ∈ J then y (x, t) else (d : ℝ) * (⌊x⌋ : ℝ)) = y (x, t)
    rw [ite_eq_left ht]
  have hyfun_off : ∀ x t, t ∉ J → yfun x t = (d : ℝ) * (⌊x⌋ : ℝ) := by
    intro x t ht
    change (if t ∈ J then y (x, t) else (d : ℝ) * (⌊x⌋ : ℝ)) = (d : ℝ) * (⌊x⌋ : ℝ)
    rw [ite_eq_right ht]
  have hmap_eq : ∀ z t, t ∈ J → map z t = c z t := by
    intro z t ht
    change (if t ∈ J then c z t else ((c 0 0).1, 0)) = c z t
    rw [ite_eq_left ht]
  have hmap_off : ∀ z t, t ∉ J → map z t = ((c 0 0).1, 0) := by
    intro z t ht
    change (if t ∈ J then c z t else ((c 0 0).1, 0)) = ((c 0 0).1, 0)
    rw [ite_eq_right ht]
  have hlift_eq : ∀ x t,
      (yfun x t : Surgery.Topology.Circle) = (map (x : Surgery.Topology.Circle) t).2 := by
    intro x t
    by_cases ht : t ∈ J
    · rw [hyfun_on x t ht, hmap_eq (x : Surgery.Topology.Circle) t ht]
      exact hy_lift (x, t) ⟨trivial, ht⟩
    · rw [hyfun_off x t ht, hmap_off (x : Surgery.Topology.Circle) t ht]
      exact hdclean x
  have hinc : ∀ x t, yfun (x + 1) t = yfun x t + d := by
    intro x t
    by_cases ht : t ∈ J
    · rw [hyfun_on (x + 1) t ht, hyfun_on x t ht]
      exact hy_inc (x, t) ⟨trivial, ht⟩
    · rw [hyfun_off (x + 1) t ht, hyfun_off x t ht]
      rw [Int.floor_add_one]
      push_cast
      ring
  let ĉ : ProductCurve M :=
    { map := map, y := yfun, degree := d, lift_eq := hlift_eq, increment := hinc }
  have hĉsm : ĉ.SmoothOn (I := I) J := by
    refine ⟨?_, ?_⟩
    · change ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
        (fun p : ℝ × ℝ => (map (p.1 : Surgery.Topology.Circle) p.2).1) (univ ×ˢ J)
      have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞
          (fun p : ℝ × ℝ => (c.lift p.1 p.2).1) (univ ×ˢ J) :=
        (contMDiff_fst_quotientProductAtlas (I := I) (M := M) A).comp_contMDiffOn hc.smooth
      refine h2.congr (fun p hp => ?_)
      change ((if p.2 ∈ J then c (p.1 : Surgery.Topology.Circle) p.2
          else ((c 0 0).1, 0)) : M × Surgery.Topology.Circle).1 = (c.lift p.1 p.2).1
      rw [ite_eq_left hp.2]
      rfl
    · change ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => yfun p.1 p.2) (univ ×ˢ J)
      exact hy_smooth.congr (fun p hp => hyfun_on p.1 p.2 hp.2)
  have himm : ĉ.ImmersedOn (I := I) J := by
    intro x t ht
    have hXeq := ĉ.map_X_eq (I := I) A hĉsm x t ht
    have hmapX : map.X (I := I.prod 𝓘(ℝ, ℝ)) x t = c.X (I := I.prod 𝓘(ℝ, ℝ)) x t :=
      CurveMap.X_congr (I := I.prod 𝓘(ℝ, ℝ)) (c := map) (d := c) (t := t)
        (fun z => hmap_eq z t ht) x
    have hne : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
        (productCoverProjection (M := M)) (ĉ.coverLift x t) (ĉ.X (I := I) x t) ≠ 0 := by
      rw [← hXeq, hmapX]
      exact hc.immersed x t ht
    exact fun hzero => hne (by rw [hzero]; exact map_zero _)
  have hU : (ĉ.unitTangent g lambda).SmoothOn (I := I) J :=
    ĉ.field_smoothOn_unitTangent (I := I) g lambda hlambda hĉsm himm
  have hyc : ContinuousOn (fun p : ℝ × ℝ => ĉ.y p.1 p.2) (univ ×ˢ J) := by
    refine hy_smooth.continuousOn.congr (fun p hp => ?_)
    change yfun p.1 p.2 = y (p.1, p.2)
    exact hyfun_on p.1 p.2 hp.2
  have hm : ĉ.map.IsSolutionOn (I := I.prod 𝓘(ℝ, ℝ))
      (fun t => quotientProductMetric A (g t) lambda hlambda) J :=
    CurveMap.isSolutionOn_congr (I := I.prod 𝓘(ℝ, ℝ)) (M := M × Surgery.Topology.Circle)
      (fun x t ht => hmap_eq _ _ ht) hc
  have huniq : ∀ t ∈ J, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) J t :=
    fun _ ht => uniqueMDiffWithinAt_of_mem_Ico_or_Icc hsu hJ ht
  exact ⟨ĉ, ĉ.isSolutionOn_of_map_isSolutionOn_of_coverSmoothLift A g lambda hlambda
    hyc hU huniq hm, hmap_eq⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductSolutionCorrespondence.lean ======
