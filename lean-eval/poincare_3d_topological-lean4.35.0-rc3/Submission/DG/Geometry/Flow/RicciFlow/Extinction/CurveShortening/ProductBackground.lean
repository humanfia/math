-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductGeometry.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductBackground.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Product
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BackgroundBounds
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Bounds.Ricci.Trace
import Submission.DG.Geometry.Curvature.DimensionOne.Flat
import Submission.DG.Geometry.Curvature.Metric.Scaling
import Submission.DG.Geometry.Flow.RicciFlow.Solution.ProductLine
import Submission.DG.Geometry.Curvature.Naturality.Pullback.LocalIterCov
import Submission.DG.Geometry.Connection.LeviCivita.Koszul.Metric
import Submission.DG.Geometry.Flow.RicciFlow.Solution.Descent

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductGeometry.lean ======
section



noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]


def coverVerticalUnit (lambda : ℝ) (p : M × ℝ) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p :=
  (0, lambda⁻¹)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem ProductCurve.verticalUnit_eq_coverVerticalUnit (c : ProductCurve M)
    (lambda x t : ℝ) :
    c.verticalUnit (I := I) lambda x t = coverVerticalUnit (I := I) lambda (c.coverLift x t) :=
  rfl


omit [CompleteSpace E] in
theorem coverVerticalUnit_unit [T2Space M] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (p : M × ℝ) :
    (coverProductMetric g lambda hlambda).inner p
      (coverVerticalUnit lambda p) (coverVerticalUnit lambda p) = 1 := by
  rw [coverProductMetric_inner]
  change (g.inner p.1) 0 0 + lambda ^ 2 * lambda⁻¹ * lambda⁻¹ = 1
  simp only [map_zero, zero_add]
  field_simp [ne_of_gt hlambda]

private def verticalOrbit (q : M × DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Circle)
    (s : ℝ) : M × DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Circle :=
  (q.1, q.2 + (s : DifferentialGeometry.PDE.RicciFlow.Surgery.Topology.Circle))

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem coverVerticalUnit_eq_orbit_derivative (A : QuotientProductAtlas I M)
    (lambda : ℝ) (p : M × ℝ) :
    letI := A.charts
    letI := A.smoothManifold
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection p
        (0, (lambda⁻¹ : ℝ)) =
      mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalOrbit (productCoverProjection p)) 0
        (lambda⁻¹ : ℝ) := by
  let := A.charts
  let := A.smoothManifold
  let line : ℝ → M × ℝ := fun s => (p.1, p.2 + s)
  have hline0 : line 0 = p := by simp [line]
  have hadd : HasFDerivAt (fun s : ℝ => p.2 + s) (ContinuousLinearMap.id ℝ ℝ) 0 := by
    simpa using! (hasFDerivAt_const p.2 (0 : ℝ)).add (hasFDerivAt_id (0 : ℝ))
  have hline : HasMFDerivAt 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) line 0
      ((0 : ℝ →L[ℝ] TangentSpace I p.1).prod (ContinuousLinearMap.id ℝ ℝ)) :=
    (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := I) p.1 (0 : ℝ)).prodMk hadd.hasMFDerivAt
  have hpi : MDifferentiableAt (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      productCoverProjection (line 0) :=
    A.cover_smooth.mdifferentiableAt (by simp)
  have hchain := mfderiv_comp (0 : ℝ) hpi hline.mdifferentiableAt
  have heq : productCoverProjection ∘ line = verticalOrbit (productCoverProjection p) := by
    funext s
    simp only [Function.comp_apply, productCoverProjection, ContinuousMap.coe_mk, line,
      verticalOrbit, AddCircle.coe_add]
  rw [heq, hline0, hline.mfderiv] at hchain
  have hv := congrArg (fun L : ℝ →L[ℝ] TangentSpace (I.prod 𝓘(ℝ, ℝ))
      (productCoverProjection p) => L (lambda⁻¹ : ℝ)) hchain
  change mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ))
      (verticalOrbit (productCoverProjection p)) 0 (lambda⁻¹ : ℝ) =
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection p
      (((0 : ℝ →L[ℝ] TangentSpace I p.1) (lambda⁻¹ : ℝ)),
        (ContinuousLinearMap.id ℝ ℝ) (lambda⁻¹ : ℝ)) at hv
  simpa only [zero_apply, ContinuousLinearMap.id_apply] using! hv.symm

variable [SigmaCompactSpace M] [T2Space M]

omit [SigmaCompactSpace M] in
theorem nablaKRm04Field_eq_iterCov {D : RealTimeInterval}
    (F : SolutionOn (I := I) (M := M) D) (t : ℝ) (m : ℕ) :
    nablaKRm04Field F t m = iterCov (F.base.metric t) 4 (metricRm04 (F.base.metric t)) m := by
  simpa only [SolutionFamily.rm04] using nablaKRm_eq_iterCov F t m


private theorem scaleEuclideanLine_bilinear_coercive (c : ℝ) (hc : 0 < c) :
    IsCoercive (c • (innerSL ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)) := by
  refine ⟨c, hc, ?_⟩
  intro v
  change c * ‖v‖ * ‖v‖ ≤ c * inner ℝ v v
  rw [real_inner_self_eq_norm_sq]
  nlinarith

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem leviCivita_apply_const_scaleEuclidean (c : ℝ) (hc : 0 < c) (a : ℝ) :
    ∀ y u : ℝ,
      (DifferentialGeometry.Geometry.Connection.LeviCivita (I := 𝓘(ℝ, ℝ))
        (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
          (DifferentialGeometry.euclideanMetric (E := ℝ)))).toFun
        (fun _ : ℝ => a) y u = 0 := by
  intro y u
  let g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ :=
    DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) c hc
      (DifferentialGeometry.euclideanMetric (E := ℝ))
  let B : ℝ → ℝ →L[ℝ] ℝ →L[ℝ] ℝ := fun _ => c • (innerSL ℝ)
  have hB : ∀ y : ℝ, tangentBilinearFormToModel y (g.inner y) = B y := by
    intro y
    ext
    rfl
  have hBdiff : DifferentiableAt ℝ B y := by
    have hcst : B = Function.const ℝ (B y) := rfl
    rw [hcst]
    exact differentiableAt_const _
  have hco : IsCoercive (B y) := scaleEuclideanLine_bilinear_coercive c hc
  have hkey := DifferentialGeometry.Geometry.Connection.const_cov_eq_koszul
    g B hB hBdiff hco u a
  have hfderiv : fderiv ℝ B y = 0 := by
    have hcst : B = Function.const ℝ (B y) := rfl
    rw [hcst, fderiv_const]
    rfl
  rw [hfderiv] at hkey
  have hzero : MetricKoszul.koszulVec hco
      (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ) u a = 0 := by
    rw [MetricKoszul.koszulVec]
    have h0 : MetricKoszul.koszulCov
        (0 : ℝ →L[ℝ] ℝ →L[ℝ] ℝ →L[ℝ] ℝ) u a = 0 := by
      simp [MetricKoszul.koszulCov]
    rw [h0, ← map_zero (B y)]
    exact IsCoercive.sharp_apply hco 0
  rw [hzero] at hkey
  rw [DifferentialGeometry.Geometry.Connection.LeviCivita_eq_leviCivitaConnectionOfMetric]
  exact (tangentSpaceModelContinuousLinearEquiv (I := 𝓘(ℝ, ℝ)) y).injective
    (by rw [map_zero]; exact hkey)

omit [SigmaCompactSpace M] in
theorem coverVerticalUnit_smooth_parallel (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) :
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun p : M × ℝ =>
        (⟨p, coverVerticalUnit lambda p⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) ∧
    ∀ (p : M × ℝ) (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p),
      (metricCov (coverProductMetric g lambda hlambda)) (coverVerticalUnit lambda) p v = 0 := by
  let hline : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ :=
    DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2) (pow_pos hlambda 2)
      (DifferentialGeometry.euclideanMetric (E := ℝ))
  refine ⟨?_, ?_⟩
  · let W : (q : ℝ) → TangentSpace 𝓘(ℝ, ℝ) q := fun _ => (lambda⁻¹ : ℝ)
    have hline_smooth : ContMDiff 𝓘(ℝ, ℝ)
        (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T% W) :=
      (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr contDiff_const
    have hpair : ContMDiff (I.prod 𝓘(ℝ, ℝ))
        ((I.prod 𝓘(ℝ, E)).prod (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ))) ∞
        (fun p : M × ℝ =>
          (TotalSpace.mk' E p.1 (0 : TangentSpace I p.1),
            TotalSpace.mk' ℝ p.2 (W p.2))) :=
      ((contMDiff_zeroSection ℝ (TangentSpace I)).comp contMDiff_fst).prodMk
        (hline_smooth.comp contMDiff_snd)
    exact (contMDiff_equivTangentBundleProd_symm (I := I) (I' := 𝓘(ℝ, ℝ))
      (M := M) (M' := ℝ)).comp hpair
  · intro p v
    let X : (q : M) → TangentSpace I q :=
      DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent (I := I) p.1 v.1
    let Y : (q : ℝ) → TangentSpace 𝓘(ℝ, ℝ) q :=
      DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent (I := 𝓘(ℝ, ℝ)) p.2 v.2
    let Z : (q : M) → TangentSpace I q := fun _ => 0
    let W : (q : ℝ) → TangentSpace 𝓘(ℝ, ℝ) q := fun _ => (lambda⁻¹ : ℝ)
    have hX : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% X) :=
      DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent_contMDiff (I := I) p.1 v.1
    have hY : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T% Y) :=
      DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent_contMDiff (I := 𝓘(ℝ, ℝ))
        p.2 v.2
    have hZ : ContMDiff I (I.prod 𝓘(ℝ, E)) ∞ (T% Z) :=
      contMDiff_zeroSection ℝ (TangentSpace I)
    have hW : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) ∞ (T% W) :=
      (contMDiff_vectorSpace_iff_contDiff (𝕜 := ℝ)).mpr contDiff_const
    have hconn := DifferentialGeometry.Geometry.Connection.leviCivita_prod
      (I := I) (J := 𝓘(ℝ, ℝ)) g hline X Z Y W hX hZ hY hW p
    have hv : (X p.1, Y p.2) = v := by
      have hX' : X p.1 = v.1 :=
        DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent_eq (I := I) p.1 v.1
      have hY' : Y p.2 = v.2 :=
        DifferentialGeometry.Geometry.Curvature.smoothExtensionTangent_eq (I := 𝓘(ℝ, ℝ)) p.2 v.2
      rw [hX', hY']
      exact Prod.eta v
    have hzero : (DifferentialGeometry.Geometry.Connection.LeviCivita (I := I)
        g).toFun Z p.1 (X p.1) = 0 := by
      change ((DifferentialGeometry.Geometry.Connection.LeviCivita (I := I) g).toFun
        (0 : (q : M) → TangentSpace I q) p.1) (X p.1) = 0
      rw [CovariantDerivative.zero]
      rfl
    have hflat : (DifferentialGeometry.Geometry.Connection.LeviCivita (I := 𝓘(ℝ, ℝ))
        hline).toFun W p.2 (Y p.2) = 0 :=
      leviCivita_apply_const_scaleEuclidean (lambda ^ 2) (pow_pos hlambda 2) (lambda⁻¹) p.2 (Y p.2)
    have hkey : (DifferentialGeometry.Geometry.Connection.LeviCivita
        (I := I.prod 𝓘(ℝ, ℝ)) (g.prod hline)).toFun
        (fun q : M × ℝ => (Z q.1, W q.2)) p (X p.1, Y p.2) = 0 := by
      rw [hconn, hzero, hflat]
      rfl
    rw [← hv]
    exact hkey

section QuotientVertical
variable (A : QuotientProductAtlas I M)

theorem coverVerticalUnit_lift_independent (lambda : ℝ)
    (p p' : M × ℝ) (hpp' : productCoverProjection p = productCoverProjection p') :
    letI := A.charts
    letI := A.smoothManifold
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection p
        (coverVerticalUnit lambda p) =
      mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection p'
        (coverVerticalUnit lambda p') := by
  let _ := (inferInstance : FiniteDimensional ℝ E)
  let _ := (inferInstance : CompleteSpace E)
  let _ := (inferInstance : SigmaCompactSpace M)
  let _ := (inferInstance : T2Space M)
  let := A.charts
  let := A.smoothManifold
  change mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection p
      (0, (lambda⁻¹ : ℝ)) =
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection p'
      (0, (lambda⁻¹ : ℝ))
  rw [coverVerticalUnit_eq_orbit_derivative, coverVerticalUnit_eq_orbit_derivative, hpp']

theorem exists_quotientVerticalUnit (lambda : ℝ) :
    letI := A.charts
    letI := A.smoothManifold
    ∃ U : ∀ q : M × Surgery.Topology.Circle, TangentSpace (I.prod 𝓘(ℝ, ℝ)) q,
      ∀ p : M × ℝ,
        mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection p
          (coverVerticalUnit lambda p) = U (productCoverProjection p) := by
  let _ := (inferInstance : FiniteDimensional ℝ E)
  let _ := (inferInstance : CompleteSpace E)
  let _ := (inferInstance : SigmaCompactSpace M)
  let _ := (inferInstance : T2Space M)
  let := A.charts
  let := A.smoothManifold
  refine ⟨fun q => mfderiv 𝓘(ℝ, ℝ) (I.prod 𝓘(ℝ, ℝ)) (verticalOrbit q) 0
    (lambda⁻¹ : ℝ), ?_⟩
  exact coverVerticalUnit_eq_orbit_derivative A lambda


def quotientVerticalUnit (lambda : ℝ) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ q : M × Surgery.Topology.Circle, TangentSpace (I.prod 𝓘(ℝ, ℝ)) q :=
  (exists_quotientVerticalUnit A lambda).choose

theorem quotientVerticalUnit_cover (lambda : ℝ) (p : M × ℝ) :
    letI := A.charts
    letI := A.smoothManifold
    mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) productCoverProjection p
      (coverVerticalUnit lambda p) = quotientVerticalUnit A lambda (productCoverProjection p) :=
  (exists_quotientVerticalUnit A lambda).choose_spec p

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem inner_quotientProductMetric_cover [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (p : M × ℝ) (v w : TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    letI := A.charts
    letI := A.smoothManifold
    (quotientProductMetric A g lambda hlambda).inner (productCoverProjection (M := M) p)
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M)) p v)
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (productCoverProjection (M := M)) p w) =
      (coverProductMetric g lambda hlambda).inner p v w := by
  let := A.charts
  let := A.smoothManifold
  rw [← localPullMetric_inner (I := I.prod 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ))
    (g := quotientProductMetric A g lambda hlambda) (f := productCoverProjection (M := M))
    (hf := isLocalDiffeomorph_productCoverProjection A) p v w]
  exact congrArg (fun k : SmoothRiemannianMetric (I.prod 𝓘(ℝ, ℝ)) (M × ℝ) => k.inner p v w)
    (localPullMetric_descendedMetric (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ)
      (N := M × Surgery.Topology.Circle) (g := coverProductMetric g lambda hlambda)
      (f := productCoverProjection (M := M))
      (hf := isLocalDiffeomorph_productCoverProjection A)
      (hsurj := surjective_productCoverProjection (M := M))
      (hcompat := metricFiberCompatible_coverProductMetric A g lambda hlambda))

omit [CompleteSpace E] [SigmaCompactSpace M] in
private theorem pullbackMetricCross_coverProjection_restrictOpen_localSection
    [I.Boundaryless] (g : SmoothRiemannianMetric I M) (lambda : ℝ) (hlambda : 0 < lambda)
    (y : M × Surgery.Topology.Circle) :
    letI := A.charts
    letI := A.smoothManifold
    let S := LocalSection.ofLocal (⇑(productCoverProjection (M := M)))
      (isLocalDiffeomorph_productCoverProjection A) (surjective_productCoverProjection (M := M)) y
    Diffeomorph.pullbackMetricCross ((coverProductMetric g lambda hlambda).restrictOpen S.V) S.s =
      (quotientProductMetric A g lambda hlambda).restrictOpen S.U := by
  let := A.charts
  let := A.smoothManifold
  let S := LocalSection.ofLocal (⇑(productCoverProjection (M := M)))
    (isLocalDiffeomorph_productCoverProjection A) (surjective_productCoverProjection (M := M)) y
  apply SmoothRiemannianMetric.ext_inner
  intro z v w
  have hsec : (⇑(productCoverProjection (M := M))) (S.toSource z) =
      (z : M × Surgery.Topology.Circle) := S.isSec z
  have hchv : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (⇑(productCoverProjection (M := M))) (S.toSource z)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) S.toSource z v) = v := by
    have h := congrArg (fun (L : TangentSpace (I.prod 𝓘(ℝ, ℝ)) z →L[ℝ]
        TangentSpace (I.prod 𝓘(ℝ, ℝ))
          (⇑(productCoverProjection (M := M)) (S.toSource z))) => L v)
      (S.dproj_sec (isLocalDiffeomorph_productCoverProjection A) z)
    simp only [ContinuousLinearMap.comp_apply] at h
    exact h.trans (mfderiv_subtype_val_apply (I := I.prod 𝓘(ℝ, ℝ)) S.U z v)
  have hchw : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
      (⇑(productCoverProjection (M := M))) (S.toSource z)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) S.toSource z w) = w := by
    have h := congrArg (fun (L : TangentSpace (I.prod 𝓘(ℝ, ℝ)) z →L[ℝ]
        TangentSpace (I.prod 𝓘(ℝ, ℝ))
          (⇑(productCoverProjection (M := M)) (S.toSource z))) => L w)
      (S.dproj_sec (isLocalDiffeomorph_productCoverProjection A) z)
    simp only [ContinuousLinearMap.comp_apply] at h
    exact h.trans (mfderiv_subtype_val_apply (I := I.prod 𝓘(ℝ, ℝ)) S.U z w)
  rw [S.pullback_inner_eval (coverProductMetric g lambda hlambda) z v w,
    SmoothRiemannianMetric.restrictOpen_inner]
  rw [← inner_quotientProductMetric_cover A g lambda hlambda (S.toSource z)
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) S.toSource z v)
    (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) S.toSource z w)]
  rw [hchv, hchw, hsec]

theorem quotientVerticalUnit_unit [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ q, (quotientProductMetric A g lambda hlambda).inner q
      (quotientVerticalUnit A lambda q) (quotientVerticalUnit A lambda q) = 1 := by
  let := A.charts
  let := A.smoothManifold
  intro q
  obtain ⟨p, hp⟩ := surjective_productCoverProjection (M := M) q
  rw [← hp, ← quotientVerticalUnit_cover A lambda p]
  rw [inner_quotientProductMetric_cover A g lambda hlambda p
    (coverVerticalUnit lambda p) (coverVerticalUnit lambda p)]
  exact coverVerticalUnit_unit g lambda hlambda p

theorem quotientVerticalUnit_contMDiff [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun q : M × Surgery.Topology.Circle =>
        (⟨q, quotientVerticalUnit A lambda q⟩ :
          TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × Surgery.Topology.Circle))) := by
  let := A.charts
  let := A.smoothManifold
  let f : M × ℝ → M × Surgery.Topology.Circle := ⇑(productCoverProjection (M := M))
  have hcover : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun p : M × ℝ =>
        (⟨p, coverVerticalUnit lambda p⟩ : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × ℝ))) :=
    (coverVerticalUnit_smooth_parallel g lambda hlambda).1
  have htangent : ContMDiff (I.prod 𝓘(ℝ, ℝ)).tangent (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (tangentMap (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) f) :=
    A.cover_smooth.contMDiff_tangentMap (le_refl _)
  have hcomp : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun p : M × ℝ =>
        (⟨f p, quotientVerticalUnit A lambda (f p)⟩ :
          TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × Surgery.Topology.Circle))) := by
    refine htangent.comp hcover |>.congr ?_
    intro p
    rw [← quotientVerticalUnit_cover A lambda p]
    rfl
  intro q
  let S := LocalSection.ofLocal f (isLocalDiffeomorph_productCoverProjection A)
    (surjective_productCoverProjection (M := M)) q
  refine (contMDiffAt_subtype_iff (U := S.U)
    (f := fun q' : M × Surgery.Topology.Circle =>
      (⟨q', quotientVerticalUnit A lambda q'⟩ :
        TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × Surgery.Topology.Circle)))
    (x := ⟨q, S.mem⟩)).mp ?_
  have hcomp2 : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun z : S.U =>
        (⟨f (((S.s z : S.V) : M × ℝ)),
          quotientVerticalUnit A lambda (f (((S.s z : S.V) : M × ℝ)))⟩ :
          TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × Surgery.Topology.Circle))) :=
    hcomp.comp (contMDiff_subtype_val.comp S.s.contMDiff)
  have hfun : (fun z : S.U =>
        (⟨f (((S.s z : S.V) : M × ℝ)),
          quotientVerticalUnit A lambda (f (((S.s z : S.V) : M × ℝ)))⟩ :
          TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × Surgery.Topology.Circle))) =
      fun z : S.U =>
        (⟨(z : M × Surgery.Topology.Circle),
          quotientVerticalUnit A lambda (z : M × Surgery.Topology.Circle)⟩ :
          TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × Surgery.Topology.Circle)) := by
    funext z
    rw [S.isSec z]
  rw [hfun] at hcomp2
  exact hcomp2.contMDiffAt

theorem metricCov_quotientProductMetric_quotientVerticalUnit [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ∀ q (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) q),
      (metricCov (quotientProductMetric A g lambda hlambda))
        (quotientVerticalUnit A lambda) q v = 0 := by
  let := A.charts
  let := A.smoothManifold
  let f : M × ℝ → M × Surgery.Topology.Circle := ⇑(productCoverProjection (M := M))
  have hf : IsLocalDiffeomorph (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) ∞ f :=
    isLocalDiffeomorph_productCoverProjection A
  let Usec : ContMDiffSection (I.prod 𝓘(ℝ, ℝ)) (E × ℝ) ∞
      (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M × Surgery.Topology.Circle → Type _) :=
    ⟨fun q => quotientVerticalUnit A lambda q,
      quotientVerticalUnit_contMDiff A g lambda hlambda⟩
  let CVsec : ContMDiffSection (I.prod 𝓘(ℝ, ℝ)) (E × ℝ) ∞
      (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : M × ℝ → Type _) :=
    ⟨fun p => coverVerticalUnit lambda p,
      (coverVerticalUnit_smooth_parallel g lambda hlambda).1⟩
  intro q v
  let S := LocalSection.ofLocal f hf (surjective_productCoverProjection (M := M)) q
  let Qres : ContMDiffSection (I.prod 𝓘(ℝ, ℝ)) (E × ℝ) ∞
      (TangentSpace (I.prod 𝓘(ℝ, ℝ)) : ↥S.U → Type _) :=
    restrictOpenTangentSection S.U Usec
  have hUsec : (fun q' : M × Surgery.Topology.Circle => Usec q') =
      quotientVerticalUnit A lambda := rfl
  have hQres : (fun z : ↥S.U => Qres z) =
      restrictOpenTangentField S.U (fun y => Usec y) := rfl
  have hQresval : ∀ z : ↥S.U, Qres z =
      (quotientVerticalUnit A lambda (z : M × Surgery.Topology.Circle) :
        TangentSpace (I.prod 𝓘(ℝ, ℝ)) (z : M × Surgery.Topology.Circle)) := by
    intro z
    simp only [Qres, restrictOpenTangentSection, ContMDiffSection.coeFn_mk,
      restrictOpenTangentField_apply]
    rfl
  have hpush : (fun y : ↥S.V => (pushFwdSectionCross S.s Qres) y) =
      restrictOpenTangentField S.V (fun y => CVsec y) := by
    funext y
    rw [restrictOpenTangentField_apply, ← Diffeomorph.apply_symm_apply S.s y]
    rw [pushFwdSectionCross_apply_at_image (I := I.prod 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ))
      (Phi := S.s) (X := Qres) (x := S.s.symm y)]
    rw [Diffeomorph.apply_symm_apply S.s y]
    have hSz : S.toSource (S.s.symm y) = (y : M × ℝ) := by
      simp only [LocalSection.toSource, Diffeomorph.apply_symm_apply]
    have hsec : (⇑(productCoverProjection (M := M))) (S.toSource (S.s.symm y)) =
        ((S.s.symm y : ↥S.U) : M × Surgery.Topology.Circle) :=
      S.isSec (S.s.symm y)
    have hchain : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) f (S.toSource (S.s.symm y))
        (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) S.toSource (S.s.symm y)
          (Qres (S.s.symm y))) =
          (Qres (S.s.symm y) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (S.toSource (S.s.symm y))) := by
      have h := congrArg (fun (L : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (S.s.symm y) →L[ℝ]
          TangentSpace (I.prod 𝓘(ℝ, ℝ)) (f (S.toSource (S.s.symm y)))) =>
            L (Qres (S.s.symm y)))
        (S.dproj_sec hf (S.s.symm y))
      simp only [ContinuousLinearMap.comp_apply] at h
      exact h.trans (mfderiv_subtype_val_apply (I := I.prod 𝓘(ℝ, ℝ)) S.U (S.s.symm y)
        (Qres (S.s.symm y)))
    have hcv : mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) f (S.toSource (S.s.symm y))
        (CVsec (S.toSource (S.s.symm y))) =
          (Qres (S.s.symm y) : TangentSpace (I.prod 𝓘(ℝ, ℝ)) (S.toSource (S.s.symm y))) := by
      change mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) f (S.toSource (S.s.symm y))
        (coverVerticalUnit lambda (S.toSource (S.s.symm y))) = (Qres (S.s.symm y) : _)
      rw [quotientVerticalUnit_cover A lambda (S.toSource (S.s.symm y)), hsec]
      exact (hQresval (S.s.symm y)).symm
    exact (S.mfderiv_toSource_apply (S.s.symm y) (Qres (S.s.symm y))).symm.trans
      (((hf.mfderivToContinuousLinearEquiv infty_ne_zero
        (S.toSource (S.s.symm y))).injective (hchain.trans hcv.symm)).trans
        (congrArg CVsec hSz))
  have hmetric : Diffeomorph.pullbackMetricCross
      ((coverProductMetric g lambda hlambda).restrictOpen S.V) S.s =
      (quotientProductMetric A g lambda hlambda).restrictOpen S.U :=
    pullbackMetricCross_coverProjection_restrictOpen_localSection A g lambda hlambda q
  have hcovercov : (metricCov ((coverProductMetric g lambda hlambda).restrictOpen S.V))
      (restrictOpenTangentField S.V (fun y => CVsec y)) (S.s ⟨q, S.mem⟩)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (⇑S.s) ⟨q, S.mem⟩ v) = 0 := by
    rw [metricCov_restrictOpen_globalSection (coverProductMetric g lambda hlambda) S.V CVsec
      (S.s ⟨q, S.mem⟩)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (⇑S.s) ⟨q, S.mem⟩ v)]
    exact (coverVerticalUnit_smooth_parallel g lambda hlambda).2
      ((S.s ⟨q, S.mem⟩ : ↥S.V) : M × ℝ)
      (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (⇑S.s) ⟨q, S.mem⟩ v)
  have hpb := metricCov_pullbackCross
    (g := (coverProductMetric g lambda hlambda).restrictOpen S.V)
    (Phi := S.s) (Y := Qres) ⟨q, S.mem⟩ v
  rw [hmetric] at hpb
  rw [hpush, hcovercov] at hpb
  have hinjS := ((S.s).mfderivToContinuousLinearEquiv infty_ne_zero ⟨q, S.mem⟩).injective
  have hzero : (metricCov ((quotientProductMetric A g lambda hlambda).restrictOpen S.U))
      (fun z => Qres z) ⟨q, S.mem⟩ v = 0 := hinjS (by rw [map_zero]; exact hpb)
  have hsec := metricCov_restrictOpen_globalSection (quotientProductMetric A g lambda hlambda)
    S.U Usec ⟨q, S.mem⟩ v
  rw [hUsec] at hsec
  rw [hQres] at hzero
  rw [← hsec]
  exact hzero

omit [CompleteSpace E] [SigmaCompactSpace M] in
theorem exists_pullbackMetricCross_quotientProductMetric [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (q : M × Surgery.Topology.Circle) :
    letI := A.charts
    letI := A.smoothManifold
    ∃ (U : TopologicalSpace.Opens (M × Surgery.Topology.Circle))
      (V : TopologicalSpace.Opens (M × ℝ))
      (s : V ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ U) (p : M × ℝ),
      q ∈ U ∧ p ∈ V ∧
      Diffeomorph.pullbackMetricCross
          ((quotientProductMetric A g lambda hlambda).restrictOpen U) s =
        (coverProductMetric g lambda hlambda).restrictOpen V := by
  let := A.charts
  let := A.smoothManifold
  let S := LocalSection.ofLocal (⇑(productCoverProjection (M := M)))
    (isLocalDiffeomorph_productCoverProjection A) (surjective_productCoverProjection (M := M)) q
  refine ⟨S.U, S.V, S.s.symm, S.toSource ⟨q, S.mem⟩, S.mem, ?_, ?_⟩
  · exact (S.s ⟨q, S.mem⟩).2
  · exact Diffeomorph.pullbackMetricCross_symm_eq_iff.mp
      (pullbackMetricCross_coverProjection_restrictOpen_localSection A g lambda hlambda q)
theorem quotientVerticalUnit_smooth_unit_parallel [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) :
    letI := A.charts
    letI := A.smoothManifold
    ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)).tangent ∞
      (fun q : M × Surgery.Topology.Circle =>
        (⟨q, quotientVerticalUnit A lambda q⟩ :
          TangentBundle (I.prod 𝓘(ℝ, ℝ)) (M × Surgery.Topology.Circle))) ∧
    (∀ q, (quotientProductMetric A g lambda hlambda).inner q
      (quotientVerticalUnit A lambda q) (quotientVerticalUnit A lambda q) = 1) ∧
    ∀ q (v : TangentSpace (I.prod 𝓘(ℝ, ℝ)) q),
      (metricCov (quotientProductMetric A g lambda hlambda))
        (quotientVerticalUnit A lambda) q v = 0 := by
  exact ⟨quotientVerticalUnit_contMDiff A g lambda hlambda,
    quotientVerticalUnit_unit A g lambda hlambda,
    metricCov_quotientProductMetric_quotientVerticalUnit A g lambda hlambda⟩
end QuotientVertical

private noncomputable def scaleEuclidean (lambda : ℝ) (hlambda : 0 < lambda) :
    SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ :=
  DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ)) (lambda ^ 2) (pow_pos hlambda 2)
    (DifferentialGeometry.euclideanMetric (E := ℝ))

private lemma scaleEuclidean_flat (lambda : ℝ) (hlambda : 0 < lambda) :
    ∀ (y : ℝ) (w : Fin 4 → TangentSpace 𝓘(ℝ, ℝ) y),
      metricRm04At (scaleEuclidean lambda hlambda) y w = 0 := by
  intro y w
  rw [← metricRm04_apply (I := 𝓘(ℝ, ℝ)) (M := ℝ) (g := scaleEuclidean lambda hlambda) (x := y)]
  rw [scaleEuclidean,
    DifferentialGeometry.Geometry.Curvature.metricRm_scale (I := 𝓘(ℝ, ℝ)) (M := ℝ)
      (c := lambda ^ 2) (hc := pow_pos hlambda 2)
      (g := DifferentialGeometry.euclideanMetric (E := ℝ)) y]
  rw [metricRm04_apply (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (g := DifferentialGeometry.euclideanMetric (E := ℝ)) (x := y)]
  rw [DifferentialGeometry.Geometry.Curvature.metricRm04At_eq_zero_of_finrank_le_one
    (I := 𝓘(ℝ, ℝ)) (M := ℝ) (g := DifferentialGeometry.euclideanMetric (E := ℝ))
    (hE := by simp) y]
  simp

private lemma scaleEuclidean_ricci_flat (lambda : ℝ) (hlambda : 0 < lambda) :
    ∀ (y : ℝ) (w : Fin 2 → TangentSpace 𝓘(ℝ, ℝ) y),
      metricRicciAt (scaleEuclidean lambda hlambda) y w = 0 := by
  intro y w
  have hw : w = (vec2 (I := 𝓘(ℝ, ℝ)) (x := y) (w 0) (w 1) :
      Fin 2 → TangentSpace 𝓘(ℝ, ℝ) y) := by
    funext i
    fin_cases i <;> rfl
  conv_lhs => rw [hw]
  rw [DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (g := scaleEuclidean lambda hlambda)
      y (w 0) (w 1),
    DifferentialGeometry.Geometry.Curvature.ricciTensor_apply_basisSum]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [DifferentialGeometry.Geometry.Curvature.riemannOp_eq_zero_of_finrank_le_one
    (I := 𝓘(ℝ, ℝ)) (M := ℝ)
    (cov := DifferentialGeometry.Geometry.Connection.LeviCivita (I := 𝓘(ℝ, ℝ))
      (scaleEuclidean lambda hlambda))
    (by simp) y _ _ _]
  simp

omit [SigmaCompactSpace M] in
theorem coverProduct_iterCov_rm04_apply [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (m : ℕ) (p : M × ℝ)
    (v : Fin (4 + m) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    iterCov (coverProductMetric g lambda hlambda) 4
        (metricRm04 (coverProductMetric g lambda hlambda)) m p v =
      iterCov g 4 (metricRm04 g) m p.1 (fun i => (v i).1) :=
  CheegerGromovCompactness.iterCov_prod_flat_apply (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)
    (g := g) (h := scaleEuclidean lambda hlambda)
    (scaleEuclidean_flat lambda hlambda) m p v

omit [SigmaCompactSpace M] in
theorem coverProduct_iterCov_ricci_apply [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (m : ℕ) (p : M × ℝ)
    (v : Fin (2 + m) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    iterCov (coverProductMetric g lambda hlambda) 2
        (metricRicci (coverProductMetric g lambda hlambda)) m p v =
      iterCov g 2 (metricRicci g) m p.1 (fun i => (v i).1) :=
  CheegerGromovCompactness.iterCov_ricci_prod_flat_apply (I := I) (J := 𝓘(ℝ, ℝ)) (M := M) (N := ℝ)
    (g := g) (h := scaleEuclidean lambda hlambda)
    (scaleEuclidean_ricci_flat lambda hlambda) m p v


omit [SigmaCompactSpace M] in
theorem coverProduct_iterCov_rm04_mixed [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (m : ℕ) (p : M × ℝ)
    (v : Fin (4 + m) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p)
    (i : Fin (4 + m)) (hi : (v i).1 = 0) :
    iterCov (coverProductMetric g lambda hlambda) 4
      (metricRm04 (coverProductMetric g lambda hlambda)) m p v = 0 := by
  rw [coverProduct_iterCov_rm04_apply]
  exact (iterCov g 4 (metricRm04 g) m p.1).map_coord_zero i hi


omit [SigmaCompactSpace M] in
theorem coverProduct_iterCov_ricci_mixed [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (m : ℕ) (p : M × ℝ)
    (v : Fin (2 + m) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p)
    (i : Fin (2 + m)) (hi : (v i).1 = 0) :
    iterCov (coverProductMetric g lambda hlambda) 2
      (metricRicci (coverProductMetric g lambda hlambda)) m p v = 0 := by
  rw [coverProduct_iterCov_ricci_apply]
  exact (iterCov g 2 (metricRicci g) m p.1).map_coord_zero i hi

omit [SigmaCompactSpace M] in
theorem coverProduct_iterCov_normSq [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (m : ℕ) (p : M × ℝ) :
    normSq0S (coverProductMetric g lambda hlambda) p (4 + m)
        (iterCov (coverProductMetric g lambda hlambda) 4
          (metricRm04 (coverProductMetric g lambda hlambda)) m p) =
      normSq0S g p.1 (4 + m) (iterCov g 4 (metricRm04 g) m p.1) ∧
    normSq0S (coverProductMetric g lambda hlambda) p (2 + m)
        (iterCov (coverProductMetric g lambda hlambda) 2
          (metricRicci (coverProductMetric g lambda hlambda)) m p) =
      normSq0S g p.1 (2 + m) (iterCov g 2 (metricRicci g) m p.1) := by
  refine ⟨?_, ?_⟩
  · exact CheegerGromovCompactness.normSq0S_prod_of_forall_fst (I := I) (J := 𝓘(ℝ, ℝ))
      (M := M) (N := ℝ) g (scaleEuclidean lambda hlambda) p (4 + m) _ _
      (fun slots => coverProduct_iterCov_rm04_apply g lambda hlambda m p slots)
  · exact CheegerGromovCompactness.normSq0S_prod_of_forall_fst (I := I) (J := 𝓘(ℝ, ℝ))
      (M := M) (N := ℝ) g (scaleEuclidean lambda hlambda) p (2 + m) _ _
      (fun slots => coverProduct_iterCov_ricci_apply g lambda hlambda m p slots)

section QuotientCurvature
variable (A : QuotientProductAtlas I M)

omit [SigmaCompactSpace M] in
theorem quotientProduct_iterCov_rm04_apply [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (m : ℕ) (p : M × ℝ)
    (v : Fin (4 + m) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    letI := A.charts
    letI := A.smoothManifold
    iterCov (quotientProductMetric A g lambda hlambda) 4
        (metricRm04 (quotientProductMetric A g lambda hlambda)) m (productCoverProjection p)
        (fun i => mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
          productCoverProjection p (v i)) =
      iterCov g 4 (metricRm04 g) m p.1 (fun i => (v i).1) := by
  let := A.charts
  let := A.smoothManifold
  have hmain := DifferentialGeometry.Geometry.Tensor.iter_cov_localPullMetric
    (I := I.prod 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ))
    (M := M × ℝ) (N := M × Surgery.Topology.Circle)
    (g := quotientProductMetric A g lambda hlambda)
    (f := productCoverProjection (M := M))
    (hf := isLocalDiffeomorph_productCoverProjection A)
    (r := 4)
    (A := metricRm04 (I := I.prod 𝓘(ℝ, ℝ)) (DifferentialGeometry.localPullMetric (quotientProductMetric A g lambda hlambda)
        (productCoverProjection (M := M)) (isLocalDiffeomorph_productCoverProjection A)))
    (B := metricRm04 (I := I.prod 𝓘(ℝ, ℝ)) (quotientProductMetric A g lambda hlambda))
    (by
      intro y w
      rw [DifferentialGeometry.Geometry.Curvature.metricRm04_apply,
          DifferentialGeometry.Geometry.Curvature.metricRm04_apply]
      exact DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric
        (g := quotientProductMetric A g lambda hlambda)
        (f := productCoverProjection (M := M))
        (hf := isLocalDiffeomorph_productCoverProjection A) y w)
    m p v
  rw [quotientProductMetric_localPull] at hmain
  rw [coverProduct_iterCov_rm04_apply (I := I) g lambda hlambda m p] at hmain
  exact hmain.symm


omit [SigmaCompactSpace M] in
theorem quotientProduct_iterCov_ricci_apply [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (m : ℕ) (p : M × ℝ)
    (v : Fin (2 + m) → TangentSpace (I.prod 𝓘(ℝ, ℝ)) p) :
    letI := A.charts
    letI := A.smoothManifold
    iterCov (quotientProductMetric A g lambda hlambda) 2
        (metricRicci (quotientProductMetric A g lambda hlambda)) m (productCoverProjection p)
        (fun i => mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
          productCoverProjection p (v i)) =
      iterCov g 2 (metricRicci g) m p.1 (fun i => (v i).1) := by
  let := A.charts
  let := A.smoothManifold
  have hmain := DifferentialGeometry.Geometry.Tensor.iter_cov_localPullMetric
    (I := I.prod 𝓘(ℝ, ℝ)) (J := I.prod 𝓘(ℝ, ℝ))
    (M := M × ℝ) (N := M × Surgery.Topology.Circle)
    (g := quotientProductMetric A g lambda hlambda)
    (f := productCoverProjection (M := M))
    (hf := isLocalDiffeomorph_productCoverProjection A)
    (r := 2)
    (A := metricRicci (I := I.prod 𝓘(ℝ, ℝ)) (DifferentialGeometry.localPullMetric (quotientProductMetric A g lambda hlambda)
        (productCoverProjection (M := M)) (isLocalDiffeomorph_productCoverProjection A)))
    (B := metricRicci (I := I.prod 𝓘(ℝ, ℝ)) (quotientProductMetric A g lambda hlambda))
    (by
      intro y w
      rw [DifferentialGeometry.Geometry.Curvature.metricRicci_apply,
        DifferentialGeometry.Geometry.Curvature.metricRicci_apply]
      exact DifferentialGeometry.Geometry.Tensor.metricRicciAt_localPullMetric
        (g := quotientProductMetric A g lambda hlambda)
        (f := productCoverProjection (M := M))
        (hf := isLocalDiffeomorph_productCoverProjection A) y w)
    m p v
  rw [quotientProductMetric_localPull] at hmain
  rw [coverProduct_iterCov_ricci_apply (I := I) g lambda hlambda m p] at hmain
  exact hmain.symm


omit [SigmaCompactSpace M] in
theorem quotientProduct_iterCov_normSq [I.Boundaryless] (g : SmoothRiemannianMetric I M)
    (lambda : ℝ) (hlambda : 0 < lambda) (m : ℕ) (q : M × Surgery.Topology.Circle) :
    letI := A.charts
    letI := A.smoothManifold
    normSq0S (quotientProductMetric A g lambda hlambda) q (4 + m)
        (iterCov (quotientProductMetric A g lambda hlambda) 4
          (metricRm04 (quotientProductMetric A g lambda hlambda)) m q) =
      normSq0S g q.1 (4 + m) (iterCov g 4 (metricRm04 g) m q.1) ∧
    normSq0S (quotientProductMetric A g lambda hlambda) q (2 + m)
        (iterCov (quotientProductMetric A g lambda hlambda) 2
          (metricRicci (quotientProductMetric A g lambda hlambda)) m q) =
      normSq0S g q.1 (2 + m) (iterCov g 2 (metricRicci g) m q.1) := by
  let := A.charts
  let := A.smoothManifold
  obtain ⟨p, rfl⟩ := surjective_productCoverProjection (M := M) q
  refine ⟨?_, ?_⟩
  · have h := DifferentialGeometry.Geometry.Tensor.normSq0S_iterCov_localPullMetric
      (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) (N := M × Surgery.Topology.Circle)
      (g := quotientProductMetric A g lambda hlambda)
      (f := productCoverProjection (M := M))
      (hf := isLocalDiffeomorph_productCoverProjection A)
      (r := 4)
      (A := metricRm04 (I := I.prod 𝓘(ℝ, ℝ)) (DifferentialGeometry.localPullMetric (quotientProductMetric A g lambda hlambda)
        (productCoverProjection (M := M)) (isLocalDiffeomorph_productCoverProjection A)))
      (B := metricRm04 (I := I.prod 𝓘(ℝ, ℝ)) (quotientProductMetric A g lambda hlambda))
      (by
        intro y w
        rw [DifferentialGeometry.Geometry.Curvature.metricRm04_apply,
          DifferentialGeometry.Geometry.Curvature.metricRm04_apply]
        exact DifferentialGeometry.Geometry.Tensor.metricRm04At_localPullMetric
          (g := quotientProductMetric A g lambda hlambda)
          (f := productCoverProjection (M := M))
          (hf := isLocalDiffeomorph_productCoverProjection A) y w)
      m p
    rw [quotientProductMetric_localPull] at h
    exact h.symm.trans (coverProduct_iterCov_normSq (I := I) g lambda hlambda m p).1
  · have h := DifferentialGeometry.Geometry.Tensor.normSq0S_iterCov_localPullMetric
      (I := I.prod 𝓘(ℝ, ℝ)) (M := M × ℝ) (N := M × Surgery.Topology.Circle)
      (g := quotientProductMetric A g lambda hlambda)
      (f := productCoverProjection (M := M))
      (hf := isLocalDiffeomorph_productCoverProjection A)
      (r := 2)
      (A := metricRicci (I := I.prod 𝓘(ℝ, ℝ)) (DifferentialGeometry.localPullMetric (quotientProductMetric A g lambda hlambda)
        (productCoverProjection (M := M)) (isLocalDiffeomorph_productCoverProjection A)))
      (B := metricRicci (I := I.prod 𝓘(ℝ, ℝ)) (quotientProductMetric A g lambda hlambda))
      (by
        intro y w
        rw [DifferentialGeometry.Geometry.Curvature.metricRicci_apply,
          DifferentialGeometry.Geometry.Curvature.metricRicci_apply]
        exact DifferentialGeometry.Geometry.Tensor.metricRicciAt_localPullMetric
          (g := quotientProductMetric A g lambda hlambda)
          (f := productCoverProjection (M := M))
          (hf := isLocalDiffeomorph_productCoverProjection A) y w)
      m p
    rw [quotientProductMetric_localPull] at h
    exact h.symm.trans (coverProduct_iterCov_normSq (I := I) g lambda hlambda m p).2

end QuotientCurvature

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductGeometry.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductBackground.lean ======
section


noncomputable section
open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M]

theorem exists_quotientProduct_ricciBackground_on_regular [I.Boundaryless]
    (A : QuotientProductAtlas I M) {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) :
    ∃ D' : RealTimeInterval, D'.carrier = D.regular ∧ D'.regular = D.regular ∧
      ∀ lambda : ℝ, ∀ hlambda : 0 < lambda,
        letI := A.charts
        letI := A.smoothManifold
        ∃ Bhat : RicciBackground (I := I.prod 𝓘(ℝ, ℝ)) (M := M × Surgery.Topology.Circle) D' a b,
          Bhat.family = quotientProductFamily A B.family lambda hlambda ∧
          Bhat.B₀ = B.B₀ ∧ Bhat.B₁ = B.B₁ ∧ Bhat.B₂ = B.B₂ ∧ Bhat.C = B.C := by
  let D' : RealTimeInterval := {
    carrier := D.regular
    regular := D.regular
    initial := a
    initial_mem := B.regular ⟨le_rfl, B.lt.le⟩
    regular_subset := Subset.rfl
    regular_isOpen := D.regular_isOpen
    regular_mem_nhds := fun ht => D.regular_isOpen.mem_nhds ht }
  let S : SolutionOn (I := I) (M := M) D' := ⟨B.family⟩
  have hD : UniqueDiffOn ℝ D'.carrier := D.regular_isOpen.uniqueDiffOn
  have hgj : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (B.family.metric p.1).inner p.2⟩ :
        TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
          (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ)))
      (D'.carrier ×ˢ univ) := fun p hp =>
    (B.smooth.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hS : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn S := by
    apply isSolutionOn_of_joint_metric D' hD B.family.metric hgj
    intro t ht x v w
    simpa only [SolutionOn.ricciAt, SolutionFamily.ricciAt, metricRicciAt_apply_eq_ricciTensor,
      SolutionOn.family_metric] using
      (metricDerivAt (show SolutionOn (I := I) (M := M) D from ⟨B.family⟩)
        B.equation ⟨t, ht⟩ x v w).hasDerivWithinAt (s := D'.carrier)
  refine ⟨D', rfl, rfl, ?_⟩
  intro lambda hlambda
  let _ := A.charts
  let _ := A.smoothManifold
  let P := S.prod (SolutionOn.const (DifferentialGeometry.scaleMetric (I := 𝓘(ℝ, ℝ))
    (lambda ^ 2) (pow_pos hlambda 2) (DifferentialGeometry.euclideanMetric (E := ℝ))) D')
  have hP : DifferentialGeometry.PDE.RicciFlow.IsSolutionOn P :=
    isSolutionOn_prod_scaleMetric_euclideanMetric S hS (lambda ^ 2) (pow_pos hlambda 2)
  have hpj : ContMDiffOn (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ)))
      ((I.prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, (E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)) ∞
      (fun p : ℝ × (M × ℝ) => (⟨p.2, (P.family.metric p.1).inner p.2⟩ :
        TotalSpace ((E × ℝ) →L[ℝ] (E × ℝ) →L[ℝ] ℝ)
          (fun x => TangentSpace (I.prod 𝓘(ℝ, ℝ)) x →L[ℝ]
            TangentSpace (I.prod 𝓘(ℝ, ℝ)) x →L[ℝ] ℝ)))
      (D'.carrier ×ˢ univ) := fun p hp =>
    (hP.smoothMetric.metricCLMSmoothAt (D.regular_isOpen.mem_nhds hp.1)).contMDiffWithinAt
  have hd := isSolutionOn_descendedMetric P hP (productCoverProjection (M := M))
    (isLocalDiffeomorph_productCoverProjection A) (surjective_productCoverProjection (M := M))
    hD hpj (fun t => metricFiberCompatible_coverProductMetric A (B.family.metric t) lambda hlambda)
  let Bhat : RicciBackground (I := I.prod 𝓘(ℝ, ℝ)) (M := M × Surgery.Topology.Circle) D' a b := {
    family := quotientProductFamily A B.family lambda hlambda
    smooth := hd.smoothMetric
    lt := B.lt
    regular := B.regular
    equation := hd
    B₀ := B.B₀
    B₁ := B.B₁
    B₂ := B.B₂
    B₀_nonneg := B.B₀_nonneg
    B₁_nonneg := B.B₁_nonneg
    B₂_nonneg := B.B₂_nonneg
    ricci_bound := by
      intro t ht q
      have hn := (quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 0 q).2
      simpa only [iterCov, Nat.rec_zero, Nat.add_zero, metricRicci_apply, SolutionFamily.ricciAt,
        quotientProductFamily] using hn.trans_le (B.ricci_bound t ht q.1)
    riemann_bound := by
      intro t ht q
      have hn := (quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 0 q).1
      simpa only [iterCov, Nat.rec_zero, Nat.add_zero, metricRm04_apply, SolutionFamily.rm04At,
        quotientProductFamily] using hn.trans_le (B.riemann_bound t ht q.1)
    nablaRicci_bound := by
      intro t ht q
      have hn := (quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 1 q).2
      have he := hn.trans_le (B.nablaRicci_bound t ht q.1)
      change normSq0S (quotientProductMetric A (B.family.metric t) lambda hlambda) q 3
        (covStep (quotientProductMetric A (B.family.metric t) lambda hlambda) 2
          (metricRicci (quotientProductMetric A (B.family.metric t) lambda hlambda)) q) ≤ B.B₂ ^ 2 at he
      simpa only [covStep_apply, SolutionFamily.connection, SolutionFamily.ricci,
        quotientProductFamily] using he }
  exact ⟨Bhat, rfl, rfl, rfl, rfl, rfl⟩

theorem RicciBackground.exists_uniform_product_curvature_derivative_bounds
    [I.Boundaryless] [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}
    (A : QuotientProductAtlas I M) (B : RicciBackground (I := I) (M := M) D a b) :
    ∃ C : ℝ, B.C ≤ C ∧
      (∀ t ∈ Icc a b, ∀ p : M, normSq0S (B.family.metric t) p 5
        (totalNabla0SFun 4 (B.family.connection t) (B.family.rm04 t) p) ≤ C ^ 2) ∧
      (∀ t ∈ Icc a b, ∀ p : M, normSq0S (B.family.metric t) p 4
        (totalNabla0SFun 3 (B.family.connection t)
          (covStep (B.family.metric t) 2 (B.family.ricci t)) p) ≤ C ^ 2) ∧
      (∀ lambda : ℝ, ∀ hlambda : 0 < lambda,
        letI := A.charts
        letI := A.smoothManifold
        let G := quotientProductFamily A B.family lambda hlambda
        ∀ t ∈ Icc a b, ∀ q : M × Surgery.Topology.Circle,
          normSq0S (G.metric t) q 5 (totalNabla0SFun 4 (G.connection t) (G.rm04 t) q) ≤ C ^ 2 ∧
          normSq0S (G.metric t) q 4 (totalNabla0SFun 3 (G.connection t)
            (covStep (G.metric t) 2 (G.ricci t)) q) ≤ C ^ 2) := by
  obtain ⟨C, hC, hR, hRic⟩ := B.exists_curvature_derivative_bounds
  refine ⟨C, hC, hR, hRic, ?_⟩
  intro lambda hlambda
  let _ := A.charts
  let _ := A.smoothManifold
  dsimp only
  intro t ht q
  constructor
  · have hn := (quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 1 q).1
    have hh := hn.trans_le (hR t ht q.1)
    change normSq0S (quotientProductMetric A (B.family.metric t) lambda hlambda) q 5
      (covStep (quotientProductMetric A (B.family.metric t) lambda hlambda) 4
        (metricRm04 (quotientProductMetric A (B.family.metric t) lambda hlambda)) q) ≤ C ^ 2 at hh
    simpa only [covStep_apply, SolutionFamily.connection, SolutionFamily.rm04,
      quotientProductFamily] using hh
  · have hn := (quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda 2 q).2
    have hh := hn.trans_le (hRic t ht q.1)
    change normSq0S (quotientProductMetric A (B.family.metric t) lambda hlambda) q 4
      (covStep (quotientProductMetric A (B.family.metric t) lambda hlambda) 3
        (covStep (quotientProductMetric A (B.family.metric t) lambda hlambda) 2
          (metricRicci (quotientProductMetric A (B.family.metric t) lambda hlambda))) q) ≤ C ^ 2 at hh
    simpa only [covStep_apply, SolutionFamily.connection, SolutionFamily.ricci,
      quotientProductFamily] using hh

theorem RicciBackground.exists_uniform_product_iterCov_bounds
    [I.Boundaryless] [CompactSpace M] {D : RealTimeInterval} {a b : ℝ}
    (A : QuotientProductAtlas I M) (B : RicciBackground (I := I) (M := M) D a b) (m : ℕ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ t ∈ Icc a b, ∀ p : M,
        normSq0S (B.family.metric t) p (4 + m)
          (iterCov (B.family.metric t) 4 (B.family.rm04 t) m p) ≤ C ^ 2 ∧
        normSq0S (B.family.metric t) p (2 + m)
          (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤ C ^ 2) ∧
      (∀ lambda : ℝ, ∀ hlambda : 0 < lambda,
        letI := A.charts
        letI := A.smoothManifold
        let G := quotientProductFamily A B.family lambda hlambda
        ∀ t ∈ Icc a b, ∀ q : M × Surgery.Topology.Circle,
          normSq0S (G.metric t) q (4 + m) (iterCov (G.metric t) 4 (G.rm04 t) m q) ≤ C ^ 2 ∧
          normSq0S (G.metric t) q (2 + m) (iterCov (G.metric t) 2 (G.ricci t) m q) ≤ C ^ 2) := by
  let F : SolutionOn (I := I) (M := M) D := ⟨B.family⟩
  obtain ⟨_, _, hbound⟩ := rfs_csf_background F B.equation B.lt B.regular
  obtain ⟨K, hK, hRm⟩ := hbound m
  let N := (Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2) * K ^ 2
  have hN : 0 ≤ N := by dsimp only [N]; positivity
  let C := K + N + 1
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hK, hN]
  have hKC : K ≤ C := by dsimp only [C]; linarith only [hN]
  have hNC : N ≤ C := by dsimp only [C]; linarith only [hK]
  have hbase (t : ℝ) (ht : t ∈ Icc a b) (p : M) :
      normSq0S (B.family.metric t) p (4 + m)
        (iterCov (B.family.metric t) 4 (B.family.rm04 t) m p) ≤ C ^ 2 ∧
      normSq0S (B.family.metric t) p (2 + m)
        (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤ C ^ 2 := by
    have hh := hRm t ht p
    rw [nablaKRm_eq_iterCov] at hh
    have hr := ricTower_normSq_le F t m p
    rw [nablaKRm_eq_iterCov] at hr
    change normSq0S (B.family.metric t) p (2 + m)
      (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤
      (Module.finrank ℝ E : ℝ) ^ ((2 + m) + 2) *
        normSq0S (B.family.metric t) p (4 + m)
          (iterCov (B.family.metric t) 4 (B.family.rm04 t) m p) at hr
    refine ⟨hh.trans (pow_le_pow_left₀ hK hKC 2), ?_⟩
    have hNbound : normSq0S (B.family.metric t) p (2 + m)
        (iterCov (B.family.metric t) 2 (B.family.ricci t) m p) ≤ N :=
      hr.trans (mul_le_mul_of_nonneg_left hh (by positivity))
    exact hNbound.trans (hNC.trans (by nlinarith only [hC]))
  refine ⟨C, hC, hbase, ?_⟩
  intro lambda hlambda
  let _ := A.charts
  let _ := A.smoothManifold
  dsimp only
  intro t ht q
  have hnorm := quotientProduct_iterCov_normSq A (B.family.metric t) lambda hlambda m q
  exact ⟨hnorm.1.trans_le (hbase t ht q.1).1, hnorm.2.trans_le (hbase t ht q.1).2⟩


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductBackground.lean ======
