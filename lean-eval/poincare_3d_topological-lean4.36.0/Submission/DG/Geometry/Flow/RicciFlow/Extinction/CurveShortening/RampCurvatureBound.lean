-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductEvolution.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductScalarRegularity.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampContinuation.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampAngleComparison.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampCurvatureBound.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductBackground
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSolution
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Ramps
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.Projection
import Submission.DG.Analysis.Calculus.TimeJet.SpatialDerivatives
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.RampAnglePotential
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ProductSliceRegularity
import Submission.DG.Analysis.Parabolic.MaximumPrinciple.PeriodicReaction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductEvolution.lean ======
section


section

noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.CheegerGromovCompactness

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    {D : RealTimeInterval} {a b s u : ℝ}

omit [SigmaCompactSpace M] in
theorem map_ricciTangent_eq (c : ProductCurve M) (A : QuotientProductAtlas I M)
    (G : SolutionFamily (I := I) (M := M)) (lambda : ℝ) (hlambda : 0 < lambda)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (x t : ℝ) (ht : t ∈ J) :
    letI := A.charts
    letI := A.smoothManifold
    c.map.ricciTangent (quotientProductFamily A G lambda hlambda) x t =
      c.ricciTangent G lambda x t := by
  let _ := A.charts
  let _ := A.smoothManifold
  have hricci := quotientProduct_iterCov_ricci_apply A (G.metric t) lambda hlambda 0
    (c.coverLift x t) (fun _ => c.unitTangent G.metric lambda x t)
  dsimp only [CurveMap.ricciTangent, ProductCurve.ricciTangent, quotientProductFamily,
    SolutionFamily.ricciAt]
  rw [c.map_unitTangent_eq A G.metric lambda hlambda hc x t ht]
  have hricci' :
      (metricRicciAt (quotientProductMetric A (G.metric t) lambda hlambda)
        (productCoverProjection (M := M) (c.coverLift x t)))
          (fun _ => mfderiv (I.prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ))
            (productCoverProjection (M := M)) (c.coverLift x t)
            (c.unitTangent G.metric lambda x t)) =
      (metricRicciAt (G.metric t) (c.projection.lift x t))
        (fun _ => (c.unitTangent G.metric lambda x t).1) := by
    simpa only [iterCov, Nat.rec_zero, Nat.add_zero, metricRicci_apply,
      ProductCurve.coverLift] using! hricci
  have he (v : E × ℝ) :
      (metricRicciAt (quotientProductMetric A (G.metric t) lambda hlambda)
        (productCoverProjection (M := M) (c.coverLift x t))) (fun _ => v) =
      (metricRicciAt (quotientProductMetric A (G.metric t) lambda hlambda)
        (c.map.lift x t)) (fun _ => v) :=
    congrArg (fun q => (metricRicciAt
      (quotientProductMetric A (G.metric t) lambda hlambda) q) (fun _ => v))
      (c.coverProjection_lift x t)
  convert (he _).symm.trans hricci' using 1 <;>
    congr 1 <;> funext i <;> fin_cases i <;> rfl

theorem hasDerivWithinAt_speed
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    HasDerivWithinAt (c.speed B.family.metric lambda x)
      (-(c.curvatureSq B.family.metric lambda x t + c.ricciTangent B.family lambda x t) *
        c.speed B.family.metric lambda x t) (Icc s u) t := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, _, _, _, _⟩ := hB lambda hlambda
  have hm : Bhat.family.metric =
      fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun F => F.metric) hf
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc s u) := by
    rw [hm]
    exact c.isSolutionOn_map A B.family.metric lambda hlambda (uniqueDiffOn_Icc hsu) hc
  have hs := CurveMap.speedEvolution_of_pairingEvolution Bhat c.map hsol.immersed
    (CurveMap.pairingEvolution Bhat hsu hwindow c.map hsol) x t ht
  have he (τ : ℝ) (hτ : τ ∈ Icc s u) :
      c.map.speed Bhat.family.metric x τ = c.speed B.family.metric lambda x τ := by
    rw [hm]
    exact c.map_speed_eq A B.family.metric lambda hlambda hc.smooth x τ hτ
  have hk : c.map.curvatureSq Bhat.family.metric x t =
      c.curvatureSq B.family.metric lambda x t := by
    rw [hm]
    exact c.map_curvatureSq_eq A B.family.metric lambda hlambda hc.smooth hc.immersed x t ht
  have hr : c.map.ricciTangent Bhat.family x t = c.ricciTangent B.family lambda x t := by
    rw [hf]
    exact c.map_ricciTangent_eq A B.family lambda hlambda hc.smooth x t ht
  rw [CurveMap.q, hk, hr, he t ht] at hs
  exact hs.congr_of_mem (fun τ hτ => (he τ hτ).symm) ht

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

end
end

section

noncomputable section

open Bundle Manifold Set
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem height_evolution (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (x t : ℝ) (ht : t ∈ J) :
    derivWithin (c.y x) J t = (c.speed g lambda x t)⁻¹ *
      deriv (fun z => (c.speed g lambda z t)⁻¹ * deriv (fun w => c.y w t) z) x := by
  simpa only [velocity, curvatureVector, Ds, Dx, unitTangent, X,
    Prod.smul_snd, smul_eq_mul] using congrArg Prod.snd (hc.equation x t ht)

private theorem ds_angle_eq_height_derivative (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) {J : Set ℝ}
    (hc : c.IsSolutionOn g lambda J) (x t : ℝ) (ht : t ∈ J) :
    c.ds g lambda (c.angle g lambda) x t = lambda * derivWithin (c.y x) J t := by
  have hangle : (fun z => c.angle g lambda z t) =
      (fun z => lambda * ((c.speed g lambda z t)⁻¹ * deriv (fun w => c.y w t) z)) := by
    funext z
    rw [c.angle_eq]
    ring
  rw [ds, hangle, deriv_const_mul_field, height_evolution c g lambda hc x t ht]
  ring

private theorem hasDerivWithinAt_angle_of_speed (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda : ℝ) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hacc : J ⊆ closure (interior J))
    (hc : c.IsSolutionOn g lambda J) (x t q : ℝ) (ht : t ∈ J)
    (hv : c.speed g lambda x t ≠ 0)
    (hspeed : HasDerivWithinAt (c.speed g lambda x)
      (-q * c.speed g lambda x t) J t) :
    HasDerivWithinAt (c.angle g lambda x)
      (c.ds g lambda (c.ds g lambda (c.angle g lambda)) x t +
        q * c.angle g lambda x t) J t := by
  have hdy : HasDerivWithinAt (fun s => deriv (fun z => c.y z s) x)
      (deriv (fun z => derivWithin (c.y z) J t) x) J t := by
    simpa only [iteratedDeriv_one] using
      DifferentialGeometry.Analysis.hasDerivWithinAt_iteratedDeriv_fst
        (G := c.y) isOpen_univ hJ hacc hc.smooth.2 1 (mem_univ x) ht
  have hds : c.ds g lambda (c.ds g lambda (c.angle g lambda)) x t =
      lambda * (c.speed g lambda x t)⁻¹ *
        deriv (fun z => derivWithin (c.y z) J t) x := by
    have heq : (fun z => c.ds g lambda (c.angle g lambda) z t) =
        fun z => lambda * derivWithin (c.y z) J t :=
      funext (fun z => ds_angle_eq_height_derivative c g lambda hc z t ht)
    change (c.speed g lambda x t)⁻¹ *
      deriv (fun z => c.ds g lambda (c.angle g lambda) z t) x = _
    rw [heq, deriv_const_mul_field]
    ring
  have hprod := ((hspeed.inv hv).const_mul lambda).mul hdy
  have hprod' : HasDerivWithinAt (c.angle g lambda x)
      ((lambda * (-(-q * c.speed g lambda x t) / c.speed g lambda x t ^ 2)) *
          deriv (fun z => c.y z t) x +
        (lambda * (c.speed g lambda x t)⁻¹) *
          deriv (fun z => derivWithin (c.y z) J t) x) J t :=
    hprod.congr_of_mem (fun s _ => c.angle_eq g lambda x s) ht
  apply hprod'.congr_deriv
  rw [hds, c.angle_eq]
  field_simp [hv]
  ring


variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
    {D : RealTimeInterval} {a b s u : ℝ}

theorem hasDerivWithinAt_angle
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    HasDerivWithinAt (c.angle B.family.metric lambda x)
      (c.ds B.family.metric lambda (c.ds B.family.metric lambda
          (c.angle B.family.metric lambda)) x t +
        (c.curvatureSq B.family.metric lambda x t + c.ricciTangent B.family lambda x t) *
          c.angle B.family.metric lambda x t) (Icc s u) t := by
  have hacc : Icc s u ⊆ closure (interior (Icc s u)) := by
    simpa only [interior_Icc, closure_Ioo hsu.ne] using (Subset.refl (Icc s u))
  exact hasDerivWithinAt_angle_of_speed c B.family.metric lambda
    (uniqueDiffOn_Icc hsu) hacc hc x t
    (c.curvatureSq B.family.metric lambda x t + c.ricciTangent B.family lambda x t) ht
    (c.speed_pos_of_immersedOn B.family.metric lambda hlambda hc.immersed x t ht).ne'
    (hasDerivWithinAt_speed B c lambda hlambda hsu hwindow hc x t ht)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

end
end

section

noncomputable section

open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

noncomputable def regularizedCurvature (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda ε x t : ℝ) : ℝ :=
  Real.sqrt (c.curvatureSq g lambda x t + ε ^ 2)

variable [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  {D : RealTimeInterval} {a b s u : ℝ}

omit [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem ds_congr (c : ProductCurve M) (g : ℝ → SmoothRiemannianMetric I M)
    (lambda : ℝ) (f h : ℝ → ℝ → ℝ) (x t : ℝ) (heq : ∀ y, f y t = h y t) :
    c.ds g lambda f x t = c.ds g lambda h x t := by
  unfold ds
  rw [funext heq]

omit [SigmaCompactSpace M] [T2Space M] [I.Boundaryless] in
private theorem regularized_curvature_periodic (c : CurveMap M)
    (g : ℝ → SmoothRiemannianMetric I M) {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (ε t : ℝ) (ht : t ∈ J) :
    Function.Periodic (fun x => c.regularizedCurvature g ε x t) 1 := by
  intro x
  have hperiod := c.curvatureSq_speed_periodic g J hc hi t ht x
  dsimp only at hperiod
  have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun z => c.lift z t) (x + 1) :=
    (contMDiffOn_univ.mp (c.space_slice_contMDiffOn J hc t ht)).mdifferentiableAt (by simp)
  have hs := c.speed_add_period g t x hγ
  have heq : c.curvatureSq g (x + 1) t = c.curvatureSq g x t := by
    rw [hs] at hperiod
    exact mul_right_cancel₀ (c.speed_pos g hi x t ht).ne' hperiod
  simp only [CurveMap.regularizedCurvature, heq]

theorem regularized_curvature_evolution
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc s u))
    (ε : ℝ) (hε : 0 < ε) :
    ContDiffOn ℝ ∞
        (fun p : ℝ × ℝ => c.regularizedCurvature B.family.metric lambda ε p.1 p.2)
        (univ ×ˢ Icc s u) ∧
      (∀ t ∈ Icc s u, Function.Periodic
        (fun x => c.regularizedCurvature B.family.metric lambda ε x t) 1) ∧
      (∀ x t, t ∈ Icc s u →
        0 ≤ c.regularizedCurvature B.family.metric lambda ε x t -
          c.curvature B.family.metric lambda x t ∧
        c.regularizedCurvature B.family.metric lambda ε x t -
          c.curvature B.family.metric lambda x t ≤ ε) ∧
      ∀ x t, t ∈ Icc s u →
        derivWithin (c.regularizedCurvature B.family.metric lambda ε x) (Icc s u) t ≤
          c.ds B.family.metric lambda
            (c.ds B.family.metric lambda (c.regularizedCurvature B.family.metric lambda ε)) x t +
          c.curvatureSq B.family.metric lambda x t *
            c.regularizedCurvature B.family.metric lambda ε x t +
          B.C * (c.regularizedCurvature B.family.metric lambda ε x t + 1) := by
  let A : QuotientProductAtlas I M := quotientProductAtlas
  let _ := A.charts
  let _ := A.smoothManifold
  obtain ⟨D', _, _, hB⟩ := exists_quotientProduct_ricciBackground_on_regular A B
  obtain ⟨Bhat, hf, _, _, _, hC⟩ := hB lambda hlambda
  have hm : Bhat.family.metric =
      fun τ => quotientProductMetric A (B.family.metric τ) lambda hlambda :=
    congrArg (fun F => F.metric) hf
  have hsol : c.map.IsSolutionOn Bhat.family.metric (Icc s u) := by
    rw [hm]
    exact c.isSolutionOn_map A B.family.metric lambda hlambda (uniqueDiffOn_Icc hsu) hc
  have hk (x t : ℝ) (ht : t ∈ Icc s u) :
      c.map.curvatureSq Bhat.family.metric x t = c.curvatureSq B.family.metric lambda x t := by
    rw [hm]
    exact c.map_curvatureSq_eq A B.family.metric lambda hlambda hc.smooth hc.immersed x t ht
  have he (x t : ℝ) (ht : t ∈ Icc s u) :
      c.map.regularizedCurvature Bhat.family.metric ε x t =
        c.regularizedCurvature B.family.metric lambda ε x t := by
    simp only [CurveMap.regularizedCurvature, regularizedCurvature, hk x t ht]
  have hds (f : ℝ → ℝ → ℝ) (x t : ℝ) (ht : t ∈ Icc s u) :
      c.map.ds Bhat.family.metric f x t = c.ds B.family.metric lambda f x t := by
    rw [hm]
    exact map_ds_eq c A B.family.metric lambda hlambda hc.smooth f x t ht
  obtain ⟨hreg, herr, hpde⟩ := rfs_csf_regularized_curvature Bhat hsu hwindow c.map hsol ε hε
  refine ⟨hreg.congr (fun p hp => (he p.1 p.2 hp.2).symm), ?_, ?_, ?_⟩
  · intro t ht x
    change c.regularizedCurvature B.family.metric lambda ε (x + 1) t =
      c.regularizedCurvature B.family.metric lambda ε x t
    rw [← he (x + 1) t ht, ← he x t ht]
    exact regularized_curvature_periodic c.map Bhat.family.metric hsol.smooth
      hsol.immersed ε t ht x
  · intro x t ht
    simpa only [he x t ht, CurveMap.curvature, hk x t ht, ProductCurve.curvature]
      using herr x t ht
  · intro x t ht
    have hd : derivWithin (c.map.regularizedCurvature Bhat.family.metric ε x) (Icc s u) t =
        derivWithin (c.regularizedCurvature B.family.metric lambda ε x) (Icc s u) t :=
      derivWithin_congr (fun τ hτ => he x τ hτ) (he x t ht)
    have hss : c.map.ds Bhat.family.metric
        (c.map.ds Bhat.family.metric (c.map.regularizedCurvature Bhat.family.metric ε)) x t =
        c.ds B.family.metric lambda
          (c.ds B.family.metric lambda (c.regularizedCurvature B.family.metric lambda ε)) x t := by
      rw [hds _ x t ht]
      apply ds_congr
      intro y
      rw [hds _ y t ht]
      exact ds_congr c B.family.metric lambda _ _ y t (fun z => he z t ht)
    simpa only [hd, hss, hk x t ht, he x t ht, hC] using hpde x t ht

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

end
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductEvolution.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductScalarRegularity.lean ======
section


noncomputable section

open Bundle Manifold Set
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    {D : RealTimeInterval}

theorem inner_X_self_contDiffOn (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    (lambda : ℝ) {J : Set ℝ} (hJ : UniqueDiffOn ℝ J) (hreg : J ⊆ D.regular)
    (hc : c.SmoothOn (I := I) J) :
    ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => c.inner g lambda p.1 p.2 (c.X p.1 p.2) (c.X p.1 p.2))
      (univ ×ˢ J) := by
  have hX := CurveMap.Field.smoothOn_X c.projection J hc.1
  have hinner := CurveMap.Field.smoothOn_inner g hG hreg c.projection hc.1
    (c.projection.X (I := I)) (c.projection.X (I := I)) hX hX
  have hy : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => deriv (fun x => c.y x p.2) p.1) (univ ×ˢ J) :=
    DifferentialGeometry.Analysis.contDiffOn_deriv_fst isOpen_univ hJ hc.2
  have hsum := hinner.add ((contDiffOn_const (c := lambda ^ 2)).mul (hy.pow 2))
  exact hsum.congr fun p _ => c.inner_X_self g lambda p.1 p.2

theorem speed_contDiffOn (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hreg : J ⊆ D.regular)
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.speed g lambda p.1 p.2) (univ ×ˢ J) := by
  have hinner := c.inner_X_self_contDiffOn g hG lambda hJ hreg hc
  change ContDiffOn ℝ ∞
    (fun p : ℝ × ℝ => Real.sqrt
      (c.inner g lambda p.1 p.2 (c.X p.1 p.2) (c.X p.1 p.2))) (univ ×ˢ J)
  refine hinner.sqrt ?_
  intro p hp
  rw [← c.speed_sq g lambda p.1 p.2]
  exact ne_of_gt (pow_pos (c.speed_pos_of_immersedOn g lambda hlambda hi p.1 p.2 hp.2) 2)

theorem angle_contDiffOn (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M)
    (hG : MetricFamilySmoothOn (I := I) (M := M) D g)
    (lambda : ℝ) (hlambda : 0 < lambda) {J : Set ℝ}
    (hJ : UniqueDiffOn ℝ J) (hreg : J ⊆ D.regular)
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => c.angle g lambda p.1 p.2) (univ ×ˢ J) := by
  have hs := c.speed_contDiffOn g hG lambda hlambda hJ hreg hc hi
  have hinv := hs.inv fun p hp =>
    ne_of_gt (c.speed_pos_of_immersedOn g lambda hlambda hi p.1 p.2 hp.2)
  have hy : ContDiffOn ℝ ∞
      (fun p : ℝ × ℝ => deriv (fun x => c.y x p.2) p.1) (univ ×ˢ J) :=
    DifferentialGeometry.Analysis.contDiffOn_deriv_fst isOpen_univ hJ hc.2
  exact ((contDiffOn_const (c := lambda)).mul hinv |>.mul hy).congr
    fun p _ => c.angle_eq g lambda p.1 p.2

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ProductScalarRegularity.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampContinuation.lean ======
section


noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

namespace ProductCurve.IsSolutionOn

omit [CompleteSpace E] in
theorem mono {g : ℝ → SmoothRiemannianMetric I M} {lambda : ℝ} {J K : Set ℝ}
    {c : ProductCurve M} (hK : K ⊆ J)
    (huniq : ∀ t ∈ K, UniqueMDiffWithinAt 𝓘(ℝ, ℝ) K t)
    (h : c.IsSolutionOn g lambda J) :
    c.IsSolutionOn g lambda K where
  smooth := ⟨h.smooth.1.mono (Set.prod_mono Subset.rfl hK),
    h.smooth.2.mono (Set.prod_mono Subset.rfl hK)⟩
  immersed := fun x t ht => h.immersed x t (hK ht)
  equation := by
    intro x t ht
    have hy : DifferentiableWithinAt ℝ (c.y x) J t := by
      have hz : ContDiffWithinAt ℝ ∞ (fun s : ℝ => ((x, s) : ℝ × ℝ)) J t := by fun_prop
      exact ((h.smooth.2 (x, t) ⟨mem_univ x, hK ht⟩).comp t hz
        (fun s hs' => ⟨mem_univ x, hs'⟩)).differentiableWithinAt (by simp)
    have hMD : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (fun s : ℝ => c.projection.lift x s) J t :=
      (c.projection.time_slice_contMDiffWithinAt (I := I) J h.smooth.1 x t
        (hK ht)).mdifferentiableWithinAt (by simp)
    have hmem : J ∈ 𝓝[K] t := Filter.mem_of_superset self_mem_nhdsWithin hK
    have h1 : mfderivWithin 𝓘(ℝ, ℝ) I (fun s : ℝ => c.projection.lift x s) K t
        = mfderivWithin 𝓘(ℝ, ℝ) I (fun s : ℝ => c.projection.lift x s) J t :=
      hMD.mfderivWithin_mono_of_mem_nhdsWithin (huniq t ht) hmem
    have h2 : derivWithin (c.y x) K t = derivWithin (c.y x) J t :=
      derivWithin_subset hK (huniq t ht).uniqueDiffWithinAt hy
    have hvel : c.velocity (I := I) K x t = c.velocity (I := I) J x t := by
      simp only [ProductCurve.velocity, CurveMap.velocity, h1, h2]
    rw [hvel]
    exact h.equation x t (hK ht)

omit [CompleteSpace E] in
theorem mono_Icc {g : ℝ → SmoothRiemannianMetric I M} {lambda : ℝ} {a a' b' b : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) (hab : a' < b') {c : ProductCurve M}
    (h : c.IsSolutionOn g lambda (Icc a b)) :
    c.IsSolutionOn g lambda (Icc a' b') :=
  mono (Icc_subset_Icc ha hb)
    (fun t ht => ((uniqueDiffOn_Icc hab) t ht).uniqueMDiffWithinAt) h

end ProductCurve.IsSolutionOn

namespace ProductCurve.IsRampOn

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem mono {g : ℝ → SmoothRiemannianMetric I M} {lambda : ℝ} {J K : Set ℝ}
    {c : ProductCurve M} (hK : K ⊆ J) (h : c.IsRampOn g lambda J) :
    c.IsRampOn g lambda K :=
  ⟨fun x t ht => h.1 x t (hK ht), fun x t ht => h.2 x t (hK ht)⟩

end ProductCurve.IsRampOn

variable [SigmaCompactSpace M] [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]

variable {D : RealTimeInterval} {a b : ℝ}

structure RampUniformExtension
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) where
  localTime : ℝ
  local_time_pos : 0 < localTime
  exists_from_start : ∀ c₀ : ProductCurve M, c₀.SmoothOn (I := I) {a} →
    c₀.IsRampOn B.family.metric lambda {a} →
    ∃ c : ProductCurve M,
      c.IsSolutionOn B.family.metric lambda (Icc a (a + localTime)) ∧
      c.IsRampOn B.family.metric lambda (Icc a (a + localTime)) ∧
      (∀ z, c.map z a = c₀.map z a) ∧
      ∀ x t, t ∈ Icc a (min b (a + localTime)) →
        c.curvature B.family.metric lambda x t ≤
          c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t
  extend : ∀ (T : ℝ) (c c₀ : ProductCurve M),
    a ≤ T → T < b → c₀.SmoothOn (I := I) {a} →
    c₀.IsRampOn B.family.metric lambda {a} →
    (∀ z, c.map z a = c₀.map z a) →
    c.IsSolutionOn B.family.metric lambda (Icc a T) →
    c.IsRampOn B.family.metric lambda (Icc a T) →
    (∀ x t, t ∈ Icc a T →
      c.curvature B.family.metric lambda x t ≤
        c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t) →
    ∃ c' : ProductCurve M,
      c'.IsSolutionOn B.family.metric lambda (Icc a (T + localTime)) ∧
      c'.IsRampOn B.family.metric lambda (Icc a (T + localTime)) ∧
      (∀ z t, t ∈ Icc a T → c'.map z t = c.map z t) ∧
      ∀ x t, t ∈ Icc a (min b (T + localTime)) →
        c'.curvature B.family.metric lambda x t ≤
          c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t

def RampLocalUniqueness
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ) : Prop :=
  ∀ (s t₁ t₂ : ℝ), a ≤ s → s < t₁ → s < t₂ → t₁ ≤ b → t₂ ≤ b →
    ∀ c₁ c₂ : ProductCurve M,
      c₁.IsSolutionOn B.family.metric lambda (Icc s t₁) →
      c₂.IsSolutionOn B.family.metric lambda (Icc s t₂) →
      (∀ z, c₁.map z s = c₂.map z s) →
      ∀ z t, t ∈ Icc s (min t₁ t₂) → c₁.map z t = c₂.map z t

namespace RampExistenceInput

private theorem min_eq_right_of_lt (b x : ℝ) (h : min b x < b) : min b x = x := by
  rcases le_total b x with hbx | hxb
  · rw [min_eq_left hbx] at h
    exact absurd h (lt_irrefl b)
  · exact min_eq_right hxb

theorem of_uniformExtension_and_localUniqueness
    (B : RicciBackground (I := I) (M := M) D a b) (lambda : ℝ)
    (H : RampUniformExtension (I := I) (M := M) (D := D) (a := a) (b := b) B lambda)
    (U : RampLocalUniqueness (I := I) (M := M) (D := D) (a := a) (b := b) B lambda) :
    RampExistenceInput (I := I) (M := M) (D := D) (a := a) (b := b) B lambda := by
  refine ⟨?_, ?_⟩
  · intro c₀ hsmooth hramp₀
    have hτ : 0 < H.localTime := H.local_time_pos
    have key : ∀ n : ℕ, 1 ≤ n → ∃ c : ProductCurve M,
        c.IsSolutionOn B.family.metric lambda (Icc a (min b (a + (n : ℝ) * H.localTime))) ∧
        c.IsRampOn B.family.metric lambda (Icc a (min b (a + (n : ℝ) * H.localTime))) ∧
        (∀ z, c.map z a = c₀.map z a) ∧
        ∀ x t, t ∈ Icc a (min b (a + (n : ℝ) * H.localTime)) →
          c.curvature B.family.metric lambda x t ≤
            c₀.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b t := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        obtain ⟨c, hsol, hramp, hdat, hcurv⟩ := H.exists_from_start c₀ hsmooth hramp₀
        have hgoal : min b (a + ((1 : ℕ) : ℝ) * H.localTime) = min b (a + H.localTime) := by
          norm_num
        rw [hgoal]
        exact ⟨c,
          ProductCurve.IsSolutionOn.mono_Icc le_rfl (min_le_right _ _)
            (lt_min B.lt (by linarith)) hsol,
          hramp.mono (Icc_subset_Icc le_rfl (min_le_right _ _)),
          hdat,
          hcurv⟩
      | succ n hn ih =>
        obtain ⟨c, hsol, hramp, hdat, hcurv⟩ := ih
        by_cases hb : min b (a + (n : ℝ) * H.localTime) = b
        · have hnext : min b (a + (((n + 1 : ℕ) : ℝ)) * H.localTime) =
              min b (a + (n : ℝ) * H.localTime) := by
            have hge : b ≤ a + (n : ℝ) * H.localTime := min_eq_left_iff.mp hb
            have hcast : a + (((n + 1 : ℕ) : ℝ)) * H.localTime =
                a + (n : ℝ) * H.localTime + H.localTime := by
              push_cast
              ring
            rw [hcast, min_eq_left (by linarith), hb]
          refine ⟨c, ?_, ?_, hdat, ?_⟩
          · rw [hnext]; exact hsol
          · rw [hnext]; exact hramp
          · intro x t ht
            rw [hnext] at ht
            exact hcurv x t ht
        · have hlt : min b (a + (n : ℝ) * H.localTime) < b :=
            lt_of_le_of_ne (min_le_left _ _) hb
          have hnonneg : (0 : ℝ) ≤ (n : ℝ) * H.localTime :=
            mul_nonneg (Nat.cast_nonneg n) hτ.le
          have hle : a ≤ min b (a + (n : ℝ) * H.localTime) := le_min B.lt.le (by linarith)
          have heq : min b (a + (n : ℝ) * H.localTime) = a + (n : ℝ) * H.localTime :=
            min_eq_right_of_lt b _ hlt
          obtain ⟨c', hsol', hramp', hagree, hcurv'⟩ :=
            H.extend (min b (a + (n : ℝ) * H.localTime)) c c₀ hle hlt hsmooth hramp₀
              hdat hsol hramp hcurv
          have hnext : min b (min b (a + (n : ℝ) * H.localTime) + H.localTime) =
              min b (a + (((n + 1 : ℕ) : ℝ)) * H.localTime) := by
            rw [heq]
            congr 1
            push_cast
            ring
          have hle' : min b (a + (((n + 1 : ℕ) : ℝ)) * H.localTime) ≤
              min b (a + (n : ℝ) * H.localTime) + H.localTime := by
            rw [← hnext]
            exact min_le_right _ _
          have hpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * H.localTime :=
            mul_pos (Nat.cast_pos.mpr (Nat.succ_pos n)) hτ
          refine ⟨c',
            ProductCurve.IsSolutionOn.mono_Icc le_rfl hle' (lt_min B.lt (by linarith)) hsol',
            hramp'.mono (Icc_subset_Icc le_rfl hle'), ?_, ?_⟩
          · intro z
            rw [hagree z a ⟨le_rfl, hle⟩]
            exact hdat z
          · intro x t ht
            rw [← hnext] at ht
            exact hcurv' x t ht
    obtain ⟨c, hsol, hramp, hdat, hcurv⟩ :=
      key (Nat.ceil ((b - a) / H.localTime))
        (Nat.succ_le_of_lt (Nat.ceil_pos.mpr (div_pos (sub_pos.mpr B.lt) hτ)))
    have hmul : (b - a) / H.localTime ≤ (Nat.ceil ((b - a) / H.localTime) : ℝ) :=
      Nat.le_ceil _
    rw [div_le_iff₀ hτ] at hmul
    have hmin : min b (a + (Nat.ceil ((b - a) / H.localTime) : ℝ) * H.localTime) = b :=
      min_eq_left (by linarith [hmul])
    rw [hmin] at hsol hramp hcurv
    exact ⟨c, hsol, hramp, hdat, hcurv⟩
  · intro c₀ c d hc hd hc₀ hd₀ z t ht
    exact (U a b b le_rfl B.lt B.lt le_rfl le_rfl c d hc hd
      (fun z => by rw [hc₀ z, hd₀ z]) z t (by simpa using ht)).symm

end RampExistenceInput

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampContinuation.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampAngleComparison.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

private theorem periodic_nonneg_on_interval
    {w : ℝ → ℝ → ℝ} {s v : ℝ} (hsv : s < v)
    (hper : ∀ x t, t ∈ Icc s v → w (x + 1) t = w x t)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, 0 ≤ w x s)
    (htdiff : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => w x τ) t)
    (hmin : ∀ x t, t ∈ Ioo s v → IsLocalMin (fun y => w y t) x →
      0 ≤ deriv (fun τ => w x τ) t) :
    ∀ x t, t ∈ Icc s v → 0 ≤ w x t := by
  classical
  let W : ℝ → ℝ → ℝ := fun x t => if t ∈ Icc s v then w x t else w x s
  have heq (x t : ℝ) (ht : t ∈ Ioo s v) :
      (fun τ => W x τ) =ᶠ[𝓝 t] fun τ => w x τ := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
    exact ite_eq_left hτ
  have h := periodic_nonneg_of_nonnegative_minimum_derivative hsv
    (w := W) (fun x t => by
      dsimp only [W]
      split_ifs with ht
      · exact hper x t ht
      · exact hper x s ⟨le_rfl, hsv.le⟩)
    (hcont.congr (fun p hp => ite_eq_left hp.2))
    (fun x => by simpa only [W, ite_eq_left (show s ∈ Icc s v from ⟨le_rfl, hsv.le⟩)]
      using hinit x)
    (fun x t ht => (htdiff x t ht).congr_of_eventuallyEq (heq x t ht))
    (fun x t ht hm => by
      have hm' : IsLocalMin (fun y => w y t) x := by
        simpa only [W, ite_eq_left (show t ∈ Icc s v from ⟨ht.1.le, ht.2.le⟩)] using hm
      rw [(heq x t ht).deriv_eq]
      exact hmin x t ht hm')
  intro x t ht
  simpa only [W, ite_eq_left ht] using h x t ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] {D : RealTimeInterval} {a b s v : ℝ}

private theorem angle_lower_bound_of_evolution
    (B : RicciBackground (I := I) (M := M) D a b)
    (lambda : ℝ) (hlambda : 0 < lambda)
    (hwindow : Icc s v ⊆ Icc a b)
    (c : ProductCurve M) (hc : c.IsSolutionOn B.family.metric lambda (Icc s v))
    (hramp : c.IsRampOn B.family.metric lambda (Icc s v))
    (u₀ : ℝ) (hinit : ∀ x, u₀ ≤ c.angle B.family.metric lambda x s)
    (hper : ∀ x t, t ∈ Icc s v → c.angle B.family.metric lambda (x + 1) t =
      c.angle B.family.metric lambda x t)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => c.angle B.family.metric lambda p.1 p.2)
      (Icc 0 1 ×ˢ Icc s v))
    (htdiff : ∀ x t, t ∈ Ioo s v →
      DifferentiableAt ℝ (fun τ => c.angle B.family.metric lambda x τ) t)
    (hxdiff : ∀ x t, t ∈ Ioo s v →
      DifferentiableAt ℝ (fun y => c.angle B.family.metric lambda y t) x)
    (hxxdiff : ∀ x t, t ∈ Ioo s v →
      DifferentiableAt ℝ (fun y => deriv (fun z => c.angle B.family.metric lambda z t) y) x)
    (hsdiff : ∀ x t, t ∈ Ioo s v →
      DifferentiableAt ℝ (fun y => c.speed B.family.metric lambda y t) x)
    (hpde : ∀ x t, t ∈ Icc s v →
      derivWithin (c.angle B.family.metric lambda x) (Icc s v) t =
        c.ds B.family.metric lambda (c.ds B.family.metric lambda
          (c.angle B.family.metric lambda)) x t +
          (c.curvatureSq B.family.metric lambda x t + c.ricciTangent B.family lambda x t) *
            c.angle B.family.metric lambda x t)
    (x t : ℝ) (ht : t ∈ Icc s v) :
    u₀ * Real.exp (-B.B₀ * (t - s)) ≤ c.angle B.family.metric lambda x t := by
  have hmain : ∀ x τ, τ ∈ Icc s v →
      0 ≤ Real.exp (B.B₀ * (τ - s)) * c.angle B.family.metric lambda x τ - u₀ := by
    rcases lt_or_ge s v with hsv | hsv
    · refine periodic_nonneg_on_interval
        (w := fun x τ => Real.exp (B.B₀ * (τ - s)) * c.angle B.family.metric lambda x τ - u₀)
        hsv ?_ ?_ ?_ ?_ ?_
      · intro x τ hτ
        rw [hper x τ hτ]
      · have h1 : ContinuousOn (fun p : ℝ × ℝ => Real.exp (B.B₀ * (p.2 - s)) *
            c.angle B.family.metric lambda p.1 p.2) (Icc 0 1 ×ˢ Icc s v) :=
          ContinuousOn.mul
            ((Real.continuous_exp.comp
              (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn)
            hcont
        exact ContinuousOn.sub h1 continuousOn_const
      · intro x
        have h := hinit x
        have h1 : Real.exp (B.B₀ * (s - s)) * c.angle B.family.metric lambda x s =
            c.angle B.family.metric lambda x s := by
          rw [sub_self, mul_zero, Real.exp_zero, one_mul]
        rw [h1]
        exact sub_nonneg.mpr h
      · intro x τ hτ
        refine DifferentiableAt.sub_const ?_ u₀
        refine DifferentiableAt.fun_mul ?_ (htdiff x τ hτ)
        fun_prop
      · intro x τ hτ hmin
        have hmin' : ∀ᶠ y in 𝓝 x,
            Real.exp (B.B₀ * (τ - s)) * c.angle B.family.metric lambda x τ - u₀ ≤
              Real.exp (B.B₀ * (τ - s)) * c.angle B.family.metric lambda y τ - u₀ := hmin
        have hangle_min : IsLocalMin (fun y => c.angle B.family.metric lambda y τ) x := by
          filter_upwards [hmin'] with y hy
          have he : 0 < Real.exp (B.B₀ * (τ - s)) := Real.exp_pos _
          have h5 : Real.exp (B.B₀ * (τ - s)) * c.angle B.family.metric lambda x τ ≤
              Real.exp (B.B₀ * (τ - s)) * c.angle B.family.metric lambda y τ := by linarith
          exact le_of_mul_le_mul_left h5 he
        have hangle_pos : 0 < c.angle B.family.metric lambda x τ :=
          hramp.2 x τ ⟨hτ.1.le, hτ.2.le⟩
        have hchain : 0 ≤ c.ds B.family.metric lambda
            (c.ds B.family.metric lambda (c.angle B.family.metric lambda)) x τ :=
          le_zero_ds_ds_of_isLocalMin c B.family.metric lambda (c.angle B.family.metric lambda) x τ
            (hsdiff x τ hτ)
            (ProductCurve.speed_pos_of_immersed c B.family.metric lambda hlambda hc.immersed x τ
              ⟨hτ.1.le, hτ.2.le⟩)
            (hxdiff x τ hτ)
            (hxxdiff x τ hτ) hangle_min
        have hQ : 0 ≤ c.curvatureSq B.family.metric lambda x τ +
            c.ricciTangent B.family lambda x τ + B.B₀ := by
          have h1 := ProductCurve.curvatureSq_add_ricciTangent_lower_bound
            B lambda x τ (hwindow ⟨hτ.1.le, hτ.2.le⟩) c
          linarith
        have hpde := hpde x τ ⟨hτ.1.le, hτ.2.le⟩
        have hdw : derivWithin (c.angle B.family.metric lambda x) (Icc s v) τ =
            deriv (c.angle B.family.metric lambda x) τ :=
          derivWithin_of_mem_nhds (Icc_mem_nhds hτ.1 hτ.2)
        rw [hdw] at hpde
        have hpde' : deriv (fun ρ => c.angle B.family.metric lambda x ρ) τ =
            c.ds B.family.metric lambda (c.ds B.family.metric lambda
                (c.angle B.family.metric lambda)) x τ +
              (c.curvatureSq B.family.metric lambda x τ +
                c.ricciTangent B.family lambda x τ) * c.angle B.family.metric lambda x τ := hpde
        have hderivw : deriv (fun ρ => Real.exp (B.B₀ * (ρ - s)) *
            c.angle B.family.metric lambda x ρ - u₀) τ =
            Real.exp (B.B₀ * (τ - s)) *
              (c.ds B.family.metric lambda (c.ds B.family.metric lambda
                  (c.angle B.family.metric lambda)) x τ +
                (c.curvatureSq B.family.metric lambda x τ +
                  c.ricciTangent B.family lambda x τ) * c.angle B.family.metric lambda x τ +
                B.B₀ * c.angle B.family.metric lambda x τ) := by
          have hda : HasDerivAt (fun ρ => c.angle B.family.metric lambda x ρ)
              (deriv (fun ρ => c.angle B.family.metric lambda x ρ) τ) τ :=
            (htdiff x τ hτ).hasDerivAt
          have hde : HasDerivAt (fun ρ : ℝ => Real.exp (B.B₀ * (ρ - s)))
              (Real.exp (B.B₀ * (τ - s)) * B.B₀) τ := by
            have h1 : HasDerivAt (fun ρ : ℝ => B.B₀ * (ρ - s)) B.B₀ τ := by
              simpa using ((hasDerivAt_id τ).sub_const s).const_mul B.B₀
            simpa using h1.exp
          have hd := (hde.mul hda).sub_const u₀
          have hd' : HasDerivAt (fun ρ => Real.exp (B.B₀ * (ρ - s)) *
              c.angle B.family.metric lambda x ρ - u₀)
              (Real.exp (B.B₀ * (τ - s)) * B.B₀ * c.angle B.family.metric lambda x τ +
                Real.exp (B.B₀ * (τ - s)) *
                  deriv (fun ρ => c.angle B.family.metric lambda x ρ) τ) τ := hd
          rw [hd'.deriv, hpde']
          ring
        rw [hderivw]
        have he : 0 < Real.exp (B.B₀ * (τ - s)) := Real.exp_pos _
        refine mul_nonneg he.le ?_
        have h1 : 0 ≤ (c.curvatureSq B.family.metric lambda x τ +
            c.ricciTangent B.family lambda x τ + B.B₀) * c.angle B.family.metric lambda x τ :=
          mul_nonneg hQ hangle_pos.le
        have h2 : (c.curvatureSq B.family.metric lambda x τ +
            c.ricciTangent B.family lambda x τ + B.B₀) * c.angle B.family.metric lambda x τ =
            (c.curvatureSq B.family.metric lambda x τ +
              c.ricciTangent B.family lambda x τ) * c.angle B.family.metric lambda x τ +
              B.B₀ * c.angle B.family.metric lambda x τ := by ring
        linarith [hchain, h1, h2]
    · intro x τ hτ
      have hτs : τ = s := le_antisymm (hτ.2.trans hsv) hτ.1
      subst hτs
      simpa using hinit x
  have h := hmain x t ht
  have h2 : u₀ ≤ Real.exp (B.B₀ * (t - s)) * c.angle B.family.metric lambda x t := by linarith
  have h4 : Real.exp (B.B₀ * (t - s)) * Real.exp (-B.B₀ * (t - s)) = 1 := by
    have h5 : B.B₀ * (t - s) + -B.B₀ * (t - s) = 0 := by ring
    rw [← Real.exp_add, h5, Real.exp_zero]
  calc u₀ * Real.exp (-B.B₀ * (t - s))
      ≤ (Real.exp (B.B₀ * (t - s)) * c.angle B.family.metric lambda x t) *
          Real.exp (-B.B₀ * (t - s)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = c.angle B.family.metric lambda x t *
          (Real.exp (B.B₀ * (t - s)) * Real.exp (-B.B₀ * (t - s))) := by ring
    _ = c.angle B.family.metric lambda x t := by rw [h4, mul_one]


theorem ProductCurve.angle_lower_bound_of_isRampOn
    [SigmaCompactSpace M] [I.Boundaryless]
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hsv : s < v) (hwindow : Icc s v ⊆ Icc a b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc s v))
    (hramp : c.IsRampOn B.family.metric lambda (Icc s v))
    (u₀ : ℝ) (hinit : ∀ x, u₀ ≤ c.angle B.family.metric lambda x s)
    (x t : ℝ) (ht : t ∈ Icc s v) :
    u₀ * Real.exp (-B.B₀ * (t - s)) ≤ c.angle B.family.metric lambda x t := by
  have hpde := c.hasDerivWithinAt_angle B lambda hlambda hsv hwindow hc
  have hangle (τ : ℝ) (hτ : τ ∈ Icc s v) :
      ContDiff ℝ ∞ (fun y => c.angle B.family.metric lambda y τ) :=
    c.angle_contDiff_of_immersedOn B.family.metric lambda hlambda hc.smooth hc.immersed τ hτ
  refine angle_lower_bound_of_evolution B lambda hlambda hwindow c hc hramp u₀ hinit
    (fun y τ hτ => c.angle_add_period B.family.metric lambda hc.smooth τ hτ y)
    ?_ ?_ ?_ ?_ ?_ ?_ x t ht
  · exact (c.angle_contDiffOn B.family.metric B.smooth lambda hlambda
      (uniqueDiffOn_Icc hsv) (fun τ hτ => B.regular (hwindow hτ))
        hc.smooth hc.immersed).continuousOn.mono
        (Set.prod_mono (subset_univ _) Subset.rfl)
  · intro y τ hτ
    exact ((hpde y τ ⟨hτ.1.le, hτ.2.le⟩).hasDerivAt
      (Icc_mem_nhds hτ.1 hτ.2)).differentiableAt
  · intro y τ hτ
    exact ((hangle τ ⟨hτ.1.le, hτ.2.le⟩).differentiable (by simp)).differentiableAt
  · intro y τ hτ
    exact (((contDiff_infty_iff_deriv.mp (hangle τ ⟨hτ.1.le, hτ.2.le⟩)).2).differentiable
      (by simp)).differentiableAt
  · intro y τ hτ
    exact ((c.speed_contDiff_of_immersedOn B.family.metric lambda hlambda hc.smooth
      hc.immersed τ ⟨hτ.1.le, hτ.2.le⟩).differentiable (by simp)).differentiableAt
  · intro y τ hτ
    exact (hpde y τ hτ).derivWithin ((uniqueDiffOn_Icc hsv) τ hτ)


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampAngleComparison.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampCurvatureBound.lean ======
section


noncomputable section

open Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve

private theorem periodic_le_on_interval
    {w : ℝ → ℝ → ℝ} {s v M : ℝ} (hsv : s < v)
    (hper : ∀ x t, t ∈ Icc s v → w (x + 1) t = w x t)
    (hcont : ContinuousOn (fun p : ℝ × ℝ => w p.1 p.2) (Icc 0 1 ×ˢ Icc s v))
    (hinit : ∀ x, w x s ≤ M)
    (htdiff : ∀ x t, t ∈ Ioo s v → DifferentiableAt ℝ (fun τ => w x τ) t)
    (hmax : ∀ x t, t ∈ Ioo s v → IsLocalMax (fun y => w y t) x →
      deriv (fun τ => w x τ) t ≤ 0) :
    ∀ x t, t ∈ Icc s v → w x t ≤ M := by
  classical
  let W : ℝ → ℝ → ℝ := fun x t => if t ∈ Icc s v then w x t else w x s
  have heq (x t : ℝ) (ht : t ∈ Ioo s v) :
      (fun τ => W x τ) =ᶠ[𝓝 t] fun τ => w x τ := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with τ hτ
    exact ite_eq_left hτ
  have h := periodic_le_of_nonpositive_maximum_derivative hsv
    (w := W) (fun x t => by
      dsimp only [W]
      split_ifs with ht
      · exact hper x t ht
      · exact hper x s ⟨le_rfl, hsv.le⟩)
    (hcont.congr (fun p hp => ite_eq_left hp.2))
    (fun x => by simpa only [W, ite_eq_left (show s ∈ Icc s v from ⟨le_rfl, hsv.le⟩)]
      using hinit x)
    (fun x t ht => (htdiff x t ht).congr_of_eventuallyEq (heq x t ht))
    (fun x t ht hm => by
      have hm' : IsLocalMax (fun y => w y t) x := by
        simpa only [W, ite_eq_left (show t ∈ Icc s v from ⟨ht.1.le, ht.2.le⟩)] using hm
      rw [(heq x t ht).deriv_eq]
      exact hmax x t ht hm')
  intro x t ht
  simpa only [W, ite_eq_left ht] using h x t ht

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

private theorem ds_linear_combination (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda K x t : ℝ)
    (f h : ℝ → ℝ → ℝ)
    (hf : DifferentiableAt ℝ (fun y => f y t) x)
    (hh : DifferentiableAt ℝ (fun y => h y t) x) :
    c.ds g lambda (fun y τ => K * f y τ - h y τ) x t =
      K * c.ds g lambda f x t - c.ds g lambda h x t := by
  unfold ds
  dsimp only
  rw [deriv_fun_sub (hf.const_mul K) hh, deriv_const_mul K hf]
  ring

private theorem ds_contDiff_of_contDiff (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda t : ℝ) (f : ℝ → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun y => c.speed g lambda y t))
    (hpos : ∀ y, c.speed g lambda y t ≠ 0)
    (hf : ContDiff ℝ ∞ (fun y => f y t)) :
    ContDiff ℝ ∞ (fun y => c.ds g lambda f y t) := by
  exact (hs.inv hpos).mul (contDiff_infty_iff_deriv.mp hf).2

private theorem ds_ds_linear_combination (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda K x t : ℝ)
    (f h : ℝ → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun y => c.speed g lambda y t))
    (hpos : ∀ y, c.speed g lambda y t ≠ 0)
    (hf : ContDiff ℝ ∞ (fun y => f y t))
    (hh : ContDiff ℝ ∞ (fun y => h y t)) :
    c.ds g lambda (c.ds g lambda (fun y τ => K * f y τ - h y τ)) x t =
      K * c.ds g lambda (c.ds g lambda f) x t -
        c.ds g lambda (c.ds g lambda h) x t := by
  have heq : (fun y => c.ds g lambda (fun z τ => K * f z τ - h z τ) y t) =
      fun y => K * c.ds g lambda f y t - c.ds g lambda h y t := by
    funext y
    exact ds_linear_combination c g lambda K y t f h
      ((hf.differentiable (by simp)).differentiableAt)
      ((hh.differentiable (by simp)).differentiableAt)
  have hd := ds_linear_combination c g lambda K x t (c.ds g lambda f) (c.ds g lambda h)
    (((ds_contDiff_of_contDiff c g lambda t f hs hpos hf).differentiable
      (by simp)).differentiableAt)
    (((ds_contDiff_of_contDiff c g lambda t h hs hpos hh).differentiable
      (by simp)).differentiableAt)
  change (c.speed g lambda x t)⁻¹ *
    deriv (fun y => c.ds g lambda (fun z τ => K * f z τ - h z τ) y t) x = _
  rw [heq]
  exact hd

private theorem ds_ds_le_mul_of_isLocalMax_quotient (c : ProductCurve M)
    (g : ℝ → SmoothRiemannianMetric I M) (lambda x t : ℝ)
    (f h : ℝ → ℝ → ℝ)
    (hs : ContDiff ℝ ∞ (fun y => c.speed g lambda y t))
    (hsp : ∀ y, 0 < c.speed g lambda y t)
    (hf : ContDiff ℝ ∞ (fun y => f y t))
    (hh : ContDiff ℝ ∞ (fun y => h y t))
    (hhpos : ∀ y, 0 < h y t)
    (hmax : IsLocalMax (fun y => f y t / h y t) x) :
    c.ds g lambda (c.ds g lambda f) x t ≤
      (f x t / h x t) * c.ds g lambda (c.ds g lambda h) x t := by
  let K := f x t / h x t
  have hmin : IsLocalMin (fun y => K * h y t - f y t) x := by
    filter_upwards [hmax] with y hy
    have hy' : f y t ≤ K * h y t := (div_le_iff₀ (hhpos y)).mp hy
    have hx : K * h x t = f x t := div_mul_cancel₀ _ (hhpos x).ne'
    rw [hx, sub_self]
    exact sub_nonneg.mpr hy'
  have hφ : ContDiff ℝ ∞ (fun y => K * h y t - f y t) :=
    (contDiff_const.mul hh).sub hf
  have hnonneg := le_zero_ds_ds_of_isLocalMin c g lambda
    (fun y τ => K * h y τ - f y τ) x t
    ((hs.differentiable (by simp)).differentiableAt) (hsp x)
    ((hφ.differentiable (by simp)).differentiableAt)
    ((((contDiff_infty_iff_deriv.mp hφ).2).differentiable (by simp)).differentiableAt) hmin
  rw [ds_ds_linear_combination c g lambda K x t h f hs (fun y => (hsp y).ne') hh hf]
    at hnonneg
  exact sub_nonneg.mp hnonneg


variable [FiniteDimensional ℝ E] [SigmaCompactSpace M] [T2Space M] [I.Boundaryless]
  {D : RealTimeInterval} {a b s u : ℝ}

private theorem quotient_deriv_le_at_max
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc s u))
    (hramp : c.IsRampOn B.family.metric lambda (Icc s u))
    (x t : ℝ) (ht : t ∈ Ioo s u)
    (hmax : IsLocalMax (fun y => c.regularizedCurvature B.family.metric lambda 1 y t /
      c.angle B.family.metric lambda y t) x) :
    deriv (fun τ => c.regularizedCurvature B.family.metric lambda 1 x τ /
        c.angle B.family.metric lambda x τ) t ≤
      (B.C + B.B₀) * (c.regularizedCurvature B.family.metric lambda 1 x t /
        c.angle B.family.metric lambda x t) + B.C / c.angle B.family.metric lambda x t := by
  have ht' : t ∈ Icc s u := ⟨ht.1.le, ht.2.le⟩
  have htN : Icc s u ∈ 𝓝 t := Icc_mem_nhds ht.1 ht.2
  obtain ⟨hreg, _, _, hpde⟩ := c.regularized_curvature_evolution B lambda hlambda
    hsu hwindow hc 1 zero_lt_one
  have hslice : ContDiff ℝ ∞
      (fun y => c.regularizedCurvature B.family.metric lambda 1 y t) :=
    contDiffOn_univ.mp (hreg.comp (f := fun y : ℝ => (y, t)) (contDiff_id.prodMk contDiff_const).contDiffOn
      (fun y _ => ⟨mem_univ y, ht'⟩))
  have htime : DifferentiableAt ℝ
      (fun τ => c.regularizedCurvature B.family.metric lambda 1 x τ) t :=
    ((hreg.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun τ hτ => ⟨mem_univ x, hτ⟩)).contDiffAt htN).differentiableAt (by simp)
  have hangle := c.angle_contDiff_of_immersedOn B.family.metric lambda hlambda
    hc.smooth hc.immersed t ht'
  have hsp := c.speed_contDiff_of_immersedOn B.family.metric lambda hlambda
    hc.smooth hc.immersed t ht'
  have hpos (y : ℝ) : 0 < c.angle B.family.metric lambda y t := hramp.2 y t ht'
  have hss := ds_ds_le_mul_of_isLocalMax_quotient c B.family.metric lambda x t
    (c.regularizedCurvature B.family.metric lambda 1) (c.angle B.family.metric lambda)
    hsp (fun y => c.speed_pos_of_immersedOn B.family.metric lambda hlambda hc.immersed y t ht')
    hslice hangle hpos hmax
  have hat := (c.hasDerivWithinAt_angle B lambda hlambda hsu hwindow hc x t ht').hasDerivAt htN
  have hderiv := (htime.hasDerivAt.div hat (hpos x).ne').deriv
  simp only [Pi.div_def] at hderiv
  have hP := hpde x t ht'
  rw [derivWithin_of_mem_nhds htN] at hP
  have hhpos : 0 ≤ c.regularizedCurvature B.family.metric lambda 1 x t := Real.sqrt_nonneg _
  have hbound : deriv (fun τ => c.regularizedCurvature B.family.metric lambda 1 x τ /
        c.angle B.family.metric lambda x τ) t ≤
      (B.C - c.ricciTangent B.family lambda x t) *
        (c.regularizedCurvature B.family.metric lambda 1 x t /
          c.angle B.family.metric lambda x t) + B.C / c.angle B.family.metric lambda x t := by
    rw [hderiv, div_le_iff₀ (sq_pos_of_pos (hpos x))]
    have h1 := mul_le_mul_of_nonneg_right hP (hpos x).le
    have h2 := mul_le_mul_of_nonneg_right hss (hpos x).le
    have hcancel : (c.regularizedCurvature B.family.metric lambda 1 x t /
        c.angle B.family.metric lambda x t) * c.angle B.family.metric lambda x t =
        c.regularizedCurvature B.family.metric lambda 1 x t :=
      div_mul_cancel₀ _ (hpos x).ne'
    have h2' : c.ds B.family.metric lambda
        (c.ds B.family.metric lambda (c.regularizedCurvature B.family.metric lambda 1)) x t *
          c.angle B.family.metric lambda x t ≤
        c.regularizedCurvature B.family.metric lambda 1 x t *
          c.ds B.family.metric lambda (c.ds B.family.metric lambda
            (c.angle B.family.metric lambda)) x t := by
      calc
        _ ≤ (c.regularizedCurvature B.family.metric lambda 1 x t /
            c.angle B.family.metric lambda x t) *
            c.ds B.family.metric lambda (c.ds B.family.metric lambda
              (c.angle B.family.metric lambda)) x t * c.angle B.family.metric lambda x t := h2
        _ = _ := by rw [mul_right_comm, hcancel]
    have hright : ((B.C - c.ricciTangent B.family lambda x t) *
          (c.regularizedCurvature B.family.metric lambda 1 x t /
            c.angle B.family.metric lambda x t) + B.C / c.angle B.family.metric lambda x t) *
        c.angle B.family.metric lambda x t ^ 2 =
        (B.C - c.ricciTangent B.family lambda x t) *
          c.regularizedCurvature B.family.metric lambda 1 x t *
          c.angle B.family.metric lambda x t + B.C * c.angle B.family.metric lambda x t := by
      field_simp [(hpos x).ne']
    rw [hright]
    nlinarith [h1, h2']
  have hric := c.ricciTangent_lower_bound B lambda x t (hwindow ht')
  have hmul := mul_le_mul_of_nonneg_right
    (by linarith : B.C - c.ricciTangent B.family lambda x t ≤ B.C + B.B₀)
    (div_nonneg hhpos (hpos x).le)
  linarith [hbound, hmul]


theorem regularizedCurvature_div_angle_le
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc s u))
    (hramp : c.IsRampOn B.family.metric lambda (Icc s u))
    (u₀ K₀ : ℝ) (hu₀ : 0 < u₀)
    (hangle₀ : ∀ x, u₀ ≤ c.angle B.family.metric lambda x s)
    (hcurv₀ : ∀ x, c.curvature B.family.metric lambda x s ≤ K₀)
    (x t : ℝ) (ht : t ∈ Icc s u) :
    c.regularizedCurvature B.family.metric lambda 1 x t /
        c.angle B.family.metric lambda x t ≤
      Real.exp ((B.C + B.B₀) * (t - s)) *
        ((K₀ + 1) / u₀ + B.C * (t - s) / (u₀ * Real.exp (-B.B₀ * (b - s)))) := by
  let m := u₀ * Real.exp (-B.B₀ * (b - s))
  let A := B.C + B.B₀
  let R := B.C / m
  let f : ℝ → ℝ → ℝ := fun y τ =>
    c.regularizedCurvature B.family.metric lambda 1 y τ / c.angle B.family.metric lambda y τ
  have hm : 0 < m := mul_pos hu₀ (Real.exp_pos _)
  have hC : 0 ≤ B.C := by
    rw [RicciBackground.C]
    linarith [B.B₀_nonneg, B.B₁_nonneg, B.B₂_nonneg]
  have hA : 0 ≤ A := add_nonneg hC B.B₀_nonneg
  have hR : 0 ≤ R := div_nonneg hC hm.le
  have hangle (y τ : ℝ) (hτ : τ ∈ Icc s u) : m ≤ c.angle B.family.metric lambda y τ := by
    have hdecay := c.angle_lower_bound_of_isRampOn B lambda hlambda hsu hwindow
      hc hramp u₀ hangle₀ y τ hτ
    refine (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) hu₀.le).trans hdecay
    have hτb := (hwindow hτ).2
    nlinarith [B.B₀_nonneg]
  have hpos (y τ : ℝ) (hτ : τ ∈ Icc s u) : 0 < c.angle B.family.metric lambda y τ :=
    hm.trans_le (hangle y τ hτ)
  obtain ⟨hreg, hper, herr, _⟩ := c.regularized_curvature_evolution B lambda hlambda
    hsu hwindow hc 1 zero_lt_one
  have hanglesm := c.angle_contDiffOn B.family.metric B.smooth lambda hlambda
    (uniqueDiffOn_Icc hsu) (fun τ hτ => B.regular (hwindow hτ)) hc.smooth hc.immersed
  have hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) (univ ×ˢ Icc s u) :=
    hreg.div hanglesm (fun p hp => (hpos p.1 p.2 hp.2).ne')
  have hftime (y τ : ℝ) (hτ : τ ∈ Ioo s u) : DifferentiableAt ℝ (f y) τ :=
    ((hf.comp (contDiff_const.prodMk contDiff_id).contDiffOn
      (fun ρ hρ => ⟨mem_univ y, hρ⟩)).contDiffAt (Icc_mem_nhds hτ.1 hτ.2)).differentiableAt
      (by simp)
  have hstart : ∀ y, f y s ≤ (K₀ + 1) / u₀ := by
    intro y
    have hs : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
    have htop : c.regularizedCurvature B.family.metric lambda 1 y s ≤ K₀ + 1 := by
      linarith [(herr y s hs).2, hcurv₀ y]
    exact (div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hu₀ (hangle₀ y)).trans
      (div_le_div_of_nonneg_right htop hu₀.le)
  have hbound : ∀ y τ, τ ∈ Icc s u →
      Real.exp (-A * (τ - s)) * f y τ - R * (τ - s) ≤ (K₀ + 1) / u₀ := by
    apply periodic_le_on_interval hsu
    · intro y τ hτ
      dsimp only [f]
      have heq : c.regularizedCurvature B.family.metric lambda 1 (y + 1) τ =
          c.regularizedCurvature B.family.metric lambda 1 y τ := hper τ hτ y
      rw [heq, c.angle_add_period B.family.metric lambda hc.smooth τ hτ y]
    · exact ((Real.continuous_exp.comp
        (continuous_const.mul (continuous_snd.sub continuous_const))).continuousOn.mul
          (hf.continuousOn.mono (Set.prod_mono (subset_univ _) Subset.rfl))).sub
            ((continuous_const.mul (continuous_snd.sub continuous_const)).continuousOn)
    · intro y
      simpa only [sub_self, mul_zero, Real.exp_zero, one_mul, sub_zero] using hstart y
    · intro y τ hτ
      exact ((by fun_prop : DifferentiableAt ℝ (fun ρ : ℝ => Real.exp (-A * (ρ - s))) τ).mul
        (hftime y τ hτ)).sub (by fun_prop)
    · intro y τ hτ hmax
      have hmaxf : IsLocalMax (fun z => f z τ) y := by
        filter_upwards [hmax] with z hz
        have h1 : Real.exp (-A * (τ - s)) * f z τ ≤
            Real.exp (-A * (τ - s)) * f y τ := by linarith
        exact le_of_mul_le_mul_left h1 (Real.exp_pos _)
      have hd := quotient_deriv_le_at_max B c lambda hlambda hsu hwindow hc hramp
        y τ hτ hmaxf
      have hsource : B.C / c.angle B.family.metric lambda y τ ≤ R :=
        div_le_div_of_nonneg_left hC hm (hangle y τ ⟨hτ.1.le, hτ.2.le⟩)
      have hd' : deriv (f y) τ ≤ A * f y τ + R := by
        change deriv (f y) τ ≤ A * f y τ +
          B.C / c.angle B.family.metric lambda y τ at hd
        linarith
      have he : HasDerivAt (fun ρ : ℝ => Real.exp (-A * (ρ - s)))
          (Real.exp (-A * (τ - s)) * (-A)) τ := by
        simpa using (((hasDerivAt_id τ).sub_const s).const_mul (-A)).exp
      have hr : HasDerivAt (fun ρ : ℝ => R * (ρ - s)) R τ := by
        simpa using ((hasDerivAt_id τ).sub_const s).const_mul R
      have hw := (he.mul (hftime y τ hτ).hasDerivAt).sub hr
      change HasDerivAt (fun ρ => Real.exp (-A * (ρ - s)) * f y ρ - R * (ρ - s))
        (Real.exp (-A * (τ - s)) * (-A) * f y τ +
          Real.exp (-A * (τ - s)) * deriv (f y) τ - R) τ at hw
      rw [hw.deriv]
      have hexp : Real.exp (-A * (τ - s)) ≤ 1 := Real.exp_le_one_iff.mpr
        (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hA) (sub_nonneg.mpr hτ.1.le))
      have hmul := mul_le_mul_of_nonneg_left hd' (Real.exp_pos (-A * (τ - s))).le
      have hsource' := mul_le_mul_of_nonneg_right hexp hR
      nlinarith [hmul, hsource']
  have hb := hbound x t ht
  have hmul := mul_le_mul_of_nonneg_left
    (show Real.exp (-A * (t - s)) * f x t ≤ (K₀ + 1) / u₀ + R * (t - s) by linarith)
    (Real.exp_pos (A * (t - s))).le
  have hexp : Real.exp (A * (t - s)) * Real.exp (-A * (t - s)) = 1 := by
    rw [← Real.exp_add]
    ring_nf
    exact Real.exp_zero
  rw [← mul_assoc, hexp, one_mul] at hmul
  simpa only [f, A, R, m, div_mul_eq_mul_div] using hmul


theorem curvature_le_of_initial_angle_and_curvature_bounds
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc s u))
    (hramp : c.IsRampOn B.family.metric lambda (Icc s u))
    (u₀ K₀ : ℝ) (hu₀ : 0 < u₀)
    (hangle₀ : ∀ x, u₀ ≤ c.angle B.family.metric lambda x s)
    (hcurv₀ : ∀ x, c.curvature B.family.metric lambda x s ≤ K₀)
    (x t : ℝ) (ht : t ∈ Icc s u) :
    c.curvature B.family.metric lambda x t ≤
      Real.exp ((B.C + B.B₀) * (t - s)) *
        ((K₀ + 1) / u₀ + B.C * (t - s) / (u₀ * Real.exp (-B.B₀ * (b - s)))) := by
  have hbound := c.regularizedCurvature_div_angle_le B lambda hlambda hsu hwindow
    hc hramp u₀ K₀ hu₀ hangle₀ hcurv₀ x t ht
  have hu := hramp.2 x t ht
  have huone : c.angle B.family.metric lambda x t ≤ 1 :=
    (abs_le.mp ((sq_le_one_iff_abs_le_one _).mp
      (c.angle_sq_le_one B.family.metric lambda x t))).2
  have hk : c.curvature B.family.metric lambda x t ≤
      c.regularizedCurvature B.family.metric lambda 1 x t := by
    unfold ProductCurve.curvature regularizedCurvature
    exact Real.sqrt_le_sqrt (by linarith)
  have hh : c.regularizedCurvature B.family.metric lambda 1 x t ≤
      c.regularizedCurvature B.family.metric lambda 1 x t /
        c.angle B.family.metric lambda x t := by
    simpa only [div_one, regularizedCurvature] using
      div_le_div_of_nonneg_left (Real.sqrt_nonneg _) hu huone
  exact hk.trans (hh.trans hbound)

theorem curvature_le_curvatureEnvelope
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    (hsu : s < u) (hwindow : Icc s u ⊆ Icc a b)
    (hc : c.IsSolutionOn B.family.metric lambda (Icc s u))
    (hramp : c.IsRampOn B.family.metric lambda (Icc s u))
    (x t : ℝ) (ht : t ∈ Icc s u) :
    c.curvature B.family.metric lambda x t ≤
      c.curvatureEnvelope B.family.metric lambda B.B₀ B.C s b t := by
  have hs : s ∈ Icc s u := ⟨le_rfl, hsu.le⟩
  have hang : Continuous (fun y => c.angle B.family.metric lambda y s) :=
    (c.angle_contDiff_of_immersedOn B.family.metric lambda hlambda
      hc.smooth hc.immersed s hs).continuous
  have hr := c.sliceRegularity_of_immersedOn B.family.metric lambda hlambda
    hc.smooth hc.immersed s hs
  have hkcont : Continuous (fun y => c.curvature B.family.metric lambda y s) :=
    Real.continuous_sqrt.comp hr.curvatureSq_continuous
  have hkper : ∀ y, c.curvature B.family.metric lambda (y + 1) s =
      c.curvature B.family.metric lambda y s := by
    intro y
    have heq := hr.curvatureSq_speed_periodic y
    dsimp only at heq
    rw [c.speed_add_period B.family.metric lambda hc.smooth s hs y] at heq
    have heq' := mul_right_cancel₀
      (c.speed_pos_of_immersedOn B.family.metric lambda hlambda hc.immersed y s hs).ne' heq
    exact congrArg Real.sqrt heq'
  have hangle₀ : ∀ y, c.initialMinAngle B.family.metric lambda s ≤
      c.angle B.family.metric lambda y s :=
    csInf_Icc_le_of_periodic
      (fun y => c.angle_add_period B.family.metric lambda hc.smooth s hs y) hang.continuousOn
  have hcurv₀ : ∀ y, c.curvature B.family.metric lambda y s ≤
      c.initialMaxCurvature B.family.metric lambda s :=
    le_csSup_Icc_of_periodic hkper hkcont.continuousOn
  have hu₀ : 0 < c.initialMinAngle B.family.metric lambda s := by
    obtain ⟨y, hy, hmin⟩ := isCompact_Icc.exists_isMinOn
      (⟨(0 : ℝ), by norm_num⟩ : (Icc (0 : ℝ) 1).Nonempty) hang.continuousOn
    have hle : c.angle B.family.metric lambda y s ≤
        c.initialMinAngle B.family.metric lambda s :=
      le_csInf ⟨_, y, hy, rfl⟩ (by rintro z ⟨w, hw, rfl⟩; exact hmin hw)
    exact (hramp.2 y s hs).trans_le hle
  exact c.curvature_le_of_initial_angle_and_curvature_bounds B lambda hlambda hsu hwindow
    hc hramp _ _ hu₀ hangle₀ hcurv₀ x t ht


theorem exists_curvature_bound_on_Ico_of_isRampOn
    (B : RicciBackground (I := I) (M := M) D a b)
    (c : ProductCurve M) (lambda : ℝ) (hlambda : 0 < lambda)
    {T : ℝ} (hTb : T ≤ b)
    (hc : c.IsSolutionOn B.family.metric lambda (Ico a T))
    (hramp : c.IsRampOn B.family.metric lambda (Ico a T)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x t, t ∈ Ico a T → c.curvature B.family.metric lambda x t ≤ K := by
  have henv : Continuous (c.curvatureEnvelope B.family.metric lambda B.B₀ B.C a b) := by
    unfold curvatureEnvelope
    fun_prop
  obtain ⟨K, hK⟩ := ((isCompact_Icc : IsCompact (Icc a b)).image henv).bddAbove
  refine ⟨max K 0, le_max_right _ _, ?_⟩
  intro x t ht
  let u := (t + T) / 2
  have hau : a < u := by dsimp [u]; linarith [ht.1, ht.2]
  have huT : u < T := by dsimp [u]; linarith [ht.2]
  have htu : t ≤ u := by dsimp [u]; linarith [ht.2]
  have hsub : Icc a u ⊆ Ico a T := fun τ hτ => ⟨hτ.1, hτ.2.trans_lt huT⟩
  have hcu : c.IsSolutionOn B.family.metric lambda (Icc a u) :=
    hc.mono hsub (fun τ hτ => ((uniqueDiffOn_Icc hau) τ hτ).uniqueMDiffWithinAt)
  have hru := hramp.mono hsub
  have hbound := c.curvature_le_curvatureEnvelope B lambda hlambda hau
    (Icc_subset_Icc le_rfl (huT.le.trans hTb)) hcu hru x t ⟨ht.1, htu⟩
  exact hbound.trans ((hK ⟨t, ⟨ht.1, ht.2.le.trans hTb⟩, rfl⟩).trans (le_max_left _ _))

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.ProductCurve
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/RampCurvatureBound.lean ======
