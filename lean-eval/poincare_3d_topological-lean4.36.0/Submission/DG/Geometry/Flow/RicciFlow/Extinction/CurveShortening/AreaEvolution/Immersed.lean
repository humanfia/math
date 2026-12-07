-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Congruence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Diffeomorphism.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Diffeomorphism.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauExistence.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonEndpoint.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/MinimizingDisk.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Embedded.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SmoothRegularLoopFamily.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ImmersedAreaFrontier.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Immersed.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaEvolution.Basic
import Submission.DG.Geometry.Curvature.DiskBoundary
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.DiffeomorphismTransport
import Submission.DG.Geometry.Flow.RicciFlow.Compactness.Solutions.Pullback
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.BackgroundBounds
import Submission.DG.Geometry.MinimalSurface.Plateau.CompactConformalDisk
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.PlateauBridge
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.PlateauUpperComparisonVariation
import Submission.DG.Topology.StandardModel
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothDensity
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.AreaError.Boundary
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.CurveShortening.ConformalAreaDensity
import Submission.DG.Geometry.MinimalSurface.Plateau.ExistenceReduction

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Congruence.lean ======
section


section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem X_eq_of_slice_eq {c c' : CurveMap Q} {t : ℝ}
    (h : ∀ theta, c theta t = c' theta t) (x : ℝ) :
    c.X (I := 𝓘(ℝ, E)) x t = c'.X (I := 𝓘(ℝ, E)) x t := by
  have hfun : (fun y : ℝ => c.lift y t) = fun y : ℝ => c'.lift y t :=
    funext fun y => h (y : Surgery.Topology.Circle)
  exact congrArg (fun f : ℝ → Q => mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) f x 1) hfun

theorem curvatureVector_eq_of_slice_eq {c c' : CurveMap Q}
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q) {t : ℝ}
    (h : ∀ theta, c theta t = c' theta t) (x : ℝ) :
    c.curvatureVector g x t = c'.curvatureVector g x t := by
  change riemannianCurveCurvature (g t) (fun y : ℝ => c.lift y t) x =
    riemannianCurveCurvature (g t) (fun y : ℝ => c'.lift y t) x
  congr 1
  exact funext fun y => h (y : Surgery.Topology.Circle)

theorem areaError_eq_of_eqOn {c c' : CurveMap Q}
    (g : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q) {J : Set ℝ}
    (h : ∀ t ∈ J, ∀ theta, c theta t = c' theta t) {t : ℝ} (ht : t ∈ J) :
    c.areaError g J t = c'.areaError g J t := by
  have hvel (x : ℝ) : c.velocity (I := 𝓘(ℝ, E)) J x t =
      c'.velocity (I := 𝓘(ℝ, E)) J x t := by
    apply congrArg (fun L : ℝ →L[ℝ] E => L 1)
    exact mfderivWithin_congr_of_mem (fun s hs => h s hs _) ht
  have hX := X_eq_of_slice_eq (E := E) (h t ht)
  have hcurv := curvatureVector_eq_of_slice_eq g (h t ht)
  have hinner (x : ℝ) : (g t).inner (c.lift x t) = (g t).inner (c'.lift x t) := by
    exact congrArg (fun p : Q => (show E →L[ℝ] E →L[ℝ] ℝ from (g t).inner p)) (h t ht (x :
      Surgery.Topology.Circle))
  have hspeed (x : ℝ) : c.speed g x t = c'.speed g x t := by
    change Real.sqrt ((g t).inner (c.lift x t) (c.X x t : E) (c.X x t : E)) =
      Real.sqrt ((g t).inner (c'.lift x t) (c'.X x t : E) (c'.X x t : E))
    rw [hinner, hX]
    rfl
  have hT (x : ℝ) : c.unitTangent g x t = c'.unitTangent g x t := by
    change (c.speed g x t)⁻¹ • (c.X x t : E) = (c'.speed g x t)⁻¹ • (c'.X x t : E)
    rw [hspeed, hX]
    rfl
  have hN (x : ℝ) : c.normalVelocityError g J x t = c'.normalVelocityError g J x t := by
    change (c.velocity J x t : E) - c.curvatureVector g x t -
      (g t).inner (c.lift x t) ((c.velocity J x t : E) - c.curvatureVector g x t)
        (c.unitTangent g x t) • (c.unitTangent g x t : E) =
      (c'.velocity J x t : E) - c'.curvatureVector g x t -
      (g t).inner (c'.lift x t) ((c'.velocity J x t : E) - c'.curvatureVector g x t)
        (c'.unitTangent g x t) • (c'.unitTangent g x t : E)
    rw [hvel, hcurv, hT, hinner]
    rfl
  simp only [areaError, integral]
  refine intervalIntegral.integral_congr fun x _ => ?_
  change Real.sqrt ((g t).inner (c.lift x t) (c.normalVelocityError g J x t : E)
      (c.normalVelocityError g J x t : E)) * c.speed g x t =
    Real.sqrt ((g t).inner (c'.lift x t) (c'.normalVelocityError g J x t : E)
      (c'.normalVelocityError g J x t : E)) * c'.speed g x t
  rw [hspeed, hN, hinner]
  rfl

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Congruence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Diffeomorphism.lean ======
section


section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem velocity_postcomposeDiffeomorph
    (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) {J : Set ℝ} {x t : ℝ}
    (hc : MDifferentiableWithinAt 𝓘(ℝ, ℝ) I (c.lift x) J t)
    (hJ : UniqueDiffWithinAt ℝ J t) :
    (c.postcomposeDiffeomorph Φ).velocity J x t =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.velocity J x t) := by
  have h := mfderiv_comp_mfderivWithin t (Φ.contMDiff.mdifferentiableAt (by simp)) hc
    hJ.uniqueMDiffWithinAt
  exact congrArg (fun L => L (1 : ℝ)) h

theorem curvatureVector_postcomposeDiffeomorph_of_mem [I.Boundaryless] [T2Space Q] [T2Space A]
    (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : ℝ → SmoothRiemannianMetric I Q)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) :
    (c.postcomposeDiffeomorph Φ).curvatureVector
        (fun s => Diffeomorph.pullbackMetricCross (g s) Φ.symm) x t =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.curvatureVector g x t) := by
  have hV : DifferentiableAt ℝ (chartRepAt (I := I) (fun y => c.lift y t)
      (fun y => c.unitTangent g y t) x) x :=
    Variation.chartRepAt_differentiableAt_of_total_contMDiffAt
      ((c.unitTangent_contMDiff g J hc hi t ht).contMDiffAt.of_le
        (by decide : (2 : WithTop ℕ∞) ≤ ∞))
  have hVT : (fun y => (c.postcomposeDiffeomorph Φ).unitTangent
      (fun s => Diffeomorph.pullbackMetricCross (g s) Φ.symm) y t) =
      fun y => mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift y t) (c.unitTangent g y t) := by
    funext y
    exact unitTangent_postcomposeDiffeomorph c Φ g y t (slice_mdifferentiableAt c J hc t ht y)
  change ((c.postcomposeDiffeomorph Φ).speed
      (fun s => Diffeomorph.pullbackMetricCross (g s) Φ.symm) x t)⁻¹ •
      covDerivAlong (Diffeomorph.pullbackMetricCross (g t) Φ.symm)
        (fun y => Φ (c.lift y t))
        (fun y => (c.postcomposeDiffeomorph Φ).unitTangent
          (fun s => Diffeomorph.pullbackMetricCross (g s) Φ.symm) y t) x = _
  rw [hVT, covDerivAlong_comp_symm (g t) Φ (fun y => c.lift y t)
    (fun y => c.unitTangent g y t) x (slice_contMDiffAt c J hc t ht x) hV,
    speed_postcomposeDiffeomorph c Φ g x t (slice_mdifferentiableAt c J hc t ht x)]
  exact (map_smul _ _ _).symm

theorem normalVelocityError_postcomposeDiffeomorph [I.Boundaryless] [T2Space Q] [T2Space A]
    (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : ℝ → SmoothRiemannianMetric I Q)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (x t : ℝ) (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t) :
    (c.postcomposeDiffeomorph Φ).normalVelocityError
        (fun s => Diffeomorph.pullbackMetricCross (g s) Φ.symm) J x t =
      mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t) (c.normalVelocityError g J x t) := by
  have hvel := velocity_postcomposeDiffeomorph c Φ
    ((c.time_slice_contMDiffWithinAt J hc x t ht).mdifferentiableWithinAt (by simp)) hJ
  have hcurv := curvatureVector_postcomposeDiffeomorph_of_mem c Φ g hc hi x t ht
  have hT := unitTangent_postcomposeDiffeomorph c Φ g x t (slice_mdifferentiableAt c J hc t ht x)
  let L := mfderiv I 𝓘(ℝ, E) (Φ : Q → A) (c.lift x t)
  let W := c.velocity J x t - c.curvatureVector g x t
  let T := c.unitTangent g x t
  have hsub : L (c.velocity J x t) - L (c.curvatureVector g x t) = L W :=
    (map_sub L _ _).symm
  have hinner := Diffeomorph.inner_pullbackMetricCross_comp (g t) Φ (c.lift x t) W T
  simp only [normalVelocityError, hvel, hcurv, hT, lift_postcomposeDiffeomorph]
  change L (c.velocity J x t) - L (c.curvatureVector g x t) -
    (Diffeomorph.pullbackMetricCross (g t) Φ.symm).inner (Φ (c.lift x t))
      (L (c.velocity J x t) - L (c.curvatureVector g x t)) (L T) • L T =
    L (W - (g t).inner (c.lift x t) W T • T)
  rw [hsub, hinner]
  exact ((map_sub L W ((g t).inner (c.lift x t) W T • T)).trans
    (congrArg (fun v => L W - v) (map_smul L ((g t).inner (c.lift x t) W T) T))).symm

theorem areaError_postcomposeDiffeomorph [I.Boundaryless] [T2Space Q] [T2Space A]
    (c : CurveMap Q) (Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (g : ℝ → SmoothRiemannianMetric I Q)
    {J : Set ℝ} (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (t : ℝ) (ht : t ∈ J) (hJ : UniqueDiffWithinAt ℝ J t) :
    (c.postcomposeDiffeomorph Φ).areaError
        (fun s => Diffeomorph.pullbackMetricCross (g s) Φ.symm) J t = c.areaError g J t := by
  simp only [areaError, integral]
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [speed_postcomposeDiffeomorph c Φ g x t (slice_mdifferentiableAt c J hc t ht x)]
  simp only [normSq, normalVelocityError_postcomposeDiffeomorph c Φ g hc hi x t ht hJ,
    lift_postcomposeDiffeomorph]
  exact congrArg (fun v : ℝ => Real.sqrt v * c.speed g x t)
    (Diffeomorph.inner_pullbackMetricCross_comp (g t) Φ (c.lift x t)
      (c.normalVelocityError g J x t) (c.normalVelocityError g J x t))

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening.CurveMap

end

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space A] [CompactSpace A] [SigmaCompactSpace A]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
  [CompactSpace A] [SigmaCompactSpace A] in
theorem CurveMap.SmoothOn.postcomposeDiffeomorph {c : CurveMap M} {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) :
    (c.postcomposeDiffeomorph Φ).SmoothOn (I := 𝓘(ℝ, E)) J :=
  Φ.contMDiff.comp_contMDiffOn hc

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M] [SigmaCompactSpace M] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]
  [CompactSpace A] [SigmaCompactSpace A] in
theorem CurveMap.ImmersedOn.postcomposeDiffeomorph {c : CurveMap M} {J : Set ℝ}
    (hc : c.SmoothOn (I := I) J) (hi : c.ImmersedOn (I := I) J)
    (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) :
    (c.postcomposeDiffeomorph Φ).ImmersedOn (I := 𝓘(ℝ, E)) J := by
  intro x t ht hz
  have hX := c.X_postcomposeDiffeomorph Φ x t ((c.smooth_slice hc ht).mdifferentiableAt (by simp))
  have hv : mfderiv I 𝓘(ℝ, E) (Φ : M → A) (c.lift x t) (c.X x t) = 0 := hX.symm.trans hz
  have hinv := congrArg (fun v => mfderiv 𝓘(ℝ, E) I (Φ.symm : A → M) (Φ (c.lift x t)) v) hv
  rw [Diffeomorph.mfderiv_symm_apply_mfderiv_apply, map_zero] at hinv
  exact hi x t ht hinv

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaError/Diffeomorphism.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Diffeomorphism.lean ======
section


section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A] [T2Space A]

omit [T2Space M] in
theorem loopFamilyLeastArea_postcomposeDiffeomorph
    (g : ℝ → SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop M) (t : ℝ) :
    loopFamilyLeastArea (fun s => Diffeomorph.pullbackMetricCross (g s) Φ.symm)
      (fun s => (⟨Φ, Φ.continuous⟩ : C(M, A)).comp (γ s)) t =
      loopFamilyLeastArea g γ t := by
  unfold loopFamilyLeastArea
  rw [Width.competitorAreas_pullbackDiffeo]
  congr 2
  ext theta
  exact Φ.symm_apply_apply (γ t theta)

theorem scalarMinimum_pullback [I.Boundaryless]
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D)
    (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) (t : ℝ) :
    scalarMinimum (S.pullback Φ.symm).base t = scalarMinimum S.base t := by
  unfold scalarMinimum
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    exact ⟨Φ.symm x, (S.pullback_scalar Φ.symm t x).symm⟩
  · rintro _ ⟨x, rfl⟩
    refine ⟨Φ x, ?_⟩
    change (S.pullback Φ.symm).scalar t (Φ x) = S.scalar t x
    rw [S.pullback_scalar, Φ.symm_apply_apply]

theorem exists_ricciBackground_pullback [I.Boundaryless] [CompactSpace A]
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A) :
    ∃ B' : RicciBackground (I := 𝓘(ℝ, E)) (M := A) D a b,
      B'.family = (SolutionOn.pullback (show SolutionOn (I := I) (M := M) D from ⟨B.family⟩)
        Φ.symm).base := by
  let S : SolutionOn (I := I) (M := M) D := ⟨B.family⟩
  obtain ⟨B', hB', _⟩ := rfs_csf_background (S.pullback Φ.symm)
    (IsSolutionOn.pullback S B.equation Φ.symm) B.lt B.regular
  exact ⟨B', hB'⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Diffeomorphism.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauExistence.lean ======
section


noncomputable section

open Manifold Set
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem conformal_disk_producer_standard_model
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    [FiniteDimensional ℝ E] [T2Space M] [CompactSpace M]
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hdim : Module.finrank ℝ E = 3) (γ : RegularLoop 𝓘(ℝ, E) M)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (loopLift γ.toContinuousLoop))
    (hemb : Topology.IsEmbedding (γ : Surgery.Topology.Circle → M))
    (himm : ∀ t : ℝ, loopVelocity (I := 𝓘(ℝ, E)) γ.toContinuousLoop t ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop γ.toContinuousLoop) :
    ∃ u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := M), ∃ σ : SmoothWeaklyMonotoneCircleMap,
      (∀ θ, u.map (diskBoundary θ) = γ (σ.map θ)) ∧
      u.IsConformal g ∧ u.IsHarmonic g ∧
      ∀ v : SmoothDisk (I := 𝓘(ℝ, E)) (Q := M),
        (∀ θ, v.map (diskBoundary θ) = γ θ) → diskArea g u.map ≤ diskArea g v.map := by
  obtain ⟨q, τ, Q, hq⟩ := Geometry.exists_conformalMinimizingDisk_of_compact g hdim
    γ.toContinuousLoop (isSmoothEmbeddedLoop_of_regularLoop γ hγ hemb himm) hctr
  let u := smoothDiskOfSmoothDiskExtension hq.extension
  obtain ⟨ψ, hψ, hmono, hinc, hlift⟩ := hq.positiveTrace
  let σ : SmoothWeaklyMonotoneCircleMap :=
    { map := τ
      lift := ψ
      smooth_lift := hψ
      monotone_lift := hmono
      increment := hinc
      lift_eq := fun t => (hlift t).symm }
  refine ⟨u, σ, ?_, ?_, ?_, ?_⟩
  · exact (diskTrace_eq_iff q (γ.toContinuousLoop.comp τ)).mp hq.trace
  · exact (u.isConformal_iff_diskMapConformalAt g hq.extension).mpr hq.conformal
  · exact u.isHarmonic_of_diskMapTension_eq_zero_on_ball g hq.extension
      (fun z hz => hq.harmonic z (Metric.ball_subset_closedBall hz))
  · intro v hv
    rw [diskArea_eq_riemannianDiskArea, diskArea_eq_riemannianDiskArea]
    exact hq.minimizesSmooth v.map v.diskSmoothUpToBoundary
      ((diskTrace_eq_iff v.map γ.toContinuousLoop).mpr hv)

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [FiniteDimensional ℝ E] [boundarylessI : I.Boundaryless] [t2Q : T2Space Q]
  [compactQ : CompactSpace Q]

theorem conformal_disk_producer (g : SmoothRiemannianMetric I Q)
    (hdim : Module.finrank ℝ E = 3) (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hemb : Topology.IsEmbedding (γ : Surgery.Topology.Circle → Q))
    (himm : ∀ t : ℝ, loopVelocity (I := I) γ.toContinuousLoop t ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop γ.toContinuousLoop) :
    ∃ u : SmoothDisk (I := I) (Q := Q), ∃ σ : SmoothWeaklyMonotoneCircleMap,
      (∀ θ, u.map (diskBoundary θ) = γ (σ.map θ)) ∧
      u.IsConformal g ∧ u.IsHarmonic g ∧
      ∀ v : SmoothDisk (I := I) (Q := Q),
        (∀ θ, v.map (diskBoundary θ) = γ θ) → diskArea g u.map ≤ diskArea g v.map := by
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let g' := Diffeomorph.pullbackMetricCross g Φ.symm
  let γ' := γ.postcomposeDiffeomorph Φ
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (loopLift γ'.toContinuousLoop) :=
    Φ.contMDiff.comp hγ
  have hemb' : Topology.IsEmbedding (γ' : Surgery.Topology.Circle → c.Q) :=
    Φ.toHomeomorph.isEmbedding.comp hemb
  have himm' (t : ℝ) : loopVelocity (I := 𝓘(ℝ, E)) γ'.toContinuousLoop t ≠ 0 := by
    rw [loopVelocity_postcomposeDiffeomorph Φ γ hγ]
    exact fun h => himm t ((mfderiv_eq_zero_iff_of_diffeomorph Φ _).mp h)
  have hctr' : Surgery.Topology.IsContractibleLoop γ'.toContinuousLoop :=
    hctr.postcompose ⟨Φ, Φ.continuous⟩
  obtain ⟨u, σ, htrace, hconf, hharm, hmin⟩ :=
    conformal_disk_producer_standard_model g' hdim γ' hγ' hemb' himm' hctr'
  let v := SmoothDisk.compDiffeomorph Φ.symm u
  refine ⟨v, σ, ?_, u.isConformal_comp_diffeomorph_symm Φ g hconf,
    u.isHarmonic_comp_diffeomorph_symm Φ g hharm, ?_⟩
  · intro θ
    change Φ.symm (u.map (diskBoundary θ)) = γ (σ.map θ)
    rw [htrace]
    exact Φ.symm_apply_apply _
  · intro w hw
    have htracew (θ) : (SmoothDisk.compDiffeomorph Φ w).map (diskBoundary θ) = γ' θ :=
      congrArg Φ (hw θ)
    calc
      diskArea g v.map = diskArea g' u.map :=
        (diskArea_pullbackMetricCross g Φ.symm u.map).symm
      _ ≤ diskArea g' (SmoothDisk.compDiffeomorph Φ w).map := hmin _ htracew
      _ = diskArea g w.map := by
        rw [diskArea_pullbackMetricCross]
        congr 1

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauExistence.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonEndpoint.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.Geometry.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem StandardModelCopy.compactSpace (c : StandardModelCopy I M F) [CompactSpace M] :
    CompactSpace c.Q :=
  c.equiv.toHomeomorph.compactSpace

end DifferentialGeometry.Geometry.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology CurveShortening

section Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem mfderivWithin_Icc_eq_mfderiv_of_mem_Ico {F : ℝ → Q} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ico a b) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I F t₀) :
    mfderivWithin 𝓘(ℝ, ℝ) I F (Icc a b) t₀ = mfderiv 𝓘(ℝ, ℝ) I F t₀ := by
  have hab : a < b := lt_of_le_of_lt ht₀.1 ht₀.2
  have ht₀Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  exact mfderivWithin_eq_mfderiv ((uniqueDiffOn_Icc hab) t₀ ht₀Icc).uniqueMDiffWithinAt hd

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
theorem mfderivWithin_Icc_eq_mfderivWithin_of_isOpen {F : ℝ → Q} {a b t₀ : ℝ} {T : Set ℝ}
    (ht₀ : t₀ ∈ Ico a b) (hd : MDifferentiableAt 𝓘(ℝ, ℝ) I F t₀)
    (hTopen : IsOpen T) (hT₀ : t₀ ∈ T) :
    mfderivWithin 𝓘(ℝ, ℝ) I F (Icc a b) t₀ = mfderivWithin 𝓘(ℝ, ℝ) I F T t₀ :=
  (mfderivWithin_Icc_eq_mfderiv_of_mem_Ico ht₀ hd).trans
    (mfderivWithin_of_mem_nhds (hTopen.mem_nhds hT₀)).symm

end Bridge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
  [hT2 : T2Space Q] [hCompact : CompactSpace Q]
  [hBoundary : I.Boundaryless] [hSigma : SigmaCompactSpace Q]

omit hSigma in
theorem rfs_plateau_upper_comparison_of_minimizingDiskCompetitor_of_openIsotopy
    (c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E) [CompactSpace c.Q]
    {D : RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (hmin : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.1.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (T : Set ℝ) (hTopen : IsOpen T) (hTsub : Icc a b ⊆ T)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ T))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta) :
    let V := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) V
    IntegrableOn (diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) V) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon := by
  have ht₀Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  have ht₀T : t₀ ∈ T := hTsub ht₀Icc
  have hreg : D.regular ∈ 𝓝 t₀ :=
    D.regular_isOpen.mem_nhds (W.regular ⟨ht₀.1, ht₀.2.le⟩)
  obtain ⟨hIntT, hFluxT, hDerivT⟩ :=
    SmoothDisk.hasDerivAt_transportedArea_isotopy_flux c W.smooth hreg u hconformal hharmonic
      hTopen ht₀T Phi hPhi hid
  have hdiff₁ (z : Disk) : DifferentiableAt ℝ (fun t : ℝ =>
      (W.family.metric t).inner (u.map z) (u.differential z (1 : ℂ))
        (u.differential z (1 : ℂ))) t₀ :=
    ((W.smooth.coeff (u.map z) (u.differential z (1 : ℂ)) (u.differential z (1 : ℂ))).contDiffAt
      hreg).differentiableAt (by simp)
  have hdiff₂ (z : Disk) : DifferentiableAt ℝ (fun t : ℝ =>
      (W.family.metric t).inner (u.map z) (u.differential z Complex.I)
        (u.differential z Complex.I)) t₀ :=
    ((W.smooth.coeff (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)).contDiffAt
      hreg).differentiableAt (by simp)
  have hdensInt : (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity W.family.metric T t₀) z) =
      ∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z := by
    refine setIntegral_congr_fun measurableSet_closedBall (fun z hz => ?_)
    rw [show diskExtension (u.metricVariationDensity W.family.metric T t₀) z =
        u.metricVariationDensity W.family.metric T t₀ ⟨z, hz⟩ from dite_eq_left hz,
      show diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z =
        u.metricVariationDensity W.family.metric (Icc a b) t₀ ⟨z, hz⟩ from dite_eq_left hz]
    simp only [SmoothDisk.metricVariationDensity]
    split_ifs with hpos
    · rw [derivWithin_of_mem_nhds (hTopen.mem_nhds ht₀T),
        derivWithin_of_mem_nhds (hTopen.mem_nhds ht₀T),
        derivWithin_Icc_eq_deriv_of_mem_Ico ht₀ (hdiff₁ ⟨z, hz⟩),
        derivWithin_Icc_eq_deriv_of_mem_Ico ht₀ (hdiff₂ ⟨z, hz⟩)]
    · rfl
  have hvel : u.isotopyVelocity Phi (Icc a b) t₀ hid =
      u.isotopyVelocity Phi T t₀ hid := by
    funext z
    change mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) (Icc a b) t₀ 1 =
      mfderivWithin 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) T t₀ 1
    have hmdiff : MDifferentiableAt 𝓘(ℝ, ℝ) I (fun r : ℝ => Phi r (u.map z)) t₀ := by
      have hbase : ContMDiffAt (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
          (u.map z, t₀) :=
        hPhi.contMDiffAt ((isOpen_univ.prod hTopen).mem_nhds ⟨trivial, ht₀T⟩)
      exact (hbase.mdifferentiableAt (by simp)).comp t₀
        (mdifferentiableAt_const.prodMk mdifferentiableAt_id)
    exact congrArg (fun L => L 1)
      (mfderivWithin_Icc_eq_mfderivWithin_of_isOpen ht₀ hmdiff hTopen ht₀T)
  have hFluxIcc : IntervalIntegrable
      (u.boundaryFluxDensity (W.family.metric t₀)
        (u.isotopyVelocity Phi (Icc a b) t₀ hid)) volume 0 1 := by
    rw [hvel]
    exact hFluxT
  have hderivIcc : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
      ((1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
        diskExtension (u.metricVariationDensity W.family.metric (Icc a b) t₀) z) -
        u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi (Icc a b) t₀ hid))
      (Icc a b) t₀ := by
    have hb : HasDerivWithinAt (u.transportedArea W.family.metric Phi)
        ((1 / 2 : ℝ) * (∫ z in Metric.closedBall (0 : ℂ) 1,
          diskExtension (u.metricVariationDensity W.family.metric T t₀) z) -
          u.boundaryFlux (W.family.metric t₀) (u.isotopyVelocity Phi T t₀ hid))
        (Icc a b) t₀ :=
      hDerivT.hasDerivWithinAt (s := Icc a b)
    convert hb using 1
    rw [hdensInt, hvel]
  exact rfs_plateau_upper_comparison_of_minimizingDiskCompetitor_and_transportedAreaDeriv
    W t₀ ht₀ gamma hgamma hemb himm hctr u sigma htrace hconformal hharmonic hmin Phi
    (hPhi.mono (Set.prod_mono Subset.rfl hTsub)) hid hboundary
    (SmoothDisk.integrableOn_diskExtension_metricVariationDensity c W ht₀ u hconformal)
    hFluxIcc hderivIcc

theorem rfs_plateau_upper_comparison_of_minimizingSmoothDisk_of_density
    {D : RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ioo a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t₀ theta) →
        diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.map)
    (hdensity : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = gamma t₀ theta) ∧
          Tendsto (fun j => diskArea (W.family.metric t₀) (w j).map) atTop
            (𝓝 (diskArea (W.family.metric t₀) v.1.map)))
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta) :
    let V := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) V
    IntegrableOn (diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) V) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon := by
  let c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E :=
    DifferentialGeometry.Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q :=
    DifferentialGeometry.Geometry.Topology.StandardModelCopy.compactSpace c
  exact rfs_plateau_upper_comparison_of_minimizingDiskCompetitor c W t₀ ht₀ gamma hgamma
    hemb himm hctr u sigma htrace hconformal hharmonic
    (diskArea_le_of_minimizingSmoothDisk_of_density (W.family.metric t₀) (gamma t₀) u hmin
      hdensity)
    Phi hPhi hid hboundary

theorem rfs_plateau_upper_comparison_of_minimizingSmoothDisk_of_density_of_openIsotopy
    {D : RealTimeInterval} {a b : ℝ} (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t₀ theta) →
        diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.map)
    (hdensity : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
        (∀ j theta, (w j).map (diskBoundary theta) = gamma t₀ theta) ∧
          Tendsto (fun j => diskArea (W.family.metric t₀) (w j).map) atTop
            (𝓝 (diskArea (W.family.metric t₀) v.1.map)))
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (T : Set ℝ) (hTopen : IsOpen T) (hTsub : Icc a b ⊆ T)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ T))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta) :
    let V := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) V
    IntegrableOn (diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) V) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon := by
  let c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E :=
    DifferentialGeometry.Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q :=
    DifferentialGeometry.Geometry.Topology.StandardModelCopy.compactSpace c
  exact rfs_plateau_upper_comparison_of_minimizingDiskCompetitor_of_openIsotopy c W t₀ ht₀
    gamma hgamma hemb himm hctr u sigma htrace hconformal hharmonic
    (diskArea_le_of_minimizingSmoothDisk_of_density (W.family.metric t₀) (gamma t₀) u hmin
      hdensity)
    Phi T hTopen hTsub hPhi hid hboundary

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal NNReal
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width
open Surgery.Topology CurveShortening

theorem rfs_plateau_upper_comparison
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [hBoundary : I.Boundaryless] [hT2 : T2Space Q] [hCompact : CompactSpace Q]
    [SigmaCompactSpace Q] {D : RealTimeInterval} {a b : ℝ}
    (W : SmoothMetricWindow (I := I) (M := Q) D a b)
    (t₀ : ℝ) (ht₀ : t₀ ∈ Ico a b)
    (gamma : ℝ → RegularLoop I Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (himm : ∀ t ∈ Icc a b, ∀ x, loopVelocity (I := I) (gamma t).toContinuousLoop x ≠ 0)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t₀).toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t₀ (sigma.map theta))
    (hconformal : u.IsConformal (W.family.metric t₀))
    (hharmonic : u.IsHarmonic (W.family.metric t₀))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t₀ theta) →
        diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.map)
    (Phi : ℝ → Diffeomorph I I Q Q ∞)
    (hPhi : ContMDiffOn (I.prod 𝓘(ℝ, ℝ)) I ∞ (fun p : Q × ℝ => Phi p.2 p.1)
      (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t₀ q = q)
    (hboundary : ∀ t ∈ Icc a b, ∀ theta, Phi t (gamma t₀ theta) = gamma t theta) :
    let V := u.isotopyVelocity Phi (Icc a b) t₀ hid
    let metricTerm := u.metricVariationDensity W.family.metric (Icc a b) t₀
    let variation := (1 / 2 : ℝ) *
      (∫ z in Metric.closedBall (0 : ℂ) 1, diskExtension metricTerm z) -
        u.boundaryFlux (W.family.metric t₀) V
    IntegrableOn (diskExtension metricTerm) (Metric.closedBall (0 : ℂ) 1) ∧
      IntervalIntegrable (u.boundaryFluxDensity (W.family.metric t₀) V) volume 0 1 ∧
      (∀ t ∈ Icc a b,
        loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t ≤
          u.transportedArea W.family.metric Phi t) ∧
      loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀ =
        u.transportedArea W.family.metric Phi t₀ ∧
      HasDerivWithinAt (u.transportedArea W.family.metric Phi) variation (Icc a b) t₀ ∧
      ∀ epsilon > 0, ∃ delta > 0, ∀ h ∈ Ioo (0 : ℝ) delta, t₀ + h ≤ b →
        (loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) (t₀ + h) -
          loopFamilyLeastArea W.family.metric (fun v => (gamma v).toContinuousLoop) t₀) / h ≤
            variation + epsilon := by
  classical
  have ht₀Icc : t₀ ∈ Icc a b := ⟨ht₀.1, ht₀.2.le⟩
  have hmin' : ∀ v : DiskCompetitor (W.family.metric t₀) (gamma t₀).toContinuousLoop,
      diskArea (W.family.metric t₀) u.map ≤ diskArea (W.family.metric t₀) v.1.map := by
    intro v
    have hγtsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞
        (loopLift (gamma t₀).toContinuousLoop) := by
      have h := CurveMap.space_slice_contMDiffOn
        (curveOfLoopFamily (fun v => (gamma v).toContinuousLoop)) (Icc a b) hgamma t₀ ht₀Icc
      rwa [contMDiffOn_univ] at h
    obtain ⟨vj, hvj, hlim⟩ := smooth_exact_disk_density
      (W.family.metric t₀) (regularLoopSlice (fun v => (gamma v).toContinuousLoop)
        hgamma t₀ ht₀Icc) hγtsmooth v
    exact ge_of_tendsto' hlim (fun j => hmin (vj j) (hvj j))
  let c : DifferentialGeometry.Geometry.Topology.StandardModelCopy I Q E :=
    DifferentialGeometry.Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q :=
    DifferentialGeometry.Geometry.Topology.StandardModelCopy.compactSpace c
  obtain ⟨hint, hflux, hderiv⟩ :=
    SmoothDisk.hasDerivWithinAt_transportedArea_isotopy_flux_on_Icc c W.smooth u
      hconformal hharmonic ht₀ W.regular Phi hPhi hid
  exact rfs_plateau_upper_comparison_of_minimizingDiskCompetitor_and_transportedAreaDeriv
    W t₀ ht₀ gamma hgamma hemb himm hctr u sigma htrace hconformal hharmonic hmin'
    Phi hPhi hid hboundary hint hflux hderiv


end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauUpperComparisonEndpoint.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/MinimizingDisk.lean ======
section


section

noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]
  [T2Space Q] [CompactSpace Q]

theorem SmoothDisk.integrableOn_scalar_mul_conformalFactor
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) :
    IntegrableOn (diskExtension (fun z : Disk =>
      metricScalarAt (I := 𝓘(ℝ, E)) g (u.map z) * u.conformalFactor g z))
      (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨U, hU⟩ := SmoothDisk.exists_smoothDiskExtension u
  obtain ⟨hUeq, N, hN, hDN, hUN⟩ := hU
  have hcont : ContinuousOn (fun z : ℂ => metricScalarAt (I := 𝓘(ℝ, E)) g (U z) *
      diskMapConformalCoefficient g U z) (Metric.closedBall (0 : ℂ) 1) :=
    ((metricScalar_smooth g).continuous.comp_continuousOn (hUN.continuousOn.mono hDN)).mul
      ((contDiffOn_diskMapConformalCoefficient g hN hUN).continuousOn.mono hDN)
  refine (hcont.integrableOn_compact (isCompact_closedBall (0 : ℂ) 1)).congr_fun_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
  rw [show diskExtension (fun w : Disk => metricScalarAt (I := 𝓘(ℝ, E)) g (u.map w) *
      u.conformalFactor g w) z = metricScalarAt (I := 𝓘(ℝ, E)) g (u.map ⟨z, hz⟩) *
      u.conformalFactor g ⟨z, hz⟩ from dite_eq_left hz]
  rw [SmoothDisk.conformalFactor_eq_diskMapConformalCoefficient u g ⟨hUeq, N, hN, hDN, hUN⟩,
    hUeq ⟨z, hz⟩]


omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ Q] [T2Space Q] [CompactSpace Q] in
theorem SmoothDisk.nonconstant_of_embedded_trace
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (hemb : Topology.IsEmbedding (gamma : Surgery.Topology.Circle → Q)) :
    ¬ ∃ q : Q, ∀ z : Disk, u.map z = q := by
  have hσ : DifferentialGeometry.Geometry.IsWeaklyMonotoneOnce sigma.map :=
    ⟨sigma.lift, sigma.smooth_lift.continuous,
      fun t => (sigma.lift_eq t).symm, Or.inl ⟨sigma.monotone_lift, sigma.increment⟩⟩
  rintro ⟨q, hq⟩
  have hconst (theta : Surgery.Topology.Circle) : gamma theta = q := by
    obtain ⟨x, hx⟩ := hσ.surjective theta
    rw [← hx, ← htrace x]
    exact hq _
  have heq : (((1 / 2 : ℝ) : Surgery.Topology.Circle)) = 0 :=
    hemb.injective ((hconst _).trans (hconst _).symm)
  have hreal := (AddCircle.coe_eq_zero_iff_of_mem_Ico
    (p := (1 : ℝ)) (a := (1 / 2 : ℝ)) (by norm_num)).mp heq
  norm_num at hreal

theorem SmoothDisk.intervalIntegrable_boundaryNormalVelocityError_isotopy
    {D : RealTimeInterval} (G : ℝ → SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (hG : MetricFamilySmoothOn D G) {J : Set ℝ} (hJ : J ⊆ D.regular)
    (hJuniq : UniqueDiffOn ℝ J)
    (γ : ℝ → Surgery.Topology.ContinuousFreeLoop Q)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := 𝓘(ℝ, E)) J)
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) J)
    {t : ℝ} (ht : t ∈ J)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    (gamma : RegularLoop 𝓘(ℝ, E) Q) (hslice : γ t = gamma.toContinuousLoop)
    (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma (sigma.map theta))
    (Phi : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q Q ∞)
    (hid : ∀ q, Phi t q = q)
    (hboundary : ∀ s ∈ J, ∀ theta, Phi s (γ t theta) = γ s theta) :
    IntervalIntegrable (u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace
      (u.isotopyVelocity Phi J t hid)) volume (0 : ℝ) 1 := by
  obtain ⟨U, hU⟩ := SmoothDisk.exists_smoothDiskExtension u
  have htraceγ : ∀ theta, u.map (diskBoundary theta) = γ t (sigma.map theta) := by
    rw [hslice]
    exact htrace
  have hpoint := SmoothDisk.curveOfLoopFamily_lift_eq_map_diskBoundary u gamma sigma htrace γ t
    (fun theta => congrArg (fun f : Surgery.Topology.ContinuousFreeLoop Q => f theta) hslice)
  have hvelocity := SmoothDisk.isotopyVelocity_boundary_eq_curve_velocity u γ sigma ht
    htraceγ Phi hid hboundary
  have hcurvature := SmoothDisk.boundaryCurvatureVelocity_eq_curve_curvatureVector
    u G gamma sigma htrace γ t hslice
  have htangent (x : ℝ) : u.boundaryTangent (diskBoundary (x : Surgery.Topology.Circle)) =
      deriv sigma.lift x • (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t := by
    have htan := SmoothDisk.boundaryTangent_eq_deriv_lift_smul_loopVelocity u gamma sigma htrace hU
      x
    have hX : (curveOfLoopFamily γ).X (I := 𝓘(ℝ, E)) (sigma.lift x) t =
        loopVelocity (I := 𝓘(ℝ, E)) gamma.toContinuousLoop (sigma.lift x) := by
      change mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun y : ℝ => γ t (y : Surgery.Topology.Circle))
          (sigma.lift x) 1 = mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E)
            (fun y : ℝ => gamma.toContinuousLoop (y : Surgery.Topology.Circle)) (sigma.lift x) 1
      rw [hslice]
    rw [hX]
    exact htan
  have hcont : Continuous (fun y : ℝ => Real.sqrt ((curveOfLoopFamily γ).normSq G
      ((curveOfLoopFamily γ).normalVelocityError G J) y t) * (curveOfLoopFamily γ).speed G y t) :=
        by
    have hdensity := CurveMap.continuousOn_normalVelocityError_density G hG hJ hJuniq
      (curveOfLoopFamily γ) hγ hi
    exact continuousOn_univ.mp (hdensity.comp (f := fun y : ℝ => (y, t))
      (continuous_id.prodMk continuous_const).continuousOn
      (show MapsTo (fun y : ℝ => (y, t)) univ (univ ×ˢ J) from fun y _ => ⟨mem_univ y, ht⟩))
  have heq : (u.boundaryNormalVelocityErrorDensity (G t) gamma sigma htrace
      (u.isotopyVelocity Phi J t hid)) = fun x : ℝ =>
      (Real.sqrt ((curveOfLoopFamily γ).normSq G ((curveOfLoopFamily γ).normalVelocityError G J)
        (sigma.lift x) t) * (curveOfLoopFamily γ).speed G (sigma.lift x) t) * deriv sigma.lift x :=
          by
    funext x
    exact SmoothDisk.boundaryNormalVelocityErrorDensity_eq_curve u G gamma sigma htrace
      (u.isotopyVelocity Phi J t hid) γ J t hpoint hvelocity hcurvature htangent x
  rw [heq]
  exact ((hcont.comp sigma.smooth_lift.continuous).mul
    (sigma.smooth_lift.continuous_deriv (by simp))).intervalIntegrable 0 1


variable [SigmaCompactSpace Q]

private theorem leastArea_slope_le_of_minimizingDisk_and_boundaryIsotopy
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := 𝓘(ℝ, E)) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3)
    (gamma : ℝ → RegularLoop 𝓘(ℝ, E) Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := 𝓘(ℝ, E)) (Icc a b))
    (hi : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).ImmersedOn
      (I := 𝓘(ℝ, E)) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (t : ℝ) (ht : t ∈ Ico a b)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t).toContinuousLoop)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t (sigma.map theta))
    (hconformal : u.IsConformal (B.family.metric t)) (hharmonic : u.IsHarmonic (B.family.metric t))
    (hmin : ∀ v : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t theta) →
        diskArea (B.family.metric t) u.map ≤ diskArea (B.family.metric t) v.map)
    (Phi : ℝ → Diffeomorph 𝓘(ℝ, E) 𝓘(ℝ, E) Q Q ∞)
    (hPhi : ContMDiffOn (𝓘(ℝ, E).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, E) ∞
      (fun p : Q × ℝ => Phi p.2 p.1) (univ ×ˢ Icc a b))
    (hid : ∀ q, Phi t q = q)
    (hboundary : ∀ s ∈ Icc a b, ∀ theta, Phi s (gamma t theta) = gamma s theta) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) (t + h) -
        loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t) / h ≤
      -2 * Real.pi - scalarMinimum B.family t *
        loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t / 2 +
      (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
        B.family.metric (Icc a b) t + ε := by
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  have himm : ∀ s ∈ Icc a b, ∀ x,
      loopVelocity (I := 𝓘(ℝ, E)) (gamma s).toContinuousLoop x ≠ 0 :=
    fun s hs x => hi x s hs
  obtain ⟨_, hflux, _, hcontact, _, hslope⟩ := rfs_plateau_upper_comparison
    B.toSmoothMetricWindow t ht gamma hgamma hemb himm hctr u sigma htrace
    hconformal hharmonic hmin Phi hPhi hid hboundary
  have harea : diskArea (B.family.metric t) u.map =
      loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t := by
    rw [SmoothDisk.transportedArea] at hcontact
    have heq : (fun z : Disk => Phi t (u.map z)) = u.map := funext fun z => hid (u.map z)
    rw [heq] at hcontact
    exact hcontact.symm
  have hmetric : ∀ z : Disk, ∀ X Y : E,
      HasDerivAt (fun r : ℝ => (B.family.metric r).inner (u.map z) X Y)
        (-2 * ricciTensor (I := 𝓘(ℝ, E)) (B.family.metric t) (u.map z) X Y) t := by
    intro z X Y
    have h := metricDerivAt (I := 𝓘(ℝ, E)) (M := Q)
      (show SolutionOn (I := 𝓘(ℝ, E)) (M := Q) D from ⟨B.family⟩)
      B.equation ⟨t, B.regular htcc⟩ (u.map z) X Y
    change HasDerivAt (fun r : ℝ => (B.family.metric r).inner (u.map z) X Y)
      (-2 * metricRicciAt (I := 𝓘(ℝ, E)) (B.family.metric t) (u.map z) (vec2 X Y)) t at h
    exact h.congr_deriv (congrArg (fun r : ℝ => -2 * r)
      (DifferentialGeometry.metricRicciAt_apply_eq_ricciTensor (I := 𝓘(ℝ, E))
        (B.family.metric t) (u.map z) X Y))
  have hbdd : BddBelow (Set.range (B.family.scalar t)) := by
    exact (isCompact_range (metricScalar_smooth (B.family.metric t)).continuous).bddBelow
  have hslice : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (loopLift (gamma t).toContinuousLoop) :=
    (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).smooth_slice hgamma htcc
  have herr := SmoothDisk.intervalIntegrable_boundaryNormalVelocityError_isotopy B.family.metric
    B.smooth B.regular (uniqueDiffOn_Icc B.lt) (fun s => (gamma s).toContinuousLoop)
    hgamma hi htcc u (gamma t) rfl sigma htrace Phi hid hboundary
  have hvar :=
    SmoothDisk.transportedAreaVariation_le_of_isConformal_isHarmonic_of_uniqueDiffWithinAt
    hdim B.family u ((uniqueDiffOn_Icc B.lt) t htcc) (gamma t) sigma htrace
    (u.nonconstant_of_embedded_trace (gamma t) sigma htrace (hemb t htcc))
    hconformal hharmonic hslice (himm t htcc) hmetric (u.isotopyVelocity Phi (Icc a b) t hid)
    hflux herr (u.integrableOn_scalar_mul_conformalFactor (B.family.metric t)) hbdd
  have herrEq := SmoothDisk.boundaryAreaError_isotopy_eq_areaError B.family.metric
    B.smooth B.regular (uniqueDiffOn_Icc B.lt) (fun s => (gamma s).toContinuousLoop)
    hgamma hi htcc u (gamma t) rfl sigma htrace Phi hid hboundary
  rw [harea, herrEq] at hvar
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hslope ε hε
  refine ⟨δ, hδ, fun h hh hb => ?_⟩
  linarith [hbound h hh hb]



private theorem leastArea_slope_le_of_minimizingDisk
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := 𝓘(ℝ, E)) (M := Q) D a b)
    (hdim : Module.finrank ℝ E = 3)
    (gamma : ℝ → RegularLoop 𝓘(ℝ, E) Q)
    (hgamma : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).SmoothOn
      (I := 𝓘(ℝ, E)) (Icc a b))
    (hi : (curveOfLoopFamily (fun t => (gamma t).toContinuousLoop)).ImmersedOn
      (I := 𝓘(ℝ, E)) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (gamma t : Surgery.Topology.Circle → Q))
    (t : ℝ) (ht : t ∈ Ico a b)
    (hctr : Surgery.Topology.IsContractibleLoop (gamma t).toContinuousLoop)
    (u : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (sigma : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (diskBoundary theta) = gamma t (sigma.map theta))
    (hconformal : u.IsConformal (B.family.metric t)) (hharmonic : u.IsHarmonic (B.family.metric t))
    (hmin : ∀ v : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q),
      (∀ theta, v.map (diskBoundary theta) = gamma t theta) →
        diskArea (B.family.metric t) u.map ≤ diskArea (B.family.metric t) v.map) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) (t + h) -
        loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t) / h ≤
      -2 * Real.pi - scalarMinimum B.family t *
        loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t / 2 +
      (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
        B.family.metric (Icc a b) t + ε := by
  let : Nonempty Q := ⟨u.map diskCenter⟩
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  obtain ⟨r, hr, Phi, hPhi, hid, hboundary⟩ := rfs_csf_boundary_isotopy
    (fun s => (gamma s).toContinuousLoop) hgamma hi hemb t htcc B.lt
  let b' : ℝ := min b (t + r / 2)
  have htb' : t < b' := lt_min ht.2 (by linarith)
  have hb'b : b' ≤ b := min_le_left _ _
  have hsub : Icc t b' ⊆ Icc a b := Icc_subset_Icc ht.1 hb'b
  have hstrip : Icc t b' ⊆ Icc a b ∩ Ioo (t - r) (t + r) := by
    intro s hs
    refine ⟨hsub hs, ?_, ?_⟩
    · linarith [hs.1]
    · have hs' : s ≤ t + r / 2 := hs.2.trans (min_le_right _ _)
      linarith
  let B' : RicciBackground (I := 𝓘(ℝ, E)) (M := Q) D t b' :=
    { family := B.family, smooth := B.smooth, lt := htb', regular := fun s hs => B.regular (hsub
      hs),
      equation := B.equation, B₀ := B.B₀, B₁ := B.B₁, B₂ := B.B₂,
      B₀_nonneg := B.B₀_nonneg, B₁_nonneg := B.B₁_nonneg, B₂_nonneg := B.B₂_nonneg,
      ricci_bound := fun s hs p => B.ricci_bound s (hsub hs) p,
      riemann_bound := fun s hs p => B.riemann_bound s (hsub hs) p,
      nablaRicci_bound := fun s hs p => B.nablaRicci_bound s (hsub hs) p }
  have hgamma' : (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).SmoothOn
      (I := 𝓘(ℝ, E)) (Icc t b') :=
    hgamma.mono (Set.prod_mono (subset_univ _) hsub)
  have hi' : (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).ImmersedOn
      (I := 𝓘(ℝ, E)) (Icc t b') := fun x s hs => hi x s (hsub hs)
  have hestimate := leastArea_slope_le_of_minimizingDisk_and_boundaryIsotopy B' hdim gamma
    hgamma' hi' (fun s hs => hemb s (hsub hs)) t ⟨le_rfl, htb'⟩ hctr u sigma htrace
    hconformal hharmonic hmin Phi (hPhi.mono (Set.prod_mono (subset_univ _) hstrip)) hid
    (fun s hs => hboundary s (hstrip hs))
  have herr : (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
      B.family.metric (Icc t b') t =
      (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
      B.family.metric (Icc a b) t :=
    CurveMap.areaError_eq_of_subset _ _ hgamma hsub ⟨le_rfl, htb'.le⟩
      ((uniqueDiffOn_Icc htb') t ⟨le_rfl, htb'.le⟩)
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hestimate ε hε
  refine ⟨min δ (b' - t), lt_min hδ (sub_pos.mpr htb'), fun h hh _ => ?_⟩
  have hhδ : h < δ := hh.2.trans_le (min_le_left _ _)
  have hb' : t + h ≤ b' := by
    have hhl := hh.2.trans_le (min_le_right _ _)
    linarith
  have hres := hbound h ⟨hh.1, hhδ⟩ hb'
  change _ ≤ -2 * Real.pi - scalarMinimum B.family t *
    loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) t / 2 +
    (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
      B.family.metric (Icc t b') t + ε at hres
  rw [herr] at hres
  exact hres

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width

end

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]

private theorem leastArea_slope_le_of_conformal_minimizing_disk_standardModel
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := 𝓘(ℝ, E)) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := 𝓘(ℝ, E)) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := 𝓘(ℝ, E)) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (t : ℝ) (ht : t ∈ Ico a b) (hctr : IsContractibleLoop (γ t))
    (u : Width.SmoothDisk (I := 𝓘(ℝ, E)) (Q := M))
    (sigma : Width.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (Width.diskBoundary theta) = γ t (sigma.map theta))
    (hconformal : u.IsConformal (B.family.metric t)) (hharmonic : u.IsHarmonic (B.family.metric t))
    (hmin : ∀ v : Width.SmoothDisk (I := 𝓘(ℝ, E)) (Q := M),
      (∀ theta, v.map (Width.diskBoundary theta) = γ t theta) →
        Width.diskArea (B.family.metric t) u.map ≤ Width.diskArea (B.family.metric t) v.map) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (loopFamilyLeastArea B.family.metric γ (t + h) - loopFamilyLeastArea B.family.metric γ t) / h
        ≤
        -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
          (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
  classical
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  let gamma : ℝ → Width.RegularLoop 𝓘(ℝ, E) M := fun s =>
    if hs : s ∈ Icc a b then regularLoopSlice γ hγ s hs else regularLoopSlice γ hγ t htcc
  have hGamma (s : ℝ) (hs : s ∈ Icc a b) : (gamma s).toContinuousLoop = γ s := by
    simp only [gamma, dite_eq_left hs, regularLoopSlice]
  have hgamma : (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).SmoothOn
      (I := 𝓘(ℝ, E)) (Icc a b) := by
    apply hγ.congr
    intro p hp
    exact congrArg (fun f : ContinuousFreeLoop M => f (p.1 : Surgery.Topology.Circle)) (hGamma p.2
      hp.2)
  have hi' : (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).ImmersedOn
      (I := 𝓘(ℝ, E)) (Icc a b) := by
    intro x s hs
    have hX := CurveMap.X_eq_of_slice_eq (E := E)
      (c := curveOfLoopFamily (fun r => (gamma r).toContinuousLoop)) (c' := curveOfLoopFamily γ)
      (t := s) (fun theta => congrArg (fun f : ContinuousFreeLoop M => f theta) (hGamma s hs)) x
    rw [hX]
    exact hi x s hs
  have hemb' : ∀ s ∈ Icc a b, Topology.IsEmbedding (gamma s : Surgery.Topology.Circle → M) := by
    intro s hs
    rw [hGamma s hs]
    exact hemb s hs
  have hctr' : IsContractibleLoop (gamma t).toContinuousLoop := by rw [hGamma t htcc]; exact hctr
  have htrace' : ∀ theta, u.map (Width.diskBoundary theta) = gamma t (sigma.map theta) := by
    intro theta
    rw [hGamma t htcc]
    exact htrace theta
  have hmin' : ∀ v : Width.SmoothDisk (I := 𝓘(ℝ, E)) (Q := M),
      (∀ theta, v.map (Width.diskBoundary theta) = gamma t theta) →
        Width.diskArea (B.family.metric t) u.map ≤ Width.diskArea (B.family.metric t) v.map := by
    intro v hv
    apply hmin v
    intro theta
    have h := hv theta
    change v.map (Width.diskBoundary theta) = (gamma t).toContinuousLoop theta at h
    rwa [hGamma t htcc] at h
  have hest := Width.leastArea_slope_le_of_minimizingDisk B hdim gamma hgamma hi' hemb' t ht hctr'
    u sigma htrace' hconformal hharmonic hmin'
  have herr : (curveOfLoopFamily (fun s => (gamma s).toContinuousLoop)).areaError
      B.family.metric (Icc a b) t = (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t :=
    CurveMap.areaError_eq_of_eqOn B.family.metric
      (fun s hs theta => congrArg (fun f : ContinuousFreeLoop M => f theta) (hGamma s hs)) htcc
  have hA (s : ℝ) (hs : s ∈ Icc a b) :
      loopFamilyLeastArea B.family.metric (fun s => (gamma s).toContinuousLoop) s =
        loopFamilyLeastArea B.family.metric γ s := by
    simp only [loopFamilyLeastArea, hGamma s hs]
  intro ε hε
  obtain ⟨δ, hδ, hbound⟩ := hest ε hε
  refine ⟨δ, hδ, fun h hh hb => ?_⟩
  have hth : t + h ∈ Icc a b := ⟨by linarith [ht.1, hh.1], hb⟩
  have hresult := hbound h hh hb
  rw [hA (t + h) hth, hA t htcc, herr] at hresult
  exact hresult

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

end

section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  {A : Type*} [TopologicalSpace A] [ChartedSpace E A] [IsManifold 𝓘(ℝ, E) ∞ A]
  [T2Space A] [CompactSpace A] [SigmaCompactSpace A]

omit [I.Boundaryless] [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  [CompactSpace A] [SigmaCompactSpace A] in
private theorem minimizing_comp_diffeomorph
    (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ A)
    (γ : ContinuousFreeLoop M) (u : Width.SmoothDisk (I := I) (Q := M))
    (hmin : ∀ v : Width.SmoothDisk (I := I) (Q := M),
      (∀ theta, v.map (Width.diskBoundary theta) = γ theta) →
        Width.diskArea g u.map ≤ Width.diskArea g v.map) :
    ∀ v : Width.SmoothDisk (I := 𝓘(ℝ, E)) (Q := A),
      (∀ theta, v.map (Width.diskBoundary theta) = Φ (γ theta)) →
        Width.diskArea (Diffeomorph.pullbackMetricCross g Φ.symm)
          (Width.SmoothDisk.compDiffeomorph Φ u).map ≤
        Width.diskArea (Diffeomorph.pullbackMetricCross g Φ.symm) v.map := by
  intro v hv
  have htr : ∀ theta, (Width.SmoothDisk.compDiffeomorph Φ.symm v).map
      (Width.diskBoundary theta) = γ theta := by
    intro theta
    change Φ.symm (v.map (Width.diskBoundary theta)) = γ theta
    rw [hv, Φ.symm_apply_apply]
  have hm := hmin (Width.SmoothDisk.compDiffeomorph Φ.symm v) htr
  rw [Width.diskArea_pullbackMetricCross, Width.diskArea_pullbackMetricCross]
  have hu : (fun z : Width.Disk => Φ.symm ((Width.SmoothDisk.compDiffeomorph Φ u).map z)) =
      u.map := by
    funext z
    exact Φ.symm_apply_apply (u.map z)
  rw [hu]
  exact hm


omit [T2Space A] [CompactSpace A] [SigmaCompactSpace A] [IsManifold 𝓘(ℝ, E) ∞ A] in
theorem leastArea_slope_le_of_conformal_minimizing_disk
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t))
    (t : ℝ) (ht : t ∈ Ico a b) (hctr : IsContractibleLoop (γ t))
    (u : Width.SmoothDisk (I := I) (Q := M))
    (sigma : Width.SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ theta, u.map (Width.diskBoundary theta) = γ t (sigma.map theta))
    (hconformal : u.IsConformal (B.family.metric t)) (hharmonic : u.IsHarmonic (B.family.metric t))
    (hmin : ∀ v : Width.SmoothDisk (I := I) (Q := M),
      (∀ theta, v.map (Width.diskBoundary theta) = γ t theta) →
        Width.diskArea (B.family.metric t) u.map ≤ Width.diskArea (B.family.metric t) v.map) :
    ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (loopFamilyLeastArea B.family.metric γ (t + h) - loopFamilyLeastArea B.family.metric γ t) / h
        ≤
        -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
          (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
  let c := DifferentialGeometry.Geometry.Topology.standardModelCopy (I := I) (M := M)
    (ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := DifferentialGeometry.Geometry.Topology.StandardModelCopy.compactSpace
    c
  let Φ : M ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let γ' : ℝ → ContinuousFreeLoop c.Q :=
    fun s => (⟨Φ, Φ.continuous⟩ : C(M, c.Q)).comp (γ s)
  let u' : Width.SmoothDisk (I := 𝓘(ℝ, E)) (Q := c.Q) := Width.SmoothDisk.compDiffeomorph Φ u
  obtain ⟨B', hB'⟩ := exists_ricciBackground_pullback B Φ
  have hm (s : ℝ) : B'.family.metric s =
      Diffeomorph.pullbackMetricCross (B.family.metric s) Φ.symm :=
    congrArg (fun F : SolutionFamily (I := 𝓘(ℝ, E)) (M := c.Q) => F.metric s) hB'
  have hγ' : (curveOfLoopFamily γ').SmoothOn (I := 𝓘(ℝ, E)) (Icc a b) :=
    hγ.postcomposeDiffeomorph Φ
  have hi' : (curveOfLoopFamily γ').ImmersedOn (I := 𝓘(ℝ, E)) (Icc a b) :=
    CurveMap.ImmersedOn.postcomposeDiffeomorph hγ hi Φ
  have hemb' : ∀ s ∈ Icc a b, Topology.IsEmbedding (γ' s) := by
    intro s hs
    exact Φ.toHomeomorph.isEmbedding.comp (hemb s hs)
  have hctr' : IsContractibleLoop (γ' t) := hctr.postcompose ⟨Φ, Φ.continuous⟩
  have htrace' : ∀ theta, u'.map (Width.diskBoundary theta) = γ' t (sigma.map theta) := by
    intro theta
    change Φ (u.map (Width.diskBoundary theta)) = Φ (γ t (sigma.map theta))
    rw [htrace]
  have hconf' : u'.IsConformal (B'.family.metric t) := by
    rw [hm]
    exact Width.SmoothDisk.isConformal_comp_diffeomorph Φ (B.family.metric t) u hconformal
  have hharm' : u'.IsHarmonic (B'.family.metric t) := by
    rw [hm]
    exact Width.SmoothDisk.isHarmonic_comp_diffeomorph Φ (B.family.metric t) u hharmonic
  have hmin' : ∀ v : Width.SmoothDisk (I := 𝓘(ℝ, E)) (Q := c.Q),
      (∀ theta, v.map (Width.diskBoundary theta) = γ' t theta) →
        Width.diskArea (B'.family.metric t) u'.map ≤ Width.diskArea (B'.family.metric t) v.map := by
    rw [hm]
    exact minimizing_comp_diffeomorph (B.family.metric t) Φ (γ t) u hmin
  have hslope := leastArea_slope_le_of_conformal_minimizing_disk_standardModel B' hdim γ'
    hγ' hi' hemb' t ht hctr' u' sigma htrace' hconf' hharm' hmin'
  have hA (s : ℝ) : loopFamilyLeastArea B'.family.metric γ' s =
      loopFamilyLeastArea B.family.metric γ s := by
    rw [hB']
    exact loopFamilyLeastArea_postcomposeDiffeomorph B.family.metric Φ γ s
  have hscalar : scalarMinimum B'.family t = scalarMinimum B.family t := by
    rw [hB']
    exact scalarMinimum_pullback (show SolutionOn (I := I) (M := M) D from ⟨B.family⟩) Φ t
  have herr : (curveOfLoopFamily γ').areaError B'.family.metric (Icc a b) t =
      (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t := by
    rw [hB']
    exact (curveOfLoopFamily γ).areaError_postcomposeDiffeomorph Φ B.family.metric hγ hi t
      ⟨ht.1, ht.2.le⟩ ((uniqueDiffOn_Icc B.lt) t ⟨ht.1, ht.2.le⟩)
  simpa only [hA, hscalar, herr] using hslope

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

end

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/MinimizingDisk.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Embedded.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [hBoundary : I.Boundaryless] [hT2 : T2Space M]
    [hCompact : CompactSpace M] [hNonempty : Nonempty M]

variable [SigmaCompactSpace M]
variable {D : RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty


theorem rfs_csf_embedded_area (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hemb : ∀ t ∈ Icc a b, Topology.IsEmbedding (γ t)) :
    ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
      (loopFamilyLeastArea B.family.metric γ (t + h) -
          loopFamilyLeastArea B.family.metric γ t) / h ≤
        -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
          (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε := by
  let _ := hNonempty
  intro t ht
  have htcc : t ∈ Icc a b := ⟨ht.1, ht.2.le⟩
  let gamma : Width.RegularLoop I M := regularLoopSlice γ hγ t htcc
  have hslice : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift gamma.toContinuousLoop) :=
    (curveOfLoopFamily γ).smooth_slice hγ htcc
  have himm : ∀ x, Width.loopVelocity (I := I) gamma.toContinuousLoop x ≠ 0 :=
    fun x => hi x t htcc
  obtain ⟨u, sigma, htrace, hconf, hharm, hmin⟩ := Width.conformal_disk_producer
    (B.family.metric t) hdim gamma hslice (hemb t htcc) himm (hctr t htcc)
  exact leastArea_slope_le_of_conformal_minimizing_disk B hdim γ hγ hi hemb t ht
    (hctr t htcc) u sigma htrace hconf hharm hmin


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Embedded.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SmoothRegularLoopFamily.lean ======
section


noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem slice_mfderivWithin_eq {Φ : ℝ × ℝ → M} {J : Set ℝ} {x t : ℝ} (ht : t ∈ J)
    (hΦ : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ J) (x, t)) :
    mfderivWithin 𝓘(ℝ, ℝ) I (fun y : ℝ => Φ (y, t)) univ x =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ J) (x, t)).comp
        (ContinuousLinearMap.inl ℝ ℝ ℝ) := by
  have hψ : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun y : ℝ => (y, t)) univ x
      (ContinuousLinearMap.inl ℝ ℝ ℝ) :=
    ((hasMFDerivAt_id (I := 𝓘(ℝ, ℝ)) x).prodMk
      (hasMFDerivAt_const (I := 𝓘(ℝ, ℝ)) (I' := 𝓘(ℝ, ℝ)) t x)).hasMFDerivWithinAt
  have hmaps : (univ : Set ℝ) ⊆ (fun y : ℝ => (y, t)) ⁻¹' (univ ×ˢ J) :=
    fun y _ => ⟨mem_univ y, ht⟩
  exact (hΦ.hasMFDerivWithinAt.comp x hψ hmaps).mfderivWithin
    (uniqueMDiffWithinAt_univ (𝓘(ℝ, ℝ)))

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem mfderiv_slice_eq {Φ : ℝ × ℝ → M} {J : Set ℝ} {x t : ℝ} (ht : t ∈ J)
    (hΦ : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ J) (x, t)) :
    mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => Φ (y, t)) x (1 : ℝ) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ J) (x, t) ((1 : ℝ), (0 : ℝ)) := by
  rw [← mfderivWithin_univ (I := 𝓘(ℝ, ℝ)) (I' := I) (f := fun y : ℝ => Φ (y, t)),
    slice_mfderivWithin_eq ht hΦ]
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem continuousOn_tangentMapWithin_slice {a b : ℝ} (hab : a < b) {Φ : ℝ × ℝ → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ Φ (univ ×ˢ Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      (⟨Φ p, mfderivWithin 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ Icc a b) p
        ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle I M))
      (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
  have hS : UniqueMDiffOn (𝓘(ℝ, ℝ × ℝ)) ((univ : Set ℝ) ×ˢ Icc a b) :=
    uniqueMDiffOn_iff_uniqueDiffOn.mpr
      (UniqueDiffOn.prod uniqueDiffOn_univ (uniqueDiffOn_Icc hab))
  have hT := hΦ.contMDiffOn_tangentMapWithin (m := 0) (by simp) hS
  have hcont : ContinuousOn (tangentMapWithin 𝓘(ℝ, ℝ × ℝ) I Φ (univ ×ˢ Icc a b))
      (Bundle.TotalSpace.proj ⁻¹' ((univ : Set ℝ) ×ˢ Icc a b)) := hT.continuousOn
  have hlam : Continuous (fun p : ℝ × ℝ =>
      (Bundle.TotalSpace.mk' (ℝ × ℝ) p ((1 : ℝ), (0 : ℝ)) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp
      (continuous_id.prodMk continuous_const)
  have hlammaps : Set.MapsTo (fun p : ℝ × ℝ =>
      (Bundle.TotalSpace.mk' (ℝ × ℝ) p ((1 : ℝ), (0 : ℝ)) :
        TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)))
      (Icc (0 : ℝ) 1 ×ˢ Icc a b)
      (Bundle.TotalSpace.proj ⁻¹' ((univ : Set ℝ) ×ˢ Icc a b)) :=
    fun p hp => ⟨mem_univ p.1, hp.2⟩
  exact (hcont.comp hlam.continuousOn hlammaps).congr (fun p _ => rfl)

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem continuous_circleParameter_of_smoothOn {a b : ℝ} {c : CurveMap M}
    (hc : c.SmoothOn (I := I) (Icc a b)) :
    Continuous (fun p : Surgery.Topology.Circle × Icc a b => c p.1 p.2.1) := by
  have hsub : Continuous (fun p : ℝ × Icc a b =>
      (⟨(p.1, (p.2 : ℝ)), ⟨mem_univ _, p.2.2⟩⟩ :
        (univ ×ˢ Icc a b : Set (ℝ × ℝ)))) :=
    (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  have hjoint : Continuous (fun p : ℝ × Icc a b => c.lift p.1 p.2.1) :=
    (continuousOn_iff_continuous_domRestrict.mp hc.continuousOn).comp hsub
  have hq : Topology.IsQuotientMap (fun x : ℝ => (x : Surgery.Topology.Circle)) :=
    isQuotientMap_quotient_mk'
  exact Topology.IsQuotientMap.continuous_lift_prod_left hq hjoint

omit [FiniteDimensional ℝ E] [CompleteSpace E] [IsManifold I ∞ M] in
theorem continuousOn_loopFamily_of_smoothOn {a b : ℝ} (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b)) :
    ContinuousOn γ (Icc a b) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine (DifferentialGeometry.Topology.FreeLoop.continuous_family_iff _).mpr ?_
  have h := continuous_circleParameter_of_smoothOn (I := I) hγ
  refine (h.comp (continuous_snd.prodMk continuous_fst)).congr (fun p => ?_)
  rfl

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem continuousOn_loopLiftVelocity_of_smoothOn {a b : ℝ} (hab : a < b)
    {c : CurveMap M} (hc : c.SmoothOn (I := I) (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ =>
      (⟨c.lift p.1 p.2, mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => c.lift y p.2) p.1 (1 : ℝ)⟩ :
        TangentBundle I M))
      (Icc (0 : ℝ) 1 ×ˢ Icc a b) := by
  have hΦ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => c.lift p.1 p.2)
      (univ ×ˢ Icc a b) := hc
  have hpt : ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
      (⟨c.lift p.1 p.2, mfderiv 𝓘(ℝ, ℝ) I (fun y : ℝ => c.lift y p.2) p.1 (1 : ℝ)⟩ :
        TangentBundle I M) =
      (⟨(fun q : ℝ × ℝ => c.lift q.1 q.2) p,
        mfderivWithin 𝓘(ℝ, ℝ × ℝ) I (fun q : ℝ × ℝ => c.lift q.1 q.2)
          (univ ×ˢ Icc a b) p ((1 : ℝ), (0 : ℝ))⟩ : TangentBundle I M) := by
    intro p hp
    have h := mfderiv_slice_eq (Φ := fun q : ℝ × ℝ => c.lift q.1 q.2) (J := Icc a b) hp.2
      ((hΦ p ⟨mem_univ p.1, hp.2⟩).mdifferentiableWithinAt (by simp))
    rw [h]
  exact (continuousOn_tangentMapWithin_slice hab hΦ).congr hpt

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem exists_continuousOn_contractibleRegularLoop_family_of_smoothOn {a b : ℝ}
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t)) :
    ∃ Γ : ℝ → Width.ContractibleRegularLoop (I := I) (Q := M),
      ContinuousOn Γ (Icc a b) ∧ ∀ t ∈ Icc a b, (Γ t).1.toContinuousLoop = γ t := by
  by_cases hab : a < b
  · have hK : Continuous (fun q : Icc a b × Icc (0 : ℝ) 1 =>
        (⟨(curveOfLoopFamily γ).lift q.2.1 q.1.1,
          Width.loopVelocity (I := I) (γ q.1.1) q.2.1⟩ : TangentBundle I M)) :=
      ((continuousOn_loopLiftVelocity_of_smoothOn hab hγ).comp_continuous
        ((continuous_subtype_val.comp continuous_snd).prodMk
          (continuous_subtype_val.comp continuous_fst))
        (fun q => ⟨q.2.2, q.1.2⟩)).congr (fun q => rfl)
    have hjet : Continuous (fun t : Icc a b =>
        (regularLoopSlice γ hγ t.1 t.2).firstJetMap) := by
      let Kmap : C(Icc a b × Icc (0 : ℝ) 1, TangentBundle I M) :=
        ⟨fun q => (⟨(curveOfLoopFamily γ).lift q.2.1 q.1.1,
          Width.loopVelocity (I := I) (γ q.1.1) q.2.1⟩ : TangentBundle I M), hK⟩
      exact Kmap.curry.continuous.congr (fun t => ContinuousMap.ext (fun s => rfl))
    have hval : Continuous (fun t : Icc a b =>
        (regularLoopSlice γ hγ t.1 t.2).toContinuousLoop) :=
      (continuousOn_iff_continuous_domRestrict.mp
        (continuousOn_loopFamily_of_smoothOn (I := I) γ hγ)).congr (fun t => rfl)
    have hRL : Continuous (fun t : Icc a b => regularLoopSlice γ hγ t.1 t.2) := by
      apply continuous_induced_rng.mpr
      exact hval.prodMk hjet
    have hF : Continuous (fun t : Icc a b =>
        (⟨regularLoopSlice γ hγ t.1 t.2, hctr t.1 t.2⟩ :
          Width.ContractibleRegularLoop (I := I) (Q := M))) :=
      hRL.subtype_mk (fun t => hctr t.1 t.2)
    refine ⟨fun t : ℝ => if ht : t ∈ Icc a b then
        (⟨regularLoopSlice γ hγ t ht, hctr t ht⟩ :
          Width.ContractibleRegularLoop (I := I) (Q := M))
      else Width.constantContractibleRegularLoop (I := I) (Q := M) (γ a 0), ?_, ?_⟩
    · rw [continuousOn_iff_continuous_domRestrict]
      exact hF.congr (fun t => by simp only [Set.domRestrict_apply, dite_eq_left t.2])
    · intro t ht
      simp only [dite_eq_left ht]
      rfl
  · have hba : b ≤ a := le_of_not_gt hab
    refine ⟨fun _ => if ha : a ∈ Icc a b then
          (⟨regularLoopSlice γ hγ a ha, hctr a ha⟩ :
            Width.ContractibleRegularLoop (I := I) (Q := M))
        else Width.constantContractibleRegularLoop (I := I) (Q := M) (γ a 0),
      continuousOn_const, ?_⟩
    intro t ht
    have hta : t = a := le_antisymm (ht.2.trans hba) ht.1
    have ha : a ∈ Icc a b := ⟨le_rfl, ht.1.trans ht.2⟩
    rw [hta, dite_eq_left ha]
    rfl

theorem continuousOn_loopFamilyLeastArea_of_smoothOn
    [T2Space M] [CompactSpace M] [Nonempty M] [I.Boundaryless]
    {D : RealTimeInterval} {a b : ℝ}
    (B : RicciBackground (I := I) (M := M) D a b) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t)) :
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) := by
  obtain ⟨Γ, hΓ, hagree⟩ :=
    exists_continuousOn_contractibleRegularLoop_family_of_smoothOn γ hγ hctr
  exact continuousOn_loopFamilyLeastArea_of_continuousRegularFamily B γ Γ hΓ hagree

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/SmoothRegularLoopFamily.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ImmersedAreaFrontier.lean ======
section

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [hBoundary : I.Boundaryless] [hT2 : T2Space M] [hCompact : CompactSpace M]
  [hNonempty : Nonempty M]
  {D : RealTimeInterval} {a b : ℝ}

theorem rfs_csf_immersed_area_of_embedded_area_of_generic_curves
    (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) {N : ℕ}
    (e : Width.SmoothLoopEmbedding (I := I) (Q := M) N)
    (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t))
    (hEmbedded : ∀ {a b : ℝ} (B' : RicciBackground (I := I) (M := M) D a b)
        (_ : Module.finrank ℝ E = 3) (γ' : ℝ → ContinuousFreeLoop M),
      (curveOfLoopFamily γ').SmoothOn (I := I) (Icc a b) →
      (curveOfLoopFamily γ').ImmersedOn (I := I) (Icc a b) →
      (∀ t ∈ Icc a b, IsContractibleLoop (γ' t)) →
      (∀ t ∈ Icc a b, Topology.IsEmbedding (γ' t)) →
      ∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (loopFamilyLeastArea B'.family.metric γ' (t + h) -
            loopFamilyLeastArea B'.family.metric γ' t) / h ≤
          -2 * Real.pi - scalarMinimum B'.family t *
              loopFamilyLeastArea B'.family.metric γ' t / 2 +
            (curveOfLoopFamily γ').areaError B'.family.metric (Icc a b) t + ε)
    (hGeneric : ∃ approximants : ℕ → ℝ → ContinuousFreeLoop M,
      (∀ j, (curveOfLoopFamily (approximants j)).SmoothOn (I := I) (Icc a b) ∧
        (curveOfLoopFamily (approximants j)).ImmersedOn (I := I) (Icc a b) ∧
        ∃ exceptional : Finset ℝ, ∀ t ∈ Icc a b,
          t ∉ exceptional → Topology.IsEmbedding (approximants j t)) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ m : ℕ, m ≤ 2 →
        ∀ p ∈ Icc (0 : ℝ) 1 ×ˢ Icc a b,
          ‖iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (approximants j q.2 (q.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) p -
            iteratedFDerivWithin ℝ m
              (fun q : ℝ × ℝ => e.map (γ q.2 (q.1 : Surgery.Topology.Circle)))
              (univ ×ˢ Icc a b) p‖ < ε) ∧
      (∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
        |(curveOfLoopFamily (approximants j)).areaError B.family.metric (Icc a b) t -
          (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t| < ε) ∧
      ((∀ t ∈ Icc a b, IsContractibleLoop (γ t)) →
        (∀ j t, t ∈ Icc a b → IsContractibleLoop (approximants j t)) ∧
        ∀ ε > 0, ∃ j₀ : ℕ, ∀ j ≥ j₀, ∀ t ∈ Icc a b,
          |loopFamilyLeastArea B.family.metric (approximants j) t -
            loopFamilyLeastArea B.family.metric γ t| < ε)) :
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        areaIntegratingFactor B.family s t * loopFamilyLeastArea B.family.metric γ t ≤
          loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (loopFamilyLeastArea B.family.metric γ (t + h) -
            loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
            (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) := by
  let restrict : ∀ {a' b' : ℝ}, a ≤ a' → a' < b' → b' ≤ b →
      RicciBackground (I := I) (M := M) D a' b' := fun {a' b'} ha' hlt hb' =>
    { family := B.family, smooth := B.smooth, lt := hlt,
      regular := fun t ht => B.regular ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩,
      equation := B.equation, B₀ := B.B₀, B₁ := B.B₁, B₂ := B.B₂,
      B₀_nonneg := B.B₀_nonneg, B₁_nonneg := B.B₁_nonneg, B₂_nonneg := B.B₂_nonneg,
      ricci_bound := fun t ht p => B.ricci_bound t ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩ p,
      riemann_bound := fun t ht p =>
        B.riemann_bound t ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩ p,
      nablaRicci_bound := fun t ht p =>
        B.nablaRicci_bound t ⟨le_trans ha' ht.1, le_trans ht.2 hb'⟩ p }
  obtain ⟨app, happ, hconv, herr, hcl⟩ :=
    hGeneric
  obtain ⟨hctrApp, hAconv⟩ := hcl hctr
  choose exc hexc using fun j => (happ j).2.2
  have hAj : ∀ j : ℕ,
      ContinuousOn (loopFamilyLeastArea B.family.metric (app j)) (Icc a b) := fun j =>
    continuousOn_loopFamilyLeastArea_of_smoothOn (I := I) (M := M) B (app j) (happ j).1
      (fun t ht => hctrApp j t ht)
  have hdini : ∀ j : ℕ, ∀ v ∈ Ioo a b, v ∉ exc j → ∀ ε > 0, ∃ δ > 0,
      ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ b →
      (loopFamilyLeastArea B.family.metric (app j) (v + h) -
          loopFamilyLeastArea B.family.metric (app j) v) / h ≤
        -2 * Real.pi - scalarMinimum B.family v *
            loopFamilyLeastArea B.family.metric (app j) v / 2 +
          (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v + ε := by
    intro j v hv hvexc ε hε
    have hclosed : IsClosed ((exc j : Set ℝ)) := (exc j).finite_toSet.isClosed
    obtain ⟨δ₀, hδ₀pos, hδ₀⟩ :=
      Metric.mem_nhds_iff.mp ((hclosed.isOpen_compl).mem_nhds (by simpa using hvexc))
    set a' : ℝ := max a (v - δ₀ / 2) with ha'def
    set b' : ℝ := min b (v + δ₀ / 2) with hb'def
    have ha_le : a ≤ a' := le_max_left _ _
    have hb'_le : b' ≤ b := min_le_left _ _
    have hva' : a' < v := by
      rw [ha'def, max_lt_iff]
      exact ⟨hv.1, by linarith [hδ₀pos]⟩
    have hvb' : v < b' := by
      rw [hb'def, lt_min_iff]
      exact ⟨hv.2, by linarith [hδ₀pos]⟩
    have ha'b' : a' < b' := lt_trans hva' hvb'
    have hmem_ball : ∀ t ∈ Icc a' b', t ∈ Metric.ball v δ₀ := by
      intro t ht
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      refine ⟨?_, ?_⟩
      · have h1 : v - δ₀ < a' := by
          rw [ha'def, lt_max_iff]
          exact Or.inr (by linarith)
        linarith [ht.1]
      · have h1 : b' < v + δ₀ := by
          rw [hb'def, min_lt_iff]
          exact Or.inr (by linarith)
        linarith [ht.2]
    have hemb' : ∀ t ∈ Icc a' b', Topology.IsEmbedding (app j t) := by
      intro t ht
      refine hexc j t ⟨le_trans ha_le ht.1, le_trans ht.2 hb'_le⟩ ?_
      exact fun hc => hδ₀ (hmem_ball t ht) hc
    have hnhd' : Icc a' b' ∈ 𝓝 v := Icc_mem_nhds hva' hvb'
    have hnhd : Icc a b ∈ 𝓝 v := Icc_mem_nhds hv.1 hv.2
    let hB' : RicciBackground (I := I) (M := M) D a' b' := restrict ha_le ha'b' hb'_le
    have hfam : hB'.family = B.family := rfl
    have hsub : Icc a' b' ⊆ Icc a b := Icc_subset_Icc ha_le hb'_le
    have hγ' : (curveOfLoopFamily (app j)).SmoothOn (I := I) (Icc a' b') :=
      (happ j).1.mono (Set.prod_mono (subset_univ _) hsub)
    have hi' : (curveOfLoopFamily (app j)).ImmersedOn (I := I) (Icc a' b') :=
      fun x t ht => (happ j).2.1 x t (hsub ht)
    have hctr' : ∀ t ∈ Icc a' b', IsContractibleLoop (app j t) :=
      fun t ht => hctrApp j t (hsub ht)
    have hvel : ∀ x : ℝ, (curveOfLoopFamily (app j)).velocity (I := I) (Icc a' b') x v =
        (curveOfLoopFamily (app j)).velocity (I := I) (Icc a b) x v := by
      intro x
      simp only [CurveMap.velocity]
      rw [mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := I) hnhd',
        mfderivWithin_of_mem_nhds (I := 𝓘(ℝ, ℝ)) (I' := I) hnhd]
    have hErr : (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a' b') v =
        (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v := by
      simp only [CurveMap.areaError, CurveMap.integral]
      refine intervalIntegral.integral_congr fun x _ => ?_
      have hnv : (curveOfLoopFamily (app j)).normalVelocityError B.family.metric
            (Icc a' b') x v =
          (curveOfLoopFamily (app j)).normalVelocityError B.family.metric (Icc a b) x v := by
        simp only [CurveMap.normalVelocityError, hvel x]
      simp only [CurveMap.normSq, hnv]
    have hres := hEmbedded hB' hdim (app j) hγ' hi' hctr' hemb'
    have hv' : v ∈ Ico a' b' := ⟨hva'.le, hvb'⟩
    obtain ⟨δ, hδpos, hδ⟩ := hres v hv' ε hε
    refine ⟨min δ (b' - v), lt_min hδpos (sub_pos.mpr hvb'), fun h hh hb => ?_⟩
    have hhδ : h < δ := lt_of_lt_of_le hh.2 (min_le_left _ _)
    have hhb' : h < b' - v := lt_of_lt_of_le hh.2 (min_le_right _ _)
    have hbbb : v + h ≤ b' := by linarith
    have h1 := hδ h ⟨hh.1, hhδ⟩ hbbb
    rw [hfam, hErr] at h1
    exact h1
  have hode : ∀ j : ℕ, ∀ s ∈ Icc a b, ∀ u ∈ Icc s b,
      areaIntegratingFactor B.family s u * loopFamilyLeastArea B.family.metric (app j) u ≤
        loopFamilyLeastArea B.family.metric (app j) s +
          ∫ v in s..u, areaIntegratingFactor B.family s v *
            (-2 * Real.pi + (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) := by
    intro j s hs u hu
    have hst : s ≤ u := hu.1
    have hsub : Icc s u ⊆ Icc a b := Icc_subset_Icc hs.1 hu.2
    have hrho : ContinuousOn (fun w => scalarMinimum B.family w / 2) (Icc s u) :=
      ((RicciBackground.continuousOn_scalarMinimum B).div_const 2).mono hsub
    have hF : ContinuousOn (fun v => -2 * Real.pi +
        (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) (Icc s u) :=
      (continuousOn_const.add
        (continuousOn_loopFamily_areaError B (app j) (happ j).1 (happ j).2.1)).mono hsub
    have hDini : ∀ v ∈ Ico s u, v ∉ (insert a (exc j) : Finset ℝ) → ∀ ε > 0, ∃ δ > 0,
        ∀ h ∈ Ioo (0 : ℝ) δ, v + h ≤ u →
          (loopFamilyLeastArea B.family.metric (app j) (v + h) -
              loopFamilyLeastArea B.family.metric (app j) v) / h ≤
            -(scalarMinimum B.family v / 2) * loopFamilyLeastArea B.family.metric (app j) v +
              (-2 * Real.pi +
                (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) + ε := by
      intro v hv hvexc ε hε
      have hva : a < v := by
        rcases lt_or_eq_of_le (le_trans hs.1 hv.1) with h | h
        · exact h
        · exact absurd (h ▸ Finset.mem_insert_self a (exc j)) hvexc
      have hvexc' : v ∉ exc j := fun hc => hvexc (Finset.mem_insert_of_mem hc)
      obtain ⟨δ, hδpos, hδ⟩ := hdini j v ⟨hva, lt_of_lt_of_le hv.2 hu.2⟩ hvexc' ε hε
      refine ⟨δ, hδpos, fun h hh hb => ?_⟩
      have h2 : -2 * Real.pi - scalarMinimum B.family v *
            loopFamilyLeastArea B.family.metric (app j) v / 2 +
            (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v + ε =
          -(scalarMinimum B.family v / 2) * loopFamilyLeastArea B.family.metric (app j) v +
            (-2 * Real.pi +
              (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) + ε := by
        ring
      exact (hδ h hh (le_trans hb hu.2)).trans_eq h2
    have hmain := rfs_csf_area_comparison_ode
      (A := loopFamilyLeastArea B.family.metric (app j))
      (rho := fun v => scalarMinimum B.family v / 2)
      (F := fun v => -2 * Real.pi +
        (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v)
      s u hst ((hAj j).mono hsub) hrho hF (insert a (exc j)) hDini
    have hrho' : (fun w => scalarMinimum B.family w / 2) =
        fun w => (1 / 2 : ℝ) * scalarMinimum B.family w := by
      funext w; ring
    rw [hrho'] at hmain
    simpa only [areaIntegratingFactor, intervalIntegral.integral_const_mul] using hmain
  have hwindow : ∀ s ∈ Icc a b, ∀ u ∈ Icc s b,
      Real.exp (∫ w in s..u, scalarMinimum B.family w / 2) *
          loopFamilyLeastArea B.family.metric γ u ≤
        loopFamilyLeastArea B.family.metric γ s +
          ∫ v in s..u, Real.exp (∫ w in s..v, scalarMinimum B.family w / 2) *
            (-2 * Real.pi + (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) := by
    intro s hs u hu
    have hst : s ≤ u := hu.1
    have hexp : ∀ v : ℝ, Real.exp (∫ w in s..v, scalarMinimum B.family w / 2) =
        areaIntegratingFactor B.family s v := by
      intro v
      rw [areaIntegratingFactor, intervalIntegral.integral_div]
      congr 1
      ring
    have hIntab : IntervalIntegrable (scalarMinimum B.family) volume a b := by
      have hc : ContinuousOn (scalarMinimum B.family) (uIcc a b) := by
        rw [uIcc_of_le B.lt.le]
        exact RicciBackground.continuousOn_scalarMinimum B
      exact hc.intervalIntegrable
    have hpr : ContinuousOn (fun v : ℝ => ∫ w in s..v, scalarMinimum B.family w)
        (Icc a b) := by
      have h := intervalIntegral.continuousOn_primitive_interval' (μ := volume)
        (f := scalarMinimum B.family) (a := s) hIntab (by rw [uIcc_of_le B.lt.le]; exact hs)
      simpa [uIcc_of_le B.lt.le] using h
    have hφcont : ContinuousOn (fun v : ℝ => areaIntegratingFactor B.family s v) (Icc a b) := by
      have h1 : ContinuousOn (fun v : ℝ => (1 / 2 : ℝ) *
          (∫ w in s..v, scalarMinimum B.family w)) (Icc a b) :=
        continuousOn_const.mul hpr
      have h2 : ContinuousOn (Real.exp ∘ fun v : ℝ => (1 / 2 : ℝ) *
          (∫ w in s..v, scalarMinimum B.family w)) (Icc a b) :=
        Real.continuous_exp.comp_continuousOn h1
      exact h2.congr (fun v _ => rfl)
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (RicciBackground.continuousOn_scalarMinimum B)
    set C' : ℝ := max C 0 with hC'def
    have hC'0 : 0 ≤ C' := le_max_right _ _
    have hC'bound : ∀ w ∈ Icc a b, ‖scalarMinimum B.family w‖ ≤ C' :=
      fun w hw => le_trans (hC w hw) (le_max_left _ _)
    set Mb : ℝ := Real.exp ((1 / 2) * (C' * (b - a))) with hMbdef
    have hMb0 : 0 ≤ Mb := le_of_lt (Real.exp_pos _)
    have hφle : ∀ v ∈ Icc a b, areaIntegratingFactor B.family s v ≤ Mb := by
      intro v hv
      have hint : (∫ w in s..v, scalarMinimum B.family w) ≤ C' * (b - a) := by
        have h1 : ‖∫ w in s..v, scalarMinimum B.family w‖ ≤ C' * |v - s| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun w hw => by
            simp only [uIoc] at hw
            exact hC'bound w ⟨le_trans (le_min hs.1 hv.1) hw.1.le,
              le_trans hw.2 (max_le hs.2 hv.2)⟩
        have h2 : |v - s| ≤ b - a := by
          rw [abs_sub_le_iff]
          exact ⟨by linarith [hv.2, hs.1], by linarith [hv.1, hs.2]⟩
        calc (∫ w in s..v, scalarMinimum B.family w)
            ≤ ‖∫ w in s..v, scalarMinimum B.family w‖ := le_abs_self _
          _ ≤ C' * |v - s| := h1
          _ ≤ C' * (b - a) := mul_le_mul_of_nonneg_left h2 hC'0
      have h3 : (1 / 2 : ℝ) * (∫ w in s..v, scalarMinimum B.family w) ≤
          (1 / 2 : ℝ) * (C' * (b - a)) :=
        mul_le_mul_of_nonneg_left hint (by norm_num)
      calc areaIntegratingFactor B.family s v
          = Real.exp ((1 / 2 : ℝ) * (∫ w in s..v, scalarMinimum B.family w)) := rfl
        _ ≤ Real.exp ((1 / 2 : ℝ) * (C' * (b - a))) := Real.exp_le_exp.mpr h3
        _ = Mb := rfl
    have hgoal : areaIntegratingFactor B.family s u * loopFamilyLeastArea B.family.metric γ u ≤
        loopFamilyLeastArea B.family.metric γ s +
          ∫ v in s..u, areaIntegratingFactor B.family s v *
            (-2 * Real.pi + (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) := by
      refine le_of_forall_pos_le_add fun ε hε => ?_
      set K : ℝ := 1 + Mb + Mb * (u - s) with hKdef
      have hK0 : 0 ≤ K := by
        have h1 : 0 ≤ Mb * (u - s) := mul_nonneg hMb0 (by linarith)
        rw [hKdef]; linarith
      have hε' : 0 < ε / (K + 1) := by positivity
      have hKε : K * (ε / (K + 1)) ≤ ε := by
        have h1 : K * (ε / (K + 1)) = ε * (K / (K + 1)) := by ring
        rw [h1]
        have h2 : K / (K + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        calc ε * (K / (K + 1)) ≤ ε * 1 := mul_le_mul_of_nonneg_left h2 hε.le
          _ = ε := mul_one ε
      obtain ⟨jA, hjA⟩ := hAconv (ε / (K + 1)) hε'
      obtain ⟨jF, hjF⟩ := herr (ε / (K + 1)) hε'
      set j : ℕ := max jA jF with hjdef
      have hjAg := hjA j (le_max_left _ _)
      have hjFg := hjF j (le_max_right _ _)
      have hAu : loopFamilyLeastArea B.family.metric γ u ≤
          loopFamilyLeastArea B.family.metric (app j) u + ε / (K + 1) := by
        have h := hjAg u ⟨le_trans hs.1 hu.1, hu.2⟩
        rw [abs_lt] at h
        linarith [h.1]
      have hAs : loopFamilyLeastArea B.family.metric (app j) s ≤
          loopFamilyLeastArea B.family.metric γ s + ε / (K + 1) := by
        have h := hjAg s hs
        rw [abs_lt] at h
        linarith [h.2]
      have hIntj : (∫ v in s..u, areaIntegratingFactor B.family s v *
            (-2 * Real.pi +
              (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v)) ≤
          (∫ v in s..u, areaIntegratingFactor B.family s v *
            (-2 * Real.pi +
              (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) +
            (ε / (K + 1)) * (Mb * (u - s)) := by
        have hφsu : ContinuousOn (fun v : ℝ => areaIntegratingFactor B.family s v) (uIcc s u) := by
          rw [uIcc_of_le hst]
          exact hφcont.mono (fun v hv => ⟨le_trans hs.1 hv.1, le_trans hv.2 hu.2⟩)
        have hFsu : ContinuousOn (fun v : ℝ => -2 * Real.pi +
            (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) (uIcc s u) := by
          rw [uIcc_of_le hst]
          exact (continuousOn_const.add
              (continuousOn_loopFamily_areaError B (app j) (happ j).1 (happ j).2.1)).mono
              (fun v hv => ⟨le_trans hs.1 hv.1, le_trans hv.2 hu.2⟩)
        have hFsuγ : ContinuousOn (fun v : ℝ => -2 * Real.pi +
            (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) (uIcc s u) := by
          rw [uIcc_of_le hst]
          exact (continuousOn_const.add
              (continuousOn_loopFamily_areaError B γ hγ hi)).mono
              (fun v hv => ⟨le_trans hs.1 hv.1, le_trans hv.2 hu.2⟩)
        have hcontj : ContinuousOn (fun v : ℝ => areaIntegratingFactor B.family s v *
            (-2 * Real.pi +
              (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v))
            (uIcc s u) := hφsu.mul hFsu
        have hcont : ContinuousOn (fun v : ℝ => areaIntegratingFactor B.family s v *
            (-2 * Real.pi +
              (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v))
            (uIcc s u) := hφsu.mul hFsuγ
        have hsplit : (∫ v in s..u, areaIntegratingFactor B.family s v *
              (-2 * Real.pi +
                (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v)) =
            (∫ v in s..u, areaIntegratingFactor B.family s v *
              (-2 * Real.pi +
                (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) +
            ∫ v in s..u, (areaIntegratingFactor B.family s v *
                (-2 * Real.pi +
                  (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) -
              areaIntegratingFactor B.family s v *
                (-2 * Real.pi +
                  (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) := by
          rw [intervalIntegral.integral_sub hcontj.intervalIntegrable hcont.intervalIntegrable]
          ring
        rw [hsplit]
        have hmono : (∫ v in s..u, (areaIntegratingFactor B.family s v *
              (-2 * Real.pi +
                (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) -
            areaIntegratingFactor B.family s v *
              (-2 * Real.pi +
                (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)))
            ≤ ∫ _v in s..u, Mb * (ε / (K + 1)) := by
          refine intervalIntegral.integral_mono_on hst ?_ intervalIntegrable_const ?_
          · exact (hcontj.sub hcont).intervalIntegrable
          · intro v hv
            have hvab : v ∈ Icc a b := ⟨le_trans hs.1 hv.1, le_trans hv.2 hu.2⟩
            have h1 : areaIntegratingFactor B.family s v *
                ((curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v -
                  (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) ≤
                areaIntegratingFactor B.family s v * (ε / (K + 1)) := by
              refine mul_le_mul_of_nonneg_left ?_ (le_of_lt (Real.exp_pos _))
              have h := hjFg v hvab
              rw [abs_lt] at h
              linarith [h.2]
            have h2 : areaIntegratingFactor B.family s v * (ε / (K + 1)) ≤
                Mb * (ε / (K + 1)) :=
              mul_le_mul_of_nonneg_right (hφle v hvab) hε'.le
            have h3 : areaIntegratingFactor B.family s v *
                  (-2 * Real.pi +
                    (curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v) -
                areaIntegratingFactor B.family s v *
                  (-2 * Real.pi +
                    (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) =
                areaIntegratingFactor B.family s v *
                  ((curveOfLoopFamily (app j)).areaError B.family.metric (Icc a b) v -
                    (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v) := by
              ring
            linarith [h1, h2, h3.le, h3.ge]
        have hMbc : (∫ _v in s..u, Mb * (ε / (K + 1))) =
            (ε / (K + 1)) * (Mb * (u - s)) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]
          ring
        rw [hMbc] at hmono
        linarith [hmono]
      have hodej := hode j s hs u hu
      have hstep1 : areaIntegratingFactor B.family s u *
            loopFamilyLeastArea B.family.metric γ u ≤
          areaIntegratingFactor B.family s u *
              loopFamilyLeastArea B.family.metric (app j) u + Mb * (ε / (K + 1)) := by
        have h1 : areaIntegratingFactor B.family s u *
              loopFamilyLeastArea B.family.metric γ u ≤
            areaIntegratingFactor B.family s u *
              (loopFamilyLeastArea B.family.metric (app j) u + ε / (K + 1)) :=
          mul_le_mul_of_nonneg_left hAu (le_of_lt (Real.exp_pos _))
        have h2 : areaIntegratingFactor B.family s u *
              (loopFamilyLeastArea B.family.metric (app j) u + ε / (K + 1)) =
            areaIntegratingFactor B.family s u *
                loopFamilyLeastArea B.family.metric (app j) u +
              areaIntegratingFactor B.family s u * (ε / (K + 1)) := by ring
        have h3 : areaIntegratingFactor B.family s u * (ε / (K + 1)) ≤
            Mb * (ε / (K + 1)) :=
          mul_le_mul_of_nonneg_right (hφle u ⟨le_trans hs.1 hu.1, hu.2⟩) hε'.le
        linarith [h1, h2.le, h2.ge, h3]
      have hstep2 : areaIntegratingFactor B.family s u *
            loopFamilyLeastArea B.family.metric (app j) u ≤
          loopFamilyLeastArea B.family.metric γ s +
            (∫ v in s..u, areaIntegratingFactor B.family s v *
              (-2 * Real.pi +
                (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) +
            (ε / (K + 1)) * (Mb * (u - s)) + ε / (K + 1) := by
        linarith [hodej, hIntj, hAs]
      have hsum : Mb * (ε / (K + 1)) + (ε / (K + 1)) * (Mb * (u - s)) + ε / (K + 1) =
          (ε / (K + 1)) * K := by rw [hKdef]; ring
      have hcombine : areaIntegratingFactor B.family s u *
            loopFamilyLeastArea B.family.metric γ u ≤
          loopFamilyLeastArea B.family.metric γ s +
            (∫ v in s..u, areaIntegratingFactor B.family s v *
              (-2 * Real.pi +
                (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) +
            (Mb * (ε / (K + 1)) + (ε / (K + 1)) * (Mb * (u - s)) + ε / (K + 1)) := by
        linarith [hstep1, hstep2]
      rw [hsum] at hcombine
      have hKε' : (ε / (K + 1)) * K ≤ ε := by rw [mul_comm]; exact hKε
      exact hcombine.trans (add_le_add le_rfl hKε')
    simpa only [hexp u, hexp] using hgoal
  have hA : ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) := by
    rw [continuousOn_iff_continuous_domRestrict, continuous_iff_continuousAt]
    intro τ
    rw [Metric.continuousAt_iff]
    intro ε hε
    obtain ⟨j₀, hj₀⟩ := hAconv (ε / 3) (by linarith)
    have hcontj : ContinuousAt
        (fun t : Icc a b => loopFamilyLeastArea B.family.metric (app j₀) t) τ :=
      (continuousOn_iff_continuous_domRestrict.mp (hAj j₀)).continuousAt
    obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hcontj (ε / 3) (by linarith)
    refine ⟨δ, hδpos, fun t ht => ?_⟩
    have h1 := hδ ht
    have h2 := hj₀ j₀ le_rfl t t.2
    have h3 := hj₀ j₀ le_rfl τ τ.2
    rw [Real.dist_eq] at h1 ⊢
    simp only [Set.domRestrict_apply] at ⊢
    rw [abs_lt] at h1 h2 h3 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  exact rfs_csf_immersed_area_of_continuousOn_leastArea_of_window (I := I) (M := M) B γ
    hγ hi hA hwindow

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/ImmersedAreaFrontier.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Immersed.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry.Geometry.Curvature

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening

open Surgery.Topology

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [CompleteSpace E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

variable [hBoundary : I.Boundaryless] [hT2 : T2Space M]
    [hCompact : CompactSpace M] [hNonempty : Nonempty M]

variable [SigmaCompactSpace M]
variable {D : RealTimeInterval} {a b : ℝ}

include hBoundary hT2 hCompact hNonempty


theorem rfs_csf_immersed_area (B : RicciBackground (I := I) (M := M) D a b)
    (hdim : Module.finrank ℝ E = 3) (γ : ℝ → ContinuousFreeLoop M)
    (hγ : (curveOfLoopFamily γ).SmoothOn (I := I) (Icc a b))
    (hi : (curveOfLoopFamily γ).ImmersedOn (I := I) (Icc a b))
    (hctr : ∀ t ∈ Icc a b, IsContractibleLoop (γ t)) :
    ContinuousOn (loopFamilyLeastArea B.family.metric γ) (Icc a b) ∧
      (∀ s ∈ Icc a b, ∀ t ∈ Icc s b,
        areaIntegratingFactor B.family s t * loopFamilyLeastArea B.family.metric γ t ≤
          loopFamilyLeastArea B.family.metric γ s +
            ∫ v in s..t, areaIntegratingFactor B.family s v *
              (-2 * Real.pi + (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) v)) ∧
      (∀ t ∈ Ico a b, ∀ ε > 0, ∃ δ > 0, ∀ h ∈ Ioo (0 : ℝ) δ, t + h ≤ b →
        (loopFamilyLeastArea B.family.metric γ (t + h) -
            loopFamilyLeastArea B.family.metric γ t) / h ≤
          -2 * Real.pi - scalarMinimum B.family t * loopFamilyLeastArea B.family.metric γ t / 2 +
            (curveOfLoopFamily γ).areaError B.family.metric (Icc a b) t + ε) := by
  obtain ⟨N, ⟨e⟩⟩ := Width.smoothLoopEmbedding_exists (I := I) (Q := M)
  refine rfs_csf_immersed_area_of_embedded_area_of_generic_curves
    (I := I) (M := M) B hdim e γ hγ hi hctr ?_
    (rfs_csf_generic_curves (I := I) (M := M) B hdim e γ hγ hi)
  intro a' b' B' hdim' γ' hγ' hi' hctr' hemb'
  exact rfs_csf_embedded_area (I := I) (M := M)
    B' hdim' γ' hγ' hi' hctr' hemb'


end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/AreaEvolution/Immersed.lean ======
