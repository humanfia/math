-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ShrinkingCylinderGauge.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ShrinkingCylinderIsometries.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Curvature.LocalPullbackRicci
import Submission.DG.Geometry.Flow.RicciFlow.Perelman.StandardSolution.ShrinkingCylinder
import Submission.DG.Geometry.Curvature.RicciRestriction
import Submission.DG.Geometry.Metric.CylinderRotation
import Submission.DG.Geometry.Metric.RoundCylinder
import Submission.DG.Geometry.Neck.BufferedRotation
import Submission.DG.Geometry.Neck.Orientation

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ShrinkingCylinderGauge.lean ======
section


set_option autoImplicit false
noncomputable section
open Set TopologicalSpace Manifold DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.CheegerGromovCompactness
open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow

open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Curvature

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fact (Module.finrank ℝ E = 2 + 1)]

private local instance : FiniteDimensional ℝ E :=
  FiniteDimensional.of_fact_finrank_eq_succ 2

private theorem shrinkingCylinderMetric_affine_eval {t : ℝ} (ht : t < 1)
    (x : Metric.sphere (0 : E) 1 × ℝ)
    (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
    (shrinkingCylinderMetric (E := E) t).inner x v w =
      (shrinkingCylinderMetric (E := E) 0).inner x v w -
        (2 * t) * ricciTensor (shrinkingCylinderMetric (E := E) 0) x v w := by
  have h := congrFun (shrinkingCylinderMetric_affine (E := E) ht) x
  exact congrArg (fun b => b v w) h

theorem localPullMetric_shrinkingCylinderMetric_of_initial
    (U V : Opens (Metric.sphere (0 : E) 1 × ℝ)) (f : U → V)
    (hf : IsLocalDiffeomorph ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) ∞ f)
    (hzero : localPullMetric ((shrinkingCylinderMetric (E := E) 0).restrictOpen V) f hf =
      (shrinkingCylinderMetric (E := E) 0).restrictOpen U)
    {t : ℝ} (ht : t < 1) :
    localPullMetric ((shrinkingCylinderMetric (E := E) t).restrictOpen V) f hf =
      (shrinkingCylinderMetric (E := E) t).restrictOpen U := by
  let : SigmaCompactSpace U := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen ((𝓡 2).prod 𝓘(ℝ)) U.isOpen)
  let : SigmaCompactSpace V := isSigmaCompact_iff_sigmaCompactSpace.mp
    (isSigmaCompact_of_isOpen ((𝓡 2).prod 𝓘(ℝ)) V.isOpen)
  have hric (x : U) (v w : TangentSpace ((𝓡 2).prod 𝓘(ℝ)) x) :
      ricciTensor (shrinkingCylinderMetric (E := E) 0)
          (f x : Metric.sphere (0 : E) 1 × ℝ)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f x v)
          (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f x w) =
        ricciTensor (shrinkingCylinderMetric (E := E) 0)
          (x : Metric.sphere (0 : E) 1 × ℝ) v w := by
    have h := ricciTensor_localPullMetric
      ((shrinkingCylinderMetric (E := E) 0).restrictOpen V) f hf x v w
    rw [hzero, DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen, DifferentialGeometry.Geometry.Curvature.ricciTensor_restrictOpen] at h
    simpa only [mfderiv_subtype_val_apply] using h.symm
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hz := congrArg
    (fun g : SmoothRiemannianMetric ((𝓡 2).prod 𝓘(ℝ)) U => g.inner x v w) hzero
  rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner] at hz
  have ha := shrinkingCylinderMetric_affine_eval ht
    (f x : Metric.sphere (0 : E) 1 × ℝ)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f x v)
    (mfderiv ((𝓡 2).prod 𝓘(ℝ)) ((𝓡 2).prod 𝓘(ℝ)) f x w)
  have hb := shrinkingCylinderMetric_affine_eval ht
    (x : Metric.sphere (0 : E) 1 × ℝ) v w
  have hc := congrArg₂ (fun a b : ℝ => a - (2 * t) * b) hz (hric x v w)
  rw [localPullMetric_inner, SmoothRiemannianMetric.restrictOpen_inner,
    SmoothRiemannianMetric.restrictOpen_inner]
  exact ha.trans (hc.trans hb.symm)

theorem pullback_shrinkingCylinderMetric_of_initial
    (U V : Opens (Metric.sphere (0 : E) 1 × ℝ))
    (Φ : U ≃ₘ⟮(𝓡 2).prod 𝓘(ℝ), (𝓡 2).prod 𝓘(ℝ)⟯ V)
    (hzero : Diffeomorph.pullbackMetric
      ((shrinkingCylinderMetric (E := E) 0).restrictOpen V) Φ =
        (shrinkingCylinderMetric (E := E) 0).restrictOpen U)
    {t : ℝ} (ht : t < 1) :
    Diffeomorph.pullbackMetric ((shrinkingCylinderMetric (E := E) t).restrictOpen V) Φ =
      (shrinkingCylinderMetric (E := E) t).restrictOpen U := by
  have hlocal (s : ℝ) :
      localPullMetric ((shrinkingCylinderMetric (E := E) s).restrictOpen V)
          Φ Φ.isLocalDiffeomorph =
        Diffeomorph.pullbackMetric ((shrinkingCylinderMetric (E := E) s).restrictOpen V) Φ := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rw [localPullMetric_inner, Diffeomorph.pullbackMetric_inner]
  have h := localPullMetric_shrinkingCylinderMetric_of_initial U V Φ
    Φ.isLocalDiffeomorph ((hlocal 0).trans hzero) ht
  rw [hlocal t] at h
  exact h

theorem pullback_shrinkingCylinderMetric_roundCylinderRestrict
    (e : E ≃ₗᵢ[ℝ] E) (a : ℝ) (U : Opens (Metric.sphere (0 : E) 1 × ℝ))
    {t : ℝ} (ht : t < 1) :
    Diffeomorph.pullbackMetric
      ((shrinkingCylinderMetric (E := E) t).restrictOpen
        (roundCylinderImage (n := 2) e a U))
      (roundCylinderRestrict (n := 2) e a U) =
        (shrinkingCylinderMetric (E := E) t).restrictOpen U := by
  apply pullback_shrinkingCylinderMetric_of_initial U
    (roundCylinderImage (n := 2) e a U) (roundCylinderRestrict (n := 2) e a U) _ ht
  simpa only [shrinkingCylinderMetric_zero] using
    pullback_roundCylinderMetric_roundCylinderRestrict (n := 2) e a U

end DifferentialGeometry.PDE.RicciFlow

end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Perelman/StandardSolution/ShrinkingCylinderGauge.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ShrinkingCylinderIsometries.lean ======
section


set_option autoImplicit false

noncomputable section

open scoped Manifold ContDiff

namespace DifferentialGeometry.PDE.RicciFlow.Surgery.Topology

open DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Neck

private instance : Fact (Module.finrank ℝ ThreeSpace = 2 + 1) := ⟨by simp⟩
private instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (2 + 1))) = 2 + 1) :=
  ⟨by simp⟩

theorem shrinkingCylinderMetric_eq_flow (t : Set.Iio (1 : ℝ)) :
    shrinkingCylinderMetric t =
      DifferentialGeometry.PDE.RicciFlow.shrinkingCylinderMetric (E := ThreeSpace) t.val := by
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  have hs := (Classical.choose_spec (exists_unique_shrinkingCylinderMetric t)).1 x v w
  have hf := DifferentialGeometry.PDE.RicciFlow.shrinkingCylinderMetric_inner t.property x v w
  apply hs.trans
  apply Eq.trans _ hf.symm
  unfold shrinkingCylinderInner
  have hfst (u : TangentSpace NeckCylinderModel x) :
      mfderiv NeckCylinderModel ThreeModel (fun p : NeckCylinder => p.1.1) x u =
        dIncl x.1 u.1 := by
    rw [show (fun p : NeckCylinder => (p.1.1 : ThreeSpace)) =
      ((↑) : Sphere 2 → ThreeSpace) ∘ Prod.fst from rfl]
    rw [mfderiv_comp x
      ((contMDiff_coe_sphere (E := ThreeSpace) (n := 2) (m := ∞)).mdifferentiableAt
        (by simp)) mdifferentiableAt_fst, mfderiv_fst]
    rfl
  rw [hfst v, hfst w, mfderiv_snd]
  rfl

theorem pullback_shrinkingCylinderMetric_bufferedCylinderRotation
    (δ : ℝ) (e : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace) (t : Set.Iio (1 : ℝ)) :
    Diffeomorph.pullbackMetric ((shrinkingCylinderMetric t).restrictOpen (bufferedCylinder δ))
      (bufferedCylinderRotation δ e) =
        (shrinkingCylinderMetric t).restrictOpen (bufferedCylinder δ) := by
  rw [shrinkingCylinderMetric_eq_flow]
  apply DifferentialGeometry.PDE.RicciFlow.pullback_shrinkingCylinderMetric_of_initial
    (bufferedCylinder δ) (bufferedCylinder δ) (bufferedCylinderRotation δ e) _ t.property
  simpa only [DifferentialGeometry.PDE.RicciFlow.shrinkingCylinderMetric_zero,
    referenceMetric] using
    pullback_referenceMetric_bufferedCylinderRotation δ e

theorem pullbackMetricCross_shrinkingCylinderMetric_bufferedCylinderRotation
    (δ : ℝ) (e : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace) (t : Set.Iio (1 : ℝ)) :
    Diffeomorph.pullbackMetricCross
      ((shrinkingCylinderMetric t).restrictOpen (bufferedCylinder δ))
      (bufferedCylinderRotation δ e) =
        (shrinkingCylinderMetric t).restrictOpen (bufferedCylinder δ) := by
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  exact pullback_shrinkingCylinderMetric_bufferedCylinderRotation δ e t

theorem image_bufferedCylinderRotation_neckClosedTest
    (δ : ℝ) (e : ThreeSpace ≃ₗᵢ[ℝ] ThreeSpace) :
    bufferedCylinderRotation δ e '' neckClosedTest δ = neckClosedTest δ :=
  image_bufferedCylinderRotation_controlledCylinder δ e

theorem pullback_shrinkingCylinderMetric_bufferedCylinderOrientation
    (δ σ : ℝ) (hσ : σ ^ 2 = 1) (t : Set.Iio (1 : ℝ)) :
    Diffeomorph.pullbackMetric ((shrinkingCylinderMetric t).restrictOpen (bufferedCylinder δ))
      (bufferedCylinderOrientation δ σ hσ) =
        (shrinkingCylinderMetric t).restrictOpen (bufferedCylinder δ) := by
  rw [shrinkingCylinderMetric_eq_flow]
  apply DifferentialGeometry.PDE.RicciFlow.pullback_shrinkingCylinderMetric_of_initial
    (bufferedCylinder δ) (bufferedCylinder δ) (bufferedCylinderOrientation δ σ hσ) _ t.property
  simpa only [DifferentialGeometry.PDE.RicciFlow.shrinkingCylinderMetric_zero,
    referenceMetric] using
    pullback_referenceMetric_bufferedCylinderOrientation δ σ hσ

theorem pullbackMetricCross_shrinkingCylinderMetric_bufferedCylinderOrientation
    (δ σ : ℝ) (hσ : σ ^ 2 = 1) (t : Set.Iio (1 : ℝ)) :
    Diffeomorph.pullbackMetricCross
      ((shrinkingCylinderMetric t).restrictOpen (bufferedCylinder δ))
      (bufferedCylinderOrientation δ σ hσ) =
        (shrinkingCylinderMetric t).restrictOpen (bufferedCylinder δ) := by
  rw [Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  exact pullback_shrinkingCylinderMetric_bufferedCylinderOrientation δ σ hσ t

theorem image_bufferedCylinderOrientation_neckClosedTest
    (δ σ : ℝ) (hσ : σ ^ 2 = 1) :
    bufferedCylinderOrientation δ σ hσ '' neckClosedTest δ = neckClosedTest δ :=
  image_bufferedCylinderOrientation_controlledCylinder δ σ hσ

end DifferentialGeometry.PDE.RicciFlow.Surgery.Topology
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Surgery/Topology/ShrinkingCylinderIsometries.lean ======
