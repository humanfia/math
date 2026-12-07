import Mathlib
import Submission.Obl.SphereFlow__metric_regularity

/-! # Pulling a metric back by a smooth local diffeomorphism -/

open Bundle Set
open scoped Manifold ContDiff

namespace Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H K : Type*} [TopologicalSpace H] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E H} {J : ModelWithCorners ℝ F K}
  {M N : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [TopologicalSpace N] [ChartedSpace K N]

noncomputable local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
noncomputable local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)
noncomputable local instance (x : M) : IsNormableSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (IsNormableSpace ℝ E)
noncomputable local instance (y : N) : NormedAddCommGroup (TangentSpace J y) :=
  inferInstanceAs (NormedAddCommGroup F)
noncomputable local instance (y : N) : NormedSpace ℝ (TangentSpace J y) :=
  inferInstanceAs (NormedSpace ℝ F)
noncomputable local instance (y : N) : IsNormableSpace ℝ (TangentSpace J y) :=
  inferInstanceAs (IsNormableSpace ℝ F)

/-- A family of linear equivalences pulls a tangent metric back to the source. -/
noncomputable def metricOfEquivalences
    (g : RiemannianMetric (TangentSpace I : M → Type _)) (p : N → M)
    (e : ∀ y : N, TangentSpace J y ≃L[ℝ] TangentSpace I (p y)) :
    RiemannianMetric (TangentSpace J : N → Type _) where
  inner y := (g.inner (p y)).bilinearComp (e y).toContinuousLinearMap
    (e y).toContinuousLinearMap
  symm y v w := g.symm (p y) (e y v) (e y w)
  pos y v hv := g.pos (p y) (e y v) ((e y).map_ne_zero_iff.mpr hv)
  continuousAt y := by
    change ContinuousAt (fun v => g.inner (p y) (e y v) (e y v)) 0
    exact (((g.inner (p y)).continuous.comp (e y).continuous).clm_apply
      (e y).continuous).continuousAt
  isVonNBounded y := by
    have h := (g.isVonNBounded (p y)).image (e y).symm.toContinuousLinearMap
    convert h using 1
    ext v
    change g.inner (p y) (e y v) (e y v) < 1 ↔
      ∃ w, g.inner (p y) w w < 1 ∧ (e y).symm w = v
    constructor
    · intro hv
      exact ⟨e y v, hv, (e y).symm_apply_apply v⟩
    · rintro ⟨w, hw, rfl⟩
      simpa using hw

/-- The pullback metric makes the derivative of a local diffeomorphism an isometry. -/
noncomputable def pullbackMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    {p : N → M} (hp : IsLocalDiffeomorph J I ∞ p) :
    RiemannianMetric (TangentSpace J : N → Type _) :=
  metricOfEquivalences g p (hp.mfderivToContinuousLinearEquiv (by simp))

theorem pullbackMetric_inner
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    {p : N → M} (hp : IsLocalDiffeomorph J I ∞ p) (y : N)
    (v w : TangentSpace J y) :
    (pullbackMetric g hp).inner y v w =
      g.inner (p y) (mfderiv J I p y v) (mfderiv J I p y w) := rfl

variable [FiniteDimensional ℝ F] [CompleteSpace F]
  [IsManifold I ∞ M] [IsManifold J ∞ N] [J.Boundaryless] [T2Space N] [CompactSpace N]

/-- Pulling back a smooth metric by a smooth local diffeomorphism gives a smooth metric. -/
theorem contMDiff_pullbackMetric
    (g : RiemannianMetric (TangentSpace I : M → Type _))
    (hg : ContMDiff I (I.prod (modelWithCornersSelf ℝ (E →L[ℝ] E →L[ℝ] ℝ))) ∞
      (fun x : M => TotalSpace.mk' (E →L[ℝ] E →L[ℝ] ℝ) x (g.inner x)))
    {p : N → M} (hp : IsLocalDiffeomorph J I ∞ p) :
    ContMDiff J (J.prod (modelWithCornersSelf ℝ (F →L[ℝ] F →L[ℝ] ℝ))) ∞
      (fun y : N => TotalSpace.mk' (F →L[ℝ] F →L[ℝ] ℝ) y ((pullbackMetric g hp).inner y)) := by
  apply Submission.SphereFlow.metric_regularity (pullbackMetric g hp)
  intro X Y hX hY y
  have hdp : ContMDiff J.tangent I.tangent ∞ (tangentMap J I p) :=
    hp.contMDiff.contMDiff_tangentMap (by simp)
  have hdX : ContMDiff J I.tangent ∞
      (fun y => TotalSpace.mk' E (p y) (mfderiv J I p y (X y))) := hdp.comp hX
  have hdY : ContMDiff J I.tangent ∞
      (fun y => TotalSpace.mk' E (p y) (mfderiv J I p y (Y y))) := hdp.comp hY
  have h := (hg.comp hp.contMDiff).clm_bundle_apply₂
    (F₃ := ℝ) (E₃ := Bundle.Trivial M ℝ) hdX hdY
  exact (contMDiffAt_totalSpace.mp (h y)).2

end Submission.Obl.SphereFlow__SurfaceCover__descend_uniform_decay
