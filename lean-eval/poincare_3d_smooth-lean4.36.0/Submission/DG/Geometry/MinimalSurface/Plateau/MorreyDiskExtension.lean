-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskReflectionCovariant.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/MorreyDiskExtension.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskReflectionDifferential
import Submission.DG.Geometry.MinimalSurface.Plateau.ConformalDisk
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskLocality
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskTensionSmoothness
import Submission.DG.Geometry.Measure.Area.Reparametrization

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskReflectionCovariant.lean ======
section




noncomputable section

open Bundle Manifold DifferentialGeometry Function
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open scoped Bundle Manifold ContDiff Topology ComplexConjugate

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]


theorem diskMapCovariantPartial_comp_conj_one (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) :
    diskMapCovariantPartial g (U ∘ conj) z 1 1 =
      diskMapCovariantPartial g U (conj z) 1 1 := by
  have hc (t : ℝ) : conj (z + t • (1 : ℂ)) = conj z + t • (1 : ℂ) := by
    simp [Complex.real_smul]
  unfold diskMapCovariantPartial
  simp only [Function.comp_apply, diskMapPartial_comp_conj_one]
  congr 1 <;> funext t
  · exact congrArg U (hc t)
  · exact congrArg (fun w : ℂ => (diskMapPartial U w 1 : E)) (hc t)




theorem diskMapCovariantPartial_comp_conj_I (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) :
    diskMapCovariantPartial g (U ∘ conj) z Complex.I Complex.I =
      diskMapCovariantPartial g U (conj z) Complex.I Complex.I := by
  let γ : ℝ → M := fun t => U (conj z + t • Complex.I)
  let V : ∀ t, TangentSpace 𝓘(ℝ, E) (γ t) :=
    fun t => diskMapPartial U (conj z + t • Complex.I) Complex.I
  have he : diskMapCovariantPartial g (U ∘ conj) z Complex.I Complex.I =
      covDerivAlong g (fun t => γ ((-1) * t)) (fun t => (-1 : ℝ) • V ((-1) * t)) 0 := by
    unfold diskMapCovariantPartial
    simp only [Function.comp_apply, diskMapPartial_comp_conj_I]
    have hc (t : ℝ) : conj (z + t • Complex.I) = conj z + ((-1 : ℝ) * t) • Complex.I := by
      simp [Complex.real_smul]
    congr 1 <;> funext t
    · exact congrArg U (hc t)
    · change -diskMapPartial U (conj (z + t • Complex.I)) Complex.I =
        (-1 : ℝ) • diskMapPartial U (conj z + ((-1 : ℝ) * t) • Complex.I) Complex.I
      rw [neg_one_smul]
      exact congrArg (fun w : ℂ => -(diskMapPartial U w Complex.I : E)) (hc t)
  rw [he, covDerivAlong_smul, covDeriv_comp_mul]
  simp only [neg_smul, one_smul, neg_neg]
  change (covDerivAlong g γ V ((-1 : ℝ) * 0) : E) = covDerivAlong g γ V 0
  exact congrArg (fun t : ℝ => (covDerivAlong g γ V t : E)) (mul_zero (-1 : ℝ))



theorem diskMapTension_comp_conj (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (U : ℂ → M) (z : ℂ) :
    diskMapTension g (U ∘ conj) z = diskMapTension g U (conj z) := by
  unfold diskMapTension
  rw [diskMapCovariantPartial_comp_conj_one, diskMapCovariantPartial_comp_conj_I]

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskReflectionCovariant.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/MorreyDiskExtension.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap Filter MeasureTheory
open DifferentialGeometry.Topology DifferentialGeometry.Analysis
open scoped Bundle Manifold ContDiff Topology ComplexConjugate NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

omit [T3Space M] in
theorem IsMorreyDisk.conformal_of_extension {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u) {U : ℂ → M}
    (hext : SmoothDiskExtension (E := E) u U) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g U z :=
  fun z hz =>
    (diskMapConformalAt_congr_of_eventuallyEq g (hext.eventuallyEq_diskExtension hz)).mpr
      (hu.conformal z hz)

omit [T3Space M] in
theorem IsMorreyDisk.tension_eq_zero_of_extension {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u) {U : ℂ → M}
    (hext : SmoothDiskExtension (E := E) u U) :
    ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g U z = 0 := by
  intro z hz
  have hval : (diskMapTension g U z : E) = 0 := by
    rw [diskMapTension_congr_of_eventuallyEq g (hext.eventuallyEq_diskExtension hz),
      hu.harmonic z hz]
    rfl
  exact hval

omit [T3Space M] in
theorem IsMorreyDisk.conformal_of_extension_closedBall {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u) {U : ℂ → M}
    (hext : SmoothDiskExtension (E := E) u U) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt g U z := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := hext
  exact diskMapConformalAt_of_ball g hN hU hDN
    (hu.conformal_of_extension ⟨heq, N, hN, hDN, hU⟩)

omit [T3Space M] in
theorem IsMorreyDisk.tension_eq_zero_of_extension_closedBall {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u) {U : ℂ → M}
    (hext : SmoothDiskExtension (E := E) u U) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, diskMapTension g U z = 0 := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := hext
  exact diskMapTension_eq_zero_of_ball g hN hU hDN
    (hu.tension_eq_zero_of_extension ⟨heq, N, hN, hDN, hU⟩)

omit [T3Space M] in
theorem IsMorreyDisk.conformal_comp_diskReflection {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u) {U : ℂ → M}
    (hext : SmoothDiskExtension (E := E) u U) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, DiskMapConformalAt g (U ∘ conj) z :=
  fun z hz => (hu.conformal_of_extension_closedBall hext (conj z) (by
    simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using hz)).comp_conj g

omit [T3Space M] in
theorem IsMorreyDisk.tension_eq_zero_comp_diskReflection {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} {u : C(closedDisk, M)} (hu : IsMorreyDisk g γ u) {U : ℂ → M}
    (hext : SmoothDiskExtension (E := E) u U) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) 1, diskMapTension g (U ∘ conj) z = 0 :=
  fun z hz => by
    rw [diskMapTension_comp_conj g U z]
    exact hu.tension_eq_zero_of_extension_closedBall hext (conj z) (by
      simpa only [Metric.mem_closedBall, dist_zero_right, Complex.norm_conj] using hz)

omit [FiniteDimensional ℝ E] [T3Space M] in
theorem riemannianDiskArea_diskReflection_of_extension (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {u : C(closedDisk, M)} {U : ℂ → M} (hext : SmoothDiskExtension (E := E) u U) :
    riemannianDiskArea g (u.comp ⟨diskReflection, diskReflection.continuous⟩) =
      riemannianDiskArea g u := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := hext
  have hconj := riemannianArea_comp_conj_of_contMDiffOn g hN hDN hU
  obtain ⟨heq', _⟩ :=
    SmoothDiskExtension.comp_diskReflection (⟨heq, N, hN, hDN, hU⟩ : SmoothDiskExtension (E := E) u U)
  rw [riemannianDiskArea_eq_of_extension g _ (U ∘ conj) heq',
    riemannianDiskArea_eq_of_extension g u U heq, hconj]

omit [T3Space M] in
theorem exists_conformal_minimizing_disk_of_smooth_positive_trace
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) (hext : ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U)
    (σ : C(loopCircle, loopCircle)) (hσ : IsSmoothPositiveCircleMap σ)
    (htr : diskTrace u = γ.comp σ ∨
      diskTrace (u.comp ⟨diskReflection, diskReflection.continuous⟩) = γ.comp σ) :
    ∃ (v : C(closedDisk, M)) (σ' : C(loopCircle, loopCircle)) (U : ℂ → M),
      (v = u ∨ v = u.comp ⟨diskReflection, diskReflection.continuous⟩) ∧
      riemannianDiskArea g v = riemannianDiskArea g u ∧
      IsConformalMinimizingDisk g γ v σ' U := by
  obtain ⟨U, hextU⟩ := hext
  rcases htr with htr | htr
  · refine ⟨u, σ, U, Or.inl rfl, rfl, ?_⟩
    exact ⟨hextU, hσ, htr, hu.conformal_of_extension_closedBall hextU,
      hu.tension_eq_zero_of_extension_closedBall hextU, hu.minimizesSmooth⟩
  · refine ⟨u.comp ⟨diskReflection, diskReflection.continuous⟩, σ, U ∘ conj, Or.inr rfl, ?_, ?_⟩
    · exact riemannianDiskArea_diskReflection_of_extension g hextU
    · exact ⟨SmoothDiskExtension.comp_diskReflection hextU, hσ, htr,
        hu.conformal_comp_diskReflection hextU, hu.tension_eq_zero_comp_diskReflection hextU,
        fun w hw hwtr => (riemannianDiskArea_diskReflection_of_extension g hextU).trans_le
          (hu.minimizesSmooth w hw hwtr)⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/MorreyDiskExtension.lean ======
