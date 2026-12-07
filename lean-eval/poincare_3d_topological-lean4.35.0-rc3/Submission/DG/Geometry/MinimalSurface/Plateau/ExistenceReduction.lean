-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/MinimalSurface/Plateau/SmoothDiskAreaDensity.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/ExistenceReduction.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Measure.Area.SpanningCompetitors
import Submission.DG.Geometry.Measure.Area.ManifoldDensity
import Submission.DG.Geometry.MinimalSurface.Plateau.ConformalDisk
import Submission.DG.Geometry.MinimalSurface.Plateau.ConformalEnergy
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskLocality
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension
import Submission.DG.Geometry.MinimalSurface.Plateau.MorreyDisk

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/SmoothDiskAreaDensity.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap Filter MeasureTheory
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem diskMapPartial_const (q : M) (z v : ℂ) :
    diskMapPartial (E := E) (fun _ : ℂ => q) z v = 0 := by
  have h : mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (fun _ : ℂ => q) z =
      (0 : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) q) := mfderiv_const
  rw [diskMapPartial, h]
  exact zero_apply v

omit [FiniteDimensional ℝ E] in
theorem diskMapConformalAt_const (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M) (z : ℂ) :
    DiskMapConformalAt g (fun _ : ℂ => q) z := by
  have h := diskMapPartial_const (E := E) q z
  unfold DiskMapConformalAt
  rw [h (1 : ℂ), h Complex.I]
  exact ⟨by simp, by simp⟩

theorem diskMapCovariantPartial_const (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M)
    (z v w : ℂ) : diskMapCovariantPartial g (fun _ : ℂ => q) z v w = 0 := by
  rw [diskMapCovariantPartial]
  have h : (fun t : ℝ => diskMapPartial (E := E) (fun _ : ℂ => q) (z + t • v) w) =
      fun _ => 0 := by
    funext t
    exact diskMapPartial_const q (z + t • v) w
  rw [h]
  exact DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong.covDerivAlong_zero
    (I := 𝓘(ℝ, E)) g (fun _ : ℝ => q) 0

theorem diskMapTension_const (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M) (z : ℂ) :
    diskMapTension g (fun _ : ℂ => q) z = 0 := by
  rw [diskMapTension, diskMapCovariantPartial_const, diskMapCovariantPartial_const, add_zero]

omit [FiniteDimensional ℝ E] in
theorem diskMapEnergyDensity_const (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M) :
    diskMapEnergyDensity g (fun _ : ℂ => q) = fun _ => 0 := by
  funext z
  rw [diskMapEnergyDensity, diskMapPartial_const, diskMapPartial_const]
  simp

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem diskExtension_const (q : M) :
    diskExtension (ContinuousMap.const closedDisk q) = fun _ : ℂ => q := by
  funext z
  simp [diskExtension]

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem smoothDiskExtension_const (q : M) :
    SmoothDiskExtension (E := E) (ContinuousMap.const closedDisk q) (fun _ => q) :=
  ⟨fun _ => rfl, univ, isOpen_univ, subset_univ _, contMDiffOn_const⟩

omit [FiniteDimensional ℝ E] in
theorem diskWeakJordanTrace_const (q : M) :
    DiskWeakJordanTrace (ContinuousMap.const loopCircle q)
      (ContinuousMap.const closedDisk q) := by
  refine ⟨ContinuousMap.id loopCircle,
    ⟨fun t : ℝ => t, continuous_id, fun _ => rfl,
      Or.inl ⟨monotone_id, fun _ => rfl⟩⟩, ?_⟩
  ext θ
  simp [diskTrace]

theorem isMorreyDisk_const (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M) :
    IsMorreyDisk g (ContinuousMap.const loopCircle q) (ContinuousMap.const closedDisk q) := by
  have hde := diskExtension_const q
  have hzero : riemannianDiskArea g (ContinuousMap.const closedDisk q) = 0 :=
    riemannianDiskArea_const g q
  refine ⟨?_, ?_, ?_, ?_, diskWeakJordanTrace_const q, ?_, ?_⟩
  · change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞
      (diskExtension (ContinuousMap.const closedDisk q)) (Metric.ball (0 : ℂ) 1)
    rw [hde]
    exact contMDiffOn_const
  · rw [hde]
    exact fun z _ => diskMapConformalAt_const g q z
  · rw [hde]
    exact fun z _ => diskMapTension_const g q z
  · rw [hde, diskMapEnergyDensity_const]
    simp
  · intro v _ _
    rw [hzero]
    exact riemannianDiskArea_nonneg g v
  · intro v _ _
    rw [hzero]
    exact riemannianDiskArea_nonneg g v

def SmoothDisksAreAreaDenseAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) : Prop :=
  ∀ v : C(closedDisk, M), v ∈ spanningDiskCompetitors g γ →
    ∃ vj : ℕ → C(closedDisk, M),
      (∀ j, DiskSmoothUpToBoundary (E := E) (vj j) ∧ diskTrace (vj j) = γ) ∧
      Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g v))

def SmoothDisksAreAreaDenseForWeakTracesAt (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) : Prop :=
  ∀ (σ : C(loopCircle, loopCircle)), IsWeaklyMonotoneOnce σ →
    ∀ v ∈ spanningDiskCompetitors g (γ.comp σ),
      ∃ vj : ℕ → C(closedDisk, M),
        (∀ j, DiskSmoothUpToBoundary (E := E) (vj j) ∧ diskTrace (vj j) = γ) ∧
        Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g v))

omit [FiniteDimensional ℝ E] in
theorem smoothDisksAreAreaDenseAt_of_weakTraces
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (h : SmoothDisksAreAreaDenseForWeakTracesAt g γ) : SmoothDisksAreAreaDenseAt g γ := by
  intro v hv
  exact h (ContinuousMap.id loopCircle)
    ⟨fun t : ℝ => t, continuous_id, fun _ => rfl, Or.inl ⟨monotone_id, fun _ => rfl⟩⟩ v
    (by simpa only [ContinuousMap.comp_id] using hv)

omit [FiniteDimensional ℝ E] in
theorem smoothDisksAreAreaDenseAt_of_exists_smooth_spanning_disks_smooth_extension
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (h : ∀ v : C(closedDisk, M), v ∈ spanningDiskCompetitors g γ →
      ∃ (vj : ℕ → C(closedDisk, M)) (Uj : ℕ → ℂ → M),
        (∀ j, SmoothDiskExtension (E := E) (vj j) (Uj j) ∧ diskTrace (vj j) = γ) ∧
        Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g v))) :
    SmoothDisksAreAreaDenseAt g γ := by
  intro v hv
  obtain ⟨vj, _, hvj, ht⟩ := h v hv
  exact ⟨vj, fun j => ⟨(hvj j).1.smoothUpToBoundary, (hvj j).2⟩, ht⟩

theorem exists_smooth_spanning_disks_smooth_extension_tendsto_area_of_areaDenseAt
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (h : SmoothDisksAreAreaDenseAt g γ) :
    ∀ v : C(closedDisk, M), v ∈ spanningDiskCompetitors g γ →
      ∃ (vj : ℕ → C(closedDisk, M)) (Uj : ℕ → ℂ → M),
        (∀ j, SmoothDiskExtension (E := E) (vj j) (Uj j) ∧ diskTrace (vj j) = γ) ∧
        Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g v)) := by
  intro v hv
  obtain ⟨vj, hvj, ht⟩ := h v hv
  choose Uj hUj using fun j =>
    exists_smoothDiskExtension_of_diskSmoothUpToBoundary (E := E) (hvj j).1
  exact ⟨vj, Uj, fun j => ⟨hUj j, (hvj j).2⟩, ht⟩

theorem exists_smooth_spanning_disks_smooth_extension_tendsto_area_of_diskSmoothUpToBoundary
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {v : C(closedDisk, M)}
    (hv : v ∈ spanningDiskCompetitors g γ) (h : DiskSmoothUpToBoundary (E := E) v) :
    ∃ (vj : ℕ → C(closedDisk, M)) (Uj : ℕ → ℂ → M),
      (∀ j, SmoothDiskExtension (E := E) (vj j) (Uj j) ∧ diskTrace (vj j) = γ) ∧
      Tendsto (fun j => riemannianDiskArea g (vj j)) atTop (𝓝 (riemannianDiskArea g v)) := by
  obtain ⟨U, hU⟩ := exists_smoothDiskExtension_of_diskSmoothUpToBoundary (E := E) h
  exact ⟨fun _ => v, fun _ => U, fun _ => ⟨hU, hv.1⟩, tendsto_const_nhds⟩

omit [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ M] in
theorem diskSmoothUpToBoundary_of_subsingleton [Subsingleton M] (v : C(closedDisk, M)) :
    DiskSmoothUpToBoundary (E := E) v := by
  change ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, E) ∞ (diskExtension v)
    (Metric.closedBall (0 : ℂ) 1)
  have h : diskExtension v = fun _ : ℂ => v ⟨0, by simp⟩ := by
    funext z
    exact Subsingleton.elim _ _
  rw [h]
  exact contMDiffOn_const

omit [FiniteDimensional ℝ E] in
theorem smoothDisksAreAreaDenseAt_of_subsingleton (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) [Subsingleton M] : SmoothDisksAreAreaDenseAt g γ := by
  intro v hv
  exact ⟨fun _ => v,
    fun _ => ⟨diskSmoothUpToBoundary_of_subsingleton v, Subsingleton.elim _ _⟩,
    tendsto_const_nhds⟩

omit [FiniteDimensional ℝ E] in
theorem smoothDisksAreAreaDenseForWeakTracesAt_of_subsingleton
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M) [Subsingleton M] :
    SmoothDisksAreAreaDenseForWeakTracesAt g γ := by
  intro σ _ v _
  exact ⟨fun _ => v,
    fun _ => ⟨diskSmoothUpToBoundary_of_subsingleton v, Subsingleton.elim _ _⟩,
    tendsto_const_nhds⟩

theorem isMorreyDisk_of_conformalMinimizingDisk_of_areaDenseForWeakTraces
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {u : C(closedDisk, M)}
    {σ : C(loopCircle, loopCircle)} {U : ℂ → M}
    (hdensity : SmoothDisksAreAreaDenseForWeakTracesAt g γ)
    (h : IsConformalMinimizingDisk g γ u σ U) : IsMorreyDisk g γ u := by
  have hconformal : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z :=
    fun z hz => (diskMapConformalAt_congr_of_eventuallyEq g
      (SmoothDiskExtension.eventuallyEq_diskExtension h.extension hz)).mp
      (h.conformal z (Metric.ball_subset_closedBall hz))
  have hharmonic : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension u) z = 0 := by
    intro z hz
    have hval : (diskMapTension g (diskExtension u) z : E) = 0 := by
      rw [← diskMapTension_congr_of_eventuallyEq g
          (SmoothDiskExtension.eventuallyEq_diskExtension h.extension hz),
        h.harmonic z (Metric.ball_subset_closedBall hz)]
      rfl
    exact hval
  have hfinite : IntegrableOn (diskMapEnergyDensity g (diskExtension u))
      (Metric.closedBall (0 : ℂ) 1) := by
    obtain ⟨_, N, hN, hDN, hU⟩ := h.extension
    have hUint : IntegrableOn (riemannianAreaDensity g U) (Metric.closedBall (0 : ℂ) 1) :=
      integrableOn_riemannianAreaDensity_of_contMDiffOn g hN (hU.of_le (by norm_num))
        (isCompact_closedBall (0 : ℂ) 1) hDN
    have hcongr : (fun z => riemannianAreaDensity g U z) =ᵐ[volume.restrict
        (Metric.closedBall (0 : ℂ) 1)] fun z => riemannianAreaDensity g (diskExtension u) z := by
      filter_upwards [ae_disk_interior] with z hz
      exact riemannianAreaDensity_congr g (SmoothDiskExtension.eventuallyEq_diskExtension
        h.extension hz)
    exact (diskArea_integrable_iff_energy_of_conformal g u hconformal).1 (hUint.congr_fun_ae hcongr)
  refine ⟨h.extension.smoothUpToBoundary.interior, hconformal, hharmonic, hfinite,
    h.weakJordanTrace, ?_, h.minimizesSmooth⟩
  intro v hv hLip
  obtain ⟨σv, hσv, htrv⟩ := hv
  obtain ⟨vj, hvj, ht⟩ := hdensity σv hσv v ⟨htrv, hLip⟩
  exact ge_of_tendsto ht
    (Eventually.of_forall fun j => h.minimizesSmooth (vj j) (hvj j).1 (hvj j).2)

theorem exists_isMorreyDisk_of_exists_conformalMinimizingDisk_of_areaDenseForWeakTraces
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M}
    (hdensity : SmoothDisksAreAreaDenseForWeakTracesAt g γ)
    (h : ∃ (u : C(closedDisk, M)) (σ : C(loopCircle, loopCircle)) (U : ℂ → M),
      IsConformalMinimizingDisk g γ u σ U) :
    ∃ u : C(closedDisk, M), IsMorreyDisk g γ u := by
  obtain ⟨u, σ, U, hconf⟩ := h
  exact ⟨u, isMorreyDisk_of_conformalMinimizingDisk_of_areaDenseForWeakTraces g hdensity hconf⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/SmoothDiskAreaDensity.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/ExistenceReduction.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap MeasureTheory Filter
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def HasMinimalConformalSpanningDisk (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (γ : freeLoop M) : Prop :=
  ∃ u : C(closedDisk, M),
    DiskSmoothInterior (E := E) u ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension u) z = 0) ∧
      IntegrableOn (diskMapEnergyDensity g (diskExtension u)) (Metric.closedBall (0 : ℂ) 1) ∧
      DiskWeakJordanTrace γ u ∧
      ∀ v : C(closedDisk, M), DiskSmoothUpToBoundary (E := E) v → diskTrace v = γ →
        riemannianDiskArea g u ≤ riemannianDiskArea g v

theorem HasMinimalConformalSpanningDisk.of_isMorreyDisk
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M} {u : C(closedDisk, M)}
    (h : IsMorreyDisk g γ u) : HasMinimalConformalSpanningDisk g γ :=
  ⟨u, h.smoothInterior, h.conformal, h.harmonic, h.finiteEnergy, h.trace, h.minimizesSmooth⟩

theorem exists_isMorreyDisk_of_hasMinimalConformalSpanningDisk_of_areaDenseForWeakTraces
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    (h : HasMinimalConformalSpanningDisk g γ)
    (hdensity : SmoothDisksAreAreaDenseForWeakTracesAt g γ) :
    ∃ u : C(closedDisk, M), IsMorreyDisk g γ u := by
  obtain ⟨u, hsmooth, hconformal, hharmonic, hfinite, htrace, hmin⟩ := h
  refine ⟨u, hsmooth, hconformal, hharmonic, hfinite, htrace, ?_, hmin⟩
  intro v hv hLip
  obtain ⟨σ, hσ, htr⟩ := hv
  obtain ⟨vj, hvj, ht⟩ := hdensity σ hσ v ⟨htr, hLip⟩
  exact ge_of_tendsto ht
    (Eventually.of_forall fun j => hmin (vj j) (hvj j).1 (hvj j).2)

theorem exists_morrey_disk_of_minimalConformalSpanningDisk_of_areaDenseForWeakTraces
    {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    (h : HasMinimalConformalSpanningDisk g γ)
    (hdensity : SmoothDisksAreAreaDenseForWeakTracesAt g γ) :
    ∃ u : C(closedDisk, M), IsMorreyDisk g γ u :=
  exists_isMorreyDisk_of_hasMinimalConformalSpanningDisk_of_areaDenseForWeakTraces h hdensity

theorem hasMinimalConformalSpanningDisk_const (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (q : M) :
    HasMinimalConformalSpanningDisk g (ContinuousMap.const loopCircle q) :=
  HasMinimalConformalSpanningDisk.of_isMorreyDisk (isMorreyDisk_const g q)

theorem exists_isMorreyDisk_const_of_subsingleton (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    [Subsingleton M] (q : M) :
    ∃ u : C(closedDisk, M), IsMorreyDisk g (ContinuousMap.const loopCircle q) u :=
  exists_isMorreyDisk_of_hasMinimalConformalSpanningDisk_of_areaDenseForWeakTraces
    (hasMinimalConformalSpanningDisk_const g q)
    (smoothDisksAreAreaDenseForWeakTracesAt_of_subsingleton g _)

private theorem surjective_of_continuous_of_add_one (ψ : ℝ → ℝ) (hcont : Continuous ψ)
    (hper : ∀ t, ψ (t + 1) = ψ t + 1) : Function.Surjective ψ := by
  have hstep : ∀ n : ℕ, ∀ t : ℝ, ψ (t + n) = ψ t + n := by
    intro n
    induction n with
    | zero => intro t; simp
    | succ n ih =>
      intro t
      rw [show (((n + 1 : ℕ)) : ℝ) = (n : ℝ) + 1 by push_cast; ring]
      rw [← add_assoc, hper, ih]
      ring
  have hint : ∀ n : ℤ, ψ (n : ℝ) = ψ 0 + n := by
    intro n
    cases n with
    | ofNat m => simpa using hstep m 0
    | negSucc m =>
      have hcast : ((Int.negSucc m : ℤ) : ℝ) = -((m : ℝ) + 1) := by push_cast; ring
      have hcast' : (((m + 1 : ℕ)) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
      have hstepm := hstep (m + 1) (-((m : ℝ) + 1))
      have h0 : -((m : ℝ) + 1) + (((m + 1 : ℕ)) : ℝ) = 0 := by push_cast; ring
      rw [h0, hcast'] at hstepm
      rw [hcast]
      linarith
  intro y
  have hmem : ∃ n : ℤ, ψ 0 + (n : ℝ) ≤ y ∧ y ≤ ψ 0 + (n : ℝ) + 1 := by
    refine ⟨⌊y - ψ 0⌋, ?_, ?_⟩
    · have := Int.floor_le (y - ψ 0); linarith
    · have := Int.lt_floor_add_one (y - ψ 0); linarith
  obtain ⟨n, hn1, hn2⟩ := hmem
  have hb1 : ψ (n : ℝ) ≤ y := by rw [hint n]; exact hn1
  have hb2 : y ≤ ψ ((n : ℝ) + 1) := by rw [hper, hint n]; exact hn2
  obtain ⟨s, -, hs⟩ := (intermediate_value_Icc (by linarith : (n : ℝ) ≤ (n : ℝ) + 1)
    hcont.continuousOn) ⟨hb1, hb2⟩
  exact ⟨s, hs⟩

theorem IsWeaklyMonotoneOnce.surjective {σ : C(loopCircle, loopCircle)}
    (hσ : IsWeaklyMonotoneOnce σ) : Function.Surjective σ := by
  obtain ⟨ψ, hψc, hψl, hinc⟩ := hσ
  have hsurjψ : Function.Surjective ψ := by
    rcases hinc with ⟨-, hper⟩ | ⟨-, hper⟩
    · exact surjective_of_continuous_of_add_one ψ hψc hper
    · have hsurjm : Function.Surjective (fun t : ℝ => ψ (-t)) :=
        surjective_of_continuous_of_add_one (fun t : ℝ => ψ (-t))
          (hψc.comp continuous_neg) (fun t => by
            have h1 : ψ ((-t - 1) + 1) = ψ (-t - 1) - 1 := hper (-t - 1)
            have h2 : (-t - 1) + 1 = -t := by ring
            rw [h2] at h1
            have h3 : -(t + 1) = -t - 1 := by ring
            rw [h3]
            linarith)
      intro y
      obtain ⟨s, hs⟩ := hsurjm y
      exact ⟨-s, by simpa using hs⟩
  intro y
  obtain ⟨t, ht⟩ : ∃ t : ℝ, (t : loopCircle) = y := Quotient.exists_rep y
  obtain ⟨s, hs⟩ := hsurjψ t
  exact ⟨(s : loopCircle), by rw [← hψl s, hs]; exact ht⟩

theorem isMorreyDisk_const_iff {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {γ : freeLoop M}
    {q : M} :
    IsMorreyDisk g γ (ContinuousMap.const closedDisk q) ↔
      γ = ContinuousMap.const loopCircle q := by
  constructor
  · intro h
    obtain ⟨σ, hσ, htr⟩ := h.trace
    have hconst : ∀ y : loopCircle, γ y = q := by
      intro y
      obtain ⟨s, hs⟩ := hσ.surjective y
      have h1 : γ (σ s) = q := by
        have h2 := congrArg (fun f : freeLoop M => f s) htr
        simpa only [diskTrace, ContinuousMap.comp_apply, ContinuousMap.const_apply] using h2.symm
      rw [← hs]
      exact h1
    exact ContinuousMap.ext hconst
  · intro h
    rw [h]
    exact isMorreyDisk_const g q

theorem not_isMorreyDisk_const_of_isSmoothEmbeddedLoop {g : SmoothRiemannianMetric 𝓘(ℝ, E) M}
    {γ : freeLoop M} (hγ : IsSmoothEmbeddedLoop (E := E) γ) (q : M) :
    ¬ IsMorreyDisk g γ (ContinuousMap.const closedDisk q) := by
  intro h
  have hc : γ = ContinuousMap.const loopCircle q := isMorreyDisk_const_iff.mp h
  have hfun : (fun t : ℝ => γ (t : loopCircle)) = fun _ => q := by
    rw [hc]
    rfl
  have hzero : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ (t : loopCircle)) 0 1 =
      0 := by
    rw [hfun]
    have h0 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun _ : ℝ => q) (0 : ℝ) =
        (0 : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E) q) := mfderiv_const
    rw [h0]
    rfl
  exact hγ.immersed 0 hzero

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/ExistenceReduction.lean ======
