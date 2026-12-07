-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskSmoothLipschitz.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/MorreyDiskCriterion.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/MinimizingSequence.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Geometry.Manifold.Riemannian.PathELength
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskDifferential
import Submission.DG.Geometry.Metric.QuadraticBounds.Unit
import Submission.DG.Geometry.Metric.Coordinates.InnerExpansion
import Submission.DG.Geometry.Metric.Distance.Basic
import Submission.DG.Geometry.MinimalSurface.Plateau.MorreyDisk
import Mathlib.Topology.Order.IsLUB
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.Lipschitz

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskSmoothLipschitz.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap MeasureTheory
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

private theorem diskClosedBall_uniqueMDiffWithinAt (z : closedDisk) :
    UniqueMDiffWithinAt 𝓘(ℝ, ℂ) (Metric.closedBall (0 : ℂ) 1) (z : ℂ) := by
  rw [uniqueMDiffWithinAt_iff_uniqueDiffWithinAt]
  exact uniqueDiffOn_convex (convex_closedBall (0 : ℂ) 1) ⟨0, by
    rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact Metric.mem_ball_self (by norm_num)⟩ z z.property

omit [FiniteDimensional ℝ E] in
private theorem continuous_tangentMetricSpeed (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) :
    Continuous (fun v : TangentBundle 𝓘(ℝ, E) M =>
      Real.sqrt (g.inner v.proj v.2 v.2)) :=
  (DifferentialGeometry.metricQuad_cont (I := 𝓘(ℝ, E)) g).sqrt

omit [FiniteDimensional ℝ E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem edist_le_of_within_speed_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (gamma : ℝ → M)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 gamma (Icc (0 : ℝ) 1))
    (V : ℝ)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (g.inner (gamma t)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma (Icc (0 : ℝ) 1) t (1 : ℝ))
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma (Icc (0 : ℝ) 1) t (1 : ℝ))) ≤ V) :
    riemannianEDistOf g (gamma 0) (gamma 1) ≤ ENNReal.ofReal V := by
  let : RiemannianBundle (TangentSpace 𝓘(ℝ, E) : M → Type _) := ⟨g.toRiemannianMetric⟩
  unfold riemannianEDistOf
  have hp := Manifold.riemannianEDist_le_pathELength (I := 𝓘(ℝ, E)) hgamma rfl rfl zero_le_one
  apply hp.trans
  calc
    pathELength 𝓘(ℝ, E) gamma 0 1 = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
        (Real.sqrt (g.inner (gamma t)
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma (Icc (0 : ℝ) 1) t 1)
          (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma (Icc (0 : ℝ) 1) t 1))) := by
      rw [pathELength_eq_lintegral_mfderivWithin_Icc]
      apply lintegral_congr
      intro t
      rw [← ofReal_norm, norm_eq_sqrt_real_inner]
      congr 2
    _ ≤ ∫⁻ _t in Icc (0 : ℝ) 1, ENNReal.ofReal V :=
      setLIntegral_mono' measurableSet_Icc (fun t ht => ENNReal.ofReal_le_ofReal (hV t ht))
    _ = ENNReal.ofReal V := by
      rw [setLIntegral_const, Real.volume_Icc]
      simp

theorem DiskSmoothUpToBoundary.exists_within_speed_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)}
    (hu : DiskSmoothUpToBoundary (E := E) u) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ v : ℂ,
      Real.sqrt (g.inner (diskExtension u z)
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u)
          (Metric.closedBall (0 : ℂ) 1) z (v : ℂ))
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u)
          (Metric.closedBall (0 : ℂ) 1) z (v : ℂ))) ≤ V * ‖v‖ := by
  have hud : UniqueMDiffOn 𝓘(ℝ, ℂ) (Metric.closedBall (0 : ℂ) 1) :=
    fun z hz => diskClosedBall_uniqueMDiffWithinAt ⟨z, hz⟩
  let j : closedDisk × closedDisk → TangentBundle 𝓘(ℝ, ℂ) ℂ := fun p =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm ((p.1 : ℂ), (p.2 : ℂ))
  have hj : Continuous j :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hjet := hu.continuousOn_tangentMapWithin (by simp) hud
  have hc : Continuous (fun p : closedDisk × closedDisk =>
      tangentMapWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (Metric.closedBall (0 : ℂ) 1) (j p)) :=
    hjet.comp_continuous hj (fun p => p.1.property)
  have hs := (continuous_tangentMetricSpeed g).comp hc
  obtain ⟨V, hV⟩ := (isCompact_range hs).bddAbove
  have hunit (z v : closedDisk) :
      Real.sqrt (g.inner (diskExtension u z)
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (Metric.closedBall (0 : ℂ) 1) z (v : ℂ))
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (Metric.closedBall (0 : ℂ) 1) z (v : ℂ)))
        ≤ max 0 V :=
    (hV ⟨(z, v), rfl⟩).trans (le_max_right _ _)
  refine ⟨max 0 V, le_max_left _ _, ?_⟩
  intro z hz v
  by_cases hv : v = 0
  · subst v
    let A : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (diskExtension u z) :=
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (Metric.closedBall (0 : ℂ) 1) z
    change Real.sqrt (g.inner (diskExtension u z) (A 0) (A 0)) ≤ max 0 V * ‖(0 : ℂ)‖
    simp
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let w : ℂ := ‖v‖⁻¹ • v
    have hw : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hn, le_refl]
    have heq : ‖v‖ • w = v := by
      simp only [w, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hb := hunit ⟨z, hz⟩ ⟨w, hw⟩
    have hscale := DifferentialGeometry.Geometry.Riemannian.sqrt_inner_smul
      (I := 𝓘(ℝ, E)) g (diskExtension u z) ‖v‖
      (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (Metric.closedBall (0 : ℂ) 1) z w)
    rw [abs_of_nonneg (norm_nonneg v)] at hscale
    have hd : mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u)
        (Metric.closedBall (0 : ℂ) 1) z v =
      ‖v‖ • mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u)
        (Metric.closedBall (0 : ℂ) 1) z w := by
      let A : ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (diskExtension u z) :=
        mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (Metric.closedBall (0 : ℂ) 1) z
      change A v = ‖v‖ • A w
      calc
        A v = A (‖v‖ • w) := congrArg A heq.symm
        _ = ‖v‖ • A w := A.map_smul ‖v‖ w
    rw [hd, hscale]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg v)).trans_eq (mul_comm _ _)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem DiskSmoothUpToBoundary.exists_lipschitz
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {u : C(closedDisk, M)}
    (hu : DiskSmoothUpToBoundary (E := E) u) :
    ∃ L : ℝ≥0, ∀ z w : closedDisk,
      riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w := by
  obtain ⟨V, hV, hbound⟩ := hu.exists_within_speed_bound g
  refine ⟨NNReal.mk V hV, fun z w => ?_⟩
  let line : ℝ → ℂ := fun t => (z : ℂ) + t • ((w : ℂ) - (z : ℂ))
  have hmaps : MapsTo line (Icc (0 : ℝ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    fun t ht => (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem z.property w.property ht
  have hline : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  let gamma : ℝ → M := diskExtension u ∘ line
  have hgamma : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 gamma (Icc (0 : ℝ) 1) :=
    (hu.comp hline.contMDiff.contMDiffOn hmaps).of_le (by simp)
  have hgamma0 : gamma 0 = u z := by simp [gamma, line, diskExtension_coe]
  have hgamma1 : gamma 1 = u w := by simp [gamma, line, diskExtension_coe]
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (g.inner (gamma t)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma (Icc (0 : ℝ) 1) t 1)
      (mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma (Icc (0 : ℝ) 1) t 1)) ≤
      V * ‖(w : ℂ) - (z : ℂ)‖ := by
    intro t ht
    have hud := (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
    have hdl : HasDerivAt line ((w : ℂ) - (z : ℂ)) t := by
      simpa only [line, id_eq, one_smul] using!
        ((hasDerivAt_id t).smul_const ((w : ℂ) - (z : ℂ))).const_add (z : ℂ)
    have hdu := (hu (line t) (hmaps ht)).mdifferentiableWithinAt (by simp)
    have hd := mfderivWithin_comp t hdu
      hdl.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.mdifferentiableWithinAt hmaps hud
    have hdl' := hdl.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin hud
    rw [hdl'] at hd
    have hd1 := congrArg (fun L : ℝ →L[ℝ] TangentSpace 𝓘(ℝ, E) (gamma t) => L 1) hd
    have heq : mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma (Icc (0 : ℝ) 1) t 1 =
        mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u) (Metric.closedBall (0 : ℂ) 1)
          (line t) ((w : ℂ) - (z : ℂ)) := by
      change mfderivWithin 𝓘(ℝ, ℝ) 𝓘(ℝ, E) gamma (Icc (0 : ℝ) 1) t (1 : ℝ) =
        (mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension u)
          (Metric.closedBall (0 : ℂ) 1) (line t) :
          ℂ →L[ℝ] TangentSpace 𝓘(ℝ, E) (gamma t)) ((1 : ℝ) • ((w : ℂ) - (z : ℂ))) at hd1
      simpa only [one_smul] using! hd1
    rw [heq]
    exact hbound (line t) (hmaps ht) ((w : ℂ) - (z : ℂ))
  have hp := edist_le_of_within_speed_bound g gamma hgamma
    (V * ‖(w : ℂ) - (z : ℂ)‖) hs
  rw [hgamma0, hgamma1, ENNReal.ofReal_mul hV] at hp
  have he : edist z w = ENNReal.ofReal ‖(w : ℂ) - (z : ℂ)‖ := by
    rw [edist_dist]
    change ENNReal.ofReal (dist (z : ℂ) (w : ℂ)) = _
    rw [dist_eq_norm, norm_sub_rev]
  simpa only [he, ENNReal.ofReal_eq_coe_nnreal hV] using hp

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/DiskSmoothLipschitz.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/MorreyDiskCriterion.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap MeasureTheory
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

theorem DiskWeakJordanTrace.of_diskTrace_eq {γ : freeLoop M} {u : C(closedDisk, M)}
    (h : diskTrace u = γ) : DiskWeakJordanTrace γ u :=
  ⟨ContinuousMap.id loopCircle,
    ⟨fun t : ℝ => t, continuous_id, fun _ => rfl,
      Or.inl ⟨monotone_id, fun _ => rfl⟩⟩,
    h.trans (ContinuousMap.comp_id γ).symm⟩

theorem isMorreyDisk_of_minimizesLipschitz (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    {γ : freeLoop M} {u : C(closedDisk, M)}
    (hsmoothInterior : DiskSmoothInterior (E := E) u)
    (hconformal : ∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension u) z)
    (hharmonic : ∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension u) z = 0)
    (hfiniteEnergy : IntegrableOn (diskMapEnergyDensity g (diskExtension u))
      (Metric.closedBall (0 : ℂ) 1))
    (htrace : DiskWeakJordanTrace γ u)
    (hminimizesLipschitz : ∀ v : C(closedDisk, M), DiskWeakJordanTrace γ v →
      (∃ L : ℝ≥0, ∀ z w : closedDisk,
        riemannianEDistOf g (v z) (v w) ≤ (L : ℝ≥0∞) * edist z w) →
      riemannianDiskArea g u ≤ riemannianDiskArea g v) :
    IsMorreyDisk g γ u :=
  ⟨hsmoothInterior, hconformal, hharmonic, hfiniteEnergy, htrace, hminimizesLipschitz,
    fun v hv htracev => hminimizesLipschitz v (DiskWeakJordanTrace.of_diskTrace_eq htracev)
      (hv.exists_lipschitz g)⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/MorreyDiskCriterion.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/MinimizingSequence.lean ======
section


noncomputable section

open Bundle Manifold DifferentialGeometry Filter Set MeasureTheory ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

def riemannianDiskEnergy (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (u : closedDisk → M) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, diskMapEnergyDensity g (diskExtension u) z

theorem riemannianDiskEnergy_nonneg (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (u : closedDisk → M) : 0 ≤ riemannianDiskEnergy g u :=
  integral_nonneg fun z =>
    div_nonneg (add_nonneg (metric_inner_self_nonneg g (diskExtension u z) _)
      (metric_inner_self_nonneg g (diskExtension u z) _)) (by norm_num)

def weaklyMonotoneDiskCompetitors (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M) :
    Set C(closedDisk, M) :=
  {u | DiskWeakJordanTrace γ u ∧ ∃ L : ℝ≥0, ∀ z w : closedDisk,
    riemannianEDistOf g (u z) (u w) ≤ (L : ℝ≥0∞) * edist z w}

theorem spanningDiskCompetitors_subset_weaklyMonotoneDiskCompetitors
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M) :
    spanningDiskCompetitors g γ ⊆ weaklyMonotoneDiskCompetitors g γ := by
  rintro u ⟨htrace, hLip⟩
  exact ⟨DiskWeakJordanTrace.of_diskTrace_eq htrace, hLip⟩

theorem exists_weakly_monotone_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    ∃ u : ℕ → C(closedDisk, M),
      (∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      Antitone (fun n => riemannianDiskEnergy g (u n)) ∧
      Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
        (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) '' weaklyMonotoneDiskCompetitors g γ))) := by
  classical
  have hnonempty : (weaklyMonotoneDiskCompetitors g γ).Nonempty :=
    hfinite.mono (spanningDiskCompetitors_subset_weaklyMonotoneDiskCompetitors g γ)
  have hbound : BddBelow ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) '' weaklyMonotoneDiskCompetitors g γ) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨u, _, rfl⟩
    exact riemannianDiskEnergy_nonneg g u
  obtain ⟨e, heanti, heconv, he⟩ :=
    exists_seq_tendsto_sInf (hnonempty.image (fun v : C(closedDisk, M) => riemannianDiskEnergy g v)) hbound
  choose u hu hue using he
  refine ⟨u, hu, ?_, ?_⟩
  · simpa only [hue] using heanti
  · simpa only [hue] using heconv

variable [FiniteDimensional ℝ E] [T3Space M]

theorem weaklyMonotoneDiskCompetitor_integrable_energy
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) {γ : freeLoop M} {u : C(closedDisk, M)}
    (hu : u ∈ weaklyMonotoneDiskCompetitors g γ) :
    IntegrableOn (diskMapEnergyDensity g (diskExtension u)) (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨_, L, hL⟩ := hu
  exact integrable_diskMapEnergyDensity g hL

end DifferentialGeometry.Geometry

end

noncomputable section

open Manifold DifferentialGeometry Filter Set MeasureTheory
open DifferentialGeometry.Topology
open scoped Manifold ContDiff Topology ENNReal NNReal

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T3Space M]

theorem exists_bounded_weakly_monotone_disk_energy_minimizing_sequence
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    ∃ (u : ℕ → C(closedDisk, M)) (B : ℝ), 0 ≤ B ∧
      (∀ n, u n ∈ weaklyMonotoneDiskCompetitors g γ) ∧
      (∀ n, IntegrableOn (diskMapEnergyDensity g (diskExtension (u n)))
        (Metric.closedBall (0 : ℂ) 1)) ∧
      (∀ n, riemannianDiskEnergy g (u n) ≤ B) ∧
      Antitone (fun n => riemannianDiskEnergy g (u n)) ∧
      Tendsto (fun n => riemannianDiskEnergy g (u n)) atTop
        (𝓝 (sInf ((fun v : C(closedDisk, M) => riemannianDiskEnergy g v) ''
          weaklyMonotoneDiskCompetitors g γ))) := by
  obtain ⟨u, hu, hanti, hlim⟩ :=
    exists_weakly_monotone_disk_energy_minimizing_sequence g γ hfinite
  exact ⟨u, riemannianDiskEnergy g (u 0), riemannianDiskEnergy_nonneg g (u 0), hu,
    fun n => weaklyMonotoneDiskCompetitor_integrable_energy g (hu n),
    fun n => hanti (Nat.zero_le n), hanti, hlim⟩

end DifferentialGeometry.Geometry

end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/MinimizingSequence.lean ======
