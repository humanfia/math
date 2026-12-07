-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Component.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/NoncompactMinimizer.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/Existence.lean, DifferentialGeometry/Geometry/MinimalSurface/Plateau/BoundaryRegularity.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.NoncompactLimit
import Submission.DG.Geometry.Metric.ConnectedComponentDistance
import Submission.DG.Geometry.MinimalSurface.Plateau.Energy.ClosedNoncompactLimit
import Submission.DG.Geometry.MinimalSurface.Plateau.Conformality
import Submission.DG.Geometry.MinimalSurface.Plateau.AreaMinimality
import Submission.DG.Geometry.HarmonicMap.DiskBoundaryRegularity
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Component.lean ======
section


noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace M] [ChartedSpace E M]
  [IsManifold 𝓘(ℝ, E) ∞ M] [T2Space M]

theorem weaklyMonotoneDiskCompetitors_component_inclusion_iff
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M)
    (q : C(closedDisk, connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))) :
    q ∈ weaklyMonotoneDiskCompetitors
        (g.restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))) (loopInComponent γ) ↔
      ((⟨Subtype.val, continuous_subtype_val⟩ :
        C(connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0), M)).comp q) ∈
          weaklyMonotoneDiskCompetitors g γ := by
  constructor
  · rintro ⟨⟨τ, hτ, ht⟩, L, hL⟩
    refine ⟨⟨τ, hτ, ?_⟩, L, ?_⟩
    · ext θ
      exact congrArg Subtype.val (congrArg (fun w => w θ) ht)
    · intro x y
      simpa only [ContinuousMap.comp_apply, ContinuousMap.coe_mk,
        Metric.edistOf_restrictOpen_connCompOpen] using hL x y
  · rintro ⟨⟨τ, hτ, ht⟩, L, hL⟩
    refine ⟨⟨τ, hτ, ?_⟩, L, ?_⟩
    · ext θ
      exact congrArg (fun w => w θ) ht
    · intro x y
      rw [Metric.edistOf_restrictOpen_connCompOpen]
      exact hL x y

theorem disk_energy_values_eq_component
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M) :
    ((fun q : C(closedDisk, connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)) =>
      riemannianDiskEnergy (g.restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))) q) ''
      weaklyMonotoneDiskCompetitors
        (g.restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))) (loopInComponent γ)) =
      ((fun q : C(closedDisk, M) => riemannianDiskEnergy g q) ''
        weaklyMonotoneDiskCompetitors g γ) := by
  ext a
  constructor
  · rintro ⟨q, hq, rfl⟩
    refine ⟨(⟨Subtype.val, continuous_subtype_val⟩ :
      C(connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0), M)).comp q,
      (weaklyMonotoneDiskCompetitors_component_inclusion_iff g γ q).mp hq, ?_⟩
    exact (riemannianDiskEnergy_restrictOpen g _ q).symm
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨τ, _, ht⟩ := hq.1
    let qC := diskInLoopComponent γ τ q ht
    refine ⟨qC, ?_, ?_⟩
    · exact (weaklyMonotoneDiskCompetitors_component_inclusion_iff g γ qC).mpr hq
    · exact riemannianDiskEnergy_restrictOpen g
        (connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)) qC

theorem disk_energy_inf_eq_component
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (γ : freeLoop M) :
    sInf ((fun q : C(closedDisk, connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)) =>
      riemannianDiskEnergy (g.restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))) q) ''
      weaklyMonotoneDiskCompetitors
        (g.restrictOpen (connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0))) (loopInComponent γ)) =
      sInf ((fun q : C(closedDisk, M) => riemannianDiskEnergy g q) ''
        weaklyMonotoneDiskCompetitors g γ) :=
  congrArg sInf (disk_energy_values_eq_component g γ)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/Component.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/NoncompactMinimizer.lean ======
section


noncomputable section

open Set Filter MeasureTheory Manifold
open DifferentialGeometry.Topology
open scoped Topology Manifold ContDiff NNReal ENNReal

namespace DifferentialGeometry.Geometry

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]

theorem exists_disk_energy_minimizer_of_homogeneously_regular
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hg : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    ∃ (q : C(closedDisk, M)) (τ : C(loopCircle, loopCircle)),
      IsWeaklyMonotoneOnce τ ∧ τ 0 = 0 ∧
      τ ((1 / 3 : ℝ) : loopCircle) = ((1 / 3 : ℝ) : loopCircle) ∧
      τ ((2 / 3 : ℝ) : loopCircle) = ((2 / 3 : ℝ) : loopCircle) ∧
      diskTrace q = γ.comp τ ∧ DiskSmoothInterior (E := E) q ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, diskMapTension g (diskExtension q) z = 0) ∧
      (∀ z ∈ Metric.ball (0 : ℂ) 1, DiskMapConformalAt g (diskExtension q) z) ∧
      IntegrableOn (diskMapEnergyDensity g (diskExtension q)) (Metric.closedBall (0 : ℂ) 1) ∧
      riemannianDiskEnergy g q = sInf
        ((fun p : C(closedDisk, M) => riemannianDiskEnergy g p) ''
          weaklyMonotoneDiskCompetitors g γ) := by
  have hnonzero : Module.finrank ℝ E ≠ 0 := by
    intro hzero
    apply hγ.immersed 0
    change (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, E) (fun t : ℝ => γ (t : loopCircle)) 0 1 : E) = 0
    exact @Subsingleton.elim E (Module.finrank_zero_iff.mp hzero) _ _
  let : NeZero (Module.finrank ℝ E) := ⟨hnonzero⟩
  let L : E ≃L[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp)
  obtain ⟨_, _, q, τ, _, _, _, _, hτ, hτ0, hτ1, hτ2, htrace, hq, hharm, hE, hle⟩ :=
    exists_closed_disk_harmonic_minimizing_limit_energy_le_inf g hg hregular L γ hγ hfinite
  let C := connectedComponentOpen (I := 𝓘(ℝ, E)) (γ 0)
  let gC : SmoothRiemannianMetric 𝓘(ℝ, E) C := g.restrictOpen C
  let γC : freeLoop C := loopInComponent γ
  let ι : C(C, M) := ⟨Subtype.val, continuous_subtype_val⟩
  let Q : C(closedDisk, M) := ι.comp q
  let : ConnectedSpace C := connectedComponentOpen_connectedSpace (I := 𝓘(ℝ, E)) (γ 0)
  have hγC : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) 1 (fun t : ℝ => γC (t : loopCircle)) :=
    (DifferentialGeometry.Manifold.contMDiff_subtypeVal_comp_iff C _).mp
      (hγ.smooth.of_le (by simp))
  have hdensity (z : ℂ) : diskMapEnergyDensity gC (diskExtension q) z =
      diskMapEnergyDensity g (diskExtension Q) z :=
    diskMapEnergyDensity_restrictOpen g C _ z
  have hEC : IntegrableOn (diskMapEnergyDensity gC (diskExtension q))
      (Metric.closedBall (0 : ℂ) 1) := by
    exact hE.congr (Eventually.of_forall fun z => (hdensity z).symm)
  have hharmC (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      diskMapTension gC (diskExtension q) z = 0 :=
    (diskMapTension_restrictOpen g C _ z
      (q.continuous.comp diskRetraction_lipschitz.continuous).continuousAt).trans (hharm z hz)
  have hleC : riemannianDiskEnergy gC q ≤ sInf
      ((fun w : C(closedDisk, C) => riemannianDiskEnergy gC w) ''
        weaklyMonotoneDiskCompetitors gC γC) := by
    rw [disk_energy_inf_eq_component g γ, riemannianDiskEnergy_restrictOpen g C q]
    exact hle
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hgeC⟩ :=
    exists_weakly_monotone_disks_tendsto_energy_of_contMDiffOn gC γC hγC q
      (hq.of_le (by simp)) hEC τ hτ hτ0 hτ1 hτ2 htrace
  have heqC := le_antisymm hleC hgeC
  have hconfC := diskMapConformalAt_of_harmonic_energy_minimizer
    gC γC hγC q hq hharmC hEC τ hτ hτ0 hτ1 hτ2 htrace heqC
  have hconf (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      DiskMapConformalAt g (diskExtension Q) z :=
    (diskMapConformalAt_restrictOpen g C _ z).mp (hconfC z hz)
  have htraceQ : diskTrace Q = γ.comp τ := by
    ext θ
    exact congrArg Subtype.val (congrArg (fun w => w θ) htrace)
  have heqQ : riemannianDiskEnergy g Q = sInf
      ((fun w : C(closedDisk, M) => riemannianDiskEnergy g w) ''
        weaklyMonotoneDiskCompetitors g γ) := by
    change riemannianDiskEnergy g (Subtype.val ∘ q) = _
    rw [← riemannianDiskEnergy_restrictOpen g C q, heqC]
    exact disk_energy_inf_eq_component g γ
  exact ⟨Q, τ, hτ, hτ0, hτ1, hτ2, htraceQ,
    (diskSmoothInterior_open_inclusion_iff C q).mpr hq, hharm, hconf, hE, heqQ⟩

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Energy/NoncompactMinimizer.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/Existence.lean ======
section














noncomputable section

open Bundle Manifold DifferentialGeometry Set ContinuousMap
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]






theorem exists_morrey_disk (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hcomplete : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    ∃ u : C(closedDisk, M), IsMorreyDisk g γ u := by
  obtain ⟨u, σ, hσ, _, _, _, htrace, hsmooth, hharm, hconf, henergy, heq⟩ :=
    exists_disk_energy_minimizer_of_homogeneously_regular g hcomplete hregular γ hγ hfinite
  exact ⟨u, isMorreyDisk_of_energy_attainment g hγ.smooth hγ.immersed
    hsmooth hconf hharm henergy ⟨σ, hσ, htrace⟩ heq⟩




def selectedMorreyDisk (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hcomplete : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) : C(closedDisk, M) :=
  Classical.choose (exists_morrey_disk g hcomplete hregular γ hγ hfinite)



theorem selectedMorreyDisk_isMorrey (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hcomplete : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    IsMorreyDisk g γ (selectedMorreyDisk g hcomplete hregular γ hγ hfinite) :=
  Classical.choose_spec (exists_morrey_disk g hcomplete hregular γ hγ hfinite)

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/Existence.lean ======

-- ====== begin DifferentialGeometry/Geometry/MinimalSurface/Plateau/BoundaryRegularity.lean ======
section








noncomputable section

open Bundle Manifold DifferentialGeometry ContinuousMap Set
open DifferentialGeometry.Topology
open scoped Bundle Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] [T3Space M]



theorem IsMorreyDisk.exists_smooth_extension (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hd : Module.finrank ℝ E = 3) {γ : freeLoop M}
    (hγ : IsSmoothEmbeddedLoop (E := E) γ) {u : C(closedDisk, M)}
    (hu : IsMorreyDisk g γ u) : ∃ U : ℂ → M, SmoothDiskExtension (E := E) u U := by
  have htrace : ∀ z : ℂ, ‖z‖ = 1 → diskExtension u z ∈ range γ := by
    intro z hz
    let c : Circle := ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
    have hb : (diskBoundary θ : ℂ) = z := by
      have hc := congrArg (fun x : Circle => (x : ℂ)) hθ
      simpa only [AddCircle.homeomorphCircle_apply] using! hc
    obtain ⟨σ, _, hσ⟩ := hu.trace
    refine ⟨σ θ, ?_⟩
    have hv := congrArg (fun f : freeLoop M => f θ) hσ
    change u (diskBoundary θ) = γ (σ θ) at hv
    rw [← hb, diskExtension_coe]
    exact hv.symm
  have hreg : DiskSmoothUpToBoundary (E := E) u :=
    contMDiffOn_closedDisk_of_embedded_loop g (by norm_num : (0 : ℝ) < 1)
      hγ.embedding hγ.smooth hγ.immersed
      (u.continuous.comp diskRetraction_lipschitz.continuous).continuousOn hu.smoothInterior htrace
      (fun z hz => (hu.conformal z hz).1) (fun z hz => (hu.conformal z hz).2) hu.harmonic
  let : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hd]; norm_num)
  obtain ⟨U, heq, N, hN, hDN, hU⟩ := exists_smoothDiskExtension_of_diskSmoothUpToBoundary hreg
  have hi : EqOn U (diskExtension u) (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    exact (heq ⟨z, Metric.ball_subset_closedBall hz⟩).trans
      (diskExtension_coe u ⟨z, Metric.ball_subset_closedBall hz⟩).symm
  have hc := hi.of_subset_closure (hU.continuousOn.mono hDN)
    (u.continuous.comp diskRetraction_lipschitz.continuous).continuousOn
    Metric.ball_subset_closedBall (by rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)])
  exact ⟨U, fun z => (hc z.property).trans (diskExtension_coe u z), N, hN, hDN, hU⟩



theorem selectedMorreyDisk_smoothUpToBoundary (g : SmoothRiemannianMetric 𝓘(ℝ, E) M)
    (hd : Module.finrank ℝ E = 3) (hcomplete : RiemannianMetricComplete g)
    (hregular : HomogeneouslyRegularMetric g)
    (γ : freeLoop M) (hγ : IsSmoothEmbeddedLoop (E := E) γ)
    (hfinite : (spanningDiskCompetitors g γ).Nonempty) :
    DiskSmoothUpToBoundary (E := E)
      (selectedMorreyDisk g hcomplete hregular γ hγ hfinite) := by
  obtain ⟨U, hU⟩ := IsMorreyDisk.exists_smooth_extension g hd hγ
    (selectedMorreyDisk_isMorrey g hcomplete hregular γ hγ hfinite)
  exact hU.smoothUpToBoundary

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/MinimalSurface/Plateau/BoundaryRegularity.lean ======
