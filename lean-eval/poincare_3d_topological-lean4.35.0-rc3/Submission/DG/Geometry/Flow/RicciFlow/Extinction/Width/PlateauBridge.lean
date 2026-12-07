-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/Plateau.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentDisk.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentDifferential.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/OpenConnection.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentHarmonic.lean, DifferentialGeometry/Geometry/HarmonicMap/Closure.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauClassical.lean, DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauBridge.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Submission.DG.Geometry.Flow.RicciFlow.Extinction.Width.AreaTransport
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothDensity
import Submission.DG.Geometry.Connection.ParallelTransport.Derivative.CovariantDerivativeAlong
import Submission.DG.Geometry.MinimalSurface.Plateau.ImmersionTraceLift
import Submission.DG.Geometry.Metric.Pullback.PartialDiffeomorph.OpenSubtype
import Submission.DG.Geometry.Geodesic.Naturality.OpenSubtype
import Submission.DG.Geometry.HarmonicMap.ConformalSource
import Submission.DG.Geometry.Metric.Pullback.Coefficients
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Analysis.Normed.Module.Connected
import Submission.DG.Geometry.HarmonicMap.DiskBoundaryRegularity
import Submission.DG.Geometry.MinimalSurface.Plateau.SmoothExtension
import Submission.DG.Geometry.Metric.UniformCharts
import Submission.DG.Topology.Connected.FiniteEDistance
import Submission.DG.Geometry.MinimalSurface.Plateau.MorreyDisk
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskLocality
import Submission.DG.Geometry.MinimalSurface.Plateau.DiskTensionSmoothness

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/Plateau.lean ======
section


noncomputable section

open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology NNReal ENNReal
open DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

structure DiskLocalExtension (u : Disk → Q) (z : Disk) where
  map : ℂ → Q
  domain : Set ℂ
  isOpen_domain : IsOpen domain
  mem_domain : (z : ℂ) ∈ domain
  smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ map domain
  agrees : EqOn map (diskExtension u) (domain ∩ Metric.closedBall (0 : ℂ) 1)

structure SmoothDisk where
  map : C(Disk, Q)
  smooth : ∀ z : Disk, Nonempty (DiskLocalExtension (I := I) map z)

omit [IsManifold I ∞ Q] in
theorem SmoothDisk.contMDiffOn_extension (u : SmoothDisk (I := I) (Q := Q)) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) := by
  intro z hz
  obtain ⟨F⟩ := u.smooth ⟨z, hz⟩
  have hdomain : F.domain ∈ 𝓝 z := F.isOpen_domain.mem_nhds F.mem_domain
  have hF : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F.map z :=
    (F.smooth z F.mem_domain).contMDiffAt hdomain
  have hdomainWithin : F.domain ∈ 𝓝[Metric.closedBall (0 : ℂ) 1] z :=
    nhdsWithin_le_nhds hdomain
  apply hF.contMDiffWithinAt.congr_of_eventuallyEq_of_mem _ hz
  filter_upwards [self_mem_nhdsWithin, hdomainWithin] with w hw hdomainw
  exact (F.agrees ⟨hdomainw, hw⟩).symm

def SmoothDisk.differential (u : SmoothDisk (I := I) (Q := Q)) (z : Disk)
    (v : ℂ) : TangentSpace I (u.map z) := by
  simpa only [diskExtension_coe] using
    mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) v

def SmoothDisk.IsConformal (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ z : Disk,
    g.inner (u.map z) (u.differential z 1) (u.differential z Complex.I) = 0 ∧
    g.inner (u.map z) (u.differential z 1) (u.differential z 1) =
      g.inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)

private theorem sqrt_inner_smul (g : SmoothRiemannianMetric I Q) (p : Q)
    (v : TangentSpace I p) (c : ℝ) (hc : 0 ≤ c) :
    Real.sqrt (g.inner p (c • v) (c • v)) = c * Real.sqrt (g.inner p v v) := by
  have hEq : g.inner p (c • v) (c • v) = c ^ 2 * g.inner p v v := by
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hEq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

private theorem disk_within_speed_bound (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := I) (Q := Q)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, ∀ v : ℂ,
      Real.sqrt (g.inner (diskExtension u.map z)
        (mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) z (v : ℂ))
        (mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) z (v : ℂ)))
        ≤ V * ‖v‖ := by
  have hud : UniqueMDiffOn 𝓘(ℝ, ℂ) (Metric.closedBall (0 : ℂ) 1) :=
    fun z hz => (disk_uniqueDiffWithinAt ⟨z, hz⟩).uniqueMDiffWithinAt
  let j : Disk × Disk → TangentBundle 𝓘(ℝ, ℂ) ℂ := fun p =>
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm ((p.1 : ℂ), (p.2 : ℂ))
  have hj : Continuous j :=
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℂ)).symm.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd))
  have hjet := u.contMDiffOn_extension.continuousOn_tangentMapWithin (by simp) hud
  have hc : Continuous (fun p : Disk × Disk =>
      tangentMapWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) (j p)) :=
    hjet.comp_continuous hj (fun p => p.1.property)
  have hs := (continuous_tangentMetricSpeed g).comp hc
  obtain ⟨V, hV⟩ := (isCompact_range hs).bddAbove
  have hunit (z v : Disk) :
      Real.sqrt (g.inner (diskExtension u.map z)
        (mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) z (v : ℂ))
        (mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) z (v : ℂ)))
        ≤ max 0 V := by
    exact (hV ⟨(z, v), rfl⟩).trans (le_max_right _ _)
  refine ⟨max 0 V, le_max_left _ _, ?_⟩
  intro z hz v
  by_cases hv : v = 0
  · subst v
    let A : ℂ →L[ℝ] TangentSpace I (diskExtension u.map z) :=
      mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) z
    change Real.sqrt (g.inner (diskExtension u.map z) (A 0) (A 0)) ≤ max 0 V * ‖(0 : ℂ)‖
    simp
  · have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    let w : ℂ := ‖v‖⁻¹ • v
    have hw : w ∈ Metric.closedBall (0 : ℂ) 1 := by
      rw [Metric.mem_closedBall, dist_zero_right]
      simp only [w, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (norm_nonneg v),
        inv_mul_cancel₀ hn, le_refl]
    have heq : ‖v‖ • w = v := by
      simp only [w, smul_smul, mul_inv_cancel₀ hn, one_smul]
    have hb := hunit (⟨z, hz⟩ : Disk) (⟨w, hw⟩ : Disk)
    have hscale := sqrt_inner_smul g (diskExtension u.map z)
      (mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) z w)
      ‖v‖ (norm_nonneg v)
    have hd : mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map)
        (Metric.closedBall (0 : ℂ) 1) z v =
      ‖v‖ • mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map)
        (Metric.closedBall (0 : ℂ) 1) z w := by
      let A : ℂ →L[ℝ] TangentSpace I (diskExtension u.map z) :=
        mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1) z
      change A v = ‖v‖ • A w
      calc
        A v = A (‖v‖ • w) := congrArg A heq.symm
        _ = ‖v‖ • A w := A.map_smul ‖v‖ w
    rw [hd, hscale]
    exact (mul_le_mul_of_nonneg_left hb (norm_nonneg v)).trans_eq (mul_comm _ _)

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
private theorem riemannianEDistOf_le_within_speed_bound
    (g : SmoothRiemannianMetric I Q) (gamma : ℝ → Q)
    (hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc (0 : ℝ) 1))
    (V : ℝ)
    (hV : ∀ t ∈ Icc (0 : ℝ) 1, Real.sqrt (g.inner (gamma t)
      (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1)
      (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1)) ≤ V) :
    riemannianEDistOf g (gamma 0) (gamma 1) ≤ ENNReal.ofReal V := by
  let : RiemannianBundle (TangentSpace I : Q → Type _) := ⟨g.toRiemannianMetric⟩
  have hp := Manifold.riemannianEDist_le_pathELength (I := I) hgamma rfl rfl zero_le_one
  change riemannianEDistOf g (gamma 0) (gamma 1) ≤ pathELength I gamma 0 1 at hp
  apply hp.trans
  calc
    pathELength I gamma 0 1 = ∫⁻ t in Icc (0 : ℝ) 1, ENNReal.ofReal
        (Real.sqrt (g.inner (gamma t)
          (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1)
          (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1))) := by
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

private theorem smooth_disk_edist_bound (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := I) (Q := Q)) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ z w : Disk,
      riemannianEDistOf g (u.map z) (u.map w) ≤ ENNReal.ofReal V * edist z w := by
  obtain ⟨V, hV, hbound⟩ := disk_within_speed_bound g u
  refine ⟨V, hV, ?_⟩
  intro z w
  let line : ℝ → ℂ := fun t => (z : ℂ) + t • ((w : ℂ) - (z : ℂ))
  have hmaps : MapsTo line (Icc (0 : ℝ) 1) (Metric.closedBall (0 : ℂ) 1) :=
    fun t ht => (convex_closedBall (0 : ℂ) 1).add_smul_sub_mem z.property w.property ht
  have hline : ContDiff ℝ ∞ line := contDiff_const.add (contDiff_id.smul contDiff_const)
  let gamma : ℝ → Q := diskExtension u.map ∘ line
  have hgamma : ContMDiffOn 𝓘(ℝ, ℝ) I 1 gamma (Icc (0 : ℝ) 1) :=
    (u.contMDiffOn_extension.comp hline.contMDiff.contMDiffOn hmaps).of_le (by simp)
  have hgamma0 : gamma 0 = u.map z := by simp [gamma, line, diskExtension_coe]
  have hgamma1 : gamma 1 = u.map w := by simp [gamma, line, diskExtension_coe]
  have hs (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      Real.sqrt (g.inner (gamma t)
        (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1)
        (mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1)) ≤ V * ‖(w : ℂ) - (z : ℂ)‖ := by
    have hud := (uniqueDiffOn_Icc_zero_one t ht).uniqueMDiffWithinAt
    have hdl : HasDerivAt line ((w : ℂ) - (z : ℂ)) t := by
      simpa only [line, id_eq, one_smul] using! ((hasDerivAt_id t).smul_const ((w : ℂ) - (z : ℂ))).const_add (z : ℂ)
    have hdu := (u.contMDiffOn_extension (line t) (hmaps ht)).mdifferentiableWithinAt (by simp)
    have hd := mfderivWithin_comp t hdu
      hdl.hasFDerivAt.hasMFDerivAt.mdifferentiableAt.mdifferentiableWithinAt hmaps hud
    have hdl' := hdl.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin hud
    rw [hdl'] at hd
    have hd1 := congrArg (fun L : ℝ →L[ℝ] TangentSpace I (gamma t) => L 1) hd
    have heq : mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t 1 =
        mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map) (Metric.closedBall (0 : ℂ) 1)
          (line t) ((w : ℂ) - (z : ℂ)) := by
      change mfderivWithin 𝓘(ℝ, ℝ) I gamma (Icc (0 : ℝ) 1) t (1 : ℝ) =
        (mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map)
          (Metric.closedBall (0 : ℂ) 1) (line t) :
          ℂ →L[ℝ] TangentSpace I (gamma t)) ((1 : ℝ) • ((w : ℂ) - (z : ℂ))) at hd1
      simpa only [one_smul] using! hd1
    rw [heq]
    exact hbound (line t) (hmaps ht) ((w : ℂ) - (z : ℂ))
  have hp := riemannianEDistOf_le_within_speed_bound g gamma hgamma (V * ‖(w : ℂ) - (z : ℂ)‖) hs
  rw [hgamma0, hgamma1, ENNReal.ofReal_mul hV] at hp
  have he : edist z w = ENNReal.ofReal ‖(w : ℂ) - (z : ℂ)‖ := by
    rw [edist_dist]
    change ENNReal.ofReal (dist (z : ℂ) (w : ℂ)) = _
    rw [dist_eq_norm, norm_sub_rev]
  simpa only [he] using hp

variable [FiniteDimensional ℝ E]

def diskLocalTension (g : SmoothRiemannianMetric I Q) (F : ℂ → Q) (z : ℂ) :
    TangentSpace I (F z) := by
  have v₁ : TangentSpace I (F z) := by
    simpa only [zero_smul, add_zero] using
      covDerivAlong g (fun t : ℝ => F (z + t • (1 : ℂ)))
        (fun t => mfderiv 𝓘(ℝ, ℂ) I F (z + t • (1 : ℂ)) (1 : ℂ)) 0
  have v₂ : TangentSpace I (F z) := by
    simpa only [zero_smul, add_zero] using
      covDerivAlong g (fun t : ℝ => F (z + t • Complex.I))
        (fun t => mfderiv 𝓘(ℝ, ℂ) I F (z + t • Complex.I) Complex.I) 0
  exact v₁ + v₂

def SmoothDisk.IsHarmonic (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ z : Disk, ∀ F : DiskLocalExtension (I := I) u.map z,
    diskLocalTension g F.map (z : ℂ) = 0

def DiskLocalTensionClosureLocality (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ {F G : ℂ → Q} {U : Set ℂ}, IsOpen U → EqOn F G U → ∀ {z : ℂ}, z ∈ closure U →
    ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F z → ContMDiffAt 𝓘(ℝ, ℂ) I ∞ G z →
    (diskLocalTension g F z : E) = (diskLocalTension g G z : E)

theorem diskLocalTension_congr_of_eqOn_of_mem_closure (g : SmoothRiemannianMetric I Q)
    (hloc : DiskLocalTensionClosureLocality (I := I) (Q := Q) g)
    {F G : ℂ → Q} {U : Set ℂ} (hU : IsOpen U) (hFG : EqOn F G U) {z : ℂ}
    (hz : z ∈ closure U) (hF : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F z)
    (hG : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ G z) :
    (diskLocalTension g F z : E) = (diskLocalTension g G z : E) :=
  hloc hU hFG hz hF hG

theorem SmoothDisk.isHarmonic_of_localExtension (g : SmoothRiemannianMetric I Q)
    (hloc : DiskLocalTensionClosureLocality (I := I) (Q := Q) g)
    (u : SmoothDisk (I := I) (Q := Q))
    {U : ℂ → Q} {N : Set ℂ} (hN : IsOpen N) (hDN : Metric.closedBall (0 : ℂ) 1 ⊆ N)
    (hsm : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U N)
    (hag : EqOn U (diskExtension u.map) (N ∩ Metric.closedBall (0 : ℂ) 1))
    (hharm : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (diskLocalTension g U z : E) = 0) :
    u.IsHarmonic g := by
  intro z F
  have hNmem : N ∈ 𝓝 (z : ℂ) := hN.mem_nhds (hDN z.property)
  have hmem : F.domain ∩ N ∈ 𝓝 (z : ℂ) :=
    Filter.inter_mem (F.isOpen_domain.mem_nhds F.mem_domain) hNmem
  have hball : (z : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
    exact z.property
  have hzcl : (z : ℂ) ∈ closure (F.domain ∩ N ∩ Metric.ball (0 : ℂ) 1) := by
    rw [mem_closure_iff_nhds]
    intro t ht
    have hA : t ∩ (F.domain ∩ N) ∈ 𝓝 (z : ℂ) := Filter.inter_mem ht hmem
    obtain ⟨w, hwtA, hwb⟩ := mem_closure_iff_nhds.mp hball (t ∩ (F.domain ∩ N)) hA
    obtain ⟨hwt, hwd, hwN⟩ := hwtA
    exact ⟨w, hwt, ⟨hwd, hwN⟩, hwb⟩
  have hVopen : IsOpen (F.domain ∩ N ∩ Metric.ball (0 : ℂ) 1) :=
    (F.isOpen_domain.inter hN).inter Metric.isOpen_ball
  have heq : EqOn F.map U (F.domain ∩ N ∩ Metric.ball (0 : ℂ) 1) := by
    intro w hw
    obtain ⟨⟨hwd, hwN⟩, hwb⟩ := hw
    rw [F.agrees ⟨hwd, Metric.ball_subset_closedBall hwb⟩,
      hag ⟨hwN, Metric.ball_subset_closedBall hwb⟩]
  have hFsm : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ F.map (z : ℂ) :=
    (F.smooth (z : ℂ) F.mem_domain).contMDiffAt (F.isOpen_domain.mem_nhds F.mem_domain)
  have hUsm : ContMDiffAt 𝓘(ℝ, ℂ) I ∞ U (z : ℂ) :=
    (hsm (z : ℂ) (hDN z.property)).contMDiffAt hNmem
  rw [hloc hVopen heq hzcl hFsm hUsm]
  exact hharm (z : ℂ) z.property

structure SmoothWeaklyMonotoneCircleMap where
  map : C(Surgery.Topology.Circle, Surgery.Topology.Circle)
  lift : ℝ → ℝ
  smooth_lift : ContDiff ℝ ∞ lift
  monotone_lift : Monotone lift
  increment : ∀ t, lift (t + 1) = lift t + 1
  lift_eq : ∀ t : ℝ, map (t : Surgery.Topology.Circle) = (lift t : Surgery.Topology.Circle)


theorem SmoothWeaklyMonotoneCircleMap.isWeaklyMonotone
    (σ : SmoothWeaklyMonotoneCircleMap) : IsWeaklyMonotoneCircleMap σ.map :=
  ⟨σ.lift, σ.smooth_lift.continuous, σ.monotone_lift, σ.increment, σ.lift_eq⟩

private theorem rectangle_uniqueMDiff : UniqueMDiffOn 𝓘(ℝ, ℂ) annulusRectangle := by
  have hprod := uniqueDiffOn_Icc_zero_one.prod uniqueDiffOn_Icc_zero_one
  have hrect : UniqueDiffOn ℝ annulusRectangle :=
    Complex.equivRealProdCLM.uniqueDiffOn_preimage_iff.mpr hprod
  exact fun z hz => (hrect z hz).uniqueMDiffWithinAt

private theorem periodic_lift_continuous {f : ℝ → ℝ}
    (hf : Function.Periodic f 1) (hc : Continuous f) : Continuous hf.lift := by
  apply isQuotientMap_quotient_mk'.continuous_iff.mpr
  change Continuous (fun x : ℝ => hf.lift (x : Surgery.Topology.Circle))
  simpa only [Function.Periodic.lift_coe] using! hc


private theorem periodic_smooth_lift_lipschitz {f : ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (hp : Function.Periodic f 1) :
    ∃ L : ℝ≥0, LipschitzWith L hp.lift := by
  have hderiv := hf.continuous_deriv (by simp)
  obtain ⟨C, hC⟩ := (isCompact_Icc : IsCompact (Icc (-1 : ℝ) 2)).exists_bound_of_continuousOn
    hderiv.continuousOn
  refine ⟨NNReal.mk (max 0 C) (le_max_left _ _), ?_⟩
  apply LipschitzWith.of_dist_le_mul
  intro x y
  obtain ⟨a, d, ha0, ha1, hd0, hd1, hay, hadx, hdist⟩ :=
    DifferentialGeometry.Topology.exists_short_circle_lifts x y
  have ha : a ∈ Icc (-1 : ℝ) 2 := by constructor <;> linarith
  have had : a + d ∈ Icc (-1 : ℝ) 2 := by constructor <;> linarith
  have hconv : Convex ℝ (Icc (-1 : ℝ) 2) := convex_Icc _ _
  have hb := Convex.norm_image_sub_le_of_norm_deriv_le
    (fun x _ => hf.differentiable (by simp) x)
    (fun x hx => (hC x hx).trans (le_max_right 0 C)) hconv ha had
  have hx : hp.lift x = f (a + d) := by rw [← hadx]; rfl
  have hy : hp.lift y = f a := by rw [← hay]; rfl
  rw [hx, hy, hdist, dist_eq_norm]
  simpa only [NNReal.coe_mk, add_sub_cancel_left, Real.norm_eq_abs] using hb

private theorem displacement_periodic (sigma : SmoothWeaklyMonotoneCircleMap) :
    Function.Periodic (fun x => sigma.lift x - x) 1 := by
  intro x
  change sigma.lift (x + 1) - (x + 1) = sigma.lift x - x
  rw [sigma.increment]
  ring

private def displacement (sigma : SmoothWeaklyMonotoneCircleMap) :
    Surgery.Topology.Circle → ℝ := (displacement_periodic sigma).lift

private theorem displacement_coe (sigma : SmoothWeaklyMonotoneCircleMap) (x : ℝ) :
    displacement sigma (x : Surgery.Topology.Circle) = sigma.lift x - x := rfl

private theorem displacement_continuous (sigma : SmoothWeaklyMonotoneCircleMap) :
    Continuous (displacement sigma) :=
  periodic_lift_continuous (displacement_periodic sigma)
    (sigma.smooth_lift.continuous.sub continuous_id)

private theorem displacement_lipschitz (sigma : SmoothWeaklyMonotoneCircleMap) :
    ∃ L : ℝ≥0, LipschitzWith L (displacement sigma) :=
  periodic_smooth_lift_lipschitz (sigma.smooth_lift.sub contDiff_id) (displacement_periodic sigma)

private def interpolationCircle (sigma : SmoothWeaklyMonotoneCircleMap) (z : Annulus) :
    Surgery.Topology.Circle := z.2 + (((1 - (z.1 : ℝ)) * displacement sigma z.2 : ℝ) :
      Surgery.Topology.Circle)

private theorem interpolationCircle_lipschitz (sigma : SmoothWeaklyMonotoneCircleMap) :
    ∃ L : ℝ≥0, LipschitzWith L (interpolationCircle sigma) := by
  obtain ⟨K, hK⟩ := displacement_lipschitz sigma
  obtain ⟨B1, hB1⟩ := (isCompact_range (displacement_continuous sigma).norm).bddAbove
  let B : ℝ := max 0 B1
  have hB : 0 ≤ B := le_max_left _ _
  have hb (x : Surgery.Topology.Circle) : |displacement sigma x| ≤ B := by
    simpa only [Real.norm_eq_abs] using (hB1 ⟨x, rfl⟩).trans (le_max_right 0 B1)
  let L : ℝ≥0 := NNReal.mk (1 + K + B) (by positivity)
  refine ⟨L, LipschitzWith.of_dist_le_mul fun z w => ?_⟩
  have hs : |(w.1 : ℝ) - (z.1 : ℝ)| ≤ dist z w := by
    simpa only [Prod.dist_eq, Subtype.dist_eq, Real.dist_eq, abs_sub_comm] using
      (le_max_left (dist z.1 w.1) (dist z.2 w.2))
  have htheta : dist z.2 w.2 ≤ dist z w := le_max_right _ _
  have hunit : |1 - (z.1 : ℝ)| ≤ 1 := by
    rw [abs_of_nonneg (sub_nonneg.mpr z.1.property.2)]
    linarith [z.1.property.1]
  have hdelta : |displacement sigma z.2 - displacement sigma w.2| ≤
      (K : ℝ) * dist z.2 w.2 := by simpa only [Real.dist_eq] using hK.dist_le_mul z.2 w.2
  have hr : |(1 - (z.1 : ℝ)) * displacement sigma z.2 -
      (1 - (w.1 : ℝ)) * displacement sigma w.2| ≤ ((K : ℝ) + B) * dist z w := by
    have hsplit : (1 - (z.1 : ℝ)) * displacement sigma z.2 -
        (1 - (w.1 : ℝ)) * displacement sigma w.2 =
      (1 - (z.1 : ℝ)) * (displacement sigma z.2 - displacement sigma w.2) +
        ((w.1 : ℝ) - (z.1 : ℝ)) * displacement sigma w.2 := by ring
    rw [hsplit]
    calc
      _ ≤ |(1 - (z.1 : ℝ)) * (displacement sigma z.2 - displacement sigma w.2)| +
          |((w.1 : ℝ) - (z.1 : ℝ)) * displacement sigma w.2| := abs_add_le _ _
      _ = |1 - (z.1 : ℝ)| * |displacement sigma z.2 - displacement sigma w.2| +
          |(w.1 : ℝ) - (z.1 : ℝ)| * |displacement sigma w.2| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * ((K : ℝ) * dist z.2 w.2) + dist z w * B :=
        add_le_add (mul_le_mul hunit hdelta (abs_nonneg _) (by norm_num))
          (mul_le_mul hs (hb w.2) (abs_nonneg _) (dist_nonneg))
      _ ≤ 1 * ((K : ℝ) * dist z w) + dist z w * B := by
        gcongr
      _ = ((K : ℝ) + B) * dist z w := by ring
  have hquot (r s : ℝ) : dist (r : Surgery.Topology.Circle) (s : Surgery.Topology.Circle) ≤
      |r - s| := by
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    simpa only [Real.norm_eq_abs] using (QuotientAddGroup.norm_mk_le_norm (m := r - s))
  calc
    dist (interpolationCircle sigma z) (interpolationCircle sigma w) ≤
        dist z.2 w.2 + dist
          (((1 - (z.1 : ℝ)) * displacement sigma z.2 : ℝ) : Surgery.Topology.Circle)
          (((1 - (w.1 : ℝ)) * displacement sigma w.2 : ℝ) : Surgery.Topology.Circle) :=
      dist_add_add_le _ _ _ _
    _ ≤ dist z w + ((K : ℝ) + B) * dist z w :=
      add_le_add htheta ((hquot _ _).trans hr)
    _ = (L : ℝ) * dist z w := by dsimp only [L, NNReal.coe_mk]; ring

private theorem interpolationCircle_coe (sigma : SmoothWeaklyMonotoneCircleMap)
    (s : Icc (0 : ℝ) 1) (x : ℝ) :
    interpolationCircle sigma (s, (x : Surgery.Topology.Circle)) =
      (((1 - (s : ℝ)) * sigma.lift x + (s : ℝ) * x : ℝ) : Surgery.Topology.Circle) := by
  unfold interpolationCircle
  rw [displacement_coe, ← AddCircle.coe_add]
  congr 1
  ring

omit [FiniteDimensional ℝ E] in
private theorem curve_phase_jacobian_zero (g : SmoothRiemannianMetric I Q)
    (f : ℝ → Q) (phase : ℂ → ℝ) (s : Set ℂ) (z : ℂ)
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) I f (phase z))
    (hp : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) phase s z)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) s z) :
    parametricJacobian g (f ∘ phase) s z = 0 := by
  have hc := hf.comp_mdifferentiableWithinAt z hp
  have hd := mfderivWithin_comp z hf.mdifferentiableWithinAt hp
    (show s ⊆ phase ⁻¹' (univ : Set ℝ) from fun _ _ => mem_univ _) hs
  rw [mfderivWithin_univ] at hd
  let A : ℝ →L[ℝ] TangentSpace I (f (phase z)) := mfderiv 𝓘(ℝ, ℝ) I f (phase z)
  let B : ℂ →L[ℝ] ℝ := mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) phase s z
  have hcol (i : Fin 2) :
      mfderivWithin 𝓘(ℝ, ℂ) I (f ∘ phase) s z (diskBasis i) =
        B (diskBasis i) • A 1 := by
    have he := congrArg (fun L : ℂ →L[ℝ] TangentSpace I (f (phase z)) => L (diskBasis i)) hd
    change mfderivWithin 𝓘(ℝ, ℂ) I (f ∘ phase) s z (diskBasis i) = A (B (diskBasis i)) at he
    calc
      _ = A (B (diskBasis i)) := he
      _ = A (B (diskBasis i) • (1 : ℝ)) := congrArg A (by simp)
      _ = B (diskBasis i) • A 1 := A.map_smul _ _
  unfold parametricJacobian
  rw [ite_eq_left hc]
  let D : ℂ →L[ℝ] E := mfderivWithin 𝓘(ℝ, ℂ) I (f ∘ phase) s z
  let G : E →L[ℝ] E →L[ℝ] ℝ := g.inner (f (phase z))
  let v : E := A 1
  change Real.sqrt (Matrix.det (fun i j : Fin 2 => G (D (diskBasis i)) (D (diskBasis j)))) = 0
  have hcolE (i : Fin 2) : D (diskBasis i) = B (diskBasis i) • v := by
    exact hcol i
  have hmatrix : (fun i j : Fin 2 => G (D (diskBasis i)) (D (diskBasis j))) =
      (fun i j : Fin 2 => G (B (diskBasis i) • v) (B (diskBasis j) • v)) := by
    funext i j
    rw [hcolE, hcolE]
  have hgram : Matrix.det (fun i j : Fin 2 =>
      G (B (diskBasis i) • v) (B (diskBasis j) • v)) = 0 := by
    let C : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of (fun i j => G (B (diskBasis i) • v) (B (diskBasis j) • v))
    change Matrix.det C = 0
    rw [Matrix.det_fin_two]
    dsimp only [C, Matrix.of_apply]
    simp only [map_smul, smul_apply, smul_eq_mul]
    ring
  rw [hmatrix, hgram, Real.sqrt_zero]
variable [boundarylessI : I.Boundaryless] [t2Q : T2Space Q] [compactQ : CompactSpace Q]
include boundarylessI t2Q compactQ

theorem SmoothDisk.exists_lipschitz (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := I) (Q := Q)) :
    ∃ v : LipschitzDisk g, v.map = u.map := by
  let _ := (inferInstance : FiniteDimensional ℝ E)
  let _ := boundarylessI
  let _ := t2Q
  let _ := compactQ
  obtain ⟨V, hV, hbound⟩ := smooth_disk_edist_bound g u
  refine ⟨⟨u.map, ?_⟩, rfl⟩
  refine ⟨NNReal.mk V hV, ?_⟩
  intro z w
  simpa only [ENNReal.ofReal_eq_coe_nnreal hV] using hbound z w

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
theorem trace_interpolation_annulus (g : SmoothRiemannianMetric I Q)
    (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (σ : SmoothWeaklyMonotoneCircleMap) :
    ∃ A : LipschitzAnnulus g,
      (∀ (s : Icc (0 : ℝ) 1) (x : ℝ),
        A.map (s, (x : Surgery.Topology.Circle)) =
          γ (((1 - (s : ℝ)) * σ.lift x + (s : ℝ) * x : ℝ) : Surgery.Topology.Circle)) ∧
      (∀ θ, A.map (⟨0, by simp⟩, θ) = γ (σ.map θ)) ∧
      (∀ θ, A.map (⟨1, by simp⟩, θ) = γ θ) ∧
      (∀ z ∈ annulusRectangle,
        parametricJacobian g (annulusExtension A.map) annulusRectangle z = 0) ∧
      annulusArea g A.map = 0 := by
  obtain ⟨L, hL⟩ := interpolationCircle_lipschitz σ
  obtain ⟨K, hK⟩ := RegularLoop.isLipschitz g γ
  let amap : C(Annulus, Q) :=
    ⟨fun z => γ (interpolationCircle σ z),
      γ.toContinuousLoop.continuous.comp hL.continuous⟩
  have halip : ∃ C : ℝ≥0, ∀ z w : Annulus,
      riemannianEDistOf g (amap z) (amap w) ≤ (C : ℝ≥0∞) * edist z w := by
    refine ⟨K * L, fun z w => ?_⟩
    calc
      _ ≤ (K : ℝ≥0∞) * edist (interpolationCircle σ z) (interpolationCircle σ w) :=
        hK _ _
      _ ≤ (K : ℝ≥0∞) * ((L : ℝ≥0∞) * edist z w) :=
        mul_le_mul' le_rfl (hL z w)
      _ = ((K * L : ℝ≥0) : ℝ≥0∞) * edist z w := by rw [ENNReal.coe_mul, mul_assoc]
  let A : LipschitzAnnulus g := ⟨amap, halip⟩
  have hformula (s : Icc (0 : ℝ) 1) (x : ℝ) :
      A.map (s, (x : Surgery.Topology.Circle)) =
        γ (((1 - (s : ℝ)) * σ.lift x + (s : ℝ) * x : ℝ) : Surgery.Topology.Circle) := by
    change γ (interpolationCircle σ (s, (x : Surgery.Topology.Circle))) = _
    rw [interpolationCircle_coe]
  have hzero (theta : Surgery.Topology.Circle) :
      A.map (⟨0, by simp⟩, theta) = γ (σ.map theta) := by
    refine QuotientAddGroup.induction_on theta ?_
    intro x
    rw [hformula, σ.lift_eq]
    simp
  have hone (theta : Surgery.Topology.Circle) :
      A.map (⟨1, by simp⟩, theta) = γ theta := by
    refine QuotientAddGroup.induction_on theta ?_
    intro x
    rw [hformula]
    simp
  let phase : ℂ → ℝ := fun z => (1 - z.re) * σ.lift z.im + z.re * z.im
  have hphase : ContDiff ℝ ∞ phase :=
    ((contDiff_const.sub Complex.reCLM.contDiff).mul
      (σ.smooth_lift.comp Complex.imCLM.contDiff)).add
      (Complex.reCLM.contDiff.mul Complex.imCLM.contDiff)
  have hext : EqOn (annulusExtension A.map) (loopLift γ.toContinuousLoop ∘ phase)
      annulusRectangle := by
    intro z hz
    rw [annulusExtension_agrees _ hz]
    exact hformula ⟨z.re, hz.1⟩ z.im
  have hjac (z : ℂ) (hz : z ∈ annulusRectangle) :
      parametricJacobian g (annulusExtension A.map) annulusRectangle z = 0 := by
    rw [parametricJacobian_congr_on g hext hz]
    exact curve_phase_jacobian_zero g (loopLift γ.toContinuousLoop) phase annulusRectangle z
      (hγ.mdifferentiable (by simp) (phase z))
      ((hphase.contMDiff.mdifferentiable (by simp) z).mdifferentiableWithinAt)
      (rectangle_uniqueMDiff z hz)
  refine ⟨A, hformula, hzero, hone, hjac, ?_⟩
  have hrect : MeasurableSet annulusRectangle := by unfold annulusRectangle; measurability
  change (∫ z in annulusRectangle,
    parametricJacobian g (annulusExtension A.map) annulusRectangle z) = 0
  calc
    _ = ∫ _z in annulusRectangle, (0 : ℝ) := setIntegral_congr_fun hrect hjac
    _ = 0 := integral_zero _ _

theorem zero_area_trace_annulus (g : SmoothRiemannianMetric I Q)
    (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (σ : SmoothWeaklyMonotoneCircleMap) (u : LipschitzDisk g)
    (htrace : ∀ θ, u.map (diskBoundary θ) = γ (σ.map θ)) :
    ∃ v : DiskCompetitor g γ.toContinuousLoop, diskArea g v.1.map = diskArea g u.map := by
  obtain ⟨A, _, hzero, hone, _, harea⟩ := trace_interpolation_annulus g γ hγ σ
  obtain ⟨v, hv⟩ := disk_annulus_gluing g (γ.toContinuousLoop.comp σ.map)
    γ.toContinuousLoop ⟨u, htrace⟩ A hzero hone
  exact ⟨v, by simpa only [harea, add_zero] using hv⟩

theorem smooth_exact_disk_density (g : SmoothRiemannianMetric I Q)
    (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (v : DiskCompetitor g γ.toContinuousLoop) :
    ∃ w : ℕ → SmoothDisk (I := I) (Q := Q),
      (∀ j θ, (w j).map (diskBoundary θ) = γ θ) ∧
      Filter.Tendsto (fun j => diskArea g (w j).map) Filter.atTop (𝓝 (diskArea g v.1.map)) := by
  classical
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let _ : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    Diffeomorph.pullbackMetricCross g c.equiv.symm
  let fc : C(Q, c.Q) := ⟨c.equiv, c.equiv.continuous⟩
  let γ' : Surgery.Topology.ContinuousFreeLoop c.Q := fc.comp γ.toContinuousLoop
  let v' : C(Disk, c.Q) := fc.comp v.1.map
  have hγ' : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞
      (fun t : ℝ => γ' (t : Surgery.Topology.Circle)) :=
    c.equiv.contMDiff.comp hγ
  have hv' : v' ∈ Geometry.spanningDiskCompetitors g' γ' := by
    apply (mem_spanningDiskCompetitors_iff g' γ' v').mpr
    refine ⟨fun θ => ?_, ?_⟩
    · exact congrArg c.equiv (v.2 θ)
    · obtain ⟨L, hL⟩ := v.1.isLipschitz
      refine ⟨L, fun z w => ?_⟩
      rw [Geometry.Metric.edistOf_pullbackMetricCross]
      simpa only [v', fc, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
        Diffeomorph.symm_apply_apply] using hL z w
  obtain ⟨vj, Uj, hdata, htend⟩ :=
    Geometry.exists_smooth_spanning_disks_smooth_extension_tendsto_area g' hγ' hv'
  let w : ℕ → SmoothDisk (I := I) (Q := Q) := fun j =>
    { map := ⟨fun z => c.equiv.symm (vj j z), c.equiv.symm.continuous.comp (vj j).continuous⟩
      smooth z := by
        obtain ⟨heq, N, hN, hDN, hUN⟩ := (hdata j).1
        refine ⟨{
          map := fun y => c.equiv.symm (Uj j y)
          domain := N
          isOpen_domain := hN
          mem_domain := hDN z.property
          smooth := c.equiv.symm.contMDiff.comp_contMDiffOn hUN
          agrees := ?_ }⟩
        intro y hy
        exact (congrArg c.equiv.symm (heq ⟨y, hy.2⟩)).trans
          (diskExtension_coe (fun z : Disk => c.equiv.symm (vj j z)) ⟨y, hy.2⟩).symm }
  have harea (u : C(Disk, c.Q)) :
      diskArea g (fun z => c.equiv.symm (u z)) = Geometry.riemannianDiskArea g' u := by
    rw [← diskArea_pullbackDiffeo g c.equiv.symm u, diskArea_eq_riemannianDiskArea]
  have hlim : Geometry.riemannianDiskArea g' v' = diskArea g v.1.map := by
    rw [← harea]
    congr 1
  refine ⟨w, ?_, ?_⟩
  · intro j θ
    change c.equiv.symm (vj j (diskBoundary θ)) = γ θ
    rw [(diskTrace_eq_iff (vj j) γ').mp (hdata j).2 θ]
    exact c.equiv.symm_apply_apply (γ θ)
  · have hw j : diskArea g (w j).map = Geometry.riemannianDiskArea g' (vj j) :=
      harea (vj j)
    simpa only [hw, hlim] using htend


def IsSignedWeaklyMonotoneTrace (u : Disk → Q) (γ : Surgery.Topology.ContinuousFreeLoop Q) : Prop :=
  ∃ φ : ℝ → ℝ, Continuous φ ∧
    ((Monotone φ ∧ ∀ t, φ (t + 1) = φ t + 1) ∨
      (Antitone φ ∧ ∀ t, φ (t + 1) = φ t - 1)) ∧
    ∀ t : ℝ, u (diskBoundary (t : Surgery.Topology.Circle)) = γ (φ t : Surgery.Topology.Circle)

omit boundarylessI t2Q compactQ in
def diskReflection (z : Disk) : Disk :=
  ⟨star (z : ℂ), by simpa only [Metric.mem_closedBall, dist_zero_right, norm_star] using z.property⟩


section PlateauTracedisk

omit boundarylessI t2Q compactQ

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem contDiff_star : ContDiff ℝ ∞ (fun z : ℂ => star z) := by
  have h : (fun z : ℂ => star z) = ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext z
    exact congrFun Complex.star_def z
  rw [h]
  exact Complex.conjCLE.contDiff

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem contMDiff_star : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (fun z : ℂ => star z) :=
  contDiff_star.contMDiff

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem mfderivWithin_star (s : Set ℂ) {z : ℂ} (hz : UniqueDiffWithinAt ℝ s z) :
    mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => star w) s z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  have h : (fun w : ℂ => star w) = ⇑(Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
    funext w
    exact congrFun Complex.star_def w
  rw [h, mfderivWithin_eq_fderivWithin]
  exact (Complex.conjCLE.hasFDerivAt (x := z)).hasFDerivWithinAt.fderivWithin hz

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem star_mem_closedBall {z : ℂ} (hz : z ∈ Metric.closedBall (0 : ℂ) 1) :
    star z ∈ Metric.closedBall (0 : ℂ) 1 := by
  simpa only [Metric.mem_closedBall, dist_zero_right, norm_star] using hz

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem diskReflection_involutive (z : Disk) : diskReflection (diskReflection z) = z := by
  refine Subtype.ext ?_
  simp only [diskReflection, star_star]

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem diskReflection_lipschitz : LipschitzWith 1 diskReflection := by
  apply LipschitzWith.of_dist_le_mul
  intro z w
  rw [Subtype.dist_eq, Subtype.dist_eq, NNReal.coe_one, one_mul]
  change dist (star (z : ℂ)) (star (w : ℂ)) ≤ dist (z : ℂ) (w : ℂ)
  exact (Complex.isometry_conj.dist_eq _ _).le

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem diskReflection_continuous : Continuous diskReflection :=
  diskReflection_lipschitz.continuous

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private def diskReflectionHomeo : Disk ≃ₜ Disk where
  toFun := diskReflection
  invFun := diskReflection
  left_inv := diskReflection_involutive
  right_inv := diskReflection_involutive
  continuous_toFun := diskReflection_continuous
  continuous_invFun := diskReflection_continuous

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem diskReflectionHomeo_symm : diskReflectionHomeo.symm = diskReflectionHomeo := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] t2Q compactQ [IsManifold I ∞ Q] in
private theorem diskExtension_comp_diskReflection (u : SmoothDisk (I := I) (Q := Q)) :
    diskExtension (fun z : Disk => u.map (diskReflection z)) =
      diskExtension u.map ∘ (fun z : ℂ => star z) := by
  funext z
  by_cases hz : z ∈ Metric.closedBall (0 : ℂ) 1
  · have hz' : star z ∈ Metric.closedBall (0 : ℂ) 1 := star_mem_closedBall hz
    have h1 : diskExtension (fun z : Disk => u.map (diskReflection z)) z =
        u.map (diskReflection ⟨z, hz⟩) := diskExtension_coe _ ⟨z, hz⟩
    have h2 : diskReflection (⟨z, hz⟩ : Disk) = ⟨star z, hz'⟩ := Subtype.ext rfl
    have h3 : u.map (⟨star z, hz'⟩ : Disk) = diskExtension u.map (star z) :=
      (diskExtension_coe u.map ⟨star z, hz'⟩).symm
    rw [Function.comp_apply, h1, h2, h3]
  · have hz' : star z ∉ Metric.closedBall (0 : ℂ) 1 := fun h =>
      hz (by simpa only [star_star] using star_mem_closedBall h)
    have hdc : diskReflection diskCenter = diskCenter := by
      refine Subtype.ext ?_
      simp only [diskReflection, diskCenter, star_zero]
    rw [Function.comp_apply]
    simp only [diskExtension, dite_eq_right hz, dite_eq_right hz', hdc]

omit [I.Boundaryless] t2Q compactQ in
def SmoothDisk.diskReflection (u : SmoothDisk (I := I) (Q := Q)) :
    SmoothDisk (I := I) (Q := Q) where
  map := ⟨fun z : Disk => u.map (Width.diskReflection z),
    u.map.continuous.comp diskReflection_continuous⟩
  smooth z := by
    obtain ⟨F⟩ := u.smooth (Width.diskReflection z)
    exact ⟨{
      map := fun w : ℂ => F.map (star w)
      domain := star ⁻¹' F.domain
      isOpen_domain := F.isOpen_domain.preimage contDiff_star.continuous
      mem_domain := F.mem_domain
      smooth := F.smooth.comp
        ((contMDiffOn_univ.mpr contMDiff_star).mono (subset_univ _)) (fun _ hw => hw)
      agrees := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := hw
        have hball : star w ∈ Metric.closedBall (0 : ℂ) 1 := star_mem_closedBall hw2
        exact (F.agrees ⟨hw1, hball⟩).trans
          (congrFun (diskExtension_comp_diskReflection u) w).symm }⟩

omit [FiniteDimensional ℝ E] [I.Boundaryless] t2Q compactQ [IsManifold I ∞ Q] in
theorem SmoothDisk.diskReflection_map (u : SmoothDisk (I := I) (Q := Q)) (z : Disk) :
    (SmoothDisk.diskReflection u).map z = u.map (Width.diskReflection z) := rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] t2Q compactQ [IsManifold I ∞ Q] in
private theorem diskExtension_diskReflection (u : SmoothDisk (I := I) (Q := Q)) :
    diskExtension (⇑(SmoothDisk.diskReflection u).map) =
      diskExtension u.map ∘ (fun z : ℂ => star z) :=
  diskExtension_comp_diskReflection u

omit [FiniteDimensional ℝ E] [I.Boundaryless] t2Q compactQ [IsManifold I ∞ Q] in
theorem SmoothDisk.differential_diskReflection (u : SmoothDisk (I := I) (Q := Q))
    (z : Disk) (v : ℂ) :
    (SmoothDisk.diskReflection u).differential z v =
      u.differential (Width.diskReflection z) ((Complex.conjCLE : ℂ →L[ℝ] ℂ) v) := by
  have hz : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) (Metric.closedBall (0 : ℂ) 1) (z : ℂ) :=
    (disk_uniqueDiffWithinAt z).uniqueMDiffWithinAt
  have hg : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I (diskExtension u.map)
      (Metric.closedBall (0 : ℂ) 1) ((Width.diskReflection z : Disk) : ℂ) :=
    (u.contMDiffOn_extension _ (star_mem_closedBall z.property)).mdifferentiableWithinAt
      (by simp)
  have hf : MDifferentiableWithinAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => star w)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) :=
    (contMDiff_star.mdifferentiableAt (by simp)).mdifferentiableWithinAt
  have hmap : Metric.closedBall (0 : ℂ) 1 ⊆ (fun w : ℂ => star w) ⁻¹'
      Metric.closedBall (0 : ℂ) 1 := fun w hw => star_mem_closedBall hw
  have hext : diskExtension (⇑(SmoothDisk.diskReflection u).map) =
      diskExtension u.map ∘ (fun w : ℂ => star w) := diskExtension_diskReflection u
  unfold SmoothDisk.differential
  rw [hext]
  rw [mfderivWithin_comp (z : ℂ) hg hf hmap hz]
  erw [ContinuousLinearMap.comp_apply, mfderivWithin_star _ hz.uniqueDiffWithinAt]
  rfl

section ReflectionConformal

omit [FiniteDimensional ℝ E] [I.Boundaryless] t2Q compactQ [IsManifold I ∞ Q] in
private theorem conjCLE_one : (Complex.conjCLE : ℂ →L[ℝ] ℂ) (1 : ℂ) = 1 := by
  change Complex.conjCLE (1 : ℂ) = 1
  rw [Complex.conjCLE_apply, map_one]

omit [FiniteDimensional ℝ E] [I.Boundaryless] t2Q compactQ [IsManifold I ∞ Q] in
private theorem conjCLE_I : (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I = -Complex.I := by
  change Complex.conjCLE Complex.I = -Complex.I
  rw [Complex.conjCLE_apply, Complex.conj_I]

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
private theorem inner_neg_neg (g : SmoothRiemannianMetric I Q) (p : Q)
    (a b : TangentSpace I p) : g.inner p (-a) (-b) = g.inner p a b := by
  simp

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
private theorem inner_neg_right (g : SmoothRiemannianMetric I Q) (p : Q)
    (a b : TangentSpace I p) : g.inner p a (-b) = -g.inner p a b := by
  simp

omit [FiniteDimensional ℝ E] [I.Boundaryless] t2Q compactQ [IsManifold I ∞ Q] in
private theorem eq_mp_neg {A : Type*} [AddGroup A] (h : A = A) (x : A) :
    h.mp (-x) = -(h.mp x) := by
  cases h
  rfl

omit [FiniteDimensional ℝ E] [I.Boundaryless] t2Q compactQ [IsManifold I ∞ Q] in
private theorem SmoothDisk.differential_neg (u : SmoothDisk (I := I) (Q := Q))
    (z : Disk) (v : ℂ) : u.differential z (-v) = -u.differential z v := by
  unfold SmoothDisk.differential
  erw [map_neg]
  exact eq_mp_neg _ _

private def SmoothDisk.IsConformalAt (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) (z : Disk) : Prop :=
  g.inner (u.map z) (u.differential z (1 : ℂ)) (u.differential z Complex.I) = 0 ∧
    g.inner (u.map z) (u.differential z (1 : ℂ)) (u.differential z (1 : ℂ)) =
      g.inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
private theorem SmoothDisk.isConformal_iff_isConformalAt (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) :
    u.IsConformal g ↔ ∀ z, u.IsConformalAt g z := Iff.rfl

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
set_option backward.isDefEq.respectTransparency false in
private theorem SmoothDisk.isConformalAt_diskReflection (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) (z : Disk) :
    (SmoothDisk.diskReflection u).IsConformalAt g z ↔
      u.IsConformalAt g (Width.diskReflection z) := by
  have hd1 : (SmoothDisk.diskReflection u).differential z (1 : ℂ) =
      u.differential (Width.diskReflection z) (1 : ℂ) := by
    have h := SmoothDisk.differential_diskReflection u z (1 : ℂ)
    rwa [conjCLE_one] at h
  have hdI : (SmoothDisk.diskReflection u).differential z Complex.I =
      -u.differential (Width.diskReflection z) Complex.I := by
    have h := SmoothDisk.differential_diskReflection u z Complex.I
    rw [conjCLE_I] at h
    exact h.trans (SmoothDisk.differential_neg u (Width.diskReflection z) Complex.I)
  unfold SmoothDisk.IsConformalAt
  rw [SmoothDisk.diskReflection_map, hd1, hdI]
  constructor
  · intro h
    exact ⟨by simpa only [inner_neg_right, neg_eq_zero] using h.1,
      by simpa only [inner_neg_neg] using h.2⟩
  · intro h
    exact ⟨by simpa only [inner_neg_right, neg_eq_zero] using h.1,
      by simpa only [inner_neg_neg] using h.2⟩

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ in
theorem SmoothDisk.diskReflection_conformal_iff (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) :
    (SmoothDisk.diskReflection u).IsConformal g ↔ u.IsConformal g := by
  rw [SmoothDisk.isConformal_iff_isConformalAt, SmoothDisk.isConformal_iff_isConformalAt]
  constructor
  · intro h z
    have hz := (SmoothDisk.isConformalAt_diskReflection u g (Width.diskReflection z)).mp
      (h (Width.diskReflection z))
    rwa [diskReflection_involutive] at hz
  · intro h z
    exact (SmoothDisk.isConformalAt_diskReflection u g z).mpr (h (Width.diskReflection z))

end ReflectionConformal

section ReflectionHarmonic

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem mfderiv_star (z : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => star w) z =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) := by
  rw [mfderiv_eq_fderiv]
  exact (Complex.conjCLE.hasFDerivAt (x := z)).fderiv

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem star_add_one (z : ℂ) (t : ℝ) :
    star (z + t • (1 : ℂ)) = star z + t • (1 : ℂ) := by
  rw [Complex.real_smul]
  simp only [map_add, Complex.star_def, Complex.conj_ofReal, mul_one]

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem star_add_I (z : ℂ) (t : ℝ) :
    star (z + t • Complex.I) = star z + ((-1 : ℝ) * t) • Complex.I := by
  have h : star (z + t • Complex.I) = star z + t • star Complex.I := by
    change (Complex.conjCLE : ℂ →L[ℝ] ℂ) (z + t • Complex.I) =
      (Complex.conjCLE : ℂ →L[ℝ] ℂ) z + t • (Complex.conjCLE : ℂ →L[ℝ] ℂ) Complex.I
    rw [map_add, map_smul]
  have hI : star Complex.I = -Complex.I := by
    rw [Complex.star_def]
    exact Complex.conj_I
  rw [h, hI, smul_neg, neg_one_mul, neg_smul]

omit [FiniteDimensional ℝ E] boundarylessI t2Q compactQ [IsManifold I ∞ Q] in
private theorem mfderiv_comp_star (U : ℂ → Q) (z : ℂ) (v : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ => U (star w)) z v =
      mfderiv 𝓘(ℝ, ℂ) I U (star z) ((Complex.conjCLE : ℂ →L[ℝ] ℂ) v) := by
  by_cases hU : MDifferentiableAt 𝓘(ℝ, ℂ) I U (star z)
  · have hcomp := mfderiv_comp (x := z) (g := U) (f := fun w : ℂ => star w) hU
      (contMDiff_star.mdifferentiableAt (by simp))
    rw [mfderiv_star z] at hcomp
    exact congrArg (fun L : ℂ →L[ℝ] TangentSpace I (U (star z)) => L v) hcomp
  · have hc : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w : ℂ => U (star w)) z := by
      intro h
      have hi : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun w : ℂ => star w) (star z) :=
        contMDiff_star.mdifferentiableAt (by simp)
      have h' : MDifferentiableAt 𝓘(ℝ, ℂ) I (fun w : ℂ => U (star w)) (star (star z)) := by
        rw [star_star]
        exact h
      have heq : ((fun w : ℂ => U (star w)) ∘ (fun w : ℂ => star w)) = U := by
        funext w
        simp only [Function.comp_apply, star_star]
      exact hU (heq ▸ h'.comp (star z) hi)
    rw [mfderiv_zero_of_not_mdifferentiableAt hc, mfderiv_zero_of_not_mdifferentiableAt hU]
    rfl

omit boundarylessI t2Q compactQ in
private theorem diskLocalTension_comp_star (g : SmoothRiemannianMetric I Q)
    (U : ℂ → Q) (z : ℂ) :
    diskLocalTension g (fun w : ℂ => U (star w)) z = diskLocalTension g U (star z) := by
  have hcurve1 : (fun t : ℝ => (fun w : ℂ => U (star w)) (z + t • (1 : ℂ))) =
      fun t : ℝ => U (star z + t • (1 : ℂ)) :=
    funext fun t => congrArg U (star_add_one z t)
  have hfield1 : (fun t : ℝ =>
        mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ => U (star w)) (z + t • (1 : ℂ)) (1 : ℂ)) =
      fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) I U (star z + t • (1 : ℂ)) (1 : ℂ) := by
    funext t
    rw [mfderiv_comp_star, star_add_one z t, conjCLE_one]
  have hcurve2 : (fun t : ℝ => (fun w : ℂ => U (star w)) (z + t • Complex.I)) =
      fun t : ℝ => U (star z + ((-1 : ℝ) * t) • Complex.I) :=
    funext fun t => congrArg U (star_add_I z t)
  have hfield2 : (fun t : ℝ =>
        mfderiv 𝓘(ℝ, ℂ) I (fun w : ℂ => U (star w)) (z + t • Complex.I) Complex.I) =
      fun t : ℝ => (-1 : ℝ) •
        mfderiv 𝓘(ℝ, ℂ) I U (star z + ((-1 : ℝ) * t) • Complex.I) Complex.I := by
    funext t
    rw [mfderiv_comp_star, star_add_I z t, conjCLE_I]
    erw [map_neg, neg_one_smul]
  have hrev : covDerivAlong g (fun t : ℝ => U (star z + ((-1 : ℝ) * t) • Complex.I))
        (fun t : ℝ => (-1 : ℝ) •
          mfderiv 𝓘(ℝ, ℂ) I U (star z + ((-1 : ℝ) * t) • Complex.I) Complex.I) 0 =
      covDerivAlong g (fun t : ℝ => U (star z + t • Complex.I))
        (fun t : ℝ => mfderiv 𝓘(ℝ, ℂ) I U (star z + t • Complex.I) Complex.I) 0 := by
    let γ : ℝ → Q := fun t => U (star z + t • Complex.I)
    let V : ∀ t, TangentSpace I (γ t) :=
      fun t => mfderiv 𝓘(ℝ, ℂ) I U (star z + t • Complex.I) Complex.I
    have hγeq : (fun t : ℝ => U (star z + ((-1 : ℝ) * t) • Complex.I)) =
        fun t : ℝ => γ ((-1) * t) := by
      funext t
      rfl
    have hVeq : (fun t : ℝ => (-1 : ℝ) •
          mfderiv 𝓘(ℝ, ℂ) I U (star z + ((-1 : ℝ) * t) • Complex.I) Complex.I) =
        fun t : ℝ => (-1 : ℝ) • V ((-1) * t) := by
      funext t
      rfl
    rw [hγeq, hVeq, covDerivAlong_smul, covDeriv_comp_mul]
    simp only [neg_smul, one_smul, neg_neg]
    exact congrArg (fun t : ℝ => (covDerivAlong g γ V t : E)) (mul_zero (-1))
  unfold diskLocalTension
  rw [hcurve1, hfield1, hcurve2, hfield2, hrev]
  change _ + _ = _ + _
  exact congrArg₂ (fun x y : E => x + y) rfl rfl

private def SmoothDisk.IsHarmonicAt (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) (z : Disk) : Prop :=
  ∀ F : DiskLocalExtension (I := I) u.map z, diskLocalTension g F.map (z : ℂ) = 0

omit boundarylessI t2Q compactQ in
private theorem SmoothDisk.isHarmonic_iff_isHarmonicAt (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) :
    u.IsHarmonic g ↔ ∀ z, u.IsHarmonicAt g z := Iff.rfl

omit boundarylessI t2Q compactQ in
private theorem SmoothDisk.isHarmonicAt_diskReflection (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) (z : Disk) :
    (SmoothDisk.diskReflection u).IsHarmonicAt g z ↔
      u.IsHarmonicAt g (Width.diskReflection z) := by
  constructor
  · intro h F
    have hG := h {
      map := fun w : ℂ => F.map (star w)
      domain := star ⁻¹' F.domain
      isOpen_domain := F.isOpen_domain.preimage contDiff_star.continuous
      mem_domain := F.mem_domain
      smooth := F.smooth.comp
        ((contMDiffOn_univ.mpr contMDiff_star).mono (subset_univ _)) (fun _ hw => hw)
      agrees := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := hw
        have hball : star w ∈ Metric.closedBall (0 : ℂ) 1 := star_mem_closedBall hw2
        exact (F.agrees ⟨hw1, hball⟩).trans
          (congrFun (diskExtension_diskReflection u) w).symm }
    rwa [diskLocalTension_comp_star g F.map z] at hG
  · intro h G
    have hF := h {
      map := fun w : ℂ => G.map (star w)
      domain := star ⁻¹' G.domain
      isOpen_domain := G.isOpen_domain.preimage contDiff_star.continuous
      mem_domain := by
        simpa only [Set.mem_preimage, Width.diskReflection, star_star] using G.mem_domain
      smooth := G.smooth.comp
        ((contMDiffOn_univ.mpr contMDiff_star).mono (subset_univ _)) (fun _ hw => hw)
      agrees := by
        intro w hw
        obtain ⟨hw1, hw2⟩ := hw
        have hball : star w ∈ Metric.closedBall (0 : ℂ) 1 := star_mem_closedBall hw2
        have hd := (G.agrees ⟨hw1, hball⟩).trans
          (congrFun (diskExtension_diskReflection u) (star w))
        simpa only [Function.comp_apply, star_star] using hd }
    have hcomp : diskLocalTension g (fun w : ℂ => G.map (star w))
        ((Width.diskReflection z : Disk) : ℂ) = diskLocalTension g G.map (z : ℂ) := by
      rw [diskLocalTension_comp_star g G.map (Width.diskReflection z)]
      congr 1
      simp only [Width.diskReflection, star_star]
    exact hcomp.symm.trans hF

omit boundarylessI t2Q compactQ in
theorem SmoothDisk.diskReflection_harmonic_iff (u : SmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) :
    (SmoothDisk.diskReflection u).IsHarmonic g ↔ u.IsHarmonic g := by
  rw [SmoothDisk.isHarmonic_iff_isHarmonicAt, SmoothDisk.isHarmonic_iff_isHarmonicAt]
  constructor
  · intro h z
    have hz := (SmoothDisk.isHarmonicAt_diskReflection u g (Width.diskReflection z)).mp
      (h (Width.diskReflection z))
    rwa [diskReflection_involutive] at hz
  · intro h z
    exact (SmoothDisk.isHarmonicAt_diskReflection u g z).mpr (h (Width.diskReflection z))

end ReflectionHarmonic

section ReflectionArea

private theorem diskReflectionHomeo_lipschitz : LipschitzWith 1 ⇑diskReflectionHomeo :=
  diskReflection_lipschitz

include boundarylessI t2Q compactQ in
theorem diskArea_diskReflection (g : SmoothRiemannianMetric I Q)
    (u : SmoothDisk (I := I) (Q := Q)) :
    diskArea g (fun z : Disk => u.map (diskReflection z)) = diskArea g u.map := by
  obtain ⟨ul, hul⟩ := u.exists_lipschitz g
  have h1 : diskArea g (fun z : Disk => u.map (diskReflection z)) =
      diskArea g (fun z : Disk => ul.map (diskReflection z)) := by
    rw [hul]
  rw [h1, ← hul]
  exact diskArea_reparametrize g ul diskReflectionHomeo ⟨1, diskReflectionHomeo_lipschitz⟩
    ⟨1, by rw [diskReflectionHomeo_symm]; exact diskReflectionHomeo_lipschitz⟩

end ReflectionArea

section MonotoneTraceLift

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q]
  [IsManifold I ∞ Q] in
private theorem periodic_circle_coe {ψ : ℝ → ℝ} (hinc : ∀ t, ψ (t + 1) = ψ t + 1) :
    Function.Periodic (fun t : ℝ => (ψ t : Surgery.Topology.Circle)) 1 := by
  intro t
  change ((ψ (t + 1) : ℝ) : Surgery.Topology.Circle) = ((ψ t : ℝ) : Surgery.Topology.Circle)
  rw [hinc t, AddCircle.coe_add, AddCircle.coe_period, add_zero]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q]
  [IsManifold I ∞ Q] in
private def smoothWeaklyMonotoneCircleMapOfLift (ψ : ℝ → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hmono : Monotone ψ) (hinc : ∀ t, ψ (t + 1) = ψ t + 1) :
    SmoothWeaklyMonotoneCircleMap where
  map := ⟨(periodic_circle_coe hinc).lift, by
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous (fun x : ℝ =>
      (periodic_circle_coe hinc).lift (x : Surgery.Topology.Circle))
    simpa only [Function.Periodic.lift_coe] using!
      (continuous_quotient_mk'.comp hψ.continuous :
        Continuous (fun x : ℝ => (ψ x : Surgery.Topology.Circle)))⟩
  lift := ψ
  smooth_lift := hψ
  monotone_lift := hmono
  increment := hinc
  lift_eq := fun t => Function.Periodic.lift_coe (periodic_circle_coe hinc) t

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] in
private theorem contMDiff_diskBoundary_coe :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t : ℝ => (diskBoundary (t : Surgery.Topology.Circle) : ℂ)) := by
  let _ := (Complex.finrank_real_complex_fact : Fact (Module.finrank ℝ ℂ = 1 + 1))
  have h1 : ContMDiff 𝓘(ℝ, ℝ) (𝓡 1) ∞
      (fun t : ℝ => Circle.exp (2 * Real.pi * t)) :=
    contMDiff_circleExp.comp (contDiff_const.mul contDiff_id).contMDiff
  have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞
      (fun t : ℝ => ((Circle.exp (2 * Real.pi * t) : Circle) : ℂ)) :=
    (contMDiff_coe_sphere (E := ℂ) (n := 1) (m := ∞)).comp h1
  exact h2.congr fun t => diskBoundary_coe t

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q]
  [IsManifold I ∞ Q] in
private theorem contMDiff_trace (u : SmoothDisk (I := I) (Q := Q)) :
    ContMDiff 𝓘(ℝ, ℝ) I ∞
      (fun t : ℝ => u.map (diskBoundary (t : Surgery.Topology.Circle))) := by
  have h := (u.contMDiffOn_extension).comp_contMDiff contMDiff_diskBoundary_coe
    (fun t => (diskBoundary (t : Surgery.Topology.Circle)).property)
  exact h.congr fun t => (diskExtension_coe u.map (diskBoundary (t : Surgery.Topology.Circle))).symm

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q]
  [IsManifold I ∞ Q] in
private theorem injective_of_apply_one_ne_zero {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : ℝ →L[ℝ] W) (h : L 1 ≠ 0) : Function.Injective L := by
  intro a b hab
  have hz : (a - b) • L 1 = 0 := by
    rw [← map_smul, smul_eq_mul, mul_one, map_sub, hab, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_right h)

omit [FiniteDimensional ℝ E] [I.Boundaryless] [T2Space Q] [CompactSpace Q]
  [IsManifold I ∞ Q] in
private theorem diskReflection_diskBoundary (θ : Surgery.Topology.Circle) :
    diskReflection (diskBoundary θ) = diskBoundary (-θ) := by
  refine Subtype.ext ?_
  have hneg : ((AddCircle.toCircle (-θ) : ℂ)) = ((AddCircle.toCircle θ : ℂ))⁻¹ := by
    rw [AddCircle.toCircle_neg, Circle.coe_inv]
  have hinv : ((AddCircle.toCircle θ : ℂ))⁻¹ =
      star (AddCircle.toCircle θ : ℂ) := by
    rw [Complex.inv_eq_conj (Circle.norm_coe (AddCircle.toCircle θ))]
    exact (congrFun Complex.star_def _).symm
  simp only [diskReflection, diskBoundary, Subtype.coe_mk]
  rw [hneg, hinv]

omit [I.Boundaryless] [T2Space Q] [CompactSpace Q] in
private theorem contDiff_signed_trace_lift (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (himm : ∀ t : ℝ, loopVelocity (I := I) γ.toContinuousLoop t ≠ 0)
    (u : SmoothDisk (I := I) (Q := Q)) (φ : ℝ → ℝ) (hφ : Continuous φ)
    (htrace : ∀ t : ℝ,
      u.map (diskBoundary (t : Surgery.Topology.Circle)) = γ (φ t : Surgery.Topology.Circle)) :
    ContDiff ℝ ∞ φ := by
  rw [contDiff_iff_contDiffAt]
  intro x
  refine Geometry.contDiffAt_parameterLift_of_manifoldImmersion
    (I := I) (E := ℝ) (G := ℝ) (M := Q)
    (f := loopLift γ.toContinuousLoop) (ψ := φ) (x := x) hγ ?_ hφ.continuousAt ?_
  · exact injective_of_apply_one_ne_zero _ (himm (φ x))
  · have htr : ContMDiffAt 𝓘(ℝ, ℝ) I ∞
        (fun t : ℝ => u.map (diskBoundary (t : Surgery.Topology.Circle))) x :=
      (contMDiff_trace u).contMDiffAt
    exact htr.congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun t => (htrace t).symm)

end MonotoneTraceLift


end PlateauTracedisk

theorem smooth_monotone_trace (g : SmoothRiemannianMetric I Q)
    (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hemb : Topology.IsEmbedding (γ : Surgery.Topology.Circle → Q))
    (himm : ∀ t : ℝ, loopVelocity (I := I) γ.toContinuousLoop t ≠ 0)
    (u : SmoothDisk (I := I) (Q := Q)) (htrace : IsSignedWeaklyMonotoneTrace u.map γ.toContinuousLoop) :
    ∃ v : SmoothDisk (I := I) (Q := Q), ∃ σ : SmoothWeaklyMonotoneCircleMap,
      ((∀ z, v.map z = u.map z) ∨ (∀ z, v.map z = u.map (diskReflection z))) ∧
      (∀ θ, v.map (diskBoundary θ) = γ (σ.map θ)) ∧
      diskArea g v.map = diskArea g u.map ∧
      (v.IsConformal g ↔ u.IsConformal g) ∧ (v.IsHarmonic g ↔ u.IsHarmonic g) := by
  obtain ⟨φ, hφcont, hφmono, hφtrace⟩ := htrace
  have hφsmooth : ContDiff ℝ ∞ φ :=
    contDiff_signed_trace_lift γ hγ himm u φ hφcont hφtrace
  rcases hφmono with ⟨hmono, hinc⟩ | ⟨hanti, hinc⟩
  · let σ := smoothWeaklyMonotoneCircleMapOfLift φ hφsmooth hmono hinc
    refine ⟨u, σ, Or.inl fun z => rfl, ?_, rfl, Iff.rfl, Iff.rfl⟩
    intro θ
    refine QuotientAddGroup.induction_on θ ?_
    intro t
    have hmap : σ.map (t : Surgery.Topology.Circle) = (φ t : Surgery.Topology.Circle) := by
      dsimp only [σ, smoothWeaklyMonotoneCircleMapOfLift]
      exact hemb.injective
        (congrArg γ (Function.Periodic.lift_coe (periodic_circle_coe hinc) t))
    rw [hmap]
    exact hφtrace t
  · have hψ : ContDiff ℝ ∞ (fun t : ℝ => φ (-t)) := hφsmooth.comp contDiff_id.neg
    have hmono' : Monotone (fun t : ℝ => φ (-t)) := fun a b hab => hanti (neg_le_neg hab)
    have hinc' : ∀ t, φ (-(t + 1)) = φ (-t) + 1 := by
      intro t
      have h := hinc (-t - 1)
      have h1 : (-t - 1 : ℝ) + 1 = -t := by ring
      have h2 : -(t + 1) = -t - 1 := by ring
      rw [h1] at h
      rw [h2]
      linarith
    let σ := smoothWeaklyMonotoneCircleMapOfLift (fun t : ℝ => φ (-t)) hψ hmono' hinc'
    refine ⟨SmoothDisk.diskReflection u, σ,
      Or.inr fun z => SmoothDisk.diskReflection_map u z, ?_, ?_,
      SmoothDisk.diskReflection_conformal_iff u g, SmoothDisk.diskReflection_harmonic_iff u g⟩
    · intro θ
      refine QuotientAddGroup.induction_on θ ?_
      intro t
      have hmap : σ.map (t : Surgery.Topology.Circle) = ((φ (-t) : ℝ) : Surgery.Topology.Circle) := by
        dsimp only [σ, smoothWeaklyMonotoneCircleMapOfLift]
        exact hemb.injective (congrArg γ (Function.Periodic.lift_coe
          (periodic_circle_coe (ψ := fun t : ℝ => φ (-t)) hinc') t))
      rw [hmap]
      rw [SmoothDisk.diskReflection_map, diskReflection_diskBoundary, ← AddCircle.coe_neg,
        hφtrace (-t)]
    · have hmap : (⇑(SmoothDisk.diskReflection u).map : Disk → Q) =
          fun z : Disk => u.map (diskReflection z) := by
        funext z
        exact SmoothDisk.diskReflection_map u z
      rw [hmap, diskArea_diskReflection]

theorem conformal_disk_attains_exact_area (g : SmoothRiemannianMetric I Q)
    (γ : RegularLoop I Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) I ∞ (loopLift γ.toContinuousLoop))
    (hctr : Surgery.Topology.IsContractibleLoop γ.toContinuousLoop)
    (u : SmoothDisk (I := I) (Q := Q)) (σ : SmoothWeaklyMonotoneCircleMap)
    (htrace : ∀ θ, u.map (diskBoundary θ) = γ (σ.map θ))
    (hmin : ∀ v : SmoothDisk (I := I) (Q := Q),
      (∀ θ, v.map (diskBoundary θ) = γ θ) → diskArea g u.map ≤ diskArea g v.map) :
    diskArea g u.map = leastArea g γ.toContinuousLoop hctr (γ.isLipschitz g) := by
  apply le_antisymm
  · apply le_csInf (competitorAreas_nonempty g γ.toContinuousLoop hctr (γ.isLipschitz g))
    rintro _ ⟨v, rfl⟩
    obtain ⟨w, htracew, hlim⟩ := smooth_exact_disk_density g γ hγ v
    exact ge_of_tendsto' hlim (fun j => hmin (w j) (htracew j))
  · obtain ⟨ulip, hulip⟩ := u.exists_lipschitz g
    have htracelip : ∀ θ, ulip.map (diskBoundary θ) = γ (σ.map θ) := by
      simpa only [hulip] using htrace
    obtain ⟨v, hv⟩ := zero_area_trace_annulus g γ hγ σ ulip htracelip
    have hle := leastArea_le_competitor g γ.toContinuousLoop hctr (γ.isLipschitz g) v
    simpa only [hv, hulip] using hle


end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/Plateau.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentDisk.lean ======
section



noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

section SmoothExtension
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]

theorem smoothDisk_subtypeVal_iff (U : TopologicalSpace.Opens Q) (v : C(Disk, U)) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    (∃ u : SmoothDisk (I := I) (Q := U), u.map = v) ↔
      ∃ u : SmoothDisk (I := I) (Q := Q), ∀ z, u.map z = (v z : Q) := by
  classical
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  constructor
  · rintro ⟨u, hu⟩
    let w : C(Disk, Q) := ⟨fun z => (v z : Q), continuous_subtype_val.comp v.continuous⟩
    have hwsmooth : ∀ z : Disk, Nonempty (DiskLocalExtension (I := I) w z) := by
      intro z
      obtain ⟨F⟩ := u.smooth z
      refine ⟨{
        map := Subtype.val ∘ F.map
        domain := F.domain
        isOpen_domain := F.isOpen_domain
        mem_domain := F.mem_domain
        smooth := (contMDiff_subtype_val (I := I) (U := U)).comp_contMDiffOn F.smooth
        agrees := ?_ }⟩
      intro y hy
      have hh := congrArg (fun z : U => (z : Q)) (F.agrees hy)
      change (F.map y : Q) = diskExtension (Q := Q) (fun z => (v z : Q)) y
      simpa only [hu, diskExtension, dite_eq_left hy.2] using hh
    exact ⟨⟨w, hwsmooth⟩, fun _ => rfl⟩
  · rintro ⟨u, hu⟩
    have hvsmooth : ∀ z : Disk, Nonempty (DiskLocalExtension (I := I) v z) := by
      intro z
      obtain ⟨F⟩ := u.smooth z
      let S := F.domain ∩ F.map ⁻¹' (U : Set Q)
      have hS : IsOpen S := F.smooth.continuousOn.isOpen_inter_preimage F.isOpen_domain U.isOpen
      have hFz : F.map z = (v z : Q) := by
        calc
          F.map z = diskExtension u.map z := F.agrees ⟨F.mem_domain, z.property⟩
          _ = u.map z := diskExtension_coe u.map z
          _ = (v z : Q) := hu z
      have hzS : (z : ℂ) ∈ S := ⟨F.mem_domain, by
        change F.map (z : ℂ) ∈ U
        rw [hFz]
        exact (v z).property⟩
      let F0 : ℂ → U := fun y => if h : F.map y ∈ U then ⟨F.map y, h⟩ else v diskCenter
      have hF0 : EqOn (Subtype.val ∘ F0) F.map S := by
        intro y hy
        have hyU : F.map y ∈ U := hy.2
        simp only [Function.comp_apply, F0, dite_eq_left hyU]
      have hF0smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F0 S := by
        have hcompose : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Subtype.val ∘ F0) S :=
          (F.smooth.mono inter_subset_left).congr hF0
        intro y hy
        exact (ContMDiffWithinAt.subtypeVal_comp_iff U F0 S y).mp (hcompose y hy)
      refine ⟨{
        map := F0
        domain := S
        isOpen_domain := hS
        mem_domain := hzS
        smooth := hF0smooth
        agrees := ?_ }⟩
      intro y hy
      apply Subtype.ext
      have hFy := F.agrees ⟨hy.1.1, hy.2⟩
      have hFy' : F.map y = u.map (⟨y, hy.2⟩ : Disk) := by
        simpa only [diskExtension, dite_eq_left hy.2] using hFy
      have huv := hu (⟨y, hy.2⟩ : Disk)
      change (F0 y : Q) = ((diskExtension (Q := U) v y : U) : Q)
      have hF0y : (F0 y : Q) = F.map y := hF0 hy.1
      rw [hF0y]
      simpa only [diskExtension, dite_eq_left hy.2] using hFy'.trans huv
    exact ⟨⟨v, hvsmooth⟩, rfl⟩

end SmoothExtension

section Area
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [T2Space Q] in
theorem mdifferentiableWithinAt_subtypeVal_iff (U : TopologicalSpace.Opens Q)
    (u : ℂ → U) (s : Set ℂ) (z : ℂ) :
    MDifferentiableWithinAt 𝓘(ℝ, ℂ) I (Subtype.val ∘ u) s z ↔
      MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u s z :=
  ChartedSpace.liftPropWithinAt_subtypeVal_comp_iff ..

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [T2Space Q] in
theorem mfderivWithin_subtypeVal (U : TopologicalSpace.Opens Q)
    (u : ℂ → U) (s : Set ℂ) (z : ℂ)
    (hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u s z)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) s z) :
    mfderivWithin 𝓘(ℝ, ℂ) I (Subtype.val ∘ u) s z =
      mfderivWithin 𝓘(ℝ, ℂ) I u s z := by
  have h := mfderiv_comp_mfderivWithin z
    (hasMFDerivAt_subtype_val (I := I) U (u z)).mdifferentiableAt hu hs
  rw [mfderiv_subtype_val] at h
  exact h.trans (by ext v; rfl)

theorem parametricJacobian_subtypeVal (g : SmoothRiemannianMetric I Q)
    (U : TopologicalSpace.Opens Q) (u : ℂ → U) (s : Set ℂ) (z : ℂ)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) s z) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    parametricJacobian (g.restrictOpen U) u s z =
      parametricJacobian g (Subtype.val ∘ u) s z := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  by_cases hu : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I u s z
  · have hv := (mdifferentiableWithinAt_subtypeVal_iff U u s z).mpr hu
    have hd := mfderivWithin_subtypeVal U u s z hu hs
    simp only [parametricJacobian, ite_eq_left hu, ite_eq_left hv]
    rw [hd]
    rfl
  · have hv : ¬ MDifferentiableWithinAt 𝓘(ℝ, ℂ) I (Subtype.val ∘ u) s z :=
      fun h => hu ((mdifferentiableWithinAt_subtypeVal_iff U u s z).mp h)
    simp only [parametricJacobian, ite_eq_right hu, ite_eq_right hv]

omit [T2Space Q] in
theorem diskExtension_subtypeVal (U : TopologicalSpace.Opens Q) (u : Disk → U) :
    diskExtension (fun z => (u z : Q)) = Subtype.val ∘ diskExtension u := by
  funext z
  simp only [diskExtension, Function.comp_apply]
  split_ifs <;> rfl

theorem diskArea_subtypeVal (g : SmoothRiemannianMetric I Q)
    (U : TopologicalSpace.Opens Q) (u : C(Disk, U)) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    diskArea (g.restrictOpen U) u = diskArea g (fun z => (u z : Q)) := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  unfold diskArea
  apply setIntegral_congr_fun Metric.isClosed_closedBall.measurableSet
  intro z hz
  simp only [diskJacobian, diskExtension_subtypeVal]
  exact parametricJacobian_subtypeVal g U (diskExtension u) _ z
    (disk_uniqueDiffWithinAt (⟨z, hz⟩ : Disk)).uniqueMDiffWithinAt

end Area

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentDisk.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentDifferential.lean ======
section


noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Extinction.Width
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]
    [T2Space Q]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ Q] [T2Space Q] in
theorem differential_subtypeVal (U : TopologicalSpace.Opens Q)
    (v : SmoothDisk (I := I) (Q := U)) (u : SmoothDisk (I := I) (Q := Q))
    (hmap : ∀ z, u.map z = (v.map z : Q)) (z : Disk) (X : ℂ) :
    (v.differential z X : E) = (u.differential z X : E) := by
  have hext : diskExtension u.map = Subtype.val ∘ diskExtension v.map := by
    rw [show (u.map : Disk → Q) = (fun z => (v.map z : Q)) from funext hmap]
    exact diskExtension_subtypeVal U v.map
  have hv : MDifferentiableWithinAt 𝓘(ℝ, ℂ) I (diskExtension v.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) :=
    (v.contMDiffOn_extension z z.2).mdifferentiableWithinAt (by simp)
  have hd := mfderivWithin_subtypeVal U (diskExtension v.map)
    (Metric.closedBall (0 : ℂ) 1) (z : ℂ) hv
    (disk_uniqueDiffWithinAt z).uniqueMDiffWithinAt
  change mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension v.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) X =
    mfderivWithin 𝓘(ℝ, ℂ) I (diskExtension u.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) X
  rw [hext, hd]
  rfl


theorem conformal_subtypeVal (g : SmoothRiemannianMetric I Q)
    (U : TopologicalSpace.Opens Q)
    (v : SmoothDisk (I := I) (Q := U)) (u : SmoothDisk (I := I) (Q := Q))
    (hmap : ∀ z, u.map z = (v.map z : Q)) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    v.IsConformal (g.restrictOpen U) ↔ u.IsConformal g := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  have hd := differential_subtypeVal U v u hmap
  unfold SmoothDisk.IsConformal
  have hi (z : Disk) (X Y : ℂ) :
      (g.restrictOpen U).inner (v.map z) (v.differential z X) (v.differential z Y) =
      g.inner (u.map z) (u.differential z X) (u.differential z Y) := by
    change g.inner (v.map z : Q) (v.differential z X) (v.differential z Y) = _
    rw [hd z X, hd z Y, hmap z]
  simp only [hi]

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentDifferential.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/OpenConnection.lean ======
section


noncomputable section
open Bundle Manifold Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

theorem covDerivAlong_restrictOpen (g : SmoothRiemannianMetric I M) (U : Opens M)
    (gamma : ℝ → U) (V : ∀ t, TangentSpace I (gamma t)) (t : ℝ)
    (hgamma : ContinuousAt gamma t) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    (show TangentSpace I (gamma t : M) from covDerivAlong (g.restrictOpen U) gamma V t) =
      covDerivAlong g (fun s => (gamma s : M))
        (fun s => (show TangentSpace I (gamma s : M) from V s)) t := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  have hnear : ∀ᶠ s in 𝓝 t, (gamma s : M) ∈ (chartAt H (gamma t : M)).source :=
    ((continuous_subtype_val.continuousAt.comp hgamma).tendsto).eventually
      ((chartAt H (gamma t : M)).open_source.mem_nhds (mem_chart_source H (gamma t : M)))
  have hrep : chartRepAt gamma V t =ᶠ[𝓝 t]
      chartRepAt (fun s => (gamma s : M))
        (fun s => (show TangentSpace I (gamma s : M) from V s)) t := by
    filter_upwards [hnear] with s hs
    have hsU : gamma s ∈ (chartAt H (gamma t)).source := by
      rw [TopologicalSpace.Opens.chartAt_eq, OpenPartialHomeomorph.subtypeRestr_source]
      exact hs
    rw [chartRepAt_apply, chartRepAt_apply,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hsU,
      TangentBundle.continuousLinearMapAt_trivializationAt_eq_core hs,
      tangentCoordChange_opens (I := I) (gamma s) (gamma t) (gamma s)
        (mem_chart_source H (gamma s : M))]
    rfl
  have hsymm : (trivializationAt E (TangentSpace I (M := U)) (gamma t)).symmL ℝ (gamma t) =
      (trivializationAt E (TangentSpace I (M := M)) (gamma t : M)).symmL ℝ (gamma t : M) := by
    rw [TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H (gamma t)),
      TangentBundle.symmL_trivializationAt_eq_core (mem_chart_source H (gamma t : M)),
      tangentCoordChange_opens (I := I) (gamma t) (gamma t) (gamma t)
        (mem_chart_source H (gamma t : M))]
  have hcurve : chartCurve (I := I) (gamma t) gamma =
      chartCurve (I := I) (gamma t : M) (fun s => (gamma s : M)) := rfl
  unfold covDerivAlong
  rw [hsymm]
  unfold chartCovDerivAlong
  rw [hrep.deriv_eq, hrep.eq_of_nhds, hcurve]
  exact congrArg (fun z =>
    (trivializationAt E (TangentSpace I (M := M)) (gamma t : M)).symmL ℝ (gamma t : M)
      (deriv (chartRepAt (I := I) (fun s => (gamma s : M))
        (fun s => (show TangentSpace I (gamma s : M) from V s)) t) t + z))
    (Geodesic.contr_open g U (gamma t) _ _)

end DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/CurveShortening/OpenConnection.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentHarmonic.lean ======
section



noncomputable section
open Bundle Manifold Set Filter TopologicalSpace
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.CovariantDerivativeAlong
open DifferentialGeometry.Geometry.Riemannian.AlongCurve
open DifferentialGeometry.PDE.RicciFlow.Extinction.CurveShortening
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width
section Germ
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem covDerivAlong_congr_germ (g : SmoothRiemannianMetric I M)
    (gamma eta : ℝ → M)
    (V : ∀ s, TangentSpace I (gamma s)) (W : ∀ s, TangentSpace I (eta s)) (t : ℝ)
    (hcurve : gamma =ᶠ[𝓝 t] eta)
    (hfield : (fun s => (V s : E)) =ᶠ[𝓝 t] (fun s => (W s : E))) :
    (covDerivAlong g gamma V t : E) = (covDerivAlong g eta W t : E) := by
  let rep (p q : M) (v : E) : E :=
    (trivializationAt E (TangentSpace I) p).continuousLinearMapAt ℝ q
      (show TangentSpace I q from v)
  let out (p : M) (v : E) : E :=
    (trivializationAt E (TangentSpace I) p).symmL ℝ p v
  let conn (p : M) (u v w : E) : E := Geodesic.chartChristoffelContraction g p u v w
  have hpoint : gamma t = eta t := hcurve.eq_of_nhds
  have hrep : chartRepAt (I := I) gamma V t =ᶠ[𝓝 t]
      chartRepAt (I := I) eta W t := by
    filter_upwards [hcurve, hfield] with s hs hVs
    change rep (gamma t) (gamma s) (V s) = rep (eta t) (eta s) (W s)
    exact (congrArg₂ (fun p q => rep p q (V s : E)) hpoint hs).trans
      (congrArg (rep (eta t) (eta s)) hVs)
  have hchart : chartCurve (I := I) (gamma t) gamma =ᶠ[𝓝 t]
      chartCurve (I := I) (eta t) eta := by
    filter_upwards [hcurve] with s hs
    exact congrArg₂ (fun p q => extChartAt I p q) hpoint hs
  change out (gamma t) (deriv (chartRepAt (I := I) gamma V t) t +
      conn (gamma t) (deriv (chartCurve (I := I) (gamma t) gamma) t)
        (chartRepAt (I := I) gamma V t t) (chartCurve (I := I) (gamma t) gamma t)) =
    out (eta t) (deriv (chartRepAt (I := I) eta W t) t +
      conn (eta t) (deriv (chartCurve (I := I) (eta t) eta) t)
        (chartRepAt (I := I) eta W t t) (chartCurve (I := I) (eta t) eta t))
  rw [hrep.deriv_eq, hrep.eq_of_nhds, hchart.deriv_eq, hchart.eq_of_nhds]
  exact congrArg (fun p => out p (deriv (chartRepAt (I := I) eta W t) t +
    conn p (deriv (chartCurve (I := I) (eta t) eta) t)
      (chartRepAt (I := I) eta W t t) (chartCurve (I := I) (eta t) eta t))) hpoint

theorem diskLocalTension_congr_germ (g : SmoothRiemannianMetric I M)
    (F G : ℂ → M) (z : ℂ) (h : F =ᶠ[𝓝 z] G) :
    (diskLocalTension g F z : E) = (diskLocalTension g G z : E) := by
  have hline (v : ℂ) : Tendsto (fun t : ℝ => z + t • v) (𝓝 0) (𝓝 z) := by
    have hc : Continuous (fun t : ℝ => z + t • v) :=
      continuous_const.add (continuous_id.smul continuous_const)
    simpa only [zero_smul, add_zero] using hc.tendsto (0 : ℝ)
  have hd (v : ℂ) : (fun y : ℂ => (mfderiv 𝓘(ℝ, ℂ) I F y v : E)) =ᶠ[𝓝 z]
      (fun y : ℂ => (mfderiv 𝓘(ℝ, ℂ) I G y v : E)) := by
    filter_upwards [h.eventuallyEq_nhds] with y hy
    exact DFunLike.congr_fun (hy.mfderiv_eq (I := 𝓘(ℝ, ℂ)) (I' := I)) v
  have heq (v : ℂ) :
      (covDerivAlong g (fun t : ℝ => F (z + t • v))
        (fun t => mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) 0 : E) =
      (covDerivAlong g (fun t : ℝ => G (z + t • v))
        (fun t => mfderiv 𝓘(ℝ, ℂ) I G (z + t • v) v) 0 : E) := by
    apply covDerivAlong_congr_germ
    · exact h.comp_tendsto (hline v)
    · exact (hd v).comp_tendsto (hline v)
  change _ + _ = _ + _
  exact congrArg₂ (fun x y : E => x + y) (heq 1) (heq Complex.I)

theorem diskLocalTension_congr_of_eqOn (g : SmoothRiemannianMetric I M)
    {F G : ℂ → M} {U : Set ℂ} (hU : IsOpen U) (h : EqOn F G U) {z : ℂ} (hz : z ∈ U) :
    (diskLocalTension g F z : E) = (diskLocalTension g G z : E) :=
  diskLocalTension_congr_germ g F G z (eventuallyEq_of_mem (hU.mem_nhds hz) h)
end Germ

section OpenTarget
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q] [T2Space Q]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ Q] [T2Space Q] in
theorem mfderiv_subtypeVal (U : TopologicalSpace.Opens Q) (F : ℂ → U) (z : ℂ) :
    (mfderiv 𝓘(ℝ, ℂ) I (Subtype.val ∘ F) z : ℂ →L[ℝ] E) =
      (mfderiv 𝓘(ℝ, ℂ) I F z : ℂ →L[ℝ] E) := by
  have hi : MDifferentiableAt 𝓘(ℝ, ℂ) I (Subtype.val ∘ F) z ↔
      MDifferentiableAt 𝓘(ℝ, ℂ) I F z := by
    simpa only [mdifferentiableWithinAt_univ] using
      mdifferentiableWithinAt_subtypeVal_iff U F univ z
  by_cases hF : MDifferentiableAt 𝓘(ℝ, ℂ) I F z
  · have hd := mfderiv_comp z (hasMFDerivAt_subtype_val (I := I) U (F z)).mdifferentiableAt hF
    rw [mfderiv_subtype_val] at hd
    exact hd.trans (by ext v; rfl)
  · rw [mfderiv_zero_of_not_mdifferentiableAt hF,
      mfderiv_zero_of_not_mdifferentiableAt (fun h => hF (hi.mp h))]
    rfl


theorem tension_subtypeVal (g : SmoothRiemannianMetric I Q)
    (U : TopologicalSpace.Opens Q) (F : ℂ → U) (z : ℂ) (hF : ContinuousAt F z) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    (diskLocalTension (g.restrictOpen U) F z : E) =
      (diskLocalTension g (Subtype.val ∘ F) z : E) := by
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  have hd := mfderiv_subtypeVal (I := I) U F
  have heq (v : ℂ) :
      (covDerivAlong (g.restrictOpen U) (fun t : ℝ => F (z + t • v))
        (fun t => mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) 0 : E) =
      (covDerivAlong g (fun t : ℝ => (F (z + t • v) : Q))
        (fun t => mfderiv 𝓘(ℝ, ℂ) I (Subtype.val ∘ F) (z + t • v) v) 0 : E) := by
    have hc : ContinuousAt (fun t : ℝ => F (z + t • v)) 0 := by
      have hline : ContinuousAt (fun t : ℝ => z + t • v) 0 :=
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
      have hF0 : ContinuousAt F (z + (0 : ℝ) • v) := by
        simpa only [zero_smul, add_zero] using hF
      exact hF0.comp (f := fun t : ℝ => z + t • v) hline
    have hh := covDerivAlong_restrictOpen g U (fun t : ℝ => F (z + t • v))
      (fun t => mfderiv 𝓘(ℝ, ℂ) I F (z + t • v) v) 0 hc
    change @Eq E _ _ at hh
    change @Eq E _ _
    simpa only [hd] using! hh
  change _ + _ = _ + _
  exact congrArg₂ (fun x y : E => x + y) (heq 1) (heq Complex.I)

theorem harmonic_subtypeVal (g : SmoothRiemannianMetric I Q)
    (U : TopologicalSpace.Opens Q)
    (v : SmoothDisk (I := I) (Q := U)) (u : SmoothDisk (I := I) (Q := Q))
    (hmap : ∀ z, u.map z = (v.map z : Q)) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    v.IsHarmonic (g.restrictOpen U) ↔ u.IsHarmonic g := by
  classical
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  have hext : diskExtension u.map = Subtype.val ∘ diskExtension v.map := by
    rw [show (u.map : Disk → Q) = (fun z => (v.map z : Q)) from funext hmap]
    exact diskExtension_subtypeVal U v.map
  constructor
  · intro hv z F
    let S := F.domain ∩ F.map ⁻¹' (U : Set Q)
    have hS : IsOpen S := F.smooth.continuousOn.isOpen_inter_preimage F.isOpen_domain U.isOpen
    have hFz : F.map z = (v.map z : Q) := by
      calc
        F.map z = diskExtension u.map z := F.agrees ⟨F.mem_domain, z.property⟩
        _ = u.map z := diskExtension_coe u.map z
        _ = (v.map z : Q) := hmap z
    have hzS : (z : ℂ) ∈ S := ⟨F.mem_domain, by
      change F.map (z : ℂ) ∈ U
      rw [hFz]
      exact (v.map z).property⟩
    let F0 : ℂ → U := fun y => if h : F.map y ∈ U then ⟨F.map y, h⟩ else v.map diskCenter
    have hF0 : EqOn (Subtype.val ∘ F0) F.map S := by
      intro y hy
      have hyU : F.map y ∈ U := hy.2
      simp only [Function.comp_apply, F0, dite_eq_left hyU]
    have hF0smooth : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ F0 S := by
      have hcompose : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (Subtype.val ∘ F0) S :=
        (F.smooth.mono inter_subset_left).congr hF0
      intro y hy
      exact (ContMDiffWithinAt.subtypeVal_comp_iff U F0 S y).mp (hcompose y hy)
    let G : DiskLocalExtension (I := I) v.map z := {
      map := F0
      domain := S
      isOpen_domain := hS
      mem_domain := hzS
      smooth := hF0smooth
      agrees := by
        intro y hy
        apply Subtype.ext
        have hyF : F.map y = diskExtension u.map y := F.agrees ⟨hy.1.1, hy.2⟩
        have hy0 : (F0 y : Q) = F.map y := hF0 hy.1
        rw [hy0, hyF, hext]
        rfl }
    have hzero := hv z G
    change (diskLocalTension (g.restrictOpen U) F0 z : E) = 0 at hzero
    have hn := tension_subtypeVal g U F0 z
      ((hF0smooth z hzS).contMDiffAt (hS.mem_nhds hzS)).continuousAt
    have hgerm : Subtype.val ∘ F0 =ᶠ[𝓝 (z : ℂ)] F.map :=
      Filter.eventuallyEq_of_mem (hS.mem_nhds hzS) hF0
    have ht := diskLocalTension_congr_germ g (Subtype.val ∘ F0) F.map z hgerm
    exact ht.symm.trans (hn.symm.trans hzero)
  · intro hu z G
    let F : DiskLocalExtension (I := I) u.map z := {
      map := Subtype.val ∘ G.map
      domain := G.domain
      isOpen_domain := G.isOpen_domain
      mem_domain := G.mem_domain
      smooth := (contMDiff_subtype_val (I := I) (U := U)).comp_contMDiffOn G.smooth
      agrees := by
        intro y hy
        have hh := congrArg (fun q : U => (q : Q)) (G.agrees hy)
        rw [hext]
        exact hh }
    have hzero := hu z F
    change (diskLocalTension g (Subtype.val ∘ G.map) z : E) = 0 at hzero
    have hn := tension_subtypeVal g U G.map z
      ((G.smooth z G.mem_domain).contMDiffAt
        (G.isOpen_domain.mem_nhds G.mem_domain)).continuousAt
    exact hn.trans hzero
end OpenTarget
end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/ComponentHarmonic.lean ======

-- ====== begin DifferentialGeometry/Geometry/HarmonicMap/Closure.lean ======
section


noncomputable section
open Set Filter Bundle Manifold InnerProductSpace
open scoped Topology ContDiff Manifold
namespace DifferentialGeometry.Geometry
open Riemannian.Geodesic Riemannian.AlongCurve

private theorem mem_closure_inter_of_nhds {s r : Set ℂ} {z : ℂ}
    (hz : z ∈ closure s) (hr : r ∈ 𝓝 z) : z ∈ closure (s ∩ r) := by
  rw [mem_closure_iff_nhds] at hz ⊢
  intro t ht
  obtain ⟨w, ⟨hwt, hwr⟩, hws⟩ := hz (t ∩ r) (inter_mem ht hr)
  exact ⟨w, hwt, hws, hwr⟩

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [I.Boundaryless]

theorem planarTension_eq_zero_of_mem_closure (g : SmoothRiemannianMetric I M)
    {U : ℂ → M} {s : Set ℂ} {z : ℂ} (hz : z ∈ closure s)
    (hU : ContMDiffAt 𝓘(ℝ, ℂ) I 2 U z)
    (hH : ∀ w ∈ s, planarTension g U w = 0) : planarTension g U z = 0 := by
  let a := U z
  let X : ℂ → E := (extChartAt I a) ∘ U
  have hsrc : U z ∈ (chartAt H a).source := mem_chart_source H a
  have hX : ContDiffAt ℝ 2 X z :=
    ((contMDiffAt_extChartAt' (I := I) (n := 2) hsrc).comp z hU).contDiffAt
  have hDX (v : ℂ) : ContinuousAt (fun q => fderiv ℝ X q v) z :=
    ((hX.fderiv_right (m := 1) (by norm_num)).continuousAt).clm_apply continuousAt_const
  have hx : X z ∈ interior (extChartAt I a).target :=
    DifferentialGeometry.Integral.DivergenceTheorem.extChartAt_target_subset_interior_of_boundaryless
      a ((extChartAt I a).map_source (by simpa only [extChartAt_source] using hsrc))
  have hΓ (v : ℂ) : ContinuousAt (fun q => chartChristoffelContraction g a
      (fderiv ℝ X q v) (fderiv ℝ X q v) (X q)) z :=
    (contDiffAt_chartChristoffelContraction g a _ _ _ hx).continuousAt.comp
      (f := fun q => (fderiv ℝ X q v, fderiv ℝ X q v, X q))
      ((hDX v).prodMk ((hDX v).prodMk hX.continuousAt))
  let J : ℂ → E := fun q => Laplacian.laplacian X q +
    chartChristoffelContraction g a (fderiv ℝ X q 1) (fderiv ℝ X q 1) (X q) +
    chartChristoffelContraction g a (fderiv ℝ X q Complex.I) (fderiv ℝ X q Complex.I) (X q)
  have hJ : ContinuousAt J z := (hX.continuousAt_laplacian.add (hΓ 1)).add (hΓ Complex.I)
  let r := {q : ℂ | ContMDiffAt 𝓘(ℝ, ℂ) I 2 U q ∧ U q ∈ (chartAt H a).source}
  have hr : r ∈ 𝓝 z :=
    ((contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hU).and
      (hU.continuousAt.preimage_mem_nhds ((chartAt H a).open_source.mem_nhds hsrc))
  have hJzero : J z = 0 := hJ.continuousWithinAt.eq_const_of_mem_closure
    (mem_closure_inter_of_nhds hz hr) (by
      intro q hq
      have h := chart_planarTension g hq.2.1 hq.2.2
      change (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ (U q)
        (planarTension g U q) = J q at h
      rw [hH q hq.1, map_zero] at h
      exact h.symm)
  have h := chart_planarTension g hU hsrc
  change (trivializationAt E (TangentSpace I) a).continuousLinearMapAt ℝ (U z)
    (planarTension g U z) = J z at h
  rw [hJzero] at h
  have hb : U z ∈ (trivializationAt E (TangentSpace I) a).baseSet := by
    simpa only [TangentBundle.trivializationAt_baseSet] using hsrc
  have he := Trivialization.symmL_continuousLinearMapAt
    (trivializationAt E (TangentSpace I) a) (R := ℝ) hb (planarTension g U z)
  rw [h, map_zero] at he
  exact he.symm

omit [FiniteDimensional ℝ E] in
private theorem continuousAt_metric_mfderiv_pair
    (g : SmoothRiemannianMetric I M) {U : ℂ → M} {z : ℂ}
    (hU : ContMDiffAt 𝓘(ℝ, ℂ) I 1 U z) (v w : ℂ) :
    ContinuousAt (fun q => g.inner (U q) (mfderiv 𝓘(ℝ, ℂ) I U q v)
      (mfderiv 𝓘(ℝ, ℂ) I U q w)) z := by
  let Φ := (extChartAtPartialDiffeomorph I ∞ (U z)).symm
  let X : ℂ → E := Φ.symm ∘ U
  have hsrc : U z ∈ Φ.target := by
    change U z ∈ (extChartAt I (U z)).source
    simpa only [extChartAt_source] using mem_chart_source H (U z)
  have hX : ContDiffAt ℝ 1 X z :=
    (((Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds hsrc)).of_le
      (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).comp z hU).contDiffAt
  have hx : X z ∈ Φ.source := Φ.toOpenPartialHomeomorph.map_target hsrc
  have hB : ContinuousAt (pullbackMetricCoefficients g Φ) (X z) :=
    (contDiffOn_pullback_metric_coefficients g Φ.open_source Φ.contMDiffOn_toFun).continuousOn.continuousAt
      (Φ.open_source.mem_nhds hx)
  have hDX (v : ℂ) : ContinuousAt (fun q => fderiv ℝ X q v) z :=
    (hX.fderiv_right (m := 0) (by norm_num)).continuousAt.clm_apply continuousAt_const
  have hc : ContinuousAt (fun q => pullbackMetricCoefficients g Φ (X q)
      (fderiv ℝ X q v) (fderiv ℝ X q w)) z :=
    ((hB.comp hX.continuousAt).clm_apply (hDX v)).clm_apply (hDX w)
  apply hc.congr_of_eventuallyEq
  filter_upwards [(contMDiffAt_iff_contMDiffAt_nhds (by norm_num)).mp hU,
    hU.continuousAt.preimage_mem_nhds (Φ.open_target.mem_nhds hsrc)] with q hq hs
  exact (pullbackMetricCoefficients_fderiv_symm g Φ (hq.mdifferentiableAt (by norm_num)) hs v w).symm

omit [FiniteDimensional ℝ E] in
theorem conformal_mfderiv_of_mem_closure (g : SmoothRiemannianMetric I M)
    {U : ℂ → M} {s : Set ℂ} {z : ℂ} (hz : z ∈ closure s)
    (hU : ContMDiffAt 𝓘(ℝ, ℂ) I 1 U z)
    (ho : ∀ q ∈ s, g.inner (U q) (mfderiv 𝓘(ℝ, ℂ) I U q (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) I U q Complex.I) = 0)
    (he : ∀ q ∈ s, g.inner (U q) (mfderiv 𝓘(ℝ, ℂ) I U q (1 : ℂ))
      (mfderiv 𝓘(ℝ, ℂ) I U q (1 : ℂ)) =
      g.inner (U q) (mfderiv 𝓘(ℝ, ℂ) I U q Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U q Complex.I)) :
    g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0 ∧
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) := by
  refine ⟨(continuousAt_metric_mfderiv_pair g hU 1 Complex.I).continuousWithinAt.eq_const_of_mem_closure hz ho, ?_⟩
  apply sub_eq_zero.mp
  exact ((continuousAt_metric_mfderiv_pair g hU 1 1).sub
    (continuousAt_metric_mfderiv_pair g hU Complex.I Complex.I)).continuousWithinAt.eq_const_of_mem_closure hz
    (fun q hq => sub_eq_zero.mpr (he q hq))

end DifferentialGeometry.Geometry
end
end
-- ====== end DifferentialGeometry/Geometry/HarmonicMap/Closure.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauClassical.lean ======
section


noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff Topology
open DifferentialGeometry
open DifferentialGeometry.PDE.RicciFlow.Extinction
namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace H Q] [IsManifold I ∞ Q]


def closedCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i, |y i| ≤ 1}

def openCube (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {y | ∀ i, |y i| < 1}

structure CubeChart (n : ℕ) where
  chart : OpenPartialHomeomorph (EuclideanSpace ℝ (Fin n)) Q
  closedCube_subset_source : closedCube n ⊆ chart.source
  smooth : ContMDiffOn 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I ∞ chart chart.source
  smooth_inverse : ContMDiffOn I 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ∞ chart.symm chart.target

def CubeChart.pullMetric (g : SmoothRiemannianMetric I Q)
    {n : ℕ} (psi : CubeChart (I := I) (Q := Q) n)
    (y v w : EuclideanSpace ℝ (Fin n)) : ℝ :=
  g.inner (psi.chart y)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I psi.chart y v)
    (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) I psi.chart y w)

structure HomogeneousCoordinates (g : SmoothRiemannianMetric I Q) (n : ℕ) where
  atPoint : Q → CubeChart (I := I) (Q := Q) n
  centered : ∀ p : Q, (atPoint p).chart 0 = p
  lowerBound : ℝ
  upperBound : ℝ
  lower_pos : 0 < lowerBound
  lower_le_upper : lowerBound ≤ upperBound
  ellipticity : ∀ (p : Q) (y : EuclideanSpace ℝ (Fin n)), y ∈ openCube n →
    ∀ v : EuclideanSpace ℝ (Fin n),
      lowerBound * ‖v‖ ^ 2 ≤ (atPoint p).pullMetric g y v v ∧
        (atPoint p).pullMetric g y v v ≤ upperBound * ‖v‖ ^ 2
  derivative_bounds : ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (p : Q) (y : EuclideanSpace ℝ (Fin n)), y ∈ closedCube n →
    ∀ i j : Fin n,
      ‖iteratedFDeriv ℝ k (fun x => (atPoint p).pullMetric g x
          (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)) y‖ ≤ C

structure InteriorSmoothDisk where
  map : C(Width.Disk, Q)
  smooth : ∀ z : Width.Disk, (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 →
    Nonempty (Width.DiskLocalExtension (I := I) map z)

def InteriorSmoothDisk.differential (u : InteriorSmoothDisk (I := I) (Q := Q))
    (z : Width.Disk) (v : ℂ) : TangentSpace I (u.map z) := by
  simpa only [Width.diskExtension_coe] using
    mfderivWithin 𝓘(ℝ, ℂ) I (Width.diskExtension u.map)
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) v

def InteriorSmoothDisk.IsConformal (u : InteriorSmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ z : Width.Disk, (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 →
    g.inner (u.map z) (u.differential z 1) (u.differential z Complex.I) = 0 ∧
    g.inner (u.map z) (u.differential z 1) (u.differential z 1) =
      g.inner (u.map z) (u.differential z Complex.I) (u.differential z Complex.I)

variable [FiniteDimensional ℝ E] [CompleteSpace E]

def InteriorSmoothDisk.IsHarmonic (u : InteriorSmoothDisk (I := I) (Q := Q))
    (g : SmoothRiemannianMetric I Q) : Prop :=
  ∀ z : Width.Disk, (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 →
    ∀ F : Width.DiskLocalExtension (I := I) u.map z,
      Width.diskLocalTension g F.map (z : ℂ) = 0

private theorem closedCube_subset_closedBall_finrank (n : ℕ) (hn : 1 ≤ n) :
    closedCube n ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) (n : ℝ) := by
  intro y hy
  rw [EuclideanSpace.closedBall_zero_eq (n : ℝ) (by positivity)]
  change ∑ i : Fin n, y i ^ 2 ≤ (n : ℝ) ^ 2
  have h1 : ∑ i : Fin n, y i ^ 2 ≤ ∑ _i : Fin n, (1 : ℝ) := by
    apply Finset.sum_le_sum
    intro i _
    have := abs_le.mp (hy i)
    nlinarith
  rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one] at h1
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  nlinarith

private theorem openCube_subset_closedCube (n : ℕ) : openCube n ⊆ closedCube n :=
  fun _ hy i => (hy i).le

omit [CompleteSpace E] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
theorem compact_homogeneous_regularity
    [I.Boundaryless] [T2Space Q] [CompactSpace Q] [ConnectedSpace Q]
    (g : SmoothRiemannianMetric I Q) (n : ℕ) (hn : 1 ≤ n)
    (hdim : Module.finrank ℝ E = n) :
    ∃ d : MetricSpace Q,
      d.toUniformSpace.toTopologicalSpace = (inferInstance : TopologicalSpace Q) ∧
      (∀ p q : Q, @edist Q d.toEDist p q = riemannianEDistOf g p q) ∧
      @CompleteSpace Q d.toUniformSpace ∧
      Nonempty (HomogeneousCoordinates g n) := by
  have hT3 : T3Space Q := inferInstance
  let : T3Space Q := hT3
  let : RiemannianBundle (TangentSpace I : Q → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : Q → Type _) :=
    ⟨⟨g.inner, g.contMDiff.continuous, by intro x v w; rfl⟩⟩
  let : EMetricSpace Q := EMetricSpace.ofRiemannianMetric I Q
  have hfin : ∀ p q : Q, edist p q ≠ ⊤ := fun p q =>
    DifferentialGeometry.Analysis.edist_ne_top_of_preconnected p q
  have hcomplete : @CompleteSpace Q (EMetricSpace.toMetricSpace hfin).toUniformSpace :=
    (DifferentialGeometry.RiemannianMetricComplete.of_compact (I := I) g).complete
  let c : Geometry.Topology.StandardModelCopy I Q E :=
    Geometry.Topology.standardModelCopy (I := I) (M := Q)
      (e := ContinuousLinearEquiv.refl ℝ E)
  let Φ : Q ≃ₘ⟮I, 𝓘(ℝ, E)⟯ c.Q := c.equiv
  let : CompactSpace c.Q := c.equiv.toHomeomorph.compactSpace
  let : Nonempty c.Q := ⟨c.equiv (Classical.arbitrary Q)⟩
  let g' : SmoothRiemannianMetric 𝓘(ℝ, E) c.Q :=
    Diffeomorph.pullbackMetricCross g Φ.symm
  let V := EuclideanSpace ℝ (Fin n)
  let e : V ≃L[ℝ] E :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [finrank_euclideanSpace_fin]; exact hdim.symm)
  obtain ⟨m, A, hm, hmA, ψ, hψ, hC⟩ :=
    DifferentialGeometry.Geometry.exists_uniform_metric_charts g' e (n : ℝ)
      (fun i : Fin n => EuclideanSpace.single i 1)
  have hcube : closedCube n ⊆ Metric.closedBall (0 : V) (n : ℝ) :=
    closedCube_subset_closedBall_finrank n hn
  let chart : Q → OpenPartialHomeomorph V Q := fun p =>
    (ψ (Φ p)).trans (Φ.symm.toHomeomorph.toOpenPartialHomeomorph)
  have hchart (p : Q) : (chart p : V → Q) = Φ.symm ∘ (ψ (Φ p)) :=
    OpenPartialHomeomorph.coe_trans _ _
  have hpt (p : Q) (y : V) : (chart p) y = Φ.symm ((ψ (Φ p)) y) := by
    rw [hchart p]
    rfl
  have hsrc (p : Q) : closedCube n ⊆ (chart p).source := by
    intro y hy
    rw [OpenPartialHomeomorph.trans_source]
    exact ⟨(hψ (Φ p)).1 (hcube hy), by simp⟩
  have hsmooth (p : Q) :
      ContMDiffOn 𝓘(ℝ, V) I ∞ (chart p) (chart p).source := by
    have h1 : ContMDiffOn 𝓘(ℝ, V) I ∞ (Φ.symm ∘ (ψ (Φ p))) (ψ (Φ p)).source :=
      (Diffeomorph.contMDiff Φ.symm).comp_contMDiffOn (hψ (Φ p)).2.2.1
    rw [hchart p, OpenPartialHomeomorph.trans_source]
    simp only [Homeomorph.toOpenPartialHomeomorph_source, preimage_univ, inter_univ]
    exact h1
  have hdiff (p : Q) (z : V) (hz : z ∈ (ψ (Φ p)).source) :
      MDifferentiableAt 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) z :=
    (((hψ (Φ p)).2.2.1 z hz).contMDiffAt ((ψ (Φ p)).open_source.mem_nhds hz)).mdifferentiableAt
      (by simp)
  have hdΦ (z : c.Q) : MDifferentiableAt 𝓘(ℝ, E) I (Φ.symm : c.Q → Q) z :=
    (Diffeomorph.mdifferentiable Φ.symm (by simp)) z
  have hchain (p : Q) {y : V} (hy : y ∈ (ψ (Φ p)).source) :
      mfderiv 𝓘(ℝ, V) I (chart p) y =
        (mfderiv 𝓘(ℝ, E) I (Φ.symm : c.Q → Q) ((ψ (Φ p)) y)).comp
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y) := by
    rw [hchart p]
    exact mfderiv_comp y (hdΦ ((ψ (Φ p)) y)) (hdiff p y hy)
  have hmfv (p : Q) {y : V} (hy : y ∈ (ψ (Φ p)).source) (v : V) :
      mfderiv 𝓘(ℝ, V) I (chart p) y v =
        mfderiv 𝓘(ℝ, E) I (Φ.symm : c.Q → Q) ((ψ (Φ p)) y)
          (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y v) := by
    erw [hchain p hy]
    rfl
  have hsymm (p : Q) :
      ContMDiffOn I 𝓘(ℝ, V) ∞ (chart p).symm (chart p).target := by
    have h1 : ContMDiffOn I 𝓘(ℝ, V) ∞ ((ψ (Φ p)).symm ∘ (Φ : Q → c.Q))
        (Φ ⁻¹' (ψ (Φ p)).target) :=
      ContMDiffOn.comp (I' := 𝓘(ℝ, E)) (hψ (Φ p)).2.2.2.1
        ((Diffeomorph.contMDiff Φ).contMDiffOn) (fun _ hy => hy)
    have h2 : ((chart p).symm : Q → V) = (ψ (Φ p)).symm ∘ (Φ : Q → c.Q) := by
      rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, OpenPartialHomeomorph.coe_trans]
      ext y
      simp [Homeomorph.toOpenPartialHomeomorph_apply]
    have h3 : (Φ.symm.toHomeomorph.toOpenPartialHomeomorph).symm ⁻¹' (ψ (Φ p)).target
        = Φ ⁻¹' (ψ (Φ p)).target := by
      congr 1
    rw [h2, OpenPartialHomeomorph.trans_target]
    rw [h3]
    simp only [Homeomorph.toOpenPartialHomeomorph_target, univ_inter]
    exact h1
  let atPoint : Q → CubeChart (I := I) (Q := Q) n := fun p => {
    chart := chart p
    closedCube_subset_source := hsrc p
    smooth := hsmooth p
    smooth_inverse := hsymm p }
  have hident (p : Q) {y : V} (hy : y ∈ (chart p).source) (v w : V) :
      (atPoint p).pullMetric g y v w
        = g'.inner ((ψ (Φ p)) y)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y v)
            (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y w) := by
    have hys : y ∈ (ψ (Φ p)).source := by
      rw [OpenPartialHomeomorph.trans_source] at hy
      exact hy.1
    have hpb := Diffeomorph.pullbackMetricCross_inner (g := g) (Φ := Φ.symm)
      ((ψ (Φ p)) y)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y v)
      (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) y w)
    unfold CubeChart.pullMetric
    erw [hmfv p hys v, hmfv p hys w, hpt p y]
    exact hpb.symm
  refine ⟨EMetricSpace.toMetricSpace hfin, rfl, ?_, hcomplete, ?_⟩
  · intro p q
    rfl
  · refine ⟨{
      atPoint := atPoint
      centered := ?_
      lowerBound := m
      upperBound := A
      lower_pos := hm
      lower_le_upper := hmA
      ellipticity := ?_
      derivative_bounds := ?_ }⟩
    · intro p
      rw [OpenPartialHomeomorph.trans_apply, (hψ (Φ p)).2.1]
      simp [Diffeomorph.symm_apply_apply]
    · intro p y hy v
      have hys : y ∈ (chart p).source := hsrc p (openCube_subset_closedCube n hy)
      rw [hident p hys v v]
      exact (hψ (Φ p)).2.2.2.2 y (hcube (openCube_subset_closedCube n hy)) v
    · intro k
      obtain ⟨C, hC0, hCb⟩ := hC k
      refine ⟨C, hC0, fun p y hy i j => ?_⟩
      have hys : y ∈ (chart p).source := hsrc p hy
      have hfun : (fun z => (atPoint p).pullMetric g z (EuclideanSpace.single i 1)
          (EuclideanSpace.single j 1))
          =ᶠ[𝓝 y] (fun z => g'.inner (ψ (Φ p) z)
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) z (EuclideanSpace.single i 1))
              (mfderiv 𝓘(ℝ, V) 𝓘(ℝ, E) (ψ (Φ p)) z (EuclideanSpace.single j 1))) := by
        filter_upwards [((chart p).open_source.mem_nhds hys)] with z hz
        exact hident p hz _ _
      have hiter := (Filter.EventuallyEq.iteratedFDeriv (𝕜 := ℝ) hfun k).eq_of_nhds
      rw [hiter]
      exact hCb (Φ p) i j y (hcube hy)


omit [CompleteSpace E] in
theorem finite_lipschitz_spanning_disk [I.Boundaryless] [T2Space Q] [CompactSpace Q]
    (g : SmoothRiemannianMetric I Q) (gamma : Width.RegularLoop I Q)
    (hctr : Surgery.Topology.IsContractibleLoop gamma.toContinuousLoop) :
    ∃ v : Width.LipschitzDisk g,
      (∀ theta, v.map (Width.diskBoundary theta) = gamma theta) ∧
      IntegrableOn (Width.diskJacobian g v.map) (Metric.closedBall (0 : ℂ) 1) := by
  obtain ⟨v⟩ := Width.rfs_disk_competitor_exists g gamma.toContinuousLoop hctr
    (Width.RegularLoop.isLipschitz (I := I) g gamma)
  exact ⟨v.1, v.2, v.1.integrable_jacobian g⟩

theorem classical_plateau_boundary_regularity
    [I.Boundaryless] [T2Space Q]
    (g : SmoothRiemannianMetric I Q) (hdim : Module.finrank ℝ E = 3)
    (gamma : Width.RegularLoop I Q)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) I ∞ (Width.loopLift gamma.toContinuousLoop))
    (hemb : Topology.IsEmbedding (gamma : Surgery.Topology.Circle → Q))
    (himm : ∀ t, Width.loopVelocity (I := I) gamma.toContinuousLoop t ≠ 0)
    (u : InteriorSmoothDisk (I := I) (Q := Q))
    (hconf : u.IsConformal g) (hharm : u.IsHarmonic g)
    (htrace : Width.IsSignedWeaklyMonotoneTrace u.map gamma.toContinuousLoop)
    (hfinite : IntegrableOn (Width.diskJacobian g u.map) (Metric.closedBall (0 : ℂ) 1))
    (hmin : ∀ w : Width.SmoothDisk (I := I) (Q := Q),
      (∀ theta, w.map (Width.diskBoundary theta) = gamma theta) →
      Width.diskArea g u.map ≤ Width.diskArea g w.map) :
    ∃ w : Width.SmoothDisk (I := I) (Q := Q),
      w.map = u.map ∧ w.IsConformal g ∧ w.IsHarmonic g := by
  suffices ∃ w : SmoothDisk (I := I) (Q := Q),
      w.map = u.map ∧ w.IsConformal g ∧ w.IsHarmonic g ∧
      IntegrableOn (diskJacobian g w.map) (Metric.closedBall (0 : ℂ) 1) ∧
      (∀ v : SmoothDisk (I := I) (Q := Q),
        (∀ theta, v.map (diskBoundary theta) = gamma theta) →
        diskArea g w.map ≤ diskArea g v.map) by
    obtain ⟨w, heq, hc, hh, _, _⟩ := this
    exact ⟨w, heq, hc, hh⟩
  let U := diskExtension u.map
  have hUc : ContinuousOn U (Metric.closedBall (0 : ℂ) 1) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact u.map.continuous.congr (fun z => (diskExtension_coe u.map z).symm)
  have hgerm {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1)
      (F : DiskLocalExtension (I := I) u.map ⟨z, Metric.ball_subset_closedBall hz⟩) :
      F.map =ᶠ[𝓝 z] U := by
    filter_upwards [F.isOpen_domain.mem_nhds F.mem_domain, Metric.isOpen_ball.mem_nhds hz] with w hw hb
    exact F.agrees ⟨hw, Metric.ball_subset_closedBall hb⟩
  have hUi : ContMDiffOn 𝓘(ℝ, ℂ) I ∞ U (Metric.ball (0 : ℂ) 1) := by
    intro z hz
    obtain ⟨F⟩ := u.smooth ⟨z, Metric.ball_subset_closedBall hz⟩ hz
    exact ((F.smooth.contMDiffAt (F.isOpen_domain.mem_nhds F.mem_domain)).congr_of_eventuallyEq
      (hgerm hz F).symm).contMDiffWithinAt
  have hH : ∀ z ∈ Metric.ball (0 : ℂ) 1, Geometry.planarTension g U z = 0 := by
    intro z hz
    obtain ⟨F⟩ := u.smooth ⟨z, Metric.ball_subset_closedBall hz⟩ hz
    have he := diskLocalTension_congr_germ g F.map U z (hgerm hz F)
    exact he.symm.trans (hharm _ hz F)
  have hd (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) (v : ℂ) :
      (u.differential ⟨z, Metric.ball_subset_closedBall hz⟩ v : E) = mfderiv 𝓘(ℝ, ℂ) I U z v := by
    change mfderivWithin 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) z v = _
    rw [mfderivWithin_of_mem_nhds (Filter.mem_of_superset
      (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall)]
  have hconf' (z : ℂ) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0 ∧
      g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
        g.inner (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) := by
    have h := hconf ⟨z, Metric.ball_subset_closedBall hz⟩ hz
    have he : U z = u.map ⟨z, Metric.ball_subset_closedBall hz⟩ := diskExtension_coe u.map ⟨z, Metric.ball_subset_closedBall hz⟩
    let G : Q → E →L[ℝ] E →L[ℝ] ℝ := fun q => g.inner q
    change G (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) = 0 ∧
      G (U z) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I U z (1 : ℂ)) =
      G (U z) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I) (mfderiv 𝓘(ℝ, ℂ) I U z Complex.I)
    rw [← hd z hz (1 : ℂ), ← hd z hz Complex.I, he]
    exact h
  have htr (z : ℂ) (hz : ‖z‖ = 1) : U z ∈ range (gamma : Surgery.Topology.Circle → Q) := by
    let c : Circle := ⟨z, by
      change z ∈ Metric.sphere (0 : ℂ) 1
      exact mem_sphere_zero_iff_norm.mpr hz⟩
    obtain ⟨θ, hθ⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective c
    obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective θ
    obtain ⟨φ, _, _, hφ⟩ := htrace
    have hb : (diskBoundary (t : Surgery.Topology.Circle) : ℂ) = z := by
      change (AddCircle.toCircle (t : Surgery.Topology.Circle) : ℂ) = z
      rw [ht, ← AddCircle.homeomorphCircle_apply one_ne_zero, hθ]
    refine ⟨(φ t : Surgery.Topology.Circle), ?_⟩
    rw [← hb]
    change gamma (φ t : Surgery.Topology.Circle) = diskExtension u.map (diskBoundary (t : Surgery.Topology.Circle))
    rw [diskExtension_coe]
    exact (hφ t).symm
  let : FiniteDimensional ℝ E := .of_finrank_pos (by rw [hdim]; norm_num)
  have hreg := Geometry.contMDiffOn_closedDisk_of_embedded_loop g (by norm_num : (0 : ℝ) < 1)
    hemb hsmooth himm hUc hUi htr (fun z hz => (hconf' z hz).1)
    (fun z hz => (hconf' z hz).2) hH
  obtain ⟨V, hVc, hVU₀, N, hN, hKN, hV⟩ :=
    DifferentialGeometry.Topology.exists_contMDiffOn_extension_closedDisk hreg
  have hi : EqOn V U (Metric.ball (0 : ℂ) 1) :=
    hVU₀.mono Metric.ball_subset_closedBall
  have hVU := hi.of_subset_closure hVc.continuousOn hUc
    Metric.ball_subset_closedBall
    (by rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)])
  let w : SmoothDisk (I := I) (Q := Q) := {
    map := u.map
    smooth := fun z => ⟨{
      map := V
      domain := N
      isOpen_domain := hN
      mem_domain := hKN z.property
      smooth := hV
      agrees := fun q hq => hVU hq.2 }⟩ }
  have hgV {q : ℂ} (hq : q ∈ Metric.ball (0 : ℂ) 1) : V =ᶠ[𝓝 q] U :=
    Filter.eventuallyEq_of_mem (Metric.isOpen_ball.mem_nhds hq) (fun r hr => hVU (Metric.ball_subset_closedBall hr))
  let G : Q → E →L[ℝ] E →L[ℝ] ℝ := fun q => g.inner q
  have hCV (q : ℂ) (hq : q ∈ Metric.ball (0 : ℂ) 1) :
      g.inner (V q) (mfderiv 𝓘(ℝ, ℂ) I V q (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I V q Complex.I) = 0 ∧
      g.inner (V q) (mfderiv 𝓘(ℝ, ℂ) I V q (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I V q (1 : ℂ)) =
        g.inner (V q) (mfderiv 𝓘(ℝ, ℂ) I V q Complex.I) (mfderiv 𝓘(ℝ, ℂ) I V q Complex.I) := by
    have hD : (mfderiv 𝓘(ℝ, ℂ) I V q : ℂ →L[ℝ] E) = mfderiv 𝓘(ℝ, ℂ) I U q := (hgV hq).mfderiv_eq
    change G (V q) (mfderiv 𝓘(ℝ, ℂ) I V q (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I V q Complex.I) = 0 ∧
      G (V q) (mfderiv 𝓘(ℝ, ℂ) I V q (1 : ℂ)) (mfderiv 𝓘(ℝ, ℂ) I V q (1 : ℂ)) =
      G (V q) (mfderiv 𝓘(ℝ, ℂ) I V q Complex.I) (mfderiv 𝓘(ℝ, ℂ) I V q Complex.I)
    rw [hD, (hgV hq).eq_of_nhds]
    exact hconf' q hq
  have hVC (q : ℂ) (hq : q ∈ Metric.closedBall (0 : ℂ) 1) :=
    Geometry.conformal_mfderiv_of_mem_closure g
      (s := Metric.ball (0 : ℂ) 1) (by simpa only [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using hq)
      ((hV.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 1)).contMDiffAt (hN.mem_nhds (hKN hq)))
      (fun r hr => (hCV r hr).1) (fun r hr => (hCV r hr).2)
  have hwd (q : Disk) (v : ℂ) : (w.differential q v : E) = mfderiv 𝓘(ℝ, ℂ) I V q v := by
    have hcongr : EqOn U V (Metric.closedBall (0 : ℂ) 1) := hVU.symm
    have h1 := mfderivWithin_congr_of_mem (I := 𝓘(ℝ, ℂ)) (I' := I) hcongr q.property
    have hmd := (hV.contMDiffAt (hN.mem_nhds (hKN q.property))).mdifferentiableAt (by simp)
    have h2 := mfderivWithin_eq_mfderiv (disk_uniqueDiffWithinAt q).uniqueMDiffWithinAt hmd
    change mfderivWithin 𝓘(ℝ, ℂ) I U (Metric.closedBall (0 : ℂ) 1) q v = _
    exact congrArg (fun D : ℂ →L[ℝ] E => D v) (h1.trans h2)
  refine ⟨w, rfl, ?_, ?_, ?_, ?_⟩
  · intro q
    have hp : V q = u.map q := (hVU q.property).trans (diskExtension_coe _ q)
    change G (u.map q) (w.differential q (1 : ℂ)) (w.differential q Complex.I) = 0 ∧
      G (u.map q) (w.differential q (1 : ℂ)) (w.differential q (1 : ℂ)) =
      G (u.map q) (w.differential q Complex.I) (w.differential q Complex.I)
    rw [hwd, hwd, ← hp]
    exact hVC q q.property
  · intro q F
    have hqcl : (q : ℂ) ∈ closure (F.domain ∩ Metric.ball (0 : ℂ) 1) :=
      F.isOpen_domain.inter_closure ⟨F.mem_domain, by
        simpa only [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)] using q.property⟩
    apply Geometry.planarTension_eq_zero_of_mem_closure g hqcl
      ((F.smooth.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contMDiffAt
        (F.isOpen_domain.mem_nhds F.mem_domain))
    intro r hr
    let Fr : DiskLocalExtension (I := I) u.map ⟨r, Metric.ball_subset_closedBall hr.2⟩ := {
      map := F.map
      domain := F.domain
      isOpen_domain := F.isOpen_domain
      mem_domain := hr.1
      smooth := F.smooth
      agrees := F.agrees }
    exact hharm _ hr.2 Fr
  · exact hfinite
  · exact hmin

namespace ComponentTopology

open Surgery.Topology

private theorem image_in_component {A Q : Type*} [TopologicalSpace A]
    [ConnectedSpace A] [TopologicalSpace Q] (f : C(A, Q)) (a : A) :
    ∀ x, f x ∈ connectedComponent (f a) := by
  intro x
  exact (isPreconnected_range f.continuous).subset_connectedComponent
    (mem_range_self a) (mem_range_self x)


private theorem component_topology {Q : Type*} [TopologicalSpace Q]
    [LocallyConnectedSpace Q] [CompactSpace Q]
    (gamma : ContinuousFreeLoop Q) (hctr : IsContractibleLoop gamma) :
    ∃ U : TopologicalSpace.Opens Q,
      (U : Set Q) = connectedComponent (gamma (0 : Surgery.Topology.Circle)) ∧
      IsClosed (U : Set Q) ∧ IsCompact (U : Set Q) ∧ IsConnected (U : Set Q) ∧
      (∀ u : C(Disk, Q),
        ((∀ theta, u (diskBoundary theta) = gamma theta) ∨
          IsSignedWeaklyMonotoneTrace u gamma) → ∀ z, u z ∈ U) ∧
      ∃ gamma0 : C(Surgery.Topology.Circle, U),
        (∀ theta, (gamma0 theta : Q) = gamma theta) ∧ IsContractibleLoop gamma0 := by
  let U : TopologicalSpace.Opens Q :=
    ⟨connectedComponent (gamma (0 : Surgery.Topology.Circle)), isOpen_connectedComponent⟩
  have hgamma : ∀ theta, gamma theta ∈ U := image_in_component gamma 0
  refine ⟨U, rfl, isClosed_connectedComponent, isClosed_connectedComponent.isCompact,
    isConnected_connectedComponent, ?_, ?_⟩
  · intro u hu
    let : ConnectedSpace Disk := isConnected_iff_connectedSpace.mp
      ⟨⟨(0 : ℂ), by norm_num⟩, (convex_closedBall (0 : ℂ) 1).isPreconnected⟩
    have hboundary : u (diskBoundary (0 : Surgery.Topology.Circle)) ∈ U := by
      rcases hu with hexact | hsigned
      · rw [hexact]
        exact hgamma 0
      · obtain ⟨phi, _hcont, _hmono, htrace⟩ := hsigned
        have he := htrace (0 : ℝ)
        simp only [AddCircle.coe_zero] at he
        rw [he]
        exact hgamma (phi 0 : Surgery.Topology.Circle)
    intro z
    have hz := image_in_component u (diskBoundary (0 : Surgery.Topology.Circle)) z
    have heq : connectedComponent (u (diskBoundary (0 : Surgery.Topology.Circle))) =
        connectedComponent (gamma (0 : Surgery.Topology.Circle)) :=
      (connectedComponent_eq hboundary).symm
    rwa [heq] at hz
  · obtain ⟨q, ⟨F⟩⟩ := hctr
    have hF : ∀ p, F p ∈ U := by
      intro p
      have h := image_in_component F.toContinuousMap (0, (0 : Surgery.Topology.Circle)) p
      change F p ∈ connectedComponent (F (0, (0 : Surgery.Topology.Circle))) at h
      rw [F.apply_zero] at h
      exact h
    have hq : q ∈ U := by
      have h := hF (1, (0 : Surgery.Topology.Circle))
      rw [F.apply_one] at h
      exact h
    let gamma0 : C(Surgery.Topology.Circle, U) :=
      ⟨fun theta => ⟨gamma theta, hgamma theta⟩, gamma.continuous.subtype_mk _⟩
    refine ⟨gamma0, fun _ => rfl, ⟨⟨q, hq⟩, ?_⟩⟩
    refine ⟨{
      toFun := fun p => ⟨F p, hF p⟩
      continuous_toFun := F.continuous.subtype_mk _
      map_zero_left := ?_
      map_one_left := ?_ }⟩
    · intro theta
      apply Subtype.ext
      exact F.apply_zero theta
    · intro theta
      apply Subtype.ext
      exact F.apply_one theta

end ComponentTopology

omit [IsManifold I ∞ Q] [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem plateau_component_topology
    [I.Boundaryless] [CompactSpace Q]
    (gamma : Width.RegularLoop I Q)
    (hctr : Surgery.Topology.IsContractibleLoop gamma.toContinuousLoop) :
    ∃ U : TopologicalSpace.Opens Q,
      (U : Set Q) = connectedComponent (gamma (0 : Surgery.Topology.Circle)) ∧
      IsClosed (U : Set Q) ∧ IsCompact (U : Set Q) ∧ IsConnected (U : Set Q) ∧
      (∀ u : C(Width.Disk, Q),
        ((∀ theta, u (Width.diskBoundary theta) = gamma theta) ∨
          Width.IsSignedWeaklyMonotoneTrace u gamma.toContinuousLoop) →
        ∀ z, u z ∈ U) ∧
      ∃ gamma0 : C(Surgery.Topology.Circle, U),
        (∀ theta, (gamma0 theta : Q) = gamma theta) ∧
        Surgery.Topology.IsContractibleLoop gamma0 := by
  let : LocallyConnectedSpace H := I.toHomeomorph.locallyConnectedSpace
  let : LocallyConnectedSpace Q := ChartedSpace.locallyConnectedSpace H Q
  exact ComponentTopology.component_topology gamma.toContinuousLoop hctr

theorem plateau_component_disk_geometry
    [I.Boundaryless] [T2Space Q]
    (g : SmoothRiemannianMetric I Q) (U : TopologicalSpace.Opens Q)
    (hclosed : IsClosed (U : Set Q)) (hconnected : IsConnected (U : Set Q)) :
    letI : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
    (∀ v : C(Width.Disk, U),
      ((∃ u : Width.SmoothDisk (I := I) (Q := U), u.map = v) ↔
        ∃ u : Width.SmoothDisk (I := I) (Q := Q), ∀ z, u.map z = (v z : Q))) ∧
    (∀ v : C(Width.Disk, U), Width.diskArea (g.restrictOpen U) v =
      Width.diskArea g (fun z => (v z : Q))) ∧
    ∀ (v : Width.SmoothDisk (I := I) (Q := U))
      (u : Width.SmoothDisk (I := I) (Q := Q)),
      (∀ z, u.map z = (v.map z : Q)) →
      (∀ z X, (v.differential z X : E) = (u.differential z X : E)) ∧
      (v.IsConformal (g.restrictOpen U) ↔ u.IsConformal g) ∧
      (v.IsHarmonic (g.restrictOpen U) ↔ u.IsHarmonic g) := by
  let _ := (inferInstance : CompleteSpace E)
  let _ := hclosed
  let _ := hconnected
  let : IsManifold I ∞ U := { U.instHasGroupoid (contDiffGroupoid ∞ I) with }
  refine ⟨?_, ?_, ?_⟩
  · intro v
    exact Width.smoothDisk_subtypeVal_iff U v
  · intro v
    exact Width.diskArea_subtypeVal g U v
  · intro v u hmap
    exact ⟨Width.differential_subtypeVal U v u hmap,
      Width.conformal_subtypeVal g U v u hmap, Width.harmonic_subtypeVal g U v u hmap⟩

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauClassical.lean ======

-- ====== begin DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauBridge.lean ======
section


noncomputable section
open Bundle Manifold Set MeasureTheory Filter Topology DifferentialGeometry
open scoped Manifold ContDiff Topology NNReal ENNReal

namespace DifferentialGeometry.PDE.RicciFlow.Extinction.Width

open Surgery.Topology

section StandardModel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
def smoothDiskOfSmoothDiskExtension {u : C(Disk, Q)} {U : ℂ → Q}
    (h : Geometry.SmoothDiskExtension (E := E) u U) :
    SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q) where
  map := u
  smooth z := by
    obtain ⟨heq, N, hN, hDN, hUN⟩ := h
    refine ⟨{
      map := U
      domain := N
      isOpen_domain := hN
      mem_domain := hDN z.property
      smooth := hUN
      agrees := ?_ }⟩
    intro w hw
    rw [heq ⟨w, hw.2⟩]
    exact (diskExtension_coe u ⟨w, hw.2⟩).symm

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothDisk.differential_eq_diskMapPartial (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q))
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U) (z : Disk) (v : ℂ) :
    (w.differential z v : E) = (Geometry.diskMapPartial U z v : E) := by
  obtain ⟨heq, N, hN, hDN, hUN⟩ := h
  have hcongr : EqOn (diskExtension (⇑w.map)) U (Metric.closedBall (0 : ℂ) 1) := by
    intro y hy
    rw [diskExtension_coe w.map ⟨y, hy⟩, heq ⟨y, hy⟩]
  have h1 : mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (⇑w.map))
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) =
      mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (Metric.closedBall (0 : ℂ) 1) (z : ℂ) :=
    mfderivWithin_congr_of_mem hcongr z.property
  have hmd : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (z : ℂ) :=
    (hUN.contMDiffAt (hN.mem_nhds (hDN z.property))).mdifferentiableAt (by simp)
  have h2 : mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (Metric.closedBall (0 : ℂ) 1) (z : ℂ) =
      mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (z : ℂ) :=
    hmd.hasMFDerivAt.hasMFDerivWithinAt.mfderivWithin
      (disk_uniqueDiffWithinAt z).uniqueMDiffWithinAt
  change mfderivWithin 𝓘(ℝ, ℂ) 𝓘(ℝ, E) (diskExtension (⇑w.map))
      (Metric.closedBall (0 : ℂ) 1) (z : ℂ) v = mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, E) U (z : ℂ) v
  exact congrArg (fun (L : ℂ →L[ℝ] E) => (L v : E)) (h1.trans h2)

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem SmoothDisk.diskSmoothUpToBoundary (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) :
    Geometry.DiskSmoothUpToBoundary (E := E) w.map :=
  w.contMDiffOn_extension.congr fun z hz =>
    (Geometry.diskExtension_coe w.map ⟨z, hz⟩).trans
      (diskExtension_coe w.map ⟨z, hz⟩).symm

theorem SmoothDisk.isConformalAt_iff_diskMapConformalAt
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U) (z : Disk) :
    (g.inner (w.map z) (w.differential z 1) (w.differential z Complex.I) = 0 ∧
      g.inner (w.map z) (w.differential z 1) (w.differential z 1) =
        g.inner (w.map z) (w.differential z Complex.I) (w.differential z Complex.I)) ↔
      Geometry.DiskMapConformalAt g U (z : ℂ) := by
  have hd (v : ℂ) := SmoothDisk.differential_eq_diskMapPartial w h z v
  have hpt : U (z : ℂ) = w.map z := h.1 z
  constructor
  · intro hw
    refine ⟨?_, ?_⟩
    · rw [hpt, ← hd 1, ← hd Complex.I]
      exact hw.1
    · rw [hpt, ← hd 1, ← hd Complex.I]
      exact hw.2
  · intro hw
    refine ⟨?_, ?_⟩
    · rw [← hpt, hd 1, hd Complex.I]
      exact hw.1
    · rw [← hpt, hd 1, hd Complex.I]
      exact hw.2

theorem SmoothDisk.isConformal_iff_diskMapConformalAt
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U) :
    w.IsConformal g ↔ ∀ z ∈ Metric.closedBall (0 : ℂ) 1, Geometry.DiskMapConformalAt g U z := by
  constructor
  · intro hw z hz
    exact (SmoothDisk.isConformalAt_iff_diskMapConformalAt w g h ⟨z, hz⟩).mp (hw ⟨z, hz⟩)
  · intro hw z
    exact (SmoothDisk.isConformalAt_iff_diskMapConformalAt w g h z).mpr (hw z z.property)

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
def DiskLocalExtension.ofSmoothDiskExtension {u : C(Disk, Q)} {U : ℂ → Q}
    (h : Geometry.SmoothDiskExtension (E := E) u U) (z : Disk) :
    DiskLocalExtension (I := 𝓘(ℝ, E)) u z :=
  let N := Classical.choose h.2
  let hN := Classical.choose_spec h.2
  { map := U
    domain := N
    isOpen_domain := hN.1
    mem_domain := hN.2.1 z.property
    smooth := hN.2.2
    agrees := fun w hw => by
      rw [h.1 ⟨w, hw.2⟩]
      exact (diskExtension_coe u ⟨w, hw.2⟩).symm }

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
@[simp] theorem DiskLocalExtension.of_smoothDiskExtension_map
    {u : C(Disk, Q)} {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) u U) (z : Disk) :
    (DiskLocalExtension.ofSmoothDiskExtension h z).map = U := rfl

variable [FiniteDimensional ℝ E]

theorem diskLocalTension_eq_diskMapTension (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (U : ℂ → Q) (z : ℂ) :
    (diskLocalTension g U z : E) = (Geometry.diskMapTension g U z : E) := rfl

theorem SmoothDisk.diskMapTension_eq_zero_of_isHarmonic
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U)
    (z : Disk) (hw : w.IsHarmonic g) :
    (Geometry.diskMapTension g U (z : ℂ) : E) = 0 := by
  have h0 := hw z (DiskLocalExtension.ofSmoothDiskExtension h z)
  rwa [DiskLocalExtension.of_smoothDiskExtension_map,
    diskLocalTension_eq_diskMapTension] at h0

theorem SmoothDisk.diskMapTension_eq_zero_of_isHarmonic_interior
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (hw : w.IsHarmonic g) {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    (Geometry.diskMapTension g (diskExtension (⇑w.map)) z : E) = 0 := by
  have hz' : z ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hz
  let F := Classical.choice (w.smooth ⟨z, hz'⟩)
  have h0 : diskLocalTension g F.map z = 0 := hw ⟨z, hz'⟩ F
  have hmem : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 z :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  have hgerm : F.map =ᶠ[𝓝 z] diskExtension (⇑w.map) := by
    filter_upwards [F.isOpen_domain.mem_nhds F.mem_domain, hmem] with y hyd hyb
    exact F.agrees ⟨hyd, hyb⟩
  rw [← diskLocalTension_eq_diskMapTension, ← diskLocalTension_congr_germ g F.map _ z hgerm]
  exact h0

theorem SmoothDisk.isHarmonic_of_diskMapTension_eq_zero_interior
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    (h : ∀ z ∈ Metric.ball (0 : ℂ) 1,
      (Geometry.diskMapTension g (diskExtension (⇑w.map)) z : E) = 0) (z : Disk) (hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1) :
    ∀ F : DiskLocalExtension (I := 𝓘(ℝ, E)) w.map z, diskLocalTension g F.map (z : ℂ) = 0 := by
  intro F
  have hmem : Metric.closedBall (0 : ℂ) 1 ∈ 𝓝 (z : ℂ) :=
    Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hz) Metric.ball_subset_closedBall
  have hgerm : F.map =ᶠ[𝓝 (z : ℂ)] diskExtension (⇑w.map) := by
    filter_upwards [F.isOpen_domain.mem_nhds F.mem_domain, hmem] with y hyd hyb
    exact F.agrees ⟨hyd, hyb⟩
  rw [diskLocalTension_congr_germ g F.map (diskExtension (⇑w.map)) (z : ℂ) hgerm,
    diskLocalTension_eq_diskMapTension]
  exact h z hz

omit [FiniteDimensional ℝ E] in
theorem SmoothDisk.isConformal_of_diskMapConformalAt_on_ball
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, Geometry.DiskMapConformalAt g U z) :
    w.IsConformal g := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := h
  exact (SmoothDisk.isConformal_iff_diskMapConformalAt w g ⟨heq, N, hN, hDN, hU⟩).mpr
    (Geometry.diskMapConformalAt_of_ball g hN hU hDN hball)

theorem SmoothDisk.isHarmonic_of_diskMapTension_eq_zero_on_ball
    (w : SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q)) (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q)
    {U : ℂ → Q} (h : Geometry.SmoothDiskExtension (E := E) w.map U)
    (hball : ∀ z ∈ Metric.ball (0 : ℂ) 1, (Geometry.diskMapTension g U z : E) = 0) :
    w.IsHarmonic g := by
  obtain ⟨heq, N, hN, hDN, hU⟩ := h
  intro z F
  have hgermU (w' : ℂ) (hw' : w' ∈ Metric.ball (0 : ℂ) 1) :
      U =ᶠ[𝓝 w'] diskExtension (⇑w.map) := by
    filter_upwards [Metric.isOpen_ball.mem_nhds hw'] with y hy
    have hyb : y ∈ Metric.closedBall (0 : ℂ) 1 := Metric.ball_subset_closedBall hy
    rw [diskExtension_coe w.map ⟨y, hyb⟩]
    exact heq ⟨y, hyb⟩
  have hgermF (w' : ℂ) (hw' : w' ∈ Metric.ball (0 : ℂ) 1)
      (hwd : w' ∈ F.domain) : F.map =ᶠ[𝓝 w'] diskExtension (⇑w.map) := by
    filter_upwards [F.isOpen_domain.mem_nhds hwd,
      Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hw') Metric.ball_subset_closedBall]
      with y hyd hyb
    exact F.agrees ⟨hyd, hyb⟩
  have hcase : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1 ∨ (z : ℂ) ∈ closure (Metric.ball (0 : ℂ) 1) := by
    by_cases hz : (z : ℂ) ∈ Metric.ball (0 : ℂ) 1
    · exact Or.inl hz
    · refine Or.inr ?_
      rw [closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
      exact z.property
  rcases hcase with hz | hz
  · have h1 : (Geometry.diskMapTension g F.map (z : ℂ) : E)
        = (Geometry.diskMapTension g U (z : ℂ) : E) :=
      (Geometry.diskMapTension_congr_of_eventuallyEq g (hgermF _ hz F.mem_domain)).trans
        (Geometry.diskMapTension_congr_of_eventuallyEq g (hgermU _ hz)).symm
    rw [diskLocalTension_eq_diskMapTension]
    exact h1.trans (hball _ hz)
  · have hzero : (Geometry.diskMapTension g F.map (z : ℂ) : E) = 0 :=
      Geometry.diskMapTension_eq_zero_of_mem_closure_ball g F.isOpen_domain F.smooth
        F.mem_domain hz (fun w' hw' hwd => by
          have h1 : (Geometry.diskMapTension g F.map w' : E)
              = (Geometry.diskMapTension g U w' : E) :=
            (Geometry.diskMapTension_congr_of_eventuallyEq g (hgermF _ hw' hwd)).trans
              (Geometry.diskMapTension_congr_of_eventuallyEq g (hgermU _ hw')).symm
          exact h1.trans (hball _ hw'))
    rw [diskLocalTension_eq_diskMapTension]
    exact hzero

end StandardModel

section Trace

variable {Q : Type*} [TopologicalSpace Q]

theorem periodic_circle_coe_of_add_one {ψ : ℝ → ℝ}
    (hinc : ∀ t, ψ (t + 1) = ψ t + 1) :
    Function.Periodic (fun t : ℝ => (ψ t : Surgery.Topology.Circle)) 1 := by
  intro t
  change ((ψ (t + 1) : ℝ) : Surgery.Topology.Circle) =
    ((ψ t : ℝ) : Surgery.Topology.Circle)
  rw [hinc t, AddCircle.coe_add, AddCircle.coe_period, add_zero]

theorem periodic_circle_coe_of_sub_one {ψ : ℝ → ℝ}
    (hinc : ∀ t, ψ (t + 1) = ψ t - 1) :
    Function.Periodic (fun t : ℝ => (ψ t : Surgery.Topology.Circle)) 1 := by
  intro t
  change ((ψ (t + 1) : ℝ) : Surgery.Topology.Circle) =
    ((ψ t : ℝ) : Surgery.Topology.Circle)
  rw [hinc t, sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, AddCircle.coe_period,
    neg_zero, add_zero]

theorem circleMapOfLift {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (hper : Function.Periodic (fun t : ℝ => (ψ t : Surgery.Topology.Circle)) 1) :
    ∃ σ : C(Surgery.Topology.Circle, Surgery.Topology.Circle),
      ∀ t : ℝ, σ (t : Surgery.Topology.Circle) = (ψ t : Surgery.Topology.Circle) :=
  ⟨{ toFun := hper.lift, continuous_toFun := by
      apply isQuotientMap_quotient_mk'.continuous_iff.mpr
      change Continuous (fun x : ℝ => hper.lift (x : Surgery.Topology.Circle))
      have hc : Continuous (fun x : ℝ => (ψ x : Surgery.Topology.Circle)) :=
        (AddCircle.continuous_mk' (1 : ℝ)).comp hψ
      simpa only [Function.Periodic.lift_coe] using hc }, fun t =>
    Function.Periodic.lift_coe hper t⟩

theorem isSignedWeaklyMonotoneTrace_iff_diskWeakJordanTrace (u : C(Disk, Q))
    (γ : ContinuousFreeLoop Q) :
    IsSignedWeaklyMonotoneTrace u γ ↔ Geometry.DiskWeakJordanTrace γ u := by
  constructor
  · rintro ⟨φ, hφ, hm, ht⟩
    have hper : Function.Periodic (fun t : ℝ => (φ t : Surgery.Topology.Circle)) 1 :=
      hm.elim (fun h => periodic_circle_coe_of_add_one h.2)
        (fun h => periodic_circle_coe_of_sub_one h.2)
    obtain ⟨σ, hσ⟩ := circleMapOfLift hφ hper
    refine ⟨σ, ⟨φ, hφ, fun t => (hσ t).symm, hm⟩, ?_⟩
    refine ContinuousMap.ext fun θ => ?_
    refine QuotientAddGroup.induction_on θ ?_
    intro t
    simp only [Topology.diskTrace, ContinuousMap.comp_apply,
      diskBoundary_eq_topologicalDiskBoundary]
    exact (ht t).trans (congrArg γ (hσ t)).symm
  · rintro ⟨σ, ⟨φ, hφ, hσ, hm⟩, htrace⟩
    refine ⟨φ, hφ, hm, fun t => ?_⟩
    have h1 : u (diskBoundary (t : Surgery.Topology.Circle)) = γ (σ (t : Surgery.Topology.Circle)) := by
      have h2 := congrArg (fun f : C(Topology.loopCircle, Q) => f (t : Topology.loopCircle)) htrace
      simpa only [Topology.diskTrace, ContinuousMap.comp_apply,
        diskBoundary_eq_topologicalDiskBoundary] using h2
    exact h1.trans (congrArg γ (hσ t)).symm

end Trace

section Loops

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem isSmoothEmbeddedLoop_iff (γ : ContinuousFreeLoop Q) :
    Geometry.IsSmoothEmbeddedLoop (E := E) γ ↔
      ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (loopLift γ) ∧ Topology.IsEmbedding γ ∧
        ∀ t : ℝ, loopVelocity (I := 𝓘(ℝ, E)) γ t ≠ 0 :=
  ⟨fun h => ⟨h.smooth, h.embedding, h.immersed⟩,
    fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

omit [IsManifold 𝓘(ℝ, E) ∞ Q] in
theorem isSmoothEmbeddedLoop_of_regularLoop (γ : RegularLoop 𝓘(ℝ, E) Q)
    (hsmooth : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (loopLift γ.toContinuousLoop))
    (hemb : Topology.IsEmbedding (γ : Surgery.Topology.Circle → Q))
    (himm : ∀ t : ℝ, loopVelocity (I := 𝓘(ℝ, E)) γ.toContinuousLoop t ≠ 0) :
    Geometry.IsSmoothEmbeddedLoop (E := E) γ.toContinuousLoop :=
  (isSmoothEmbeddedLoop_iff γ.toContinuousLoop).mpr ⟨hsmooth, hemb, himm⟩

end Loops

section Competitors

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {Q : Type*} [TopologicalSpace Q] [ChartedSpace E Q] [IsManifold 𝓘(ℝ, E) ∞ Q]

omit [FiniteDimensional ℝ E] in
theorem mem_spanningDiskCompetitors_of_diskCompetitor
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (γ : ContinuousFreeLoop Q)
    (v : DiskCompetitor g γ) : v.1.map ∈ Geometry.spanningDiskCompetitors g γ :=
  (mem_spanningDiskCompetitors_iff g γ v.1.map).mpr ⟨v.2, v.1.isLipschitz⟩

omit [FiniteDimensional ℝ E] in
theorem diskArea_eq_riemannianDiskArea_of_diskCompetitor
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (γ : ContinuousFreeLoop Q)
    (v : DiskCompetitor g γ) :
    diskArea g v.1.map = Geometry.riemannianDiskArea g v.1.map :=
  diskArea_eq_riemannianDiskArea g v.1.map

section StandardDensity

variable [CompactSpace Q] [T3Space Q]

theorem smooth_exact_disk_density_stdModel
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) Q) (γ : RegularLoop 𝓘(ℝ, E) Q)
    (hγ : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ (loopLift γ.toContinuousLoop))
    (v : DiskCompetitor g γ.toContinuousLoop) :
    ∃ w : ℕ → SmoothDisk (I := 𝓘(ℝ, E)) (Q := Q),
      (∀ j θ, (w j).map (diskBoundary θ) = γ θ) ∧
      Filter.Tendsto (fun j => diskArea g (w j).map) Filter.atTop (𝓝 (diskArea g v.1.map)) := by
  have hv : v.1.map ∈ Geometry.spanningDiskCompetitors g γ.toContinuousLoop :=
    mem_spanningDiskCompetitors_of_diskCompetitor g γ.toContinuousLoop v
  obtain ⟨vj, Uj, hdata, htend⟩ :=
    Geometry.exists_smooth_spanning_disks_smooth_extension_tendsto_area g hγ hv
  refine ⟨fun j => smoothDiskOfSmoothDiskExtension (E := E) (hdata j).1, ?_, ?_⟩
  · intro j θ
    have h1 : (smoothDiskOfSmoothDiskExtension (E := E) (hdata j).1).map = vj j := rfl
    rw [h1]
    exact (diskTrace_eq_iff (vj j) γ.toContinuousLoop).mp (hdata j).2 θ
  · have hfun : (fun j => diskArea g
        (smoothDiskOfSmoothDiskExtension (E := E) (hdata j).1).map) =
        fun j => Geometry.riemannianDiskArea g (vj j) := by
      funext j
      rw [diskArea_eq_riemannianDiskArea]
      rfl
    rw [hfun, diskArea_eq_riemannianDiskArea g v.1.map]
    exact htend

end StandardDensity

end Competitors

section Transport

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
  {H₁ : Type*} [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁] [IsManifold I₁ ∞ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  {H₂ : Type*} [TopologicalSpace H₂] {I₂ : ModelWithCorners ℝ E₂ H₂}
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂] [IsManifold I₂ ∞ M₂]

def SmoothDisk.compDiffeomorph (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (u : SmoothDisk (I := I₁) (Q := M₁)) : SmoothDisk (I := I₂) (Q := M₂) where
  map := ⟨fun z => Φ (u.map z), Φ.continuous.comp u.map.continuous⟩
  smooth z := by
    obtain ⟨F⟩ := u.smooth z
    refine ⟨{
      map := fun w => Φ (F.map w)
      domain := F.domain
      isOpen_domain := F.isOpen_domain
      mem_domain := F.mem_domain
      smooth := Φ.contMDiff.comp_contMDiffOn F.smooth
      agrees := ?_ }⟩
    intro w hw
    simp only [diskExtension, dite_eq_left hw.2, F.agrees ⟨hw.1, hw.2⟩, ContinuousMap.coe_mk]

def InteriorSmoothDisk.compDiffeomorph (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (u : InteriorSmoothDisk (I := I₁) (Q := M₁)) : InteriorSmoothDisk (I := I₂) (Q := M₂) where
  map := ⟨fun z => Φ (u.map z), Φ.continuous.comp u.map.continuous⟩
  smooth z hz := by
    obtain ⟨F⟩ := u.smooth z hz
    refine ⟨{
      map := fun w => Φ (F.map w)
      domain := F.domain
      isOpen_domain := F.isOpen_domain
      mem_domain := F.mem_domain
      smooth := Φ.contMDiff.comp_contMDiffOn F.smooth
      agrees := ?_ }⟩
    intro w hw
    simp only [diskExtension, dite_eq_left hw.2, F.agrees ⟨hw.1, hw.2⟩, ContinuousMap.coe_mk]

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
theorem IsSignedWeaklyMonotoneTrace.comp_diffeomorph (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    {u : Disk → M₁} {γ : ContinuousFreeLoop M₁} (h : IsSignedWeaklyMonotoneTrace u γ) :
    IsSignedWeaklyMonotoneTrace (fun z => Φ (u z))
      ((⟨Φ, Φ.continuous⟩ : C(M₁, M₂)).comp γ) := by
  obtain ⟨φ, hφ, hm, ht⟩ := h
  exact ⟨φ, hφ, hm, fun t => congrArg Φ (ht t)⟩

omit [IsManifold I₁ ∞ M₁] [IsManifold I₂ ∞ M₂] in
theorem SmoothDisk.comp_diffeomorph_map (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (u : SmoothDisk (I := I₁) (Q := M₁)) (z : Disk) :
    (SmoothDisk.compDiffeomorph Φ u).map z = Φ (u.map z) := rfl

variable [FiniteDimensional ℝ E₁] [T2Space M₁]

theorem riemannianAreaDensity_pullbackMetricCross
    (g : SmoothRiemannianMetric I₂ M₂) (Ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (U : ℂ → M₁) (z : ℂ) :
    Geometry.riemannianAreaDensity (Diffeomorph.pullbackMetricCross g Ψ) U z =
      Geometry.riemannianAreaDensity g (fun w => Ψ (U w)) z := by
  by_cases hU : MDifferentiableAt 𝓘(ℝ, ℂ) I₁ U z
  · have hd : mfderiv 𝓘(ℝ, ℂ) I₂ (fun w => Ψ (U w)) z =
        (mfderiv I₁ I₂ (Ψ : M₁ → M₂) (U z)).comp (mfderiv 𝓘(ℝ, ℂ) I₁ U z) :=
      mfderiv_comp z (Ψ.contMDiff.contMDiffAt.mdifferentiableAt (by simp)) hU
    have hv (c : ℂ) : (mfderiv I₁ I₂ (Ψ : M₁ → M₂) (U z))
        ((mfderiv 𝓘(ℝ, ℂ) I₁ U z) c) =
        (mfderiv 𝓘(ℝ, ℂ) I₂ (fun w => Ψ (U w)) z) c := by
      rw [hd]
      rfl
    simp only [Geometry.riemannianAreaDensity, Geometry.tangentTwoJacobian,
      Diffeomorph.pullbackMetricCross_inner, hv]
  · have hU' : ¬ MDifferentiableAt 𝓘(ℝ, ℂ) I₂ (fun w => Ψ (U w)) z := by
      intro h
      refine hU ?_
      have hcomp : MDifferentiableAt 𝓘(ℝ, ℂ) I₁ (fun w => Ψ.symm (Ψ (U w))) z :=
        (Ψ.symm.contMDiff.contMDiffAt.mdifferentiableAt (by simp)).comp z h
      have heq : (fun w => Ψ.symm (Ψ (U w))) = U :=
        funext fun w => Ψ.symm_apply_apply (U w)
      rwa [heq] at hcomp
    rw [Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU,
      Geometry.riemannianAreaDensity_eq_zero_of_not_mdifferentiableAt _ hU']

theorem riemannianDiskArea_pullbackMetricCross
    (g : SmoothRiemannianMetric I₂ M₂) (Ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (u : Disk → M₁) :
    Geometry.riemannianDiskArea (Diffeomorph.pullbackMetricCross g Ψ) u =
      Geometry.riemannianDiskArea g (fun z => Ψ (u z)) := by
  rw [Geometry.riemannianDiskArea, Geometry.riemannianDiskArea]
  refine integral_congr_ae ?_
  filter_upwards [Geometry.ae_disk_interior] with z hz
  rw [riemannianAreaDensity_pullbackMetricCross]
  refine Geometry.riemannianAreaDensity_congr g ?_
  filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
  simp only [Geometry.diskExtension, Function.comp_apply]

theorem diskArea_pullbackMetricCross
    (g : SmoothRiemannianMetric I₂ M₂) (Ψ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂) (u : Disk → M₁) :
    diskArea (Diffeomorph.pullbackMetricCross g Ψ) u = diskArea g (fun z => Ψ (u z)) := by
  rw [diskArea_eq_riemannianDiskArea, diskArea_eq_riemannianDiskArea,
    riemannianDiskArea_pullbackMetricCross]

theorem diskArea_comp_diffeomorph (Φ : M₁ ≃ₘ⟮I₁, I₂⟯ M₂)
    (g : SmoothRiemannianMetric I₂ M₂) (u : SmoothDisk (I := I₁) (Q := M₁)) :
    diskArea (Diffeomorph.pullbackMetricCross g Φ) u.map =
      diskArea g (fun z => Φ (u.map z)) :=
  diskArea_pullbackMetricCross g Φ u.map

end Transport

end DifferentialGeometry.PDE.RicciFlow.Extinction.Width
end
end
-- ====== end DifferentialGeometry/Geometry/Flow/RicciFlow/Extinction/Width/PlateauBridge.lean ======
