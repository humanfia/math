import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.GaussLemma
import Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists.RadialPotential

open Set Filter
open scoped ContDiff Topology

namespace Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
namespace CoordinateSpray

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]

/-- The local data supplied by the geodesic equation, including a smooth logarithm and the
Gauss identity on the whole source of the exponential chart. -/
structure NormalNeighborhood (g : E → E →L[ℝ] E →L[ℝ] ℝ)
    (Γ : E → E →L[ℝ] E →L[ℝ] E) (U : Set E) (q : E) where
  field : E × E → E × E
  smooth : ContDiff ℝ ∞ field
  compact : HasCompactSupport field
  chart : OpenPartialHomeomorph E E
  chart_eq : (chart : E → E) = exponential field smooth compact q
  zero_mem : (0 : E) ∈ chart.source
  chart_zero : chart 0 = q
  chart_deriv_zero : HasFDerivAt chart (ContinuousLinearMap.id ℝ E) 0
  inverse_smooth : ContDiffOn ℝ ∞ chart.symm chart.target
  target_subset : chart.target ⊆ U
  geodesic : ∀ v ∈ chart.source, ∀ t ∈ Icc (0 : ℝ) 1,
    (StaticFlow.flow field smooth compact t (q, v)).1 ∈ U ∧
    HasDerivAt (fun s => StaticFlow.flow field smooth compact s (q, v))
      (spray Γ (StaticFlow.flow field smooth compact t (q, v))) t
  gauss : ∀ v ∈ chart.source, ∀ w,
    g (chart v) (StaticFlow.flow field smooth compact 1 (q, v)).2
      (fderiv ℝ chart v w) = g q v w

/-- Smooth symmetric compatible coordinate data give normal neighborhoods. -/
theorem exists_normalNeighborhood
    (g : E → E →L[ℝ] E →L[ℝ] ℝ) (Γ : E → E →L[ℝ] E →L[ℝ] E)
    {U : Set E} (hU : IsOpen U) (hg : ContDiffOn ℝ ∞ g U)
    (hΓ : ContDiffOn ℝ ∞ Γ U)
    (hsymm : ∀ z ∈ U, ∀ a b, g z a b = g z b a)
    (hΓsymm : ∀ z ∈ U, ∀ a b, Γ z a b = Γ z b a)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {q : E} (hq : q ∈ U) : Nonempty (NormalNeighborhood g Γ U q) := by
  obtain ⟨f, hf, hc, heq, hzero, _, hd⟩ := exists_cutoff hU hΓ hq
  obtain ⟨e₀, he₀, h0, hi⟩ := exists_smooth_local_inverse (exponential_contDiff f hf hc q) hd
  have hnear := (eventually_geodesic f hf hc q heq (hU.mem_nhds hq)).and
    (eventually_gauss g Γ hU hg hsymm hΓsymm hcompat f hf hc q hq heq)
  obtain ⟨V, hVsub, hVo, hV0⟩ := mem_nhds_iff.mp hnear
  let e := e₀.restr V
  have he : (e : E → E) = exponential f hf hc q := he₀
  have hsource : e.source = e₀.source ∩ V := by simp [e, hVo.interior_eq]
  have hgeo (v : E) (hv : v ∈ e.source) := (hVsub ((hsource ▸ hv).2)).1
  have hezero : e 0 = q := by rw [he]; exact exponential_zero f hf hc q hzero
  refine ⟨⟨f, hf, hc, e, he, ?_, hezero, ?_, ?_, ?_, hgeo, ?_⟩⟩
  · rw [hsource]
    exact ⟨h0, hV0⟩
  · rw [he]
    exact hd
  · exact hi.mono (by intro y hy; exact hy.1)
  · intro y hy
    have h := (hgeo (e.symm y) (e.map_target hy) 1 ⟨zero_le_one, le_rfl⟩).1
    change exponential f hf hc q (e.symm y) ∈ U at h
    rwa [← he, e.right_inv hy] at h
  · intro v hv w
    rw [he]
    exact (hVsub ((hsource ▸ hv).2)).2 w

namespace NormalNeighborhood

variable {g : E → E →L[ℝ] E →L[ℝ] ℝ}
  {Γ : E → E →L[ℝ] E →L[ℝ] E} {U : Set E} {q : E}
  (N : NormalNeighborhood g Γ U q)

theorem chart_smooth : ContDiff ℝ ∞ N.chart := by
  rw [N.chart_eq]
  exact exponential_contDiff N.field N.smooth N.compact q

theorem center_mem : q ∈ N.chart.target := by
  simpa only [N.chart_zero] using N.chart.map_source N.zero_mem

theorem inverse_center : N.chart.symm q = 0 := by
  simpa only [N.chart_zero] using N.chart.left_inv N.zero_mem

theorem inverse_hasFDerivAt_center :
    HasFDerivAt N.chart.symm (ContinuousLinearMap.id ℝ E) q := by
  have hlog := ((N.inverse_smooth.contDiffAt
    (N.chart.open_target.mem_nhds N.center_mem)).differentiableAt (by simp)).hasFDerivAt
  have hc := derivative_comp_inverse N.chart N.chart_smooth N.inverse_smooth N.center_mem
  rw [N.inverse_center, N.chart_deriv_zero.fderiv, ContinuousLinearMap.id_comp] at hc
  rwa [hc] at hlog

/-- The squared radial coordinate in a normal neighborhood. -/
noncomputable def radiusSq (z : E) : ℝ := g q (N.chart.symm z) (N.chart.symm z)

/-- The velocity at the end of the corresponding radial geodesic. -/
noncomputable def radialVelocity (z : E) : E :=
  (StaticFlow.flow N.field N.smooth N.compact 1 (q, N.chart.symm z)).2

theorem radiusSq_smooth : ContDiffOn ℝ ∞ N.radiusSq N.chart.target :=
  quadratic_radius_contDiffOn (g q) N.chart N.inverse_smooth

theorem radiusSq_center : N.radiusSq q = 0 := by
  simp [radiusSq, N.inverse_center]

theorem radialVelocity_smooth : ContDiffOn ℝ ∞ N.radialVelocity N.chart.target :=
  contDiff_snd.comp_contDiffOn
    ((StaticFlow.spatial_contDiff N.field N.smooth N.compact 1 ⟨zero_le_one, le_rfl⟩).comp_contDiffOn (contDiffOn_const.prodMk N.inverse_smooth))

theorem radiusSq_hasFDerivAt (hsymm : ∀ a b, g q a b = g q b a)
    {z : E} (hz : z ∈ N.chart.target) :
    HasFDerivAt N.radiusSq ((2 : ℝ) • g z (N.radialVelocity z)) z :=
  quadratic_radius_hasFDerivAt (g q) hsymm g
    (fun v => (StaticFlow.flow N.field N.smooth N.compact 1 (q, v)).2)
    N.chart N.chart_smooth N.inverse_smooth N.gauss hz

theorem radialVelocity_energy
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {z : E} (hz : z ∈ N.chart.target) :
    g z (N.radialVelocity z) (N.radialVelocity z) = N.radiusSq z := by
  have h := CoordinateEnergy.energy_eq_initial hg hcompat zero_le_one
    (fun t ht => (N.geodesic (N.chart.symm z) (N.chart.map_target hz) t ht).2)
    (fun t ht => (N.geodesic (N.chart.symm z) (N.chart.map_target hz) t ht).1)
    (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one, le_rfl⟩)
  rw [StaticFlow.initial] at h
  change g (exponential N.field N.smooth N.compact q (N.chart.symm z))
    (N.radialVelocity z) (N.radialVelocity z) = N.radiusSq z at h
  rwa [← N.chart_eq, N.chart.right_inv hz] at h

/-- A radial geodesic is a globally smooth curve with the prescribed endpoints. -/
noncomputable def radialPath (v : E) (t : ℝ) : E :=
  (StaticFlow.flow N.field N.smooth N.compact t (q, v)).1

theorem radialPath_smooth (v : E) : ContDiff ℝ ∞ (N.radialPath v) :=
  contDiff_fst.comp (StaticFlow.time_contDiff N.field N.smooth N.compact (q, v))

theorem radialPath_zero (v : E) : N.radialPath v 0 = q := by
  simp [radialPath, StaticFlow.initial]

theorem radialPath_one (v : E) : N.radialPath v 1 = N.chart v := by
  rw [N.chart_eq]
  rfl

theorem radialPath_hasDerivAt {v : E} (hv : v ∈ N.chart.source)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (N.radialPath v) (StaticFlow.flow N.field N.smooth N.compact t (q, v)).2 t :=
  hasDerivAt_fst (N.geodesic v hv t ht).2

theorem radialPath_energy
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {v : E} (hv : v ∈ N.chart.source) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    g (N.radialPath v t) (deriv (N.radialPath v) t) (deriv (N.radialPath v) t) =
      g q v v := by
  rw [(N.radialPath_hasDerivAt hv ht).deriv]
  have h := CoordinateEnergy.energy_eq_initial hg hcompat zero_le_one
    (fun s hs => (N.geodesic v hv s hs).2)
    (fun s hs => (N.geodesic v hv s hs).1) ht
  simpa only [StaticFlow.initial, radialPath] using h

/-- The radial path has exactly the square root of the initial quadratic energy as length. -/
theorem radialPath_length
    (hg : ∀ z ∈ U, DifferentiableAt ℝ g z)
    (hcompat : ∀ z ∈ U, ∀ a b c,
      fderiv ℝ g z a b c = g z (Γ z a b) c + g z b (Γ z a c))
    {v : E} (hv : v ∈ N.chart.source) :
    (∫ t in (0 : ℝ)..1, Real.sqrt
      (g (N.radialPath v t) (deriv (N.radialPath v) t) (deriv (N.radialPath v) t))) =
      Real.sqrt (g q v v) := by
  calc
    _ = ∫ _t in (0 : ℝ)..1, Real.sqrt (g q v v) := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact congrArg Real.sqrt (N.radialPath_energy hg hcompat hv (t := t) (by simpa using ht))
    _ = _ := by simp

end NormalNeighborhood
end CoordinateSpray
end Submission.Obl.SphereFlow__Geodesic__minimizing_curve_exists
