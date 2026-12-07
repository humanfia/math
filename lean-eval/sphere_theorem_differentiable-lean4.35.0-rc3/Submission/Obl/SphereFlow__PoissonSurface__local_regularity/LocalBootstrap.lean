import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.LocalEquation
import Submission.Obl.SphereFlow__PoissonSurface__local_regularity.Patching

open Set MeasureTheory
open scoped Topology

namespace Submission.Obl.SphereFlow__PoissonSurface__local_regularity

open Submission.Obl.SphereFlow__SurfaceParabolic__short_time

/-- Cutoff bootstrapping gives every local Sobolev order for a weak solution
and for each of its first coordinate derivatives. -/
theorem all_localSobolev_of_elliptic
    {U : Set R2} (hU : IsOpen U) {a : Fin 2 → Fin 2 → R2 → ℝ}
    {u F : R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    {c L : ℝ} (hc : 0 < c)
    (hell : ∀ x (v : Fin 2 → ℝ),
      c * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a i j x * v j * v i)
    (hDa : ∀ i j x, ‖fderiv ℝ (a i j) x‖ ≤ L)
    (hu : ∀ K : Set R2, IsCompact K → K ⊆ U → MemLp u 2 (volume.restrict K))
    (hG : ∀ j K, IsCompact K → K ⊆ U → MemLp (G j) 2 (volume.restrict K))
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hgrad : ∀ j, HasWeakPartialOn U u (G j) j) (hdiv : WeakEllipticOn U a G F) :
    ∀ n : ℕ, LocalSobolev n U u ∧ ∀ j, LocalSobolev n U (G j) := by
  have hu0 := localSobolev_zero hu
  have hG0 (j : Fin 2) := localSobolev_zero (hG j)
  have huL := locallyIntegrableOn_of_memLp_compacts hU hu
  have hGL (j : Fin 2) := locallyIntegrableOn_of_memLp_compacts hU (hG j)
  have hFL := hF.continuousOn.locallyIntegrableOn hU.measurableSet (μ := volume)
  intro n
  induction n with
  | zero => exact ⟨hu0, hG0⟩
  | succ n ih =>
    have huGain : LocalSobolev (n+2) U u := by
      intro χ hχ
      have hC0 (j : Fin 2) := cutoffGradient_sobolev hu0 hG0 hχ j
      exact compact_elliptic_gain ha hc hell hDa n (hu0 χ hχ) hC0
        (fun j => (hgrad j).cutoff huL (hGL j) hχ)
        (hdiv.cutoff ha hgrad huL hGL hFL hχ)
        (cutoffSource_sobolev ha hχ ih.1 ih.2 (localSobolev_smooth hU hF n))
    refine ⟨huGain.mono (by omega), fun j χ hχ => ?_⟩
    have hC0 := cutoffGradient_sobolev hu0 hG0 hχ j
    have hC : CompactSobolev (n+1) (cutoffGradient χ u G j) :=
      (huGain χ hχ).partial ((hgrad j).cutoff huL (hGL j) hχ)
        hC0.locallyIntegrable hC0.support
    have hD : CompactSobolev (n+1) (fun x => pderiv j χ x * u x) :=
      (huGain _ (hχ.partial j)).mono (by omega)
    convert hC.sub hD using 1
    funext x
    dsimp [cutoffGradient]
    ring

/-- A cutoff equal to one on a smaller neighborhood of a specified point. -/
theorem exists_test_one_near {U : Set R2} (hU : IsOpen U) {x : R2} (hx : x ∈ U) :
    ∃ χ : R2 → ℝ, TestOn U χ ∧ (∀ y, χ y ∈ Icc (0:ℝ) 1) ∧
      ∃ V : Set R2, IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ∀ y ∈ V, χ y = 1 := by
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let b : ContDiffBump x := ⟨r/4, r/2, by positivity, by linarith⟩
  have hbs : tsupport b ⊆ U := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by dsimp [b]; linarith)).trans hball
  refine ⟨b, ⟨b.contDiff, b.hasCompactSupport, hbs⟩,
    fun y => ⟨b.nonneg, b.le_one⟩, Metric.ball x b.rIn, Metric.isOpen_ball,
      Metric.mem_ball_self b.rIn_pos, ?_, ?_⟩
  · exact (Metric.ball_subset_ball (by dsimp [b]; linarith)).trans hball
  · intro y hy
    exact b.one_of_mem_closedBall (Metric.ball_subset_closedBall hy)

/-- All local weak Sobolev orders produce smooth local representatives that
patch on overlaps. -/
theorem smooth_representative_of_all_localSobolev
    {U : Set R2} (hU : IsOpen U) {u : R2 → ℝ}
    (hu : ∀ n : ℕ, LocalSobolev n U u) :
    ∃ w : R2 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w U ∧ u =ᵐ[volume.restrict U] w := by
  apply patch_smooth_representatives volume
  intro x hx
  obtain ⟨χ, hχ, _, V, hVo, hxV, hVU, hχV⟩ := exists_test_one_near hU hx
  obtain ⟨w, hw, hae⟩ := smooth_representative_of_all_compactSobolev (fun n => hu n χ hχ)
  refine ⟨V, hVo, hxV, hVU, w, hw.contDiffOn, ?_⟩
  filter_upwards [ae_restrict_of_ae hae, ae_restrict_mem hVo.measurableSet] with y hy hyV
  simpa only [hχV y hyV, one_mul] using hy

theorem local_regularity_uniform_coefficients
    {U : Set R2} (hU : IsOpen U) {a : Fin 2 → Fin 2 → R2 → ℝ}
    {u F : R2 → ℝ} {G : Fin 2 → R2 → ℝ}
    (ha : ∀ i j, ContDiff ℝ (⊤ : ℕ∞) (a i j))
    {c L : ℝ} (hc : 0 < c)
    (hell : ∀ x (v : Fin 2 → ℝ),
      c * (∑ i, v i ^ 2) ≤ ∑ i, ∑ j, a i j x * v j * v i)
    (hDa : ∀ i j x, ‖fderiv ℝ (a i j) x‖ ≤ L)
    (hu : ∀ K : Set R2, IsCompact K → K ⊆ U → MemLp u 2 (volume.restrict K))
    (hG : ∀ j K, IsCompact K → K ⊆ U → MemLp (G j) 2 (volume.restrict K))
    (hF : ContDiffOn ℝ (⊤ : ℕ∞) F U)
    (hgrad : ∀ j, HasWeakPartialOn U u (G j) j) (hdiv : WeakEllipticOn U a G F) :
    ∃ w : R2 → ℝ, ContDiffOn ℝ (⊤ : ℕ∞) w U ∧ u =ᵐ[volume.restrict U] w :=
  smooth_representative_of_all_localSobolev hU
    (fun n => (all_localSobolev_of_elliptic hU ha hc hell hDa hu hG hF hgrad hdiv n).1)

end Submission.Obl.SphereFlow__PoissonSurface__local_regularity
