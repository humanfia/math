import Submission.Obl.attachment_periodic_access_height.EscapingAnglePartition

/-!
# Continued radial rays provide cut-avoiding landing arcs

Continuity propagates the exterior formula to the critical equipotential.
Below it the forward image lies strictly below the start of the critical cut.
Thus a noncritical continued ray gives the arcs needed by the angle partition.
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate Real unitInterval
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma continued_ray_forward_coordinate {c : ℂ} (hc : c ∉ Mandelbar)
    {r : ℝ → ℂ} {S θ : ℝ} (hS : green c 0 < S)
    (hr : ContinuousOn r (Icc 0 S)) (hG : ∀ u ∈ Icc 0 S, green c (r u) = u)
    (hext : ∀ u ∈ Ioc (green c 0) S, r u = bpt c u θ) :
    ∀ u ∈ Icc (green c 0) S, bchart c (Tantibar c (r u)) = rpt (2 * u) (-2 * θ) := by
  have hI : Icc (green c 0) S ⊆ Icc 0 S :=
    fun _ hu => ⟨(green_nonneg c 0).trans hu.1, hu.2⟩
  have hf : Continuous (Tantibar c) := by unfold Tantibar; fun_prop
  have hleft : ContinuousOn (fun u => bchart c (Tantibar c (r u))) (Icc (green c 0) S) := by
    apply (bchart c).continuousOn.comp (hf.comp_continuousOn (hr.mono hI))
    intro u hu
    rw [bchart_source]
    change green c 0 < green c (Tantibar c (r u))
    rw [green_tantibar, hG u (hI hu)]
    have hpos := green_zero_pos hc
    linarith [hu.1]
  have hright : ContinuousOn (fun u => rpt (2 * u) (-2 * θ)) (Icc (green c 0) S) :=
    (continuous_rpt.comp ((continuous_const.mul continuous_id).prodMk continuous_const)).continuousOn
  have heq : EqOn (fun u => bchart c (Tantibar c (r u)))
      (fun u => rpt (2 * u) (-2 * θ)) (Ioc (green c 0) S) := by
    intro u hu
    dsimp only
    rw [hext u hu, bchart_tantibar_bpt hu.1]
  exact heq.of_subset_closure hleft hright Ioc_subset_Icc_self
    (by rw [closure_Ioc (ne_of_lt hS)])

lemma continued_ray_avoids_critical_cut {c : ℂ} (hc : c ∉ Mandelbar)
    {r : ℝ → ℂ} {S θ φ T : ℝ} (hS : green c 0 < S) (hT : 2 * S < T)
    (hφ : ppar c = rpt (2 * green c 0) φ)
    (hn : ∀ n : ℤ, -2 * θ - φ ≠ n)
    (hr : ContinuousOn r (Icc 0 S)) (hG : ∀ u ∈ Icc 0 S, green c (r u) = u)
    (hext : ∀ u ∈ Ioc (green c 0) S, r u = bpt c u θ) :
    ∀ u ∈ Icc 0 S, Tantibar c (r u) ∈ criticalSlitDomain c T := by
  intro u hu
  refine ⟨?_, ?_⟩
  · change green c (Tantibar c (r u)) < T
    rw [green_tantibar, hG u hu]
    linarith [hu.2]
  · intro hcut
    have hGu : 2 * green c 0 ≤ 2 * u := by
      simpa only [green_tantibar, hG u hu] using hcut.1
    have hu' : u ∈ Icc (green c 0) S := ⟨by linarith, hu.2⟩
    have hcoord := continued_ray_forward_coordinate hc hS hr hG hext u hu'
    have hratio : bchart c (Tantibar c (r u)) / ppar c =
        rpt (2 * u - 2 * green c 0) (-2 * θ - φ) := by
      rw [hcoord, hφ, rpt_div_rpt]
    have hi : (rpt (2 * u - 2 * green c 0) (-2 * θ - φ)).im = 0 := by
      rw [← hratio]
      exact hcut.2.1
    have hre : 0 < (rpt (2 * u - 2 * green c 0) (-2 * θ - φ)).re := by
      rw [← hratio]
      exact zero_lt_one.trans_le hcut.2.2
    obtain ⟨n, hn'⟩ := rpt_positive_real_angle hi hre
    exact hn n hn'

/-- A Green-parametrized continued ray gives a closed landing arc whose
forward image remains in the slit domain. -/
theorem exists_slit_landing_arc {c : ℂ} (hc : c ∉ Mandelbar)
    {r : ℝ → ℂ} {S θ φ T : ℝ} (hS : green c 0 < S) (hT : 2 * S < T)
    (hφ : ppar c = rpt (2 * green c 0) φ)
    (hn : ∀ n : ℤ, -2 * θ - φ ≠ n)
    (hr : ContinuousOn r (Icc 0 S)) (hG : ∀ u ∈ Icc 0 S, green c (r u) = u)
    (hext : ∀ u ∈ Ioc (green c 0) S, r u = bpt c u θ) :
    ∃ γ : C(unitInterval, ℂ), γ 0 = r 0 ∧ γ 1 = bpt c S θ ∧
      ∀ t, Tantibar c (γ t) ∈ criticalSlitDomain c T := by
  have hSpos : 0 < S := (green_nonneg c 0).trans_lt hS
  have hmaps : ∀ t : unitInterval, (t : ℝ) * S ∈ Icc 0 S := by
    intro t
    refine ⟨mul_nonneg t.property.1 hSpos.le, ?_⟩
    simpa only [one_mul] using mul_le_mul_of_nonneg_right t.property.2 hSpos.le
  let γ : C(unitInterval, ℂ) := ⟨fun t => r ((t : ℝ) * S),
    hr.comp_continuous (continuous_subtype_val.mul_const S) hmaps⟩
  refine ⟨γ, by simp [γ], ?_, ?_⟩
  · simpa [γ] using hext S ⟨hS, le_rfl⟩
  · intro t
    exact continued_ray_avoids_critical_cut hc hS hT hφ hn hr hG hext _ (hmaps t)

end Submission.Obl.attachment_periodic_access_height
