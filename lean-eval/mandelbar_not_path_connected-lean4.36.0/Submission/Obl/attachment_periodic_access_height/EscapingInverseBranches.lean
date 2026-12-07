import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.LogAlongCut
import Submission.Obl.attachment_periodic_access_height.BottcherRays

-- v4.36 port: noncomputable section
noncomputable section


/-!
# Inverse branches below the escaping critical value

For an escaping parameter the critical value's outward Böttcher ray avoids
the strict Green sublevel at that value. Moving the cut out along that ray
gives two continuous antiholomorphic inverse branches on the whole sublevel.
-/

open Complex Set Filter Topology Function Metric
open scoped ComplexConjugate unitInterval
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

/-- The strict Green sublevel through the critical value. -/
def criticalSublevel (c : ℂ) : Set ℂ := {z | green c z < 2 * green c 0}

lemma isOpen_criticalSublevel (c : ℂ) : IsOpen (criticalSublevel c) :=
  isOpen_lt (continuous_green_left c) continuous_const

lemma isBounded_criticalSublevel (c : ℂ) : Bornology.IsBounded (criticalSublevel c) := by
  apply Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr
  refine ⟨max (2 * ‖c‖ + 2) (Real.exp (2 * green c 0 + 1)), ?_⟩
  intro z hz
  rw [mem_closedBall_zero_iff]
  exact green_sublevel_norm_bound le_rfl hz.le

/-- An outward part of the critical-value ray supplies a cut past the
bounded Green sublevel. -/
theorem exists_critical_cut {c : ℂ} (hc : c ∉ Mandelbar) :
    ∃ ρ : C(unitInterval, ℂ), ρ 0 = c ∧
      (∀ t, ρ t ∉ criticalSublevel c) ∧
      ∀ z ∈ criticalSublevel c, ‖z‖ < ‖ρ 1‖ := by
  let R := max (2 * ‖c‖ + 2) (Real.exp (2 * green c 0 + 1))
  obtain ⟨B, hB⟩ := (isCompact_closedBall (0 : ℂ) R).exists_bound_of_continuousOn
    (continuous_green_left c).continuousOn
  let T := max B 0 + 1
  have hT : 0 ≤ T := by dsimp [T]; linarith [le_max_right B 0]
  have hgreen : 0 < green c 0 := green_zero_pos hc
  let w : unitInterval → ℂ := fun t => Complex.exp (((t : ℝ) * T : ℝ) : ℂ) * ppar c
  have hw : ∀ t, ‖w t‖ = Real.exp ((t : ℝ) * T + 2 * green c 0) := by
    intro t
    simp only [w, norm_mul, Complex.norm_exp, Complex.ofReal_re, norm_ppar hc,
      Real.exp_add]
  have htarget : ∀ t, w t ∈ (bchart c).target := by
    intro t
    rw [bchart_target]
    change Real.exp (green c 0) < ‖w t‖
    rw [hw, Real.exp_lt_exp]
    have hn : 0 ≤ (t : ℝ) * T := mul_nonneg t.property.1 hT
    linarith
  have hcont : Continuous w := by dsimp [w]; fun_prop
  let ρ : C(unitInterval, ℂ) := ⟨fun t => (bchart c).symm (w t),
    (bchart c).continuousOn_symm.comp_continuous hcont htarget⟩
  have hg (t : unitInterval) : green c (ρ t) = (t : ℝ) * T + 2 * green c 0 := by
    change green c ((bchart c).symm (w t)) = _
    rw [green_eq_log_bchart c _ ((bchart c).map_target (htarget t)),
      (bchart c).right_inv (htarget t), hw, Real.log_exp]
  refine ⟨ρ, ?_, ?_, ?_⟩
  · change (bchart c).symm (w 0) = c
    have hw0 : w 0 = bchart c c := by simp [w, bchart_apply, ppar]
    rw [hw0]
    apply (bchart c).left_inv
    rw [bchart_source]
    exact param_mem_bdom hc
  · intro t ht
    change green c (ρ t) < 2 * green c 0 at ht
    rw [hg] at ht
    have hn : 0 ≤ (t : ℝ) * T := mul_nonneg t.property.1 hT
    linarith
  · intro z hz
    have hzR : ‖z‖ ≤ R := green_sublevel_norm_bound le_rfl hz.le
    have hρ : R < ‖ρ 1‖ := by
      by_contra hn
      have hbound := hB (ρ 1) (by rw [mem_closedBall_zero_iff]; exact le_of_not_gt hn)
      rw [Real.norm_eq_abs, abs_of_nonneg (green_nonneg c (ρ 1)), hg] at hbound
      change 1 * T + 2 * green c 0 ≤ B at hbound
      dsimp [T] at hbound
      linarith [le_max_left B 0]
    exact hzR.trans_lt hρ

/-- There is one holomorphic choice of the square root on the entire
critical-value sublevel. -/
theorem exists_critical_sqrt {c : ℂ} (hc : c ∉ Mandelbar) :
    ∃ s : ℂ → ℂ, DifferentiableOn ℂ s (criticalSublevel c) ∧
      ∀ z ∈ criticalSublevel c, s z ^ 2 = z - c := by
  obtain ⟨ρ, hρ0, havoid, hfar⟩ := exists_critical_cut hc
  obtain ⟨s, hs, he⟩ := exists_holomorphic_sqrt_of_cut_path
    (isOpen_criticalSublevel c) ρ havoid hfar
  exact ⟨s, hs, fun z hz => by simpa only [hρ0] using he z hz⟩

/-- A continuous antiholomorphic inverse branch, whose negative is the
other inverse branch. Both strictly halve the Green potential. -/
theorem exists_critical_inverse {c : ℂ} (hc : c ∉ Mandelbar) :
    ∃ g : ℂ → ℂ, ContinuousOn g (criticalSublevel c) ∧
      DifferentiableOn ℂ (fun z => conj (g z)) (criticalSublevel c) ∧
      ∀ z ∈ criticalSublevel c,
        Tantibar c (g z) = z ∧ green c (g z) = green c z / 2 ∧ g z ≠ 0 ∧
        ∀ w, Tantibar c w = z ↔ w = g z ∨ w = -g z := by
  obtain ⟨s, hs, he⟩ := exists_critical_sqrt hc
  let g : ℂ → ℂ := fun z => conj (s z)
  have hge : ∀ z ∈ criticalSublevel c, Tantibar c (g z) = z := by
    intro z hz
    simp only [Tantibar, g, starRingEnd_self_apply, he z hz, sub_add_cancel]
  refine ⟨g, Complex.continuous_conj.comp_continuousOn hs.continuousOn, ?_, ?_⟩
  · simpa only [g, starRingEnd_self_apply] using hs
  · intro z hz
    refine ⟨hge z hz, ?_, ?_, ?_⟩
    · have hh := green_tantibar c (g z)
      rw [hge z hz] at hh
      linarith
    · intro hn
      have hh := hge z hz
      rw [hn] at hh
      have hz' : z = c := by simpa [Tantibar] using hh.symm
      have hzc : green c c < 2 * green c 0 := hz' ▸ hz
      rw [green_param] at hzc
      exact (lt_irrefl _ hzc)
    · intro w
      conv_lhs => rw [← hge z hz]
      simp only [Tantibar, add_left_inj, sq_eq_sq_iff_eq_or_eq_neg]
      constructor
      · rintro (h | h)
        · left
          simpa only [starRingEnd_self_apply] using congrArg (starRingEnd ℂ) h
        · right
          simpa only [map_neg, starRingEnd_self_apply] using congrArg (starRingEnd ℂ) h
      · rintro (h | h)
        · exact Or.inl (congrArg (starRingEnd ℂ) h)
        · exact Or.inr (by simpa only [map_neg] using congrArg (starRingEnd ℂ) h)

/-- The image of either branch lies in a compact Green sublevel strictly
inside its domain. -/
lemma critical_inverse_compact_range {c : ℂ} (hc : c ∉ Mandelbar) {g : ℂ → ℂ}
    (hg : ∀ z ∈ criticalSublevel c, Tantibar c (g z) = z) :
    ∃ K : Set ℂ, IsCompact K ∧ K ⊆ criticalSublevel c ∧
      g '' criticalSublevel c ⊆ K := by
  let K := {z : ℂ | green c z ≤ green c 0}
  have hKclosed : IsClosed K := isClosed_le (continuous_green_left c) continuous_const
  have hKbounded : Bornology.IsBounded K := by
    apply Metric.isBounded_iff_subset_closedBall (0 : ℂ) |>.mpr
    refine ⟨max (2 * ‖c‖ + 2) (Real.exp (green c 0 + 1)), ?_⟩
    intro z hz
    rw [mem_closedBall_zero_iff]
    exact green_sublevel_norm_bound le_rfl hz
  refine ⟨K, (isCompact_iff_isClosed_bounded.mpr ⟨hKclosed, hKbounded⟩), ?_, ?_⟩
  · intro z hz
    have hpos := green_zero_pos hc
    change green c z < 2 * green c 0
    change green c z ≤ green c 0 at hz
    linarith
  · rintro z ⟨w, hw, rfl⟩
    change green c (g w) ≤ green c 0
    have hh := green_tantibar c (g w)
    rw [hg w hw] at hh
    change green c w < 2 * green c 0 at hw
    linarith

/-- Inside the lower sublevel, belonging to the closure of one branch image
already determines the branch. -/
lemma critical_inverse_eq_of_mem_closure {c : ℂ} {g : ℂ → ℂ}
    (hg : ContinuousOn g (criticalSublevel c))
    (he : ∀ z ∈ criticalSublevel c, Tantibar c (g z) = z)
    {w : ℂ} (hw : green c w < green c 0)
    (hwcl : w ∈ closure (g '' criticalSublevel c)) : g (Tantibar c w) = w := by
  have hf : Continuous (Tantibar c) := by unfold Tantibar; fun_prop
  have hwD : Tantibar c w ∈ criticalSublevel c := by
    change green c (Tantibar c w) < 2 * green c 0
    rw [green_tantibar]
    linarith
  have hcomp : ContinuousAt (fun x => g (Tantibar c x)) w :=
    (hg.continuousAt ((isOpen_criticalSublevel c).mem_nhds hwD)).comp hf.continuousAt
  have : (𝓝[g '' criticalSublevel c] w).NeBot := mem_closure_iff_clusterPt.mp hwcl
  apply tendsto_nhds_unique_of_eventuallyEq
    (hcomp.continuousWithinAt (s := g '' criticalSublevel c))
    (continuousAt_id.continuousWithinAt (s := g '' criticalSublevel c))
  filter_upwards [self_mem_nhdsWithin] with x hx
  obtain ⟨z, hz, rfl⟩ := hx
  exact congrArg g (he z hz)

/-- The two inverse-domain closures cannot meet on the filled Julia set.
This is the separation needed for comparing landing-point itineraries. -/
theorem critical_inverse_closures_disjoint_on_zero {c : ℂ} (hc : c ∉ Mandelbar)
    {g : ℂ → ℂ} (hg : ContinuousOn g (criticalSublevel c))
    (he : ∀ z ∈ criticalSublevel c, Tantibar c (g z) = z)
    {w : ℂ} (hw : green c w = 0) (hplus : w ∈ closure (g '' criticalSublevel c)) :
    w ∉ closure ((fun z => -g z) '' criticalSublevel c) := by
  intro hminus
  have hwlt : green c w < green c 0 := by rw [hw]; exact green_zero_pos hc
  have h₁ := critical_inverse_eq_of_mem_closure hg he hwlt hplus
  have h₂ := critical_inverse_eq_of_mem_closure hg.neg
    (fun z hz => by simpa [Tantibar] using he z hz) hwlt hminus
  change -g (Tantibar c w) = w at h₂
  rw [h₁] at h₂
  have hw0 : w = 0 := by linear_combination -1 / 2 * h₂
  rw [hw0] at hw
  exact (ne_of_gt (green_zero_pos hc)) hw

end Submission.Obl.attachment_periodic_access_height
