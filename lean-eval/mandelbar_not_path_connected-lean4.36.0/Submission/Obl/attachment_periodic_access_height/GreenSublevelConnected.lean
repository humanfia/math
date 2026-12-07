import Submission.Port.RealIrreducible
import Submission.Obl.attachment_periodic_access_height.EscapingInverseBranches
import Submission.Obl.attachment_periodic_access_height.SeparatorTopology

/-!
# Connectedness of the critical Green sublevel

The part above the critical potential is a connected Böttcher collar.
Every component of the sublevel meets that collar: otherwise its closure
would stay inside the sublevel, making it clopen in the plane.
-/

open Complex Set Filter Topology Function Metric
open LeanEval.ComplexAnalysis

namespace Submission.Obl.attachment_periodic_access_height

lemma isPreconnected_critical_collar (c : ℂ) :
    IsPreconnected {z : ℂ | green c 0 < green c z ∧ green c z < 2 * green c 0} := by
  let S : Set (ℝ × ℝ) := Ioo (green c 0) (2 * green c 0) ×ˢ univ
  let e : ℝ × ℝ → ℂ := fun p => Complex.exp ((p.1 : ℂ) + p.2 * I)
  let F : ℝ × ℝ → ℂ := fun p => (bchart c).symm (e p)
  have hnorm (p : ℝ × ℝ) : ‖e p‖ = Real.exp p.1 := by simp [e, Complex.norm_exp]
  have ht : MapsTo e S (bchart c).target := by
    intro p hp
    rw [bchart_target]
    change Real.exp (green c 0) < ‖e p‖
    rw [hnorm, Real.exp_lt_exp]
    exact hp.1.1
  have hF : ContinuousOn F S := by
    apply (bchart c).continuousOn_symm.comp _ ht
    apply Continuous.continuousOn
    dsimp [e]
    fun_prop
  have hg (p : ℝ × ℝ) (hp : p ∈ S) : green c (F p) = p.1 := by
    change green c ((bchart c).symm (e p)) = p.1
    rw [green_eq_log_bchart c _ ((bchart c).map_target (ht hp)),
      (bchart c).right_inv (ht hp), hnorm, Real.log_exp]
  have himage : F '' S =
      {z : ℂ | green c 0 < green c z ∧ green c z < 2 * green c 0} := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      change green c 0 < green c (F p) ∧ green c (F p) < 2 * green c 0
      rw [hg p hp]
      exact hp.1
    · intro hz
      have hsrc : z ∈ (bchart c).source := by rw [bchart_source]; exact hz.1
      have hn : bchart c z ≠ 0 := by
        have hh := (bchart c).map_source hsrc
        rw [bchart_target] at hh
        exact norm_pos_iff.mp ((Real.exp_pos _).trans hh)
      have hre : (Complex.log (bchart c z)).re = green c z := by
        rw [Complex.log_re, green_eq_log_bchart c z hsrc]
      refine ⟨(green c z, (Complex.log (bchart c z)).im), ⟨hz, mem_univ _⟩, ?_⟩
      dsimp [F, e]
      rw [← hre, Complex.re_add_im, Complex.exp_log hn, (bchart c).left_inv hsrc]
  rw [← himage]
  exact (isPreconnected_Ioo.prod isPreconnected_univ).image F hF

lemma critical_component_meets_collar {c : ℂ} (hc : c ∉ Mandelbar)
    {z : ℂ} (hz : z ∈ criticalSublevel c) :
    ∃ w ∈ connectedComponentIn (criticalSublevel c) z, green c 0 < green c w := by
  by_contra hn
  push Not at hn
  let V := connectedComponentIn (criticalSublevel c) z
  have hsub : V ⊆ {w : ℂ | green c w ≤ green c 0} := hn
  have hcl : closure V ⊆ {w : ℂ | green c w ≤ green c 0} :=
    closure_minimal hsub (isClosed_le (continuous_green_left c) continuous_const)
  have hclD : closure V ⊆ criticalSublevel c := by
    intro w hw
    have hh := hcl hw
    change green c w ≤ green c 0 at hh
    change green c w < 2 * green c 0
    have hpos := green_zero_pos hc
    linarith
  have hclosed : IsClosed V := isClosed_of_closure_subset fun w hw =>
    closure_component_inter_subset hz ⟨hw, hclD hw⟩
  have hopen : IsOpen V := (isOpen_criticalSublevel c).connectedComponentIn
  have heq : V = univ := (show IsClopen V from ⟨hclosed, hopen⟩).eq_univ
    ⟨z, mem_connectedComponentIn hz⟩
  have hcV : c ∈ V := heq ▸ mem_univ c
  have hcD := connectedComponentIn_subset (criticalSublevel c) z hcV
  change green c c < 2 * green c 0 at hcD
  rw [green_param] at hcD
  exact lt_irrefl _ hcD

/-- The domain of the two escaping inverse branches is connected. -/
theorem isConnected_criticalSublevel {c : ℂ} (hc : c ∉ Mandelbar) :
    IsConnected (criticalSublevel c) := by
  have h0 : (0 : ℂ) ∈ criticalSublevel c := by
    change green c 0 < 2 * green c 0
    linarith [green_zero_pos hc]
  have hD : criticalSublevel c = connectedComponentIn (criticalSublevel c) 0 := by
    apply subset_antisymm _ (connectedComponentIn_subset _ _)
    intro z hz
    obtain ⟨w₀, hw₀, hw₀G⟩ := critical_component_meets_collar hc h0
    obtain ⟨w, hw, hwG⟩ := critical_component_meets_collar hc hz
    have hw₀D := connectedComponentIn_subset (criticalSublevel c) 0 hw₀
    have hwD := connectedComponentIn_subset (criticalSublevel c) z hw
    have hcol := (isPreconnected_critical_collar c).subset_connectedComponentIn
      (⟨hw₀G, hw₀D⟩ : green c 0 < green c w₀ ∧ green c w₀ < 2 * green c 0)
      (show {v : ℂ | green c 0 < green c v ∧ green c v < 2 * green c 0} ⊆
        criticalSublevel c from fun _ hv => hv.2)
      (⟨hwG, hwD⟩ : green c 0 < green c w ∧ green c w < 2 * green c 0)
    have heq₀ := connectedComponentIn_eq hw₀
    have heq := connectedComponentIn_eq hw
    rw [heq₀, connectedComponentIn_eq hcol, ← heq]
    exact mem_connectedComponentIn hz
  rw [hD]
  exact isConnected_connectedComponentIn_iff.mpr h0

end Submission.Obl.attachment_periodic_access_height
