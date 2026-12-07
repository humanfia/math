import Submission.Port.RealIrreducible
import Mathlib

open Set Metric

namespace Submission.Obl.simple_parabolic_five_component_gate

/-- A connected local part of a locus belongs to the marked component if it
contains every point of that locus sufficiently close to a frontier point. -/
theorem local_side_subset_component {A S U : Set ℂ} {b c : ℂ}
    (hS : IsPreconnected S) (hSA : S ⊆ A)
    (hU : U ∈ nhds c) (hUS : U ∩ A ⊆ S)
    (hc : c ∈ closure (connectedComponentIn A b)) :
    S ⊆ connectedComponentIn A b := by
  obtain ⟨x, hxU, hxH⟩ := mem_closure_iff_nhds.1 hc U hU
  have hxS : x ∈ S := hUS ⟨hxU, connectedComponentIn_subset A b hxH⟩
  have hSH := hS.subset_connectedComponentIn hxS hSA
  rwa [← connectedComponentIn_eq hxH] at hSH

/-- In a locally connected parameter plane, a frontier point of a component
of an open locus is outside the entire locus, not merely outside that component. -/
theorem frontier_component_not_mem_open {A : Set ℂ} {b c : ℂ}
    (hA : IsOpen A) (hc : c ∈ frontier (connectedComponentIn A b)) : c ∉ A := by
  intro hcA
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hA c hcA
  have hsub : ball c ε ⊆ connectedComponentIn A b :=
    local_side_subset_component (convex_ball c ε).isPreconnected hball
      (ball_mem_nhds c hε) inter_subset_left hc.1
  have hcH : c ∈ connectedComponentIn A b := hsub (mem_ball_self hε)
  apply hc.2
  rwa [hA.connectedComponentIn.interior_eq]

/-- Topological assembly for a local fold. The analytic input is a connected
attracting side `S` whose closure contains the projection of all nearby roots. -/
theorem gate_of_local_side {A S U : Set ℂ} {b c z : ℂ}
    {F : ℂ → ℂ → ℂ} {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ)
    (hS : IsPreconnected S) (hSA : S ⊆ A)
    (hU : U ∈ nhds c) (hUS : U ∩ A ⊆ S)
    (hc : c ∈ closure (connectedComponentIn A b))
    (hroot : ∀ a w : ℂ, dist a c < δ → dist w z < ρ → F a w = w →
      a ∈ closure S) :
    ∃ r : ℝ, 0 < r ∧ ∀ a : ℂ, dist a c < r →
      a ∉ closure (connectedComponentIn A b) →
      ∀ w : ℂ, dist w z < r → F a w ≠ w := by
  have hSH := local_side_subset_component hS hSA hU hUS hc
  refine ⟨min δ ρ, lt_min hδ hρ, ?_⟩
  intro a ha hnot w hw hfix
  apply hnot
  exact closure_mono hSH (hroot a w
    (ha.trans_le (min_le_left _ _)) (hw.trans_le (min_le_right _ _)) hfix)

/-- Equivalent neighborhood form of the desired conclusion. It is often easier
to construct separate neighborhoods in parameter and dynamical space. -/
theorem gate_iff_eventually {H : Set ℂ} {c z : ℂ} {F : ℂ → ℂ → ℂ} :
    (∃ r : ℝ, 0 < r ∧ ∀ a : ℂ, dist a c < r → a ∉ closure H →
      ∀ w : ℂ, dist w z < r → F a w ≠ w) ↔
    ∀ᶠ p : ℂ × ℂ in nhds (c, z), F p.1 p.2 = p.2 → p.1 ∈ closure H := by
  constructor
  · rintro ⟨r, hr, hg⟩
    apply Metric.eventually_nhds_iff.2
    refine ⟨r, hr, ?_⟩
    intro p hp hfix
    by_contra hn
    rw [Prod.dist_eq, max_lt_iff] at hp
    exact hg p.1 hp.1 hn p.2 hp.2 hfix
  · intro hg
    obtain ⟨r, hr, hg⟩ := Metric.eventually_nhds_iff.1 hg
    refine ⟨r, hr, ?_⟩
    intro a ha hn w hw hfix
    exact hn (hg (show dist (a, w) (c, z) < r by
      simpa only [Prod.dist_eq, max_lt_iff] using And.intro ha hw) hfix)

end Submission.Obl.simple_parabolic_five_component_gate
