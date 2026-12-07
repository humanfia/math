import Submission.Port.RealIrreducible
import Submission.Obl.relative_characteristic_wake.CharacteristicComponent
import Submission.Obl.relative_characteristic_wake.CharacteristicAnchors
import Submission.Obl.relative_characteristic_wake.Topology

-- v4.36 port: noncomputable section
noncomputable section


open Set Filter Topology
open LeanEval.ComplexAnalysis Submission.Seed.Mandelbar

namespace Submission.Obl.relative_characteristic_wake

/-- Common landing does not depend on the normalized Böttcher chart chosen. -/
theorem exists_bottcher_commonLanding_iff {c : ℂ} (hc : c ∈ Mandelbar) :
    (∃ b : OpenPartialHomeomorph ℂ ℂ, Bottcher c b ∧
      ∃ p : ℂ, Tendsto (ray b 371) atBot (𝓝 p) ∧
        Tendsto (ray b 404) atBot (𝓝 p)) ↔ CharacteristicCommonLanding c := by
  constructor
  · rintro ⟨b, hb, p, h₁, h₂⟩
    rw [ray_eq_bchart_ray hc hb 371] at h₁
    rw [ray_eq_bchart_ray hc hb 404] at h₂
    exact ⟨p, h₁, h₂⟩
  · rintro ⟨p, h₁, h₂⟩
    exact ⟨bchart c, bchart_bottcher hc, p, h₁, h₂⟩

/-- The closure of the common-landing parameter locus. -/
def commonLandingLocus : Set ℂ :=
  closure {c : ℂ | c ∈ Mandelbar ∧ CharacteristicCommonLanding c}

theorem component_subset_commonLandingLocus {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) : H ⊆ commonLandingLocus := by
  intro c hc
  apply subset_closure
  have hcA : c ∈ AttractingFive := by
    rw [hH] at hc
    exact connectedComponentIn_subset _ _ hc
  have hcM := attractingFive_subset_mandelbar hcA
  rcases interior_subset (component_subset_interior_characteristicSide hH hc) with h | h
  · exact h
  · exact (h.1 hcM).elim

theorem zero_not_mem_commonLandingLocus : (0 : ℂ) ∉ commonLandingLocus := by
  intro h
  apply zero_not_mem_closure_characteristicSide
  exact closure_mono (fun c hc => Or.inl hc) h

theorem commonLandingLocus_wake {H : Set ℂ}
    (hH : H = connectedComponentIn AttractingFive cW) :
    ∃ B : Set ℂ, IsOpen B ∧ cW ∈ B ∧ (0 : ℂ) ∉ closure B ∧ H ⊆ B ∧
      ∀ c ∈ frontier B ∩ Mandelbar,
        c ∈ commonLandingLocus ∩ closure (Mandelbar \ commonLandingLocus) := by
  have hHo : IsOpen H := by rw [hH]; exact isOpen_attractingFive.connectedComponentIn
  have hcW : cW ∈ H := by
    rw [hH]
    exact mem_connectedComponentIn marked_mem_attractingFive
  exact exists_relative_wake isClosed_closure hHo (component_subset_commonLandingLocus hH)
    hcW Submission.zero_mem_mandelbar zero_not_mem_commonLandingLocus

end Submission.Obl.relative_characteristic_wake
