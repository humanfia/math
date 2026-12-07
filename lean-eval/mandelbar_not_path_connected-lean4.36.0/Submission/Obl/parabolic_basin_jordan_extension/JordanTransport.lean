import Submission.Port.RealIrreducible
import Mathlib
import Submission.Seed.TauCeti.Topology.JordanCurve.Basic

namespace Submission.Obl.parabolic_basin_jordan_extension

open Set Topology

/-- The parametrization used in the frozen statement is the seed's Jordan-curve predicate. -/
theorem jordan_param_iff {S : Set ℂ} :
    (∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = S) ↔
      Submission.Seed.TauCeti.IsJordanCurve S := by
  constructor
  · rintro ⟨γ, hγ, hγi, rfl⟩
    exact ⟨(hγ.isClosedEmbedding hγi).isEmbedding.toHomeomorph.symm⟩
  · rintro ⟨e⟩
    exact ⟨Submission.Seed.TauCeti.jordanParam e,
      Submission.Seed.TauCeti.continuous_jordanParam e,
      Submission.Seed.TauCeti.jordanParam_injective e,
      Submission.Seed.TauCeti.range_jordanParam e⟩

/-- Conjugation commutes with closure. -/
theorem closure_conj_image (U : Set ℂ) :
    closure ((starRingEnd ℂ) '' U) = (starRingEnd ℂ) '' closure U := by
  exact (Complex.conjCLE.toHomeomorph.image_closure U).symm

/-- Conjugation commutes with frontier. -/
theorem frontier_conj_image (U : Set ℂ) :
    frontier ((starRingEnd ℂ) '' U) = (starRingEnd ℂ) '' frontier U := by
  exact (Complex.conjCLE.toHomeomorph.image_frontier U).symm

/-- The reflected Jordan curve has the reflected parametrization. -/
theorem jordan_frontier_conj {U : Set ℂ}
    (hU : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U) :
    ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
      range γ = frontier ((starRingEnd ℂ) '' U) := by
  obtain ⟨γ, hγc, hγi, hγr⟩ := hU
  refine ⟨(starRingEnd ℂ) ∘ γ, Complex.continuous_conj.comp hγc,
    (starRingEnd ℂ).injective.comp hγi, ?_⟩
  rw [range_comp, hγr, frontier_conj_image]

/-- All the elementary Jordan-domain hypotheses are preserved by conjugation. -/
theorem conj_domain_properties {U : Set ℂ}
    (hUo : IsOpen U) (hUc : IsConnected U) (hUb : Bornology.IsBounded U)
    (hUj : ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧ range γ = frontier U) :
    IsOpen ((starRingEnd ℂ) '' U) ∧ IsConnected ((starRingEnd ℂ) '' U) ∧
      Bornology.IsBounded ((starRingEnd ℂ) '' U) ∧
      ∃ γ : Circle → ℂ, Continuous γ ∧ Function.Injective γ ∧
        range γ = frontier ((starRingEnd ℂ) '' U) := by
  refine ⟨Complex.conjCLE.toHomeomorph.isOpenMap _ hUo,
    hUc.image _ Complex.continuous_conj.continuousOn,
    Complex.isometry_conj.lipschitzWith.isBounded_image hUb, jordan_frontier_conj hUj⟩

end Submission.Obl.parabolic_basin_jordan_extension
