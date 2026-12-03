import Submission.Lib.HS304CharacterGeometry.Basic

set_option autoImplicit false

namespace Submission.Obl.hs304_proper_germ_quotient_identity

open Topology TopologicalSpace
open Submission.Lib.HS304SheafWitt
open Submission.Lib.HS304CharacterGeometry (openSpace)

noncomputable section

/-- Two open test neighborhoods have a common open test neighborhood.
The two maps to the ambient space agree literally. -/
theorem common_open_neighborhood (X N₁ N₂ : TestSpace)
    (k₁ : C(N₁.top, X.top)) (k₂ : C(N₂.top, X.top))
    (hk₁ : IsOpenEmbedding k₁) (hk₂ : IsOpenEmbedding k₂)
    (S : Set X.top) (h₁ : S ⊆ Set.range k₁) (h₂ : S ⊆ Set.range k₂) :
    ∃ (V : TestSpace) (m₁ : C(V.top, N₁.top)) (m₂ : C(V.top, N₂.top)),
      IsOpenEmbedding m₁ ∧ IsOpenEmbedding m₂ ∧
      k₁.comp m₁ = k₂.comp m₂ ∧ S ⊆ Set.range (k₁.comp m₁) := by
  classical
  let O : Opens N₁.top := ⟨k₁ ⁻¹' Set.range k₂,
    hk₂.isOpen_range.preimage k₁.continuous⟩
  let V := openSpace N₁ O
  let m₁ : C(V.top, N₁.top) := ⟨Subtype.val, continuous_subtype_val⟩
  let f : V.top → N₂.top := fun x => Classical.choose x.property
  have hf (x : V.top) : k₂ (f x) = k₁ (m₁ x) := Classical.choose_spec x.property
  have hfc : Continuous f := hk₂.isEmbedding.continuous_iff.mpr (by
    have hfun : k₂ ∘ f = k₁ ∘ m₁ := funext hf
    rw [hfun]
    exact k₁.continuous.comp m₁.continuous)
  let m₂ : C(V.top, N₂.top) := ⟨f, hfc⟩
  have hm₁ : IsOpenEmbedding m₁ := O.isOpen.isOpenEmbedding_subtypeVal
  have heq : k₁.comp m₁ = k₂.comp m₂ := ContinuousMap.ext (fun x => (hf x).symm)
  have hm₂ : IsOpenEmbedding m₂ := hk₂.of_comp m₂ (by
    change IsOpenEmbedding (k₂.comp m₂)
    rw [← heq]
    exact hk₁.comp hm₁)
  refine ⟨V, m₁, m₂, hm₁, hm₂, heq, ?_⟩
  intro x hx
  obtain ⟨y, hy⟩ := h₁ hx
  have hyO : y ∈ O := by
    change k₁ y ∈ Set.range k₂
    rw [hy]
    exact h₂ hx
  exact ⟨⟨y, hyO⟩, hy⟩

end
end Submission.Obl.hs304_proper_germ_quotient_identity
