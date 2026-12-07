import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
open Set Topology

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_double_immersion_normal_position.exists_coordinate_localization, obligation o332, Submission/Obl/hs_neat_double_immersion_normal_position/CoordinateLocalization.lean:8-40, lib 73afa41051ce.
/-- If a parameter patch has open subspace coordinates, its image near a point
can be restricted to any specified open parameter neighborhood. -/
theorem exists_coordinate_localization
    {A Y F : Type*} [TopologicalSpace A] [TopologicalSpace Y] [TopologicalSpace F]
    {d : A → Y} {U : Set A} {O : Set Y} (hO : IsOpen O) (hmap : MapsTo d U O)
    {S : Set F} (g : U → S) (hg : IsOpenEmbedding g)
    (c : Y → F) (hc : ContinuousOn c O) (hgc : ∀ v : U, (g v : F) = c (d v))
    {z : A} (hz : z ∈ U) {N : Set A} (hN : IsOpen N) (hzN : z ∈ N) :
    ∃ W : Set Y, IsOpen W ∧ d z ∈ W ∧ W ⊆ O ∧
      ∀ y ∈ W, y ∈ d '' U ↔ y ∈ d '' (U ∩ N) := by
  let V : Set U := (Subtype.val : U → A) ⁻¹' N
  have hV : IsOpen V := hN.preimage continuous_subtype_val
  obtain ⟨T, hT, hTg⟩ := isOpen_induced_iff.mp (hg.isOpenMap V hV)
  let W := O ∩ c ⁻¹' T
  have hzT : c (d z) ∈ T := by
    rw [← hgc ⟨z, hz⟩]
    change g ⟨z, hz⟩ ∈ (Subtype.val : S → F) ⁻¹' T
    rw [hTg]
    exact ⟨⟨z, hz⟩, hzN, rfl⟩
  refine ⟨W, hc.isOpen_inter_preimage hO hT, ⟨hmap hz, hzT⟩, inter_subset_left, ?_⟩
  intro y hy
  constructor
  · rintro ⟨v, hv, rfl⟩
    have hgv : g ⟨v, hv⟩ ∈ g '' V := by
      rw [← hTg]
      change (g ⟨v, hv⟩ : F) ∈ T
      rw [hgc]
      exact hy.2
    obtain ⟨w, hw, hweq⟩ := hgv
    have heq : w = ⟨v, hv⟩ := hg.injective hweq
    exact ⟨v, ⟨hv, by simpa only [heq, V, mem_preimage] using hw⟩, rfl⟩
  · rintro ⟨v, hv, hvy⟩
    exact ⟨v, hv.1, hvy⟩

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_neat_double_immersion_normal_position
end

end
