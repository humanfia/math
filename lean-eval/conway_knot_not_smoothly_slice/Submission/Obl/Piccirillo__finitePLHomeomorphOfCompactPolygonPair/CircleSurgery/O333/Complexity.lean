import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery.O333.Basic

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.componentEquiv, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Complexity.lean:13-22, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Complexity.lean.
/-- A homeomorphism identifies the sets of connected components. -/
noncomputable def componentEquiv (h : W ≃ₜ Z) : ConnectedComponents W ≃ ConnectedComponents Z where
  toFun := h.continuous.connectedComponentsMap
  invFun := h.symm.continuous.connectedComponentsMap
  left_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp
  right_inv c := by
    obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
    simp

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.clopen_components_injective, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Complexity.lean:24-35, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Complexity.lean.
/-- Inclusion of a clopen set is injective on connected components. -/
theorem clopen_components_injective {U : Set Z} (hU : IsClopen U) :
    Function.Injective (continuous_subtype_val : Continuous ((↑) : U → Z)).connectedComponentsMap := by
  have heq (x : U) : Subtype.val '' connectedComponent x = connectedComponent (x : Z) := by
    rw [← connectedComponentIn_eq_image x.property, hU.connectedComponentIn_eq x.property]
  intro c d hcd
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  obtain ⟨y, rfl⟩ := ConnectedComponents.surjective_coe d
  rw [ConnectedComponents.coe_eq_coe]
  apply Set.image_injective.mpr Subtype.val_injective
  rw [heq, heq]
  exact ConnectedComponents.coe_eq_coe.mp hcd

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.clopen_components_not_surjective, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Complexity.lean:37-47, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Complexity.lean.
/-- Omitting a point of a clopen complement omits its entire component. -/
theorem clopen_components_not_surjective {U : Set Z} (hU : IsClopen U) (hne : U ≠ univ) :
    ¬ Function.Surjective
      (continuous_subtype_val : Continuous ((↑) : U → Z)).connectedComponentsMap := by
  obtain ⟨z, hz⟩ : ∃ z, z ∉ U := not_forall.mp (fun h => hne (eq_univ_of_forall h))
  intro hsurj
  obtain ⟨c, hc⟩ := hsurj (ConnectedComponents.mk z)
  obtain ⟨x, rfl⟩ := ConnectedComponents.surjective_coe c
  have hxz : connectedComponent (x : Z) = connectedComponent z :=
    ConnectedComponents.coe_eq_coe.mp hc
  exact hz (hU.connectedComponent_subset x.property (hxz.symm ▸ mem_connectedComponent))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.card_components_clopen_lt, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Complexity.lean:49-60, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Complexity.lean.
/-- A proper clopen subset of a space with finitely many components has
strictly fewer connected components. -/
theorem card_components_clopen_lt [Finite (ConnectedComponents Z)]
    {U : Set Z} (hU : IsClopen U) (hne : U ≠ univ) :
    Nat.card (ConnectedComponents U) < Nat.card (ConnectedComponents Z) := by
  let f := (continuous_subtype_val : Continuous ((↑) : U → Z)).connectedComponentsMap
  have hi : Function.Injective f := clopen_components_injective hU
  have : Finite (ConnectedComponents U) := Finite.of_injective f hi
  letI := Fintype.ofFinite (ConnectedComponents U)
  letI := Fintype.ofFinite (ConnectedComponents Z)
  simpa only [Nat.card_eq_fintype_card] using
    Fintype.card_lt_of_injective_not_surjective f hi (clopen_components_not_surjective hU hne)

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
open Set Topology
variable {Z W : Type*} [TopologicalSpace Z] [TopologicalSpace W]
variable {Y : Type*} [TopologicalSpace Y]

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_circle_reduction.diagramComplexity_lt_of_clopen_model, obligation o333, Submission/Obl/hs_neat_normal_disk_circle_reduction/Complexity.lean:64-72, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this tree, o308 session x0564 (branch x0564 of o308, commit e8eb59c),
--     Submission/Obl/hs_double_cover_embedded_disk_descent/Complexity.lean.
/-- A surgery whose new double locus is a proper clopen part of the old one
satisfies the strict decrease required by the descent induction. -/
theorem diagramComplexity_lt_of_clopen_model {d e : C(Disk, Y)}
    [Finite (ConnectedComponents (collisionPairs id d))]
    {U : Set (collisionPairs id d)} (hU : IsClopen U) (hne : U ≠ univ)
    (h : collisionPairs id e ≃ₜ U) : diagramComplexity e < diagramComplexity d := by
  unfold diagramComplexity
  rw [Nat.card_congr (componentEquiv h)]
  exact card_components_clopen_lt hU hne

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.CircleSurgery
end
end
