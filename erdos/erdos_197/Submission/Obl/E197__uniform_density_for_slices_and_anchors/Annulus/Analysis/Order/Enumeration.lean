-- Source in the supplied problem: Submission/Erdos197/Analysis/Order/Enumeration.lean

import Mathlib
namespace Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus

open Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
namespace Erdos197

theorem exists_equiv_strictMono_reindex_of_image_subset_range
    {α β : Type*} {enumeration : ℕ → α} {map : β → α}
    (henumeration : Function.Injective enumeration) (hmap : Function.Injective map)
    {target : Set β} (hinfinite : target.Infinite)
    (hsubset : map '' target ⊆ Set.range enumeration) :
    ∃ restricted : ℕ ≃ target, ∃ index : ℕ → ℕ, StrictMono index ∧
      ∀ position, enumeration (index position) = map (restricted position) := by
  classical
  let indices := enumeration ⁻¹' (map '' target)
  have hentry (index : indices) : ∃ entry : target, map entry = enumeration index := by
    obtain ⟨entry, hmem, heq⟩ := index.property
    exact ⟨⟨entry, hmem⟩, heq⟩
  let entry : indices → target := fun index ↦ (hentry index).choose
  have hvalue (index : indices) : map (entry index) = enumeration index :=
    (hentry index).choose_spec
  have hsurjective : Function.Surjective entry := by
    intro value
    obtain ⟨index, heq⟩ := hsubset ⟨value, value.property, rfl⟩
    let selected : indices := ⟨index, value, value.property, heq.symm⟩
    exact ⟨selected, Subtype.ext (hmap ((hvalue selected).trans heq))⟩
  have hinjective : Function.Injective entry := by
    intro first second heq
    exact Subtype.ext (henumeration ((hvalue first).symm.trans
      ((congrArg (fun value : target ↦ map value) heq).trans (hvalue second))))
  let _ : Infinite target := hinfinite.to_subtype
  let _ : Infinite indices := Infinite.of_surjective entry hsurjective
  let order := Nat.Subtype.orderIsoOfNat indices
  let restricted := order.toEquiv.trans (Equiv.ofBijective entry ⟨hinjective, hsurjective⟩)
  exact ⟨restricted, fun position ↦ (order position).val, order.strictMono,
    fun position ↦ (hvalue (order position)).symm⟩

end Erdos197

end Submission.Obl.E197__uniform_density_for_slices_and_anchors.Annulus
