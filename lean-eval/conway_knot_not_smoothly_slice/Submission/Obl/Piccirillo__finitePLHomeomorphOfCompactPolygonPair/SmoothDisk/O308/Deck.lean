import Mathlib

noncomputable section

section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
open Set Topology Filter
section Fibers
variable {X Y : Type*} {p : X → Y}
variable (hc : ∀ y ∈ range p, Nat.card ↥(p ⁻¹' {y}) = 2)

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.existsUnique_other, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Deck.lean:15-21, lib 73afa41051ce.
include hc in
/-- Every point has a unique other point in its fiber. -/
theorem existsUnique_other (x : X) : ∃! y : X, p y = p x ∧ y ≠ x := by
  obtain ⟨y, hy, hu⟩ :=
    (Nat.card_eq_two_iff' (⟨x, rfl⟩ : p ⁻¹' {p x})).mp (hc _ ⟨x, rfl⟩)
  refine ⟨y, ⟨y.property, fun h => hy (Subtype.ext h)⟩, ?_⟩
  intro z hz
  exact congrArg Subtype.val (hu ⟨z, hz.1⟩ (fun h => hz.2 (congrArg Subtype.val h)))

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.other, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Deck.lean:23-24, lib 73afa41051ce.
/-- The other point of the same fiber. -/
noncomputable def other (x : X) : X := (existsUnique_other hc x).exists.choose

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.other_proj, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Deck.lean:26-27, lib 73afa41051ce.
theorem other_proj (x : X) : p (other hc x) = p x :=
  (existsUnique_other hc x).exists.choose_spec.1

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.other_ne, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Deck.lean:29-30, lib 73afa41051ce.
theorem other_ne (x : X) : other hc x ≠ x :=
  (existsUnique_other hc x).exists.choose_spec.2

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_double_cover_embedded_disk_descent.eq_other, obligation o308, Submission/Obl/hs_double_cover_embedded_disk_descent/Deck.lean:32-34, lib 73afa41051ce.
theorem eq_other {x y : X} (hy : p y = p x) (hne : y ≠ x) : y = other hc x :=
  (existsUnique_other hc x).unique ⟨hy, hne⟩
    ⟨other_proj hc x, other_ne hc x⟩

end Fibers
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl.hs_double_cover_embedded_disk_descent
end

end
