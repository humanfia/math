-- Adapted from this LOT tree, obligation o169, session x0622, commit 0da4e964171f6b588d2d6abfda488f2485bcc19b;
-- Original source: Submission/Obl/hs304_compact_support_image_duality/AmbientSupport/PushforwardSupport.lean. Earlier source credits are retained below.
-- Adapted from this LOT tree, obligation o004, session x0100, commit a4ecfb7d85c4c44649e83bb53e994b929b651e9f;
-- Submission/Lib/HS304ProperSheaves/PushforwardSupport.lean. The unadmitted ProperSheaves candidate is copied pending accepted imports.
-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.SheafCharacters
import Mathlib.Topology.Sheaves.Functors
import Mathlib.Topology.Compactness.Compact

/-!
# Vanishing outside the closed image of a sheaf map

A neighborhood disjoint from the image has empty preimage, so every
direct-image stalk there vanishes. Compact sources give a compact closed
support bound independent of the source sheaf.
-/

namespace Submission.Obl.hs304_open_core_image_duality.AmbientSupport

open Submission.Lib.HS304SheafCharacters
open scoped Submission.Lib.HS304SheafCharacters

open scoped Submission.Obl.hs304_open_core_image_duality.AmbientSupport

noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite Set

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {K : Type} [Field K] {X Y : TopCat.{0}}

/-- A direct-image stalk vanishes off the closed image of the map. -/
theorem pushforward_stalk_isZero_of_not_mem_range
    (q : X ⟶ Y) (hq : IsClosed (range q))
    (F : TopCat.Sheaf (ModuleCat.{0} K) X) (y : Y) (hy : y ∉ range q) :
    IsZero ((sheafStalk y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F)) := by
  let G := (TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F
  let V : Opens Y := ⟨(range q)ᶜ, hq.isOpen_compl⟩
  have hyV : y ∈ V := hy
  apply ModuleCat.isZero_iff_subsingleton.mpr
  apply _root_.subsingleton_of_forall_eq 0
  intro v
  obtain ⟨U, hUV, hyU, s, rfl⟩ := G.presheaf.exists_le_germ_eq v hyV
  have hs : s = 0 := by
    apply TopCat.Presheaf.section_ext F ((Opens.map q).obj U)
    intro x hx
    exact False.elim ((hUV hx) (mem_range_self x))
  rw [hs, map_zero]

/-- A compact source gives the same uniform compact support bound for
every ordinary direct-image sheaf. -/
theorem compact_source_pushforward_stalk_isZero [CompactSpace X] [T2Space Y]
    (q : X ⟶ Y) (F : TopCat.Sheaf (ModuleCat.{0} K) X) (y : Y) (hy : y ∉ range q) :
    IsZero ((sheafStalk y).obj ((TopCat.Sheaf.pushforward (ModuleCat.{0} K) q).obj F)) :=
  pushforward_stalk_isZero_of_not_mem_range q (isCompact_range q.hom.continuous).isClosed F y hy

end

end Submission.Obl.hs304_open_core_image_duality.AmbientSupport
