/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PrefixedGridEventEntropy.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PrefixedGridEventEntropy.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/PrefixedGridEventEntropy.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.EventListEntropy
import Submission.Obl.br3_selected_profile_affine_block_laws.GridInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

variable {S T P : Type*} [Fintype S] [Fintype T] {d : ℕ}

noncomputable def prefixedGridEventList (decodeX : S → P × (Fin d → ℤ))
    (decodeY : T → P × (Fin d → ℤ)) (N : ℕ) (y : T) : Finset S :=
  univ.filter fun x => (decodeX x).1 = (decodeY y).1 ∧
    ∀ k, |(decodeX x).2 k - (decodeY y).2 k| ≤ (N : ℤ)

/-- Keeping an already observed prefix costs no alphabet factor in a
grid prediction list, including on an exceptional-event split. -/
theorem prefixedGridEventList_card (decodeX : S → P × (Fin d → ℤ))
    (decodeY : T → P × (Fin d → ℤ)) (hX : Function.Injective decodeX) (N : ℕ) (y : T) :
    (prefixedGridEventList decodeX decodeY N y).card ≤ (2 * N + 1) ^ d := by
  let list := prefixedGridEventList decodeX decodeY N y
  have hinj : Set.InjOn (fun x => (decodeX x).2) list := by
    intro a ha b hb hab
    apply hX
    exact Prod.ext ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) hab
  have hsub : list.image (fun x => (decodeX x).2) ⊆ integerGridNeighbors (decodeY y).2 N := by
    rintro q hq
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
    exact mem_integerGridNeighbors_of_abs_le (mem_filter.mp hx).2.2
  calc
    _ = (list.image (fun x => (decodeX x).2)).card := (card_image_of_injOn hinj).symm
    _ ≤ (integerGridNeighbors (decodeY y).2 N).card := card_le_card hsub
    _ = _ := card_integerGridNeighbors _ _

variable {Ω : Type*} [Fintype Ω]
  [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace T] [MeasurableSingletonClass T]

/-- A physical grid predictor valid except on a rare event gives its
entropy cost on the original law, with no minimum event or atom mass. -/
theorem conditional_le_prefixed_grid_event (p : Ω → ℝ) (hp : ∀ ω, 0 ≤ p ω) (hp1 : ∑ ω, p ω = 1)
    (x : Ω → S) (y : Ω → T) (decodeX : S → P × (Fin d → ℤ))
    (decodeY : T → P × (Fin d → ℤ)) (hX : Function.Injective decodeX) (N : ℕ)
    (good : Ω → Prop) [DecidablePred good]
    (hclose : ∀ ω, 0 < p ω → good ω →
      (decodeX (x ω)).1 = (decodeY (y ω)).1 ∧
        ∀ k, |(decodeX (x ω)).2 k - (decodeY (y ω)).2 k| ≤ (N : ℤ)) :
    conditional (tableMeasure p) x y ≤ Real.log 2 + Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) +
      (∑ ω, if good ω then 0 else p ω) * Real.log (Fintype.card S) := by
  apply conditional_le_event_list p hp hp1 x y good
    (prefixedGridEventList decodeX decodeY N) (by positivity)
    (fun ω hω hg => mem_filter.mpr ⟨mem_univ _, hclose ω hω hg⟩)
    (prefixedGridEventList_card decodeX decodeY hX N)

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
