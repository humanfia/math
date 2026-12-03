/-
Adapted from this LOT tree, obligation o134, branch x0483, commit 816af6ce246dc5efa8c94c79dbfa5a54fcc08539.
Source: Submission/Obl/br3_selected_critical_information_profile/PrefixedGridInformation.lean.
Relocated to o210 by x0837; all earlier attributions are retained below.
-/

/-
Adapted from this LOT tree, obligation o080, branch x0559, commit d0db9c033091c297f2c2d84711a88e0052aebd62.
Source: Submission/Obl/br3_positive_least_critical_aspect_exclusion/PrefixedGridInformation.lean. Written in this workspace; all nested original attributions retained below.
Relocated to o134 by x0483.
-/

/-
Adapted from this LOT tree, obligation o040, branch x0145, commit cad7e04d0ac834b513c8aa681591e54946b0a571.
Source: Submission/Obl/br3_transport_of_cap_bounds/PrefixedGridInformation.lean.
Relocated into o080; all previous provenance comments retained.
-/

import Submission.Obl.br3_selected_profile_affine_block_laws.GridInformation

namespace Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile

open Finset MeasureTheory
open Submission.Lib.BR3PacketFinite.Information
open scoped Classical

/-- A bounded grid ambiguity costs only its grid count when an additional
prefix in the decoded observation is already known from the conditioning
label. The prefix alphabet itself is unrestricted. -/
lemma conditional_le_prefixed_grid_ambiguity {Ω S T P : Type*}
    [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [Fintype S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    [Fintype T] [MeasurableSpace T] [MeasurableSingletonClass T]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (X : Ω → S) (Y : Ω → T)
    {d : ℕ} (decodeX : S → P × (Fin d → ℤ)) (decodeY : T → P × (Fin d → ℤ))
    (hX : Function.Injective decodeX) (N : ℕ)
    (hclose : ∀ᵐ ω ∂μ, (decodeX (X ω)).1 = (decodeY (Y ω)).1 ∧
      ∀ k, |(decodeX (X ω)).2 k - (decodeY (Y ω)).2 k| ≤ (N : ℤ)) :
    conditional μ X Y ≤ Real.log (((2 * N + 1) ^ d : ℕ) : ℝ) := by
  let list (y : T) := univ.filter fun x : S => (decodeX x).1 = (decodeY y).1 ∧
    ∀ k, |(decodeX x).2 k - (decodeY y).2 k| ≤ (N : ℤ)
  apply conditional_le_log_of_ae_lists μ X Y list (by positivity)
  · filter_upwards [hclose] with ω hω
    exact mem_filter.mpr ⟨mem_univ _, hω⟩
  · intro y
    have hinj : Set.InjOn (fun x => (decodeX x).2) (list y) := by
      intro a ha b hb hab
      apply hX
      exact Prod.ext ((mem_filter.mp ha).2.1.trans (mem_filter.mp hb).2.1.symm) hab
    have hsub : (list y).image (fun x => (decodeX x).2) ⊆ integerGridNeighbors (decodeY y).2 N := by
      intro q hq
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hq
      exact mem_integerGridNeighbors_of_abs_le (mem_filter.mp hx).2.2
    calc
      (list y).card = ((list y).image (fun x => (decodeX x).2)).card := (card_image_of_injOn hinj).symm
      _ ≤ (integerGridNeighbors (decodeY y).2 N).card := card_le_card hsub
      _ = _ := card_integerGridNeighbors _ _

end Submission.Obl.br3_selected_profile_affine_block_laws.PhysicalProfile
