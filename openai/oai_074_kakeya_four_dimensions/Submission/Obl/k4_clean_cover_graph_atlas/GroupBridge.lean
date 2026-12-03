-- Adapted from this LOT tree, o173, session x0581, commit b15c2c4d,
-- Submission/Obl/k4_quadratic_cover_to_analytical_atlas/GroupBridge.lean (namespace renamed).

import Submission.Obl.k4_clean_cover_graph_atlas.GroupGlue

/-!
# From merged-bin lists of one group to lists of representative entries

A group's analytic recovery returns lists of merged jet bins `L x`, a representative candidate
`rep b` for each bin and the bin `lab a` of each candidate. Through an indexing `ent` of the
group's candidates by entries, the list of representative entries `(L x).image (ent ∘ rep)` is
measurable, no longer than `L x`, and contains the representative entry of every candidate whose
bin is listed (`entryLists_spec`). The per-group success inequality transfers verbatim
(`entry_success_of_bin_success`).
-/

namespace Submission.Obl.k4_clean_cover_graph_atlas

open MeasureTheory

section Lists

variable {X : Type*} {β Ent : Type*} [DecidableEq Ent] {n : ℕ}

/-- Lists of representative entries. -/
def entryLists (L : X → Finset β) (rep : β → Fin n) (ent : Fin n → Ent) (x : X) : Finset Ent :=
  (L x).image (fun b => ent (rep b))

theorem card_entryLists_le (L : X → Finset β) (rep : β → Fin n) (ent : Fin n → Ent) (x : X) :
    (entryLists L rep ent x).card ≤ (L x).card :=
  Finset.card_image_le

theorem measurableSet_entryLists [MeasurableSpace X] [Fintype β] (L : X → Finset β) (rep : β → Fin n)
    (ent : Fin n → Ent) (hL : ∀ b, MeasurableSet {x | b ∈ L x}) (e : Ent) :
    MeasurableSet {x | e ∈ entryLists L rep ent x} := by
  classical
  have h : {x | e ∈ entryLists L rep ent x} =
      ⋃ b ∈ Finset.univ.filter (fun b => ent (rep b) = e), {x | b ∈ L x} := by
    ext x
    simp only [entryLists, Finset.mem_image, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨b, hb, hbe⟩; exact ⟨b, hbe, hb⟩
    · rintro ⟨b, hbe, hb⟩; exact ⟨b, hb, hbe⟩
  rw [h]
  exact Finset.measurableSet_biUnion _ fun b _ => hL b

theorem entryLists_spec (L : X → Finset β) (rep : β → Fin n) (ent : Fin n → Ent)
    (lab : Fin n → β) (a : Fin n) (x : X) (h : lab a ∈ L x) :
    ent (rep (lab a)) ∈ entryLists L rep ent x :=
  Finset.mem_image.mpr ⟨lab a, h, rfl⟩

end Lists

/-- The per-group success transfers from bins to representative entries. -/
theorem entry_success_of_bin_success {Z X : Type*} [MeasurableSpace Z] {β Ent : Type*}
    [DecidableEq Ent] {n : ℕ} (μ : Fin n → Measure Z) (O : Z → X) (L : X → Finset β)
    (rep : β → Fin n) (ent : Fin n → Ent) (lab : Fin n → β) (err : ENNReal)
    (h : (∑ a, μ a Set.univ) ≤ (∑ a, μ a {z | lab a ∈ L (O z)}) + err) :
    (∑ a, μ a Set.univ) ≤
      (∑ a, μ a {z | ent (rep (lab a)) ∈ entryLists L rep ent (O z)}) + err := by
  refine h.trans (add_le_add_left (Finset.sum_le_sum fun a _ => measure_mono ?_) _)
  intro z hz
  exact entryLists_spec L rep ent lab a (O z) hz

end Submission.Obl.k4_clean_cover_graph_atlas
