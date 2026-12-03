import Submission.Obl.k4_profile_adapted_degree_reduction.Defs

namespace Submission.Obl.k4_profile_adapted_degree_reduction.OccupiedJointCells

open Set

noncomputable section

open Classical in
/-- Keep exactly the cells of the supplied actual joint census that are
occupied by this source. No preselected group floor is built into it. -/
def used {Ω J : Type*} (catalogue : Finset J) (state : Ω → J) (Source : Set Ω) : Finset J :=
  catalogue.filter (fun j => ∃ x ∈ Source, state x = j)

theorem subset_catalogue {Ω J : Type*} (catalogue : Finset J) (state : Ω → J) (Source : Set Ω) :
    used catalogue state Source ⊆ catalogue := by
  classical
  exact Finset.filter_subset _ _

theorem mem_used {Ω J : Type*} (catalogue : Finset J) (state : Ω → J) (Source : Set Ω) (j : J) :
    j ∈ used catalogue state Source ↔ j ∈ catalogue ∧ ∃ x ∈ Source, state x = j := by
  classical
  exact Finset.mem_filter

/-- Every actually occupied base cell is paid by a distinct joint cell.
The joint census is the one constructed before choosing this source. -/
theorem base_card_le {Ω J B : Type*} (catalogue : Finset J)
    (state : Ω → J) (base : Ω → B) (projection : J → B) (Source : Set Ω)
    (hprojection : ∀ x, projection (state x) = base x)
    (hcover : ∀ x ∈ Source, state x ∈ catalogue)
    (baseCells : Finset B) (hbase : (↑baseCells : Set B) = base '' Source) :
    baseCells.card ≤ (used catalogue state Source).card := by
  classical
  apply (Finset.card_le_card (t := (used catalogue state Source).image projection) ?_).trans
    (Finset.card_image_le)
  intro b hb
  have hmem : b ∈ base '' Source := hbase ▸ hb
  obtain ⟨x,hx,hxb⟩ := hmem
  apply Finset.mem_image.mpr
  refine ⟨state x,(mem_used catalogue state Source _).mpr ⟨hcover x hx,x,hx,rfl⟩,?_⟩
  exact (hprojection x).trans hxb

end
end Submission.Obl.k4_profile_adapted_degree_reduction.OccupiedJointCells
