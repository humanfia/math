/- Adapted from LOT o169, branch x0621, file Witness/Thinning.lean. -/
import Submission.Obl.br3_rw_degree_controlled_collision_localization.Interfaces
import Submission.Lib.BR3TwoSided.Packing

/-!
# Thinning a separated planar set

A `ρ`-separated finite planar set contains a `2ρ`-separated subset carrying a
fixed fraction of its points. A largest `2ρ`-separated subset is maximal, so
every point lies within `2ρ` of it, and the packing bound of accepted o034
caps the points near each retained one.
-/

set_option autoImplicit false

namespace Submission.Obl.br3_rw_degree_controlled_collision_localization

open Submission.Obl.br3_rw_degree_controlled_collision_localization

theorem exists_double_separated_subset {ρ : ℝ} (hρ : 0 < ρ) (S : Finset Plane)
    (hsep : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ρ ≤ dist x y) :
    ∃ S' ⊆ S, (∀ x ∈ S', ∀ y ∈ S', x ≠ y → 2 * ρ ≤ dist x y) ∧
      (S.card : ℝ) ≤ 400 * S'.card := by
  classical
  let F := S.powerset.filter
    (fun A => ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 2 * ρ ≤ dist x y)
  have hF : F.Nonempty := ⟨∅, Finset.mem_filter.mpr
    ⟨Finset.empty_mem_powerset S, by simp⟩⟩
  obtain ⟨S', hS'F, hmax⟩ := Finset.exists_max_image F Finset.card hF
  obtain ⟨hS'S, hS'sep⟩ := Finset.mem_filter.mp hS'F
  have hS'S : S' ⊆ S := Finset.mem_powerset.mp hS'S
  have hnear : ∀ x ∈ S, ∃ y ∈ S', dist x y ≤ 2 * ρ := by
    intro x hx
    by_cases hxS' : x ∈ S'
    · exact ⟨x, hxS', by simp [hρ.le]⟩
    by_contra hfar
    push Not at hfar
    have hins : insert x S' ∈ F := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr
        (Finset.insert_subset hx hS'S), ?_⟩
      intro u hu v hv huv
      rcases Finset.mem_insert.mp hu with hux | huS
      · rcases Finset.mem_insert.mp hv with hvx | hvS
        · exact absurd (hux.trans hvx.symm) huv
        · rw [hux]
          exact (hfar v hvS).le
      · rcases Finset.mem_insert.mp hv with hvx | hvS
        · rw [hvx, dist_comm]
          exact (hfar u huS).le
        · exact hS'sep u huS v hvS huv
    have hle := hmax _ hins
    rw [Finset.card_insert_of_notMem hxS'] at hle
    omega
  have hcover : S ⊆ S'.biUnion (fun y => S.filter (fun x => dist x y ≤ 2 * ρ)) := by
    intro x hx
    obtain ⟨y, hy, hxy⟩ := hnear x hx
    exact Finset.mem_biUnion.mpr ⟨y, hy, Finset.mem_filter.mpr ⟨hx, hxy⟩⟩
  refine ⟨S', hS'S, hS'sep, ?_⟩
  have hball (y : Plane) :
      ((S.filter (fun x => dist x y ≤ 2 * ρ)).card : ℝ) ≤ 400 := by
    have hh := Submission.Lib.BR3TwoSided.Packing.separated_ball_card hρ
      (by linarith : ρ ≤ 2 * ρ) S hsep y
    have hq : (2 * ρ / ρ) ^ 2 = (4 : ℝ) := by
      field_simp
      norm_num
    rw [hq] at hh
    linarith
  calc
    (S.card : ℝ) ≤ ((S'.biUnion (fun y => S.filter (fun x => dist x y ≤ 2 * ρ))).card : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hcover)
    _ ≤ ∑ y ∈ S', ((S.filter (fun x => dist x y ≤ 2 * ρ)).card : ℝ) := by
      exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ _y ∈ S', (400 : ℝ) := Finset.sum_le_sum (fun y _ => hball y)
    _ = 400 * S'.card := by rw [Finset.sum_const, nsmul_eq_mul]; ring

end Submission.Obl.br3_rw_degree_controlled_collision_localization
