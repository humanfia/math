import Mathlib
import ChallengeDeps
import Submission.Obl.ub__black_cells
import Submission.Obl.ub__saturated_tiles
import Submission.Obl.ub__saturated_disjoint
import Submission.Obl.ub__border_tiles
import Submission.Obl.ub__cross_disjoint
import Submission.Obl.ub__coverage
set_option linter.unusedVariables false

/-!
# `Submission.upper_bound`

Glue of the split of o002.  The six children supply:

* `Submission.ub.black_cells`   -- the black set `B` (formula, card, rows/columns);
* `Submission.ub.saturated_tiles`  -- the 1936 saturated tiles `S` over `B`;
* `Submission.ub.saturated_disjoint` -- `S` is pairwise disjoint;
* `Submission.ub.border_tiles`  -- the 176 border tiles `D` over `B`;
* `Submission.ub.cross_disjoint` -- every tile of `S` is disjoint from every tile of `D`;
* `Submission.ub.coverage`      -- disjointness plus the area count give unique coverage.

The glue only assembles these: it takes `partition := S ∪ D`.
-/

theorem Submission.upper_bound :
    ∃ (all_black : Finset (Imo2025P6.Point 2025))
      (partition : Finset (Imo2025P6.Matilda 2025 all_black)),
      Imo2025P6.IsValidConfiguration 2025 all_black partition ∧ partition.card ≤ 2112 := by
  obtain ⟨B, hBcard, hBchar, hBrow, hBcol⟩ := Submission.ub.black_cells
  -- Two `Matilda` tiles with the same four coordinate fields are equal (the remaining
  -- fields are proofs of propositions), which gives `DecidableEq` for tiles.
  letI : DecidableEq (Imo2025P6.Matilda 2025 B) :=
    (show Function.Injective (fun m : Imo2025P6.Matilda 2025 B =>
        ((m.x_min, m.x_max, m.y_min, m.y_max) : ℕ × ℕ × ℕ × ℕ)) from by
      intro a b h
      cases a; cases b
      simp_all).decidableEq
  obtain ⟨S, hScard, hSchar, hSavoid, hSarea⟩ := Submission.ub.saturated_tiles B hBchar
  obtain ⟨D, hDcard, hDchar, hDavoid, hDdisj, hDarea⟩ := Submission.ub.border_tiles B hBchar
  have hSdisj := Submission.ub.saturated_disjoint B S hSchar
  have hcross := Submission.ub.cross_disjoint B S D hSchar hDchar
  -- Every tile is nonempty, so `S` and `D` are disjoint as finsets.
  have hSD : Disjoint S D := by
    rw [Finset.disjoint_left]
    intro m hmS hmD
    have hp : m.mem (⟨m.x_min, by have h1 := m.h_x_le; have h2 := m.h_x_bound; omega⟩,
                     ⟨m.y_min, by have h1 := m.h_y_le; have h2 := m.h_y_bound; omega⟩) := by
      simp only [Imo2025P6.Matilda.mem]
      exact ⟨le_rfl, m.h_x_le, le_rfl, m.h_y_le⟩
    exact hcross m hmS m hmD _ hp hp
  -- Avoidance of the black cells by the union.
  have hUavoid : ∀ m ∈ S ∪ D, ∀ p : Imo2025P6.Point 2025, m.mem p → p ∉ B := by
    intro m hm p hp
    rcases Finset.mem_union.mp hm with h | h
    · exact hSavoid m h p hp
    · exact hDavoid m h p hp
  -- Pairwise disjointness of the union.
  have hUdisj : ∀ m1 ∈ S ∪ D, ∀ m2 ∈ S ∪ D, m1 ≠ m2 →
      ∀ p : Imo2025P6.Point 2025, m1.mem p → m2.mem p → False := by
    intro m1 hm1 m2 hm2 hne p h1 h2
    rcases Finset.mem_union.mp hm1 with h1S | h1D
    · rcases Finset.mem_union.mp hm2 with h2S | h2D
      · exact hSdisj m1 h1S m2 h2S hne p h1 h2
      · exact hcross m1 h1S m2 h2D p h1 h2
    · rcases Finset.mem_union.mp hm2 with h2S | h2D
      · exact hcross m2 h2S m1 h1D p h2 h1
      · exact hDdisj m1 h1D m2 h2D hne p h1 h2
  -- Total area of the union: 1936*2025 + 178200 = 2025*2024.
  have hUarea : (∑ m ∈ S ∪ D,
      (m.x_max - m.x_min + 1) * (m.y_max - m.y_min + 1)) = 2025 * 2024 := by
    rw [Finset.sum_union hSD, hSarea, hDarea]
  -- Cardinality of the union: 1936 + 176 = 2112.
  have hUcard : (S ∪ D).card = 2112 := by
    rw [Finset.card_union_of_disjoint hSD, hScard, hDcard]
  refine ⟨B, S ∪ D, ⟨hBcard, hBrow, hBcol, ?_⟩, by omega⟩
  exact Submission.ub.coverage B (S ∪ D) hBcard hUavoid hUdisj hUarea
