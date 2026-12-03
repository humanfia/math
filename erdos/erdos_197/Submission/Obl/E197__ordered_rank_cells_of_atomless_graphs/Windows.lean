import Submission.Lib.WideBandCells

namespace Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs

open Filter MeasureTheory Set
open scoped Topology
open Submission.Lib.WideBandCells

def interval (b : ℚ × ℚ) : Set ℝ := Ioo (b.1 : ℝ) (b.2 : ℝ)

/-- Rational windows around a finite family of ranks preserve every strict comparison. -/
theorem finite_rank_windows {ι : Type*} [Finite ι] (v : ι → ℝ) :
    ∃ bounds : ℝ → ℚ × ℚ, (∀ x, x ∈ interval (bounds x)) ∧
      ∀ i j, v i < v j → Before (interval (bounds (v i))) (interval (bounds (v j))) := by
  have gaps : ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ i j, v i < v j → δ < (v j - v i) / 2 := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases h : v i < v j
    · have hnear : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (v j - v i) / 2 :=
        mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by linarith))
      exact hnear.mono fun _ ha _ ↦ ha
    · exact Eventually.of_forall fun _ hh ↦ (h hh).elim
  obtain ⟨δ, hδ, hgap⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ from self_mem_nhdsWithin).and gaps).exists
  choose lo hlo₁ hlo₂ using fun x : ℝ ↦ exists_rat_btwn (sub_lt_self x hδ)
  choose hi hhi₁ hhi₂ using fun x : ℝ ↦ exists_rat_btwn (lt_add_of_pos_right x hδ)
  refine ⟨fun x ↦ (lo x, hi x), fun x ↦ ⟨hlo₂ x, hhi₁ x⟩, ?_⟩
  intro i j h x hx y hy
  exact hx.2.trans ((show (hi (v i) : ℝ) < lo (v j) by
    linarith [hhi₂ (v i), hlo₁ (v j), hgap i j h]).trans hy.1)

end Submission.Obl.E197__ordered_rank_cells_of_atomless_graphs
