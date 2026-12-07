
import Mathlib
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.Basic
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.O334.CutSides

noncomputable section

open _root_.Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.SmoothDisk.Source.Obl


section
open Set Metric
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction

-- Inlined from LOT tree hilbert_smith_padic_dimension_three (another tree's accepted result):
--   Submission.Obl.hs_neat_normal_disk_arc_reduction.exists_outermost_cutSide, obligation o334, Submission/Obl/hs_neat_normal_disk_arc_reduction/OutermostCut.lean:13-56, lib 73afa41051ce.
--   Where its file says its code came from (keep this with it):
--     Adapted from this workspace's o308 session x0564, commit 0e93026,
--     Submission/Obl/hs_double_cover_embedded_disk_descent/OutermostCut.lean (namespace renamed).
--     Adapted from this tree, o234 session x0572, commit a7cf7a0,
--     Submission/Obl/hs_regular_level_smooth_loop_disk/OutermostCut.lean.
/-- A finite nonempty disjoint family of crosscuts has an outermost side.
The argument minimizes the number of whole crosscuts in a side; nesting would
strictly lower that number if it were positive. -/
theorem exists_outermost_cutSide {ι : Type*} [Finite ι] [Nonempty ι]
    (e : ι → Disk ≃ₜ Disk)
    (hdis : Pairwise fun i j => Disjoint (cutLocus (e i)) (cutLocus (e j))) :
    ∃ i b, ∀ j, Disjoint (cutSide (e i) b) (cutLocus (e j)) := by
  classical
  let : Fintype ι := Fintype.ofFinite ι
  let inside : ι × Bool → Finset ι := fun p =>
    Finset.univ.filter (fun j => cutLocus (e j) ⊆ cutSide (e p.1) p.2)
  obtain ⟨⟨i, b⟩, hmin⟩ := Finite.exists_min (fun p => (inside p).card)
  have hnone (j : ι) : ¬ cutLocus (e j) ⊆ cutSide (e i) b := by
    intro hj
    obtain ⟨c, hc⟩ := exists_nested_cutSide (e i) (e j) b hj
    have hsub : inside (j, c) ⊆ inside (i, b) := by
      intro k hk
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ k,
        (Finset.mem_filter.mp hk).2.trans hc⟩
    have hji : j ∈ inside (i, b) := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩
    have hjj : j ∉ inside (j, c) := by
      intro h
      obtain ⟨z, hz⟩ := cutLocus_nonempty (e j)
      exact Set.disjoint_left.mp (disjoint_cutSide_locus (e j) c)
        ((Finset.mem_filter.mp h).2 hz) hz
    have hlt : (inside (j, c)).card < (inside (i, b)).card := by
      apply Finset.card_lt_card
      exact Finset.ssubset_iff_subset_ne.mpr
        ⟨hsub, fun heq => hjj (heq.symm ▸ hji)⟩
    exact (not_lt_of_ge (hmin (j, c))) hlt
  refine ⟨i, b, ?_⟩
  intro j
  by_cases hji : j = i
  · subst j
    exact disjoint_cutSide_locus (e i) b
  obtain ⟨c, hc⟩ := exists_cutSide_of_preconnected (e i)
    (cutLocus_preconnected (e j)) (hdis hji)
  have hne : c ≠ b := by
    intro h
    subst c
    exact hnone j hc
  have heq : c = !b := by cases c <;> cases b <;> simp_all
  rw [heq] at hc
  exact (disjoint_cutSides (e i) b).mono_right hc

end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.ArcSurgery.Source.Obl.hs_neat_normal_disk_arc_reduction
end

end
