import Mathlib
import ChallengeDeps
import Submission.Lib.BraidLee
import Submission.Lib.LeeFiltered
import Submission.Lib.RibbonPresentation
import Submission.Lib.BraidBands.BandWords
import Submission.Lib.LeeMovieRank
import Submission.Obl.Piccirillo__leeBoundariesAreCycles
import Submission.Obl.Piccirillo__leeRankBraidRelation
import Submission.Obl.Piccirillo__leeRankStabilization
import Submission.Obl.Piccirillo__leeRankCrossingSmoothing
import Submission.Obl.Piccirillo__leeRankUnusedStrand
import Submission.Obl.Piccirillo__leeFusionRetraction.FilteredRetraction
import Submission.Obl.Piccirillo__leeFusionRetraction.Unknot
import Submission.Obl.Piccirillo__leeFusionRetraction.Endpoints

/-! The ordinary orientation rank controls the filtration-one subspace. Its dual
analogue controls the quotient. In a fusion movie each unused strand supplies
one filtration level and each band spends one. -/

namespace Submission.Obl.Piccirillo__leeFusionRetraction

open Submission.Lib Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank Submission.Piccirillo

private theorem zero_move {a b : Diagram} (h : Move a b 0) (ha : a.Valid) (hb : b.Valid)
    (dual : Bool) (k : ℤ) : rank a dual k = rank b dual k := by
  by_cases hs : a.strands = b.strands
  · exact leeRankBraidRelation a b h hs ha hb dual k
  cases h with
  | stabilize n w g hg => exact leeRankStabilization ⟨n, w⟩ g ha hg dual k
  | _ => exact (hs rfl).elim

private theorem step_bounds {a b : Diagram} {t : ℕ} (h : Move a b t)
    (ha : a.Valid) (hb : b.Valid) (dual : Bool) (k : ℤ) :
    rank a dual k ≤ rank b dual (k - t) ∧ rank b dual k ≤ rank a dual (k - t) := by
  have ht : t = 0 ∨ t = 1 := by cases h <;> simp
  rcases ht with rfl | rfl
  · simp [zero_move h ha hb dual k]
  · exact leeRankCrossingSmoothing a b h ha hb dual k

private theorem movie_bound {a b : Diagram} {s : ℕ} (h : Movie a b s) (dual : Bool) (k : ℤ) :
    rank a dual k ≤ rank b dual (k - s) := by
  induction h with
  | refl => simp
  | @snoc b c s t prev step hc ih =>
    have hb := BraidBands.movie_target_valid prev
    have hlast : rank b dual (k - s) ≤ rank c dual ((k - s) - t) :=
      step.elim (fun h => (step_bounds h hb hc dual _).1) (fun h => (step_bounds h hc hb dual _).2)
    simpa only [Nat.cast_add, sub_sub] using ih.trans hlast

private theorem knotEnd_valid (e : KnotEnd) : e.diagram.Valid := by
  cases e with
  | unknot => exact ⟨by decide, by simp [KnotEnd.diagram]⟩
  | braid b =>
    obtain ⟨g, hg⟩ := b.word.exists_mem_of_ne_nil b.nonempty
    exact ⟨(b.valid g hg).1.trans (b.valid g hg).2, b.valid⟩

private theorem strand_bound (d : Diagram) (hd : d.Valid) (m : ℕ) (dual : Bool) (k : ℤ) :
    rank d dual k ≤ rank ⟨d.strands + m, d.word⟩ dual (k + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    let enlarged : Diagram := ⟨d.strands + m, d.word⟩
    have hv : enlarged.Valid := ⟨Nat.add_pos_left hd.1 _, fun g hg =>
      ⟨(hd.2 g hg).1, (hd.2 g hg).2.trans_le (Nat.le_add_right _ _)⟩⟩
    have hstep := leeRankUnusedStrand enlarged hv dual (k + m)
    simpa only [enlarged, Nat.add_succ, Nat.cast_succ, add_assoc] using ih.trans hstep

private theorem fusion_bound {e : KnotEnd} {j : BraidLee.KnotBraid} (h : Fusion e j)
    (dual : Bool) (k : ℤ) : rank e.diagram dual k ≤ rank (KnotEnd.braid j).diagram dual k := by
  obtain ⟨m, movie⟩ := h
  have hstart := strand_bound e.diagram (knotEnd_valid e) m dual k
  change rank e.diagram dual k ≤ rank ⟨j.strands, j.word⟩ dual k
  simpa only [add_sub_cancel_right] using hstart.trans (movie_bound movie dual (k + m))

end Submission.Obl.Piccirillo__leeFusionRetraction

open Submission.Lib Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Obl.Piccirillo__leeFusionRetraction

theorem Submission.Piccirillo.leeFusionRetraction : ∀ (e : Submission.Lib.RibbonPresentation.KnotEnd) (j : Submission.Lib.BraidLee.KnotBraid), Submission.Lib.RibbonPresentation.Fusion e j → ∃ (f : Submission.Lib.RibbonPresentation.KnotEnd.homology e →ₗ[ℚ] Submission.Lib.LeeFiltered.homology j) (g : Submission.Lib.LeeFiltered.homology j →ₗ[ℚ] Submission.Lib.RibbonPresentation.KnotEnd.homology e), Function.LeftInverse g f ∧ Submodule.map f (Submission.Lib.RibbonPresentation.KnotEnd.high e) ≤ Submission.Lib.LeeFiltered.filteredHomology j ∧ Submodule.map g (Submission.Lib.LeeFiltered.filteredHomology j) ≤ Submission.Lib.RibbonPresentation.KnotEnd.high e := by
  intro e j fusion
  have source :
      rank e.diagram false 1 = Module.finrank ℚ e.high ∧
      rank e.diagram true 0 = Module.finrank ℚ (e.homology ⧸ e.high) := by
    cases e with
    | unknot => exact unknot_endpoint_ranks
    | braid b => exact knot_endpoint_ranks b
  have target := knot_endpoint_ranks j
  have hhigh := fusion_bound fusion false 1
  have hquot := fusion_bound fusion true 0
  rw [source.1, target.1] at hhigh
  rw [source.2, target.2] at hquot
  let _ : FiniteDimensional ℚ e.homology := by
    cases e with
    | unknot => exact (inferInstance : FiniteDimensional ℚ (ℚ × ℚ))
    | braid b => exact (inferInstance : FiniteDimensional ℚ (LeeFiltered.homology b))
  exact (filtered_retraction_iff e.high (LeeFiltered.filteredHomology j)).mpr ⟨hhigh, hquot⟩
