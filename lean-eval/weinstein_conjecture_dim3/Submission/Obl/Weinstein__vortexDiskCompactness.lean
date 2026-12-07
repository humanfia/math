import Mathlib
import ChallengeDeps
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__vortexDiskCompactness.Persistence

/-! # Packing and persistence for approximate vortices on a disk -/

open Submission.Lib.MonopoleVortices Submission.Obl.Weinstein__vortexDiskCompactness
open Filter Metric Set

theorem Submission.Weinstein.vortexDiskCompactness : ∀ (r : ℕ → ℝ) (u : ℕ → ℂ → ℂ),
    Submission.Lib.MonopoleVortices.LargeScale r → Submission.Lib.MonopoleVortices.SliceBounds r u →
    Submission.Lib.MonopoleVortices.DiskControl u := by
  intro r u hr hs
  obtain ⟨h⟩ := sliceData_nonempty hs
  obtain ⟨d, hd, N, hpack⟩ := h.packing hr
  refine ⟨⟨N, pack_macroscopic hpack hr⟩, ?_⟩
  intro δ hδ ε hε
  by_contra bad
  obtain ⟨i, hi, hb⟩ := extraction_of_frequently_atTop (not_eventually.mp bad)
  push Not at hb
  choose c hc hdef g hg hclose hnz using hb
  have hinner (n) : ‖c n‖ < 1/4 := mem_ball_zero_iff.mp (hc n)
  obtain ⟨x,hx,j,hj,ht⟩ := (isCompact_closedBall (0:ℂ) (1/4)).tendsto_subseq
    (x := c) (fun n ↦ mem_closedBall_zero_iff.mpr (hinner n).le)
  exact no_bad_sequence h hr hd hpack hδ hε (hi.tendsto_atTop.comp hj.tendsto_atTop)
    (mem_closedBall_zero_iff.mp hx) ht
    (fun n ↦ mem_ball_zero_iff.mpr (show ‖c (j n)‖ < 1/2 by linarith [hinner (j n)]))
    (fun n ↦ hdef (j n)) (g ∘ j) (fun n ↦ hg (j n))
    (fun n ↦ hclose (j n)) (fun n ↦ hnz (j n))
