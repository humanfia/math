import Mathlib
import ChallengeDeps
import Submission.Obl.geom_bins
import Submission.Obl.geom_core_push
import Submission.Obl.geom_core_top
set_option linter.unusedVariables false

/-!
# `Submission.geom_lower`

Glue: `geom_lower` follows from the three children.

* `Submission.geom_bins` regroups `pieceLengths (A_n ∪ B)` into the `n+1` lists
  `G_j` of pieces lying in the `j`-th geometric interval; each `G_j` has
  positive entries summing to `2^j / (2^(n+1) - 1)`, the flattened list has at
  most `2(n+1)-1` entries, and the first-player share is unchanged.
* `Submission.geom_core_push` replaces this partition of the bins by a partition
  `G'` with no more pieces, in which every bin except the largest is a single
  piece, and with `firstPlayerShare (flatten G') ≤ firstPlayerShare (flatten G)`.
* `Submission.geom_core_top` bounds the share in that extremal case:
  `2^(m-1)/(2^m-1) ≤ firstPlayerShare (flatten G')` for `m = n+1`.

Chaining, and using `L A B = firstPlayerShare (pieceLengths (A ∪ B))`, gives the
statement.
-/

theorem Submission.geom_lower : ∀ (n : ℕ) (hn : 0 < n) (B : Finset ℝ), (↑B ⊆ Set.Ioo (0 : ℝ) 1) → Disjoint ((Finset.range n).image (fun k => ((2 : ℝ) ^ (k + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1))) B → B.card ≤ n → (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1) ≤ LiuBangXiangYu.L ((Finset.range n).image (fun k => ((2 : ℝ) ^ (k + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1))) B := by
  intro n hn B hB hdisj hcard
  obtain ⟨G, hsum, hpos, hlen, hshare⟩ := Submission.geom_bins n hn B hB hdisj hcard
  obtain ⟨G', hsum', hpos', hlen', hsingle, hle⟩ :=
    Submission.geom_core_push (n + 1) (by omega) G hsum hpos hlen
  have hlen'' : (List.ofFn G').flatten.length ≤ 2 * (n + 1) - 1 := le_trans hlen' hlen
  have hcore := Submission.geom_core_top (n + 1) (by omega) G' hsum' hpos' hlen'' hsingle
  have hexp : (n + 1) - 1 = n := by omega
  rw [hexp] at hcore
  unfold LiuBangXiangYu.L
  calc (2 : ℝ) ^ n / ((2 : ℝ) ^ (n + 1) - 1)
      ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G').flatten := hcore
    _ ≤ LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := hle
    _ = LiuBangXiangYu.firstPlayerShare (LiuBangXiangYu.pieceLengths (((Finset.range n).image (fun k => ((2 : ℝ) ^ (k + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1))) ∪ B)) := hshare.symm
