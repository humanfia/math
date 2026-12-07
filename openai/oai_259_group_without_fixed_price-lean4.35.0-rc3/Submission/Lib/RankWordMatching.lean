/-
Adapted from: here:o007
Original signed-word and marked-cut helpers written in this workspace by x0029/x0088.
-/

import Submission.Lib.RankWordMatching.Shortening
import Submission.Lib.RankWordMatching.BackBlocks
import Submission.Lib.RankWordMatching.CutWords
import Submission.Lib.RankWordMatching.CycleLists
import Submission.Lib.RankWordMatching.CyclicPositions
import Submission.Lib.RankWordMatching.PortBlocks
import Submission.Lib.RankWordMatching.Linearize
import Submission.Lib.RankWordMatching.BlockSelection
import Submission.Lib.RankWordMatching.OrbitSelection

/-!
# Signed words, coefficient-sensitive matches, and row shortening

Written in this workspace for o007, from Section 6 of the supplied paper.
The package keeps the original coefficient-word spelling, proves that a long
match gives an original-alphabet complement of length 1 through 12, and provides
block-necklace rotation/reversal and marked-cut helpers. It assumes the long
match; it does not construct planar fillings.
-/
