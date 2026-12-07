-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/IncomingPacked.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.RowView

/- Ported from this LOT tree, o059/x0206 at c89802c, DiskSchur/IncomingPacked.lean. -/

/-! The 24-bit incoming term format is from o145/x0349,
Closing/Packed.lean at 6c61f6e. The expanded and reduced words are from
o134/x0351, DiskData, at 40cf0cb. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

theorem incomingWord_bounded (w : ℕ) : ∀ p ∈ incomingWord w, p.dots < 128 := by
  have aux (n v : ℕ) : ∀ p ∈ incomingFields n v, p.dots < 128 := by
    induction n generalizing v with
    | zero => simp [incomingFields]
    | succ n ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact lt_trans (Nat.mod_lt _ (by decide : 0 < 64)) (by decide)
      · exact ih _ _ h
  unfold incomingWord
  split
  · simp
  · exact aux _ _

/-- A row composed of ordinary dotted arrows only reads ordinary characters. -/
theorem evalDots_values_congr {F : Type*} [CommRing F] (χ ψ : ℕ → F)
    (same : ∀ n < 128, χ n = ψ n) (i : ℕ) (r : Row)
    (bounded : ∀ p ∈ r, p.dots < 128) :
    evalDots χ (valuesAt i r) = evalDots ψ (valuesAt i r) := by
  induction r with
  | nil => rfl
  | cons t xs ih =>
    have rest := ih (fun p hp => bounded p (List.mem_cons_of_mem t hp))
    by_cases hi : t.dest = i
    · simp only [valuesAt,hi,ite_true,evalDots,same _ (bounded t List.mem_cons_self),rest]
    · simpa only [valuesAt,hi,ite_false] using rest

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
