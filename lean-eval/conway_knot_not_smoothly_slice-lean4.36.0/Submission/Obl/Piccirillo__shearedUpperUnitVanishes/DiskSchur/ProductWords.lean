-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSchur/ProductWords.lean.

/- The signed 15-bit product words and their mask bound come from this
LOT tree, o059/x0206 at c89802c, DiskSchur/Packed.lean. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

def unzig (x : Nat) : Int := if x % 2 = 0 then (x/2 : Nat) else -((x/2 : Nat) : Int) - 1

private def products : Nat → Nat → List (Nat × Int)
  | 0, _ => []
  | k+1, word => (word % 128,unzig ((word >>> 7) % 256)) :: products k (word >>> 15)

def unpackProduct (word : Nat) : List (Nat × Int) :=
  if word = 0 then [] else products (word.log2 / 15 + 1) word

theorem unpackProduct_bounded (w : Nat) : ∀ p ∈ unpackProduct w, p.1 < 128 := by
  have aux (n w : Nat) : ∀ p ∈ products n w, p.1 < 128 := by
    induction n generalizing w with
    | zero => simp [products]
    | succ n ih =>
      intro p hp
      rcases List.mem_cons.mp hp with rfl | h
      · exact Nat.mod_lt _ (by decide)
      · exact ih _ _ h
  unfold unpackProduct
  split
  · simp
  · exact aux _ _

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
