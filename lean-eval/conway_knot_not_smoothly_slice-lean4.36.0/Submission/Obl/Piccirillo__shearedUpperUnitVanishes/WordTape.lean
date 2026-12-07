-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/WordTape.lean.
-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/WordTape.lean.
/- The fixed-width tree is from this LOT tree, o145/x0382 at 18c5d825,
DiskLookup.lean. The disk tables and signed Schur certificates share its reader. -/
/- Function-based reader adapted from this LOT tree, o161/x0453 at a71edbf5, WordTape.lean. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay

/-- Random access to a sequence of packed coefficient words. -/
structure WordTape where
  get : Nat → Nat
  deriving Inhabited

/-- Extract a fixed-width entry from the block. -/
def WordTape.block (width word : Nat) : WordTape :=
  ⟨fun i => (word >>> (width*i)) &&& ((1 <<< width)-1)⟩

/-- Consecutive offsets delimit variable-width entries in a single word.
An empty interval, including an index past the last entry, reads as zero. -/
def WordTape.fields (indexWidth offsets payload : Nat) : WordTape :=
  ⟨fun i =>
    let mask := (1 <<< indexWidth) - 1
    let indices := offsets >>> (indexWidth * i)
    let first := indices &&& mask
    let last := (indices >>> indexWidth) &&& mask
    (payload >>> first) &&& ((1 <<< (last - first)) - 1)⟩

/-- Fixed-width labels select the entries of a small dictionary.
The certificate stores zero at dictionary index zero. -/
def WordTape.dictionary (width labels : Nat) (values : WordTape) : WordTape :=
  ⟨fun i => values.get ((labels >>> (width * i)) &&& ((1 <<< width) - 1))⟩

/-- Concatenate two tables by splitting the requested index at the cut. -/
def WordTape.join (cut : Nat) (left right : WordTape) : WordTape :=
  ⟨fun i => if i < cut then left.get i else right.get (i-cut)⟩

abbrev Pages := WordTape

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay
