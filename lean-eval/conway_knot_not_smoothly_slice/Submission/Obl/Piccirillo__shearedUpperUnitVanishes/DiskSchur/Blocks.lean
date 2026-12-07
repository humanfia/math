-- From DiskSchur/Packed.lean at o161/x0466 19c0990f, adapted there from
-- this LOT tree, o145 at 8620f1f and o059/x0206 at c89802c.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.PackedData

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur

/-- Kernel checking can be divided into fixed-width blocks of original source IDs. -/
theorem Stage.certifiedOfBlocks (S : Stage) (width blocks : Nat) (hw : 0 < width)
    (enough : S.size ≤ blocks*width) (hcount : S.count ≤ S.size)
    (run : ∀ j : Fin blocks, S.blockCheck (width*j.val) width = true)
    (info : ∀ j : Fin blocks, S.metadata (width*j.val) width = true) : S.Certified := by
  have bound (i : Nat) (hi : i < S.size) : i / width < blocks :=
    (Nat.div_lt_iff_lt_mul hw).2 (Nat.lt_of_lt_of_le hi enough)
  have get {pred : Nat → Bool} (i : Nat) (hi : i < S.size)
      (h : ∀ j : Fin blocks, (List.range width).all (fun k => pred (width*j.val+k)) = true) :
      pred i = true := by
    have hh := List.all_eq_true.mp (h ⟨i/width,bound i hi⟩) (i%width) (List.mem_range.mpr (Nat.mod_lt _ hw))
    simpa only [Nat.div_add_mod] using hh
  constructor
  · exact fun i hi => get i hi run
  · intro i hi
    have h := get (pred := fun z => (if z < S.size then S.roleCheck z else true) &&
        (if z < S.count then S.pivotCheck z else true)) i hi info
    simpa [hi] using (Bool.and_eq_true_iff.mp h).1
  · intro i hi
    have h := get (pred := fun z => (if z < S.size then S.roleCheck z else true) &&
        (if z < S.count then S.pivotCheck z else true)) i (Nat.lt_of_lt_of_le hi hcount) info
    simpa [hi] using (Bool.and_eq_true_iff.mp h).2

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur
