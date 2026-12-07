-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ReplaySemanticDisk.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskValue

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk

open ColorBundle SemanticDisk
noncomputable section

def term (u : DiskReplay.Term) : Closing.Term := ⟨u.src,u.dots,u.coeff⟩

def data (t : DiskReplay.Table) : Closing.Disk where
  vertex i := let u := t.vertex i; ⟨u.matching,u.hom,u.quantum⟩
  incoming i := (t.incoming i).map term
  oriented := t.oriented
  mark := t.mark.map term

def table (t : DiskReplay.Table) (markQ : ℤ) : SemanticDisk.Table :=
  ⟨t.boundary.length,t.size,t.live,data t,markQ⟩

def character (n : ℕ) : Character n := fun a b d φ => DiskReplay.DiskValue.value φ a b d

def read (t : DiskReplay.Table) (markQ : ℤ) :
    Marked (generators (table t markQ)) (orientation (table t markQ)) :=
  readWith (table t markQ) (character t.boundary.length)

theorem entries_row (t : DiskReplay.Table) (φ : Fin t.boundary.length → Bool)
    (a b : ℕ) (xs : List DiskReplay.Term) :
    entries (character _) (t.vertex a).matching b a φ (xs.map term) =
      DiskReplay.DiskValue.row t φ a b xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x.src = a
    · simpa [entries,terms,term,DiskReplay.DiskValue.row,h,character] using
        congrArg (fun z : ℂ => x.coeff * DiskReplay.DiskValue.value φ (t.vertex a).matching b x.dots + z) ih
    · simpa [entries,terms,term,DiskReplay.DiskValue.row,h] using ih

theorem differential (t : DiskReplay.Table) (q : ℤ) (φ : Fin t.boundary.length → Bool)
    (y x : (generators (table t q)).Fiber φ) : (read t q).D φ y x =
    DiskReplay.DiskValue.differential t φ x.val.val.val y.val.val.val :=
  entries_row t φ _ _ _

theorem marked (t : DiskReplay.Table) (q : ℤ) (φ : Fin t.boundary.length → Bool)
    (y : (orientation (table t q)).Fiber φ) (x : (generators (table t q)).Fiber φ) :
    (read t q).U φ y x = DiskReplay.DiskValue.marked t φ x.val.val.val :=
  entries_row t φ _ _ _

theorem partner_eq {n w : ℕ} (M : PackedDiskMatching.IsMatching n w) :
    DiskReplay.DiskValue.partner w = M.mate := by
  funext k
  have h : DiskReplay.mate w k.val < n := M.bounded k
  simp only [DiskReplay.DiskValue.partner,dite_eq_left h]
  rfl

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ReplaySemanticDisk
