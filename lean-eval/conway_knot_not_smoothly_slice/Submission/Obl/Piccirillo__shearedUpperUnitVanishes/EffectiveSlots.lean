-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/EffectiveSlots.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.LedgerSeamChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Observations

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.LedgerSeamChart
open DiskWiring DiskSeamColors PackedDiskMatching ColorBundle

private theorem same_slots {L : Layout} {φ ψ : Fin L.after → Bool} (x : Extension L φ) (y : Extension L ψ)
    (hl : leftRead x = leftRead y) (hr : rightRead x = rightRead y) : x.val = y.val := by
  funext i
  by_cases h : i.val < L.before
  · exact congrFun hl ⟨i.val,h⟩
  · let k : Fin 4 := ⟨i.val - L.before,by have := i.isLt; change _ < L.before+4 at this; omega⟩
    have e : corner L k = i := Fin.ext (by change L.before + (i.val-L.before) = i.val; omega)
    exact e ▸ congrFun hr k

theorem effective (L : Layout) (bound : ∀ k : Fin L.after, outputAt L k.val < Size L) :
    EffectiveWiring (wiring L) where
  unique t u l r := Subtype.ext (same_slots t u l r)
  outer t u l r := by
    funext k
    let i : Fin (Size L) := ⟨outputAt L k.val,bound k⟩
    exact (t.property.2 k i rfl).symm.trans
      ((congrFun (same_slots t u l r) i).trans (u.property.2 k i rfl))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.LedgerSeamChart
