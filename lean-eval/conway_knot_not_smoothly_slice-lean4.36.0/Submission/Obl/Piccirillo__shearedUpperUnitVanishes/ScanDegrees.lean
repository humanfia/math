-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ScanDegrees.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Scan

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Scan
open scoped Classical
noncomputable section
variable {n : ℕ} (S : Scan n)

def position (i : Fin (n+1)) (k : Fin i.val) : Fin n :=
  ⟨k.val,by have := k.isLt; have := i.isLt; omega⟩

theorem hom_states : ∀ (i : Fin (n+1)) (f : Fin i.val → Bool),
    (S.raw i).shape.hom (S.states i f) =
      ∑ k, (((f k).toNat : ℤ) - (S.negative (position i k)).toNat) := by
  refine Fin.induction ?_ ?_
  · intro f
    change (0 : ℤ) = ∑ k : Fin 0, _
    simp
  · intro i ih f
    refine Eq.trans ?_ (Fin.sum_univ_castSucc (fun k : Fin (i.val+1) =>
      ((f k).toNat : ℤ) - (S.negative (position i.succ k)).toNat)).symm
    change (S.raw i.castSucc).shape.hom (S.states i.castSucc (fun j => f j.castSucc)) +
      ((f (Fin.last i.val)).toNat - (S.negative i).toNat : ℤ) = _
    rw [ih]
    rfl

theorem shift_states : ∀ (i : Fin (n+1)) (f : Fin i.val → Bool),
    (S.raw i).shape.shift (S.states i f) =
      ∑ k, (((f k).toNat : ℤ) + (if S.negative (position i k) then -2 else 1)) := by
  refine Fin.induction ?_ ?_
  · intro f
    change (0 : ℤ) = ∑ k : Fin 0, _
    simp
  · intro i ih f
    refine Eq.trans ?_ (Fin.sum_univ_castSucc (fun k : Fin (i.val+1) =>
      ((f k).toNat : ℤ) + (if S.negative (position i.succ k) then -2 else 1))).symm
    change (S.raw i.castSucc).shape.shift (S.states i.castSucc (fun j => f j.castSucc)) +
      ((f (Fin.last i.val)).toNat + (if S.negative i then -2 else 1) : ℤ) = _
    rw [ih]
    rfl

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Scan
