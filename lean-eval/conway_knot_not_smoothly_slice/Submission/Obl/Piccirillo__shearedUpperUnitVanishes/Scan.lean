-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Scan.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawWord

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes
open ColorBundle
open scoped Classical
noncomputable section

/-- A prescribed succession of crossing attachments. The boundary type is
allowed to vary with the position in the scan. -/
structure Scan (n : ℕ) where
  Port : Fin (n+1) → Type
  zero : IsEmpty (Port 0)
  negative : Fin n → Bool
  wire : (i : Fin n) → Wiring (Port i.castSucc) (Fin 4) (Port i.succ)
  charts : (i : Fin n) → Charts (wire i)
  effective : (i : Fin n) → EffectiveWiring (wire i)

namespace Scan
variable {n : ℕ} (S : Scan n)

def raw : (i : Fin (n+1)) → RawWord (S.Port i) := Fin.induction
  (@RawWord.empty _ S.zero)
  (fun i prev => RawWord.sew (S.charts i) (S.effective i) prev (RawWord.crossing (S.negative i)))

theorem raw_zero : S.raw 0 = @RawWord.empty _ S.zero := rfl

theorem raw_succ (i : Fin n) : S.raw i.succ =
    RawWord.sew (S.charts i) (S.effective i) (S.raw i.castSucc) (RawWord.crossing (S.negative i)) := rfl

/-- Read the scan's resolution pair at every step as its list of bits. -/
def states : (i : Fin (n+1)) → (Fin i.val → Bool) ≃ (S.raw i).shape.State := Fin.induction
  (show (Fin 0 → Bool) ≃ Unit from Equiv.equivPUnit _)
  (fun (i : Fin n) eq =>
    ((Fin.snocEquiv (fun _ : Fin (i.val+1) => Bool)).symm.trans (Equiv.prodComm _ _)).trans
      (Equiv.prodCongr eq (Equiv.refl Bool)))

theorem states_zero (f : Fin 0 → Bool) : S.states 0 f = () := rfl

theorem states_next (i : Fin n) (f : Fin (i.val+1) → Bool) : S.states i.succ f =
    (S.states i.castSucc (fun j => f j.castSucc),f (Fin.last i.val)) := rfl

/-- The vertical branch at each crossing picks out the oriented pattern. -/
theorem oriented : ∀ i : Fin (n+1),
    S.states i (fun k => S.negative ⟨k.val,by have := k.isLt; have := i.isLt; omega⟩) =
      (S.raw i).oriented := Fin.induction rfl (fun i ih => by
    change (S.states i.castSucc _,S.negative i) = ((S.raw i.castSucc).oriented,S.negative i)
    exact Prod.ext ih rfl)

theorem width : ∀ i : Fin (n+1), (S.raw i).reading.width = i.val := Fin.induction rfl (fun i ih => by
  change (S.raw i.castSucc).reading.width + 1 = i.val + 1
  rw [ih]
  rfl)

end Scan
end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes
