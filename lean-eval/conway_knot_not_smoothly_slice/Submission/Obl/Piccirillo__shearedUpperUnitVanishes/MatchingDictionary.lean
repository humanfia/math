-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/MatchingDictionary.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.MatchingDictionary

open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.PackedDiskMatching Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingLedger
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskMatchingData Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskWiring
open Submission.Obl.Piccirillo__shearedUpperUnitVanishes.CompanionFrontiers

private theorem digit_succ (x k : ℕ) : digit (x/16) k = digit x (k+1) := by
  have shift : x >>> 4 = x/16 := by rw [Nat.shiftRight_eq_div_pow]
  unfold digit
  rw [← shift,← Nat.shiftRight_add]
  congr 2
  omega

private theorem digits_determine (n a b : ℕ) (ha : a < 16^n) (hb : b < 16^n)
    (h : ∀ k : Fin n, digit a k.val = digit b k.val) : a = b := by
  induction n generalizing a b with
  | zero => simp_all
  | succ n ih =>
    have lo := h 0
    change a % 16 = b % 16 at lo
    have hi : a/16 = b/16 := ih _ _
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using ha))
      ((Nat.div_lt_iff_lt_mul (by decide)).mpr (by simpa [pow_succ] using hb))
      (by intro k; rw [digit_succ,digit_succ]; exact h k.succ)
    omega

def atCode (r : Bool) (n : Fin 32) (k : Fin (codes r n).size) := (codes r n).getD k.val 0

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

private theorem boundedList : ∀ r n, (codes r n).toList.all (fun w => w < 16^(frontier r n).length) = true := by
  decide +kernel

private theorem sortedList : ∀ r n, (codes r n).toList.IsChain (· < ·) := by decide +kernel

private theorem atGet (r : Bool) (n : Fin 32) (k : Fin (codes r n).size) :
    atCode r n k = (codes r n)[k.val] := by
  simp [atCode,Array.getD_eq_getD_getElem?]

theorem codeBound (r : Bool) (n : Fin 32) (k : Fin (codes r n).size) :
    atCode r n k < 16^(frontier r n).length := by
  rw [atGet]
  apply of_decide_eq_true
  apply List.all_eq_true.mp (boundedList r n)
  exact List.get_mem (codes r n).toList ⟨k.val,by simp⟩

private theorem ordered (r : Bool) (n : Fin 32) (k : Fin (codes r n).size) (h : k.val+1 < (codes r n).size) :
    atCode r n k < atCode r n ⟨k.val+1,h⟩ := by
  simp only [atGet]
  exact (sortedList r n).getElem k.val (by simpa using h)

private theorem injective_of_order {n : ℕ} (f : Fin n → ℕ)
    (h : ∀ k : Fin n, ∀ w : k.val+1 < n, f k < f ⟨k.val+1,w⟩) : Function.Injective f := by
  cases n with
  | zero => exact fun k => k.elim0
  | succ n => exact (Fin.strictMono_iff_lt_succ.mpr
      (fun k : Fin n => h k.castSucc k.succ.isLt)).injective

theorem code_injective (r : Bool) (n : Fin 32) : Function.Injective (atCode r n) :=
  injective_of_order _ (ordered r n)

theorem quad_injective : Function.Injective quadMate := by
  intro a b h
  have hh : ∀ a b : Bool, quadMate a 0 = quadMate b 0 → a = b := by decide +kernel
  exact hh a b (congrFun h 0)

variable (L : Ledger)

abbrev Index := Fin L.before.size × Bool

def input (H : L.Valid) (x : Index L) :
    (Fin L.layout.before → Fin L.layout.before) × (Fin 4 → Fin 4) :=
  ((H x.1 x.2).2.2.oldMatch.mate,quadMate x.2)

theorem input_injective (r : Bool) (i : Fin 31) (H : (stage r i).Valid) :
    Function.Injective (input (stage r i) H) := by
  intro x y h
  have V := quad_injective (congrArg Prod.snd h)
  have M := congrArg Prod.fst h
  have K := digits_determine (frontier r i.castSucc).length _ _
    (codeBound r i.castSucc x.1) (codeBound r i.castSucc y.1)
    (fun k => congrArg Fin.val (congrFun M k))
  exact Prod.ext (code_injective r i.castSucc K) V

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.MatchingDictionary
