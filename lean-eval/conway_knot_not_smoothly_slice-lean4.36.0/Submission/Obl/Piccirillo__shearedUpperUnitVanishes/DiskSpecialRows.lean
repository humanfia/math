-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSpecialRows.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskTwoDotsPhase
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskCirclePhase

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SpecialRows

open DiskValue JointPhase

def special (w : ℕ) (P : Blocks) (ac bc f y : ℕ) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  match ts with
  | [(0,g,1)] => decide (ac = 0 ∧ bc = 1) && OneInput.check w P f g y
  | [(0,g,1),(i,k,1)] =>
    if i = 0 then decide (ac = 0 ∧ bc = 0) && TwoDots.check w P f g k
    else decide (i = 1 ∧ ac = 1 ∧ bc = 0) && OneOutput.check w P f g k
  | _ => false

def checkRows (w : ℕ) (P : Blocks) (ac bc f y : ℕ) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  special w P ac bc f y ts || CirclePhase.checkRows w P ac bc f y ts

theorem checkRows_sound {w d : ℕ} (hd : d < 2^w) {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (reading : P.Reads d l a b r s A B φ)
    (f x y : ℕ) (ts : List (ℕ × ℕ × ℤ)) (hx : x < 2^A.count)
    (ok : checkRows w P A.count B.count f y ts = true) :
    Joint.colorCheck l a b r s f x y A B ts φ = true := by
  rcases Bool.or_eq_true_iff.mp ok with e | e
  · unfold special at e
    split at e
    · obtain ⟨counts,checked⟩ := Bool.and_eq_true_iff.mp e
      obtain ⟨ca,cb⟩ := of_decide_eq_true counts
      have zero : x = 0 := by simpa [ca] using hx
      subst x
      exact OneInput.color hd reading ca cb f _ y checked
    · split at e
      · rename_i hi
        subst_vars
        obtain ⟨counts,checked⟩ := Bool.and_eq_true_iff.mp e
        obtain ⟨ca,cb⟩ := of_decide_eq_true counts
        have zero : x = 0 := by simpa [ca] using hx
        subst x
        exact TwoDots.color hd reading ca cb f _ _ y checked
      · obtain ⟨counts,checked⟩ := Bool.and_eq_true_iff.mp e
        obtain ⟨rfl,ca,cb⟩ := of_decide_eq_true counts
        rw [ca] at hx
        rcases (by omega : x=0 ∨ x=1) with rfl|rfl
        · exact OneOutput.color hd reading ca cb f _ _ y false checked
        · exact OneOutput.color hd reading ca cb f _ _ y true checked
    · contradiction
  · exact CirclePhase.checkRows_sound hd reading f x y ts hx e

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SpecialRows
