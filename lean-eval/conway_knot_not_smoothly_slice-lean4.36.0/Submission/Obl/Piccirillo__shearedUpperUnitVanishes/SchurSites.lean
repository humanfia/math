-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/SchurSites.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Guarded
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Gaussian
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.SemanticDisk

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stage
open ColorBundle
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite

variable (S : Stage) (n : ℕ)

def family (j : ℕ) : ColorBundle (Fin n) where
  Gen := S.Site j
  finiteGen := Fintype.ofFinite _
  mate a := SemanticDisk.packedMate (S.rawMatching (S.siteId a))
  h a := S.hom (S.siteId a)
  q a := S.quantum (S.siteId a)

variable {S} (C : S.Certified)

def Certified.pair (j : ℕ) (hj : j < S.count) : PairSites (S.family n j) (S.family n (j+1)) where
  numbering := C.numbering j hj
  keep_mate _ := rfl
  keep_h _ := rfl
  keep_q _ := rfl
  pair_mate := congrArg (fun w => SemanticDisk.packedMate (n := n) (readBank S.patterns w)) (C.pivot_roles j hj).2.2.1
  pair_q := (C.pivot_grading j hj).2
  weight := (S.pivot j).sign
  weight_ne := S.sign_ne_zero j

abbrev Input (n : ℕ) := (Fin n → Bool) → ℕ → ℕ → ℂ

variable (S) (O : ColorBundle (Fin n)) (D : Input n)

/-- The auxiliary destination at the end of the numerical table reads the
oriented output. The surviving ordinary generators use their original IDs. -/
def remaining (j : ℕ) : Marked (S.family n j) O where
  D φ z a := S.eliminate (D φ) j (S.siteId z.val) (S.siteId a.val)
  U φ _ a := S.eliminate (D φ) j S.size (S.siteId a.val)

variable {n} in
structure PivotLaw : Prop where
  pivot : ∀ j < S.count, ∀ φ, Fits (SemanticDisk.packedMate (S.rawMatching (S.pivot j).lower)) φ →
    S.eliminate (D φ) j (S.pivot j).upper (S.pivot j).lower = ((S.pivot j).sign : ℂ)
  absent : ∀ j < S.count, ∀ φ, ¬Fits (SemanticDisk.packedMate (S.rawMatching (S.pivot j).lower)) φ →
    ∀ z, D φ z (S.pivot j).lower = 0

variable {S n} (h : S.PivotLaw D)

include h in
private theorem corrected (j : ℕ) (hj : j < S.count) (φ : Fin n → Bool) (z a : ℕ) :
    S.eliminate (D φ) (j+1) z a = S.eliminate (D φ) j z a -
      (if Fits (SemanticDisk.packedMate (S.rawMatching (S.pivot j).lower)) φ then
        S.eliminate (D φ) j z (S.pivot j).lower * (((S.pivot j).sign : ℚ) : ℂ)⁻¹ *
          S.eliminate (D φ) j (S.pivot j).upper a else 0) := by
  push_cast
  exact S.eliminate_guarded _ _ _ _ _ (h.absent j hj φ)

def Certified.pairEdit (j : ℕ) (hj : j < S.count) :
    Edit (S.remaining n O D j) (S.remaining n O D (j+1)) := by
  let p := C.pair n j hj
  apply p.edit_of_schur
  · intro φ hv
    exact (h.pivot j hj φ hv).trans (Rat.cast_intCast _).symm
  · intro φ z a
    have e := corrected D h j hj φ (S.siteId z.val) (S.siteId a.val)
    unfold PairSites.schurEntry
    split
    · rename_i hv
      rw [ite_eq_left (show Fits (SemanticDisk.packedMate (S.rawMatching (S.pivot j).lower)) φ from hv)] at e
      exact e
    · rename_i hv
      rw [ite_eq_right (show ¬Fits (SemanticDisk.packedMate (S.rawMatching (S.pivot j).lower)) φ from hv)] at e
      exact e
  · intro φ o a
    have e := corrected D h j hj φ S.size (S.siteId a.val)
    unfold PairSites.schurEntry
    split
    · rename_i hv
      rw [ite_eq_left (show Fits (SemanticDisk.packedMate (S.rawMatching (S.pivot j).lower)) φ from hv)] at e
      exact e
    · rename_i hv
      rw [ite_eq_right (show ¬Fits (SemanticDisk.packedMate (S.rawMatching (S.pivot j).lower)) φ from hv)] at e
      exact e

include C h in
/-- All signed pivots of one table stage are legitimate local marked edits
and can be performed before gluing the stage into any exterior. -/
theorem Certified.sequence : ∀ j ≤ S.count,
    Reduces (S.remaining n O D 0) (S.remaining n O D j) := by
  intro j
  induction j with
  | zero => intro _; exact .refl _
  | succ j ih =>
    intro hj
    exact .trans (ih (by omega)) (.single (C.pairEdit O D h j (by omega)))

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSchur.Stage
