-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/PullCoordinates.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Renumber
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColoredJoin

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle.Renumber

open Matrix
open scoped Classical
noncomputable section
attribute [local instance] ColorBundle.finiteGen ColorBundle.fiberFinite
local infixr:75 " ≫ₘ " => comp

variable {B : Type} {X K O : ColorBundle B} (s : Renumber K X)

def symm : Renumber X K where
  index := s.index.symm
  mate k := by simpa using (s.mate (s.index.symm k)).symm
  hom k := by simpa using (s.hom (s.index.symm k)).symm
  grade k := by simpa using (s.grade (s.index.symm k)).symm

theorem fiber_symm (φ : B → Bool) (z : X.Fiber φ) : s.symm.fiber φ z = (s.fiber φ).symm z :=
  Subtype.ext rfl

def pull (f : X.Hom X) : K.Hom K := fun φ => (f φ).submatrix (s.fiber φ) (s.fiber φ)

theorem pull_comp (f g : X.Hom X) :
    s.pull (f ≫ₘ g) = s.pull f ≫ₘ s.pull g := by
  funext φ
  exact (Matrix.submatrix_mul_equiv (f φ) (g φ) (s.fiber φ) (s.fiber φ) (s.fiber φ)).symm

theorem pull_ident : s.pull (ident X) = ident K := by
  funext φ
  exact Matrix.submatrix_one_equiv (s.fiber φ)

theorem pull_parity : s.pull (parity X) = parity K := by
  funext φ k a
  change parity X φ (s.fiber φ k) (s.fiber φ a) = parity K φ k a
  by_cases h : k = a
  · subst a
    simp only [parity, Matrix.diagonal_apply_eq]
    exact congrArg paritySign (s.hom k.val)
  · simp [parity,Matrix.diagonal_apply_ne _ h,Matrix.diagonal_apply_ne _ (mt (s.fiber φ).injective.eq_iff.mp h)]

def marked (A : Marked X O) : Marked K O where
  D := s.pull A.D
  U φ := (A.U φ).submatrix id (s.fiber φ)

def edit_to_pull (A : Marked X O) : Edit A (s.marked A) :=
  s.edit _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)

def edit_from_pull (A : Marked X O) : Edit (s.marked A) A :=
  s.symm.edit _ _ (by
    intro φ z a
    change A.D φ z a = A.D φ (s.fiber φ (s.symm.fiber φ z)) (s.fiber φ (s.symm.fiber φ a))
    simp [s.fiber_symm]) (by
    intro φ o a
    change A.U φ o a = A.U φ o (s.fiber φ (s.symm.fiber φ a))
    simp [s.fiber_symm])

def frame (f : Frame X) : Frame K where
  std := s.pull f.std
  color := s.pull f.color
  right_inv := by rw [← pull_comp,f.right_inv,s.pull_ident]
  left_inv := by rw [← pull_comp,f.left_inv,s.pull_ident]
  comm_parity := by rw [← s.pull_parity,← pull_comp,← pull_comp,f.comm_parity]

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ColorBundle.Renumber
