-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ResolutionGluingTransport.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

universe u
variable {P L R P' L' R' : Type u} {l : P → L} {r : P → R} {l' : P' → L'} {r' : P' → R'}

/-- A commuting map of the two boundary maps acts on the glued circles. -/
def mapGlued (b : P → P') (f : L → L') (g : R → R')
    (hl : ∀ p, f (l p) = l' (b p)) (hr : ∀ p, g (r p) = r' (b p)) : Glued l r → Glued l' r' :=
  Quot.lift (Sum.elim (leftComponent l' r' ∘ f) (rightComponent l' r' ∘ g)) (by
    rintro _ _ ⟨p⟩
    change leftComponent l' r' (f (l p)) = rightComponent l' r' (g (r p))
    rw [hl,hr]
    exact at_port l' r' (b p))

/-- Relabel both pieces and their common boundary. -/
def congrGlued (b : P ≃ P') (f : L ≃ L') (g : R ≃ R')
    (hl : ∀ p, f (l p) = l' (b p)) (hr : ∀ p, g (r p) = r' (b p)) : Glued l r ≃ Glued l' r' where
  toFun := mapGlued b f g hl hr
  invFun := mapGlued b.symm f.symm g.symm
    (fun p => f.apply_eq_iff_eq.mp (by rw [f.apply_symm_apply,hl,b.apply_symm_apply]))
    (fun p => g.apply_eq_iff_eq.mp (by rw [g.apply_symm_apply,hr,b.apply_symm_apply]))
  left_inv x := by
    induction x using Quot.ind with
    | _ z =>
      rcases z with a | a
      · exact congrArg (leftComponent l r) (f.symm_apply_apply a)
      · exact congrArg (rightComponent l r) (g.symm_apply_apply a)
  right_inv x := by
    induction x using Quot.ind with
    | _ z =>
      rcases z with a | a
      · exact congrArg (leftComponent l' r') (f.apply_symm_apply a)
      · exact congrArg (rightComponent l' r') (g.apply_symm_apply a)

namespace Cut
variable {A : Type u} (C : Cut A)

theorem glued_left (a : Subtype C.onLeft) :
    C.gluedEquiv (Quot.mk _ a.val) = leftComponent C.leftPort C.rightPort (Quot.mk _ a) :=
  C.gluedEquiv.eq_symm_apply.mp rfl

theorem glued_right (a : Subtype C.onRight) :
    C.gluedEquiv (Quot.mk _ a.val) = rightComponent C.leftPort C.rightPort (Quot.mk _ a) :=
  C.gluedEquiv.eq_symm_apply.mp rfl

end Cut

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing
