-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/GluedBoundary.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluingSplit

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing

universe u
variable {B L R : Type u} (p : B → L) (q : B → R)

private def reverseJoin : Glued p q → Glued q p :=
  (compatibleLabels p q _).symm ⟨(rightComponent q p,leftComponent q p),fun b => (at_port q p b).symm⟩

def exchangeSides : Glued p q ≃ Glued q p where
  toFun := reverseJoin p q
  invFun := reverseJoin q p
  left_inv z := by induction z using Quot.ind with | _ x => cases x <;> rfl
  right_inv z := by induction z using Quot.ind with | _ x => cases x <;> rfl

variable {I A : Type u} (s : R ≃ I ⊕ A) (a : B → A) (hq : ∀ b, s (q b) = .inr (a b))

/-- An unused component of the second disk survives independently. -/
def splitRight : Glued p q ≃ I ⊕ Glued p a :=
  (exchangeSides p q).trans ((splitUnused s a hq).trans ((Equiv.refl I).sumCongr (exchangeSides a p)))

theorem splitRight_left (c : L) : splitRight p q s a hq (leftComponent p q c) =
    .inr (leftComponent p a c) := rfl

theorem splitRight_right (c : R) : splitRight p q s a hq (rightComponent p q c) =
    (s c).map id (rightComponent p a) := by
  change Sum.map id (exchangeSides a p) (Sum.map id (leftComponent a p) (s c)) = _
  cases s c <;> rfl

variable (pl : L → B) (qr : R → B) (hl : ∀ c, p (pl c) = c) (hr : ∀ c, q (qr c) = c)

private def readBoundary : Glued p q → Boundary p q :=
  (compatibleLabels p q _).symm ⟨(fun x => Quot.mk _ (pl x),fun y => Quot.mk _ (qr y)),by
    intro b
    exact (Quot.sound (r := PortJoin p q) (Or.inl (hl (p b)))).trans
      (Quot.sound (r := PortJoin p q) (Or.inr (hr (q b)).symm))⟩

/-- When all arcs end at the seam, its alternating components account for
the entire glued quotient. The two chosen lifts can be either endpoint. -/
def byBoundary : Glued p q ≃ Boundary p q where
  toFun := readBoundary p q pl qr hl hr
  invFun := external p q
  left_inv z := by
    induction z using Quot.ind with
    | _ x =>
      rcases x with l | r
      · exact congrArg (leftComponent p q) (hl l)
      · exact (at_port p q (qr r)).trans (congrArg (rightComponent p q) (hr r))
  right_inv z := by
    induction z using Quot.ind with
    | _ b => exact Quot.sound (r := PortJoin p q) (Or.inl (hl (p b)))

theorem byBoundary_left (b : B) : byBoundary p q pl qr hl hr (leftComponent p q (p b)) = Quot.mk _ b :=
  Quot.sound (r := PortJoin p q) (Or.inl (hl (p b)))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ResolutionGluing
