import Submission.MorseEvents

/-!
# The oriented four-end pairing at a saddle

Removing a small disk around a saddle leaves four boundary ends.  Label the
ends by two bits: the first bit is the positive-slice branch and the second is
the negative-slice branch.  The two orientable pairings flip exactly one bit.
The third perfect matching flips both bits and preserves the checkerboard
parity, so it cannot be induced by an oriented exterior arc.

This file isolates the finite combinatorial step.  The geometric production
argument only has to construct its exterior mate involution and prove that it
reverses `checker`; the merge/split dichotomy then follows formally.
-/

set_option autoImplicit false

namespace Submission

/-- Checkerboard parity on the four saddle ends. -/
def saddleEndChecker : Bool × Bool → Bool
  | (false, false) => false
  | (false, true) => true
  | (true, false) => true
  | (true, true) => false

/-- The local pairing visible on the positive slice. -/
def saddleEndFlipSecond (p : Bool × Bool) : Bool × Bool :=
  (p.1, !p.2)

/-- The local pairing visible on the negative slice. -/
def saddleEndFlipFirst (p : Bool × Bool) : Bool × Bool :=
  (!p.1, p.2)

/-- An exterior perfect matching together with the orientation condition.

`mate_involutive` says that the exterior arcs pair their two endpoints.
`checker_reversing` is the boundary-orientation consequence which rules out
the diagonal (both-bit-flipping) matching. -/
structure OrientedSaddleEndPairing where
  mate : Bool × Bool → Bool × Bool
  mate_involutive : Function.Involutive mate
  checker_reversing : ∀ p, saddleEndChecker (mate p) = !saddleEndChecker p

namespace OrientedSaddleEndPairing

/-- There are exactly two oriented perfect matchings of the four saddle ends:
the positive local pairing and the negative local pairing. -/
theorem eq_flipSecond_or_eq_flipFirst (P : OrientedSaddleEndPairing) :
    (∀ p, P.mate p = saddleEndFlipSecond p) ∨
      (∀ p, P.mate p = saddleEndFlipFirst p) := by
  have h00 := P.mate_involutive (false, false)
  have h01 := P.mate_involutive (false, true)
  have h10 := P.mate_involutive (true, false)
  have h11 := P.mate_involutive (true, true)
  have c00 := P.checker_reversing (false, false)
  have c01 := P.checker_reversing (false, true)
  have c10 := P.checker_reversing (true, false)
  have c11 := P.checker_reversing (true, true)
  rcases hP00 : P.mate (false, false) with ⟨a00, b00⟩
  rcases hP01 : P.mate (false, true) with ⟨a01, b01⟩
  rcases hP10 : P.mate (true, false) with ⟨a10, b10⟩
  rcases hP11 : P.mate (true, true) with ⟨a11, b11⟩
  cases a00 <;> cases b00 <;> cases a01 <;> cases b01 <;>
    cases a10 <;> cases b10 <;> cases a11 <;> cases b11 <;>
    simp_all [saddleEndChecker, saddleEndFlipSecond, saddleEndFlipFirst]

end OrientedSaddleEndPairing

/-! ## Direct `SaddleBranch` form -/

namespace SaddleBranch

/-- The other branch of a two-branch saddle slice. -/
def other : SaddleBranch → SaddleBranch
  | .negative => .positive
  | .positive => .negative

@[simp] theorem other_negative : other .negative = .positive := rfl
@[simp] theorem other_positive : other .positive = .negative := rfl

end SaddleBranch

/-- Checkerboard parity stated directly on the geometric branch labels. -/
def saddleBranchEndChecker : SaddleBranch × SaddleBranch → Bool
  | (.negative, .negative) => false
  | (.negative, .positive) => true
  | (.positive, .negative) => true
  | (.positive, .positive) => false

/-- Positive-slice local pairing on geometric branch labels. -/
def saddleBranchEndFlipSecond
    (p : SaddleBranch × SaddleBranch) : SaddleBranch × SaddleBranch :=
  (p.1, p.2.other)

/-- Negative-slice local pairing on geometric branch labels. -/
def saddleBranchEndFlipFirst
    (p : SaddleBranch × SaddleBranch) : SaddleBranch × SaddleBranch :=
  (p.1.other, p.2)

/-- Geometric-label version of `OrientedSaddleEndPairing`. -/
structure OrientedSaddleBranchEndPairing where
  mate : SaddleBranch × SaddleBranch → SaddleBranch × SaddleBranch
  mate_involutive : Function.Involutive mate
  checker_reversing :
    ∀ p, saddleBranchEndChecker (mate p) = !saddleBranchEndChecker p

namespace OrientedSaddleBranchEndPairing

/-- Direct merge/split classification in the labels used by the production
saddle chart. -/
theorem eq_flipSecond_or_eq_flipFirst (P : OrientedSaddleBranchEndPairing) :
    (∀ p, P.mate p = saddleBranchEndFlipSecond p) ∨
      (∀ p, P.mate p = saddleBranchEndFlipFirst p) := by
  have hnn := P.mate_involutive (.negative, .negative)
  have hnp := P.mate_involutive (.negative, .positive)
  have hpn := P.mate_involutive (.positive, .negative)
  have hpp := P.mate_involutive (.positive, .positive)
  have cnn := P.checker_reversing (.negative, .negative)
  have cnp := P.checker_reversing (.negative, .positive)
  have cpn := P.checker_reversing (.positive, .negative)
  have cpp := P.checker_reversing (.positive, .positive)
  rcases hPnn : P.mate (.negative, .negative) with ⟨ann, bnn⟩
  rcases hPnp : P.mate (.negative, .positive) with ⟨anp, bnp⟩
  rcases hPpn : P.mate (.positive, .negative) with ⟨apn, bpn⟩
  rcases hPpp : P.mate (.positive, .positive) with ⟨app, bpp⟩
  cases ann <;> cases bnn <;> cases anp <;> cases bnp <;>
    cases apn <;> cases bpn <;> cases app <;> cases bpp <;>
    simp_all [saddleBranchEndChecker, saddleBranchEndFlipSecond,
      saddleBranchEndFlipFirst, SaddleBranch.other]
  all_goals
    by_cases h : P.mate (SaddleBranch.negative, SaddleBranch.negative) =
        (SaddleBranch.negative, SaddleBranch.positive)
    · left
      intro a b
      cases a <;> cases b <;>
        simp_all
    · right
      intro a b
      cases a <;> cases b <;>
        simp_all

end OrientedSaddleBranchEndPairing

end Submission
