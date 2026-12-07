-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSignedPhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSingletonPhase
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSignedMask

/-! Compare a whole crossing-lift row in the output disk's ordinary basis.
The two exponents on a supported internal coloring have the same parities
as the output. Removing their excess pairs leaves a signed integer. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedPhase

open DiskValue JointPhase ProductPhase Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask

def common (eq : ℕ) (P Q : DiskForm) := (eq &&& P.support) &&& Q.support

def product (w : ℕ) (P Q : DiskForm) (left right : Weight) :=
  (((fixed w left).add P.powers).add Q.powers).add (fixed w right)

abbrev SignedTerm := Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask.Term

def align (m phase : ℕ) (z : ℤ) (out src : Profile) : Option SignedTerm :=
  if m = 0 then some ⟨0,0,0⟩ else
    let p := (src.total-out.total)/2
    if src.total = out.total+2*p ∧ (m &&& (src.black.1 ^^^ out.black.1)) = 0 then
      some ⟨m,phase ^^^ (src.black.2 ^^^ out.black.2),(2:ℤ)^p*z⟩
    else none

def input (w eq : ℕ) (O P Q : DiskForm) (f : ℕ) (left right : Weight) : Option SignedTerm :=
  align (common eq P Q) (P.dotted f ^^^ Q.dotted 0) (left.coeff*right.coeff)
    O.powers (product w P Q left right)

def inTerm (w : ℕ) (P : Blocks) (ac bc f x y : ℕ) (q : ℕ × ℕ) :=
  input w (P.same q.1 q.2) P.out (P.old q.1) (P.leaf q.1) f
    (tensorWeight false bc q.2 y) (tensorWeight true ac q.1 x)

def outTerm (w : ℕ) (O : DiskForm) (factor : ℤ) (q : ℕ × ℤ) : Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask.Term :=
  ⟨Parity.full w,O.dotted q.1,-(factor*q.2)⟩

def row (w : ℕ) (P : Blocks) (ac bc f x y : ℕ) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  let source := ts.filterMap (fun (i,k,z) => if i = x then some (k,z) else none)
  let outs := source.map (outTerm w P.out (2^(ac+bc)))
  let ps := (List.range (2^ac)).flatMap fun u => (List.range (2^bc)).map (Prod.mk u)
  P.out.support == Parity.full w &&
    match ps.mapM (inTerm w P ac bc f x y) with
    | none => false
    | some ins => balanced (Parity.full w) 0 (outs++ins)

/-- Use the single-character equality for a unit row without closed circles. -/
def quick (w : ℕ) (P : Blocks) (ac bc f x y : ℕ) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  if ac = 0 ∧ bc = 0 ∧ x = 0 then
    match ts with
    | [(0,_,1)] => SingletonPhase.quick w P ac bc f x y ts
    | _ => row w P ac bc f x y ts
  else row w P ac bc f x y ts

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedPhase
