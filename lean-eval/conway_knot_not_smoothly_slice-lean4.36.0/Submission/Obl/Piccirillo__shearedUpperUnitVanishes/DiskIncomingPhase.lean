-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskIncomingPhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSignedPhaseLaws

/-! When only the incoming side closes a circle, its color is determined
by the exterior. It can be read as one additional bit column in the two
original disk profiles. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.OneInput

open DiskValue JointPhase ProductPhase

def augmented (p : Profile) (chosen : ℕ) : Profile :=
  ⟨p.total+1,(p.black.1 ^^^ chosen,p.black.2 ^^^ (p.black.1 &&& chosen))⟩

def check (w : ℕ) (P : Blocks) (f g y : ℕ) : Bool :=
  let m := P.same 0 1
  let a := P.old 0
  let b := P.leaf 0
  let v := augmented (a.powers.add b.powers) m
  let n := (a.dotted f ^^^ b.dotted 0) ^^^ (if y.testBit 0 then m else 0)
  ((P.out.support &&& a.support) &&& b.support) == Parity.full w &&
    P.same 0 0 == (Parity.full w ^^^ m) &&
    v.total == P.out.powers.total+2 && v.black.1 == P.out.powers.black.1 &&
    (n ^^^ v.black.2) == (P.out.dotted g ^^^ P.out.powers.black.2)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.OneInput

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.OneInput

open DiskValue JointPhase ProductPhase

theorem aug_tracks {p : Profile} {m d : ℕ} {v : Weight} (h : Tracks p d v) (dual label : Bool) :
    Tracks (augmented p m) d ((tensorFactor dual (m.testBit d) label).mul v) := by
  have T := h.total
  have B := h.bits
  constructor
  · cases em : m.testBit d <;> simp [augmented,tensorFactor,Weight.mul,T] <;> omega
  · have ⟨lo,hi⟩ := add_bits v.black (m.testBit d).toNat
    obtain ⟨h₁,h₂⟩ := B
    cases em : m.testBit d <;> simp [augmented,reads,Nat.testBit_xor,Nat.testBit_and,h₁,h₂,
      tensorFactor,Weight.mul,em,low,high,Nat.add_comm 1] at lo hi ⊢
    simp_all [Bool.xor_comm]

theorem tensor_one (dual c : Bool) (y : ℕ) :
    tensorWeight dual 1 c.toNat y = tensorFactor dual c (y.testBit 0) := by
  cases c <;> simp [tensorWeight,List.range_one,tensorFactor,Weight.mul,Weight.unit]

private theorem pure (c : Bool) (label : Bool) :
    (tensorFactor false c label).coeff = sign (label && c) := by
  cases c <;> cases label <;> decide

private theorem add_assoc_weight (x a b : Weight) :
    ((x.mul a).mul b).mul Weight.unit = x.mul (a.mul b) := by
  cases x; cases a; cases b; simp [Weight.mul,Weight.unit,mul_assoc,add_assoc]

theorem scaled {s : Signature} {H : Weight} {G : ℕ}
    (one : s.base.coeff = 1) (deg : H.white+H.black = s.base.white+s.base.black+2)
    (parity : low s.base.black = low H.black)
    (phase : H.coeff*sign (high H.black) = signsAt G s.signs*sign (high s.base.black)) :
    ((s.atDots G).scaleBy 2).coefficients = H.coefficients := by
  have z : signsAt G s.signs = sign (xor (high H.black) (high s.base.black))*H.coeff := by
    rw [sign_xor]
    calc
      _ = signsAt G s.signs*(sign (high s.base.black)*sign (high s.base.black)) := by rw [sign_sq,mul_one]
      _ = (signsAt G s.signs*sign (high s.base.black))*sign (high s.base.black) := by ring
      _ = _ := by rw [← phase]; ring
  have E : ((s.atDots G).scaleBy 2).reduce = H.reduce := by
    apply reduce_eq _ _ 1
    · exact deg
    · exact parity
    · simp [Weight.scaleBy,Signature.atDots,one,z,mul_assoc]
  unfold Weight.coefficients
  rw [E]

private theorem pointed {w d f g y : ℕ} {P : Blocks} {s a b : Signature}
    (hd : d < 2^w) (O : P.out.Reads d s) (A : (P.old 0).Reads d a) (B : (P.leaf 0).Reads d b)
    (ok : check w P f g y = true) :
    ((s.atDots g).scaleBy 2).coefficients =
      ((tensorFactor false ((P.same 0 1).testBit d) (y.testBit 0)).mul
        ((a.atDots f).mul (b.atDots 0))).coefficients := by
  let m := P.same 0 1
  let base := (P.old 0).powers.add (P.leaf 0).powers
  let V := augmented base m
  let c := m.testBit d
  let l := tensorFactor false c (y.testBit 0)
  let H := l.mul ((a.atDots f).mul (b.atDots 0))
  change ((s.atDots g).scaleBy 2).coefficients = H.coefficients
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨full,_,total,parity,phase⟩ := ok
  have bits := congrArg (fun k : ℕ => k.testBit d) full
  simp only [Nat.testBit_and,show (Parity.full w).testBit d = true by simp [Parity.full,hd],
    Bool.and_eq_true,and_assoc] at bits
  obtain ⟨ho,ha,hb⟩ := bits
  have so := O.supported ho
  have sa := A.supported ha
  have sb := B.supported hb
  have sa' : Tracks (P.old 0).powers d (a.atDots f) := ⟨sa.total,sa.black⟩
  have sb' : Tracks (P.leaf 0).powers d (b.atDots 0) := ⟨sb.total,sb.black⟩
  have ht : Tracks V d H := aug_tracks (sa'.mul sb') false _
  have hp : low s.base.black = low H.black :=
    so.black.1.symm.trans ((congrArg (fun k : ℕ => k.testBit d) parity.symm).trans ht.bits.1)
  have E := congrArg (fun k : ℕ => sign (k.testBit d)) phase
  change sign (((((P.old 0).dotted f ^^^ (P.leaf 0).dotted 0) ^^^ (if y.testBit 0 then m else 0)) ^^^ V.black.2).testBit d) = _ at E
  have lab : (if y.testBit 0 then m else 0).testBit d = (y.testBit 0 && c) := by
    cases ey : y.testBit 0 <;> simp [c]
  simp only [Nat.testBit_xor,sign_xor,lab,ht.bits.2,so.black.2,A.dotted ha,B.dotted hb,O.dotted ho] at E
  have Hcoeff : H.coeff = sign (y.testBit 0 && c) * (signsAt f a.signs * signsAt 0 b.signs) := by
    simp [H,l,Weight.mul,Signature.atDots,pure,sa.coefficient,sb.coefficient]
  apply scaled so.coefficient (ht.total.symm.trans (total.trans (congrArg (·+2) so.total))) hp
  rw [Hcoeff]
  linear_combination E

theorem left_zero (z : Coefficients) : ({} : Coefficients).add z = z := by
  cases z; simp [Coefficients.add]

theorem right_zero (z : Coefficients) : z.add {} = z := by
  cases z; simp [Coefficients.add]

theorem color {w d : ℕ} {P : Blocks} {l : Layout} {a b r s : ℕ} {A B : Joint.Side}
    {φ : Color l.outerPorts.length} (hd : d < 2^w) (R : P.Reads d l a b r s A B φ)
    (ca : A.count = 0) (cb : B.count = 1) (f g y : ℕ) (ok : check w P f g y = true) :
    Joint.colorCheck l a b r s f 0 y A B [(0,g,1)] φ = true := by
  have checks := ok
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at checks
  have comp := congrArg (fun k : ℕ => k.testBit d) checks.2.1
  let c := (P.same 0 1).testBit d
  have h0 : (P.same 0 0).testBit d = !c := by
    simpa [c,Nat.testBit_xor,Parity.full,hd] using comp
  have chosen : (P.same 0 c.toNat).testBit d = true := by
    cases e : c with
    | false => simpa [e] using h0
    | true => exact e
  have eq := pointed hd R.out (R.old 0 c.toNat chosen) (R.leaf 0 c.toNat chosen) ok
  rw [signature_at (n := l.oldSize) (fun i => A.color φ 0 i.val) a b f,
    signature_at (n := l.size-l.oldSize) (fun i => A.color φ 0 (l.oldSize+i.val)) r s 0] at eq
  let O := signature φ A.matching B.matching
  have out : Joint.outputWeight φ A B 0 [(0,g,1)] = (O.atDots g).scaleBy 2 := by
    simp [Joint.outputWeight_eq,ca,cb,O,Weight.scaleBy,Signature.combine,Signature.atDots]
  apply decide_eq_true
  rw [out]
  have two : List.range (2^1) = [0,1] := by decide
  have tf0 := tensor_one false false y
  have tf1 := tensor_one false true y
  change tensorWeight false 1 0 y = _ at tf0
  change tensorWeight false 1 1 y = _ at tf1
  have tu : tensorWeight true 0 0 0 = Weight.unit := rfl
  simp only [ca,cb,pow_zero,List.range_one,two,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,List.append_nil,Coefficients.total,List.foldr_cons,List.foldr_nil,right_zero,
    Joint.summand,← R.same 0 0,← R.same 0 1,h0,tf0,tf1,tu,add_assoc_weight]
  change ((O.atDots g).scaleBy 2).coefficients = ((if (!c) then _ else Weight.zero).coefficients).add
    ((if c then _ else Weight.zero).coefficients)
  change ((O.atDots g).scaleBy 2).coefficients = ((tensorFactor false c (y.testBit 0)).mul _).coefficients at eq
  have z : Weight.zero.coefficients = {} := rfl
  cases e : c <;> simpa only [e,Bool.not_false,Bool.not_true,ite_true,Bool.false_eq_true,ite_false,z,left_zero,right_zero] using eq

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.OneInput
