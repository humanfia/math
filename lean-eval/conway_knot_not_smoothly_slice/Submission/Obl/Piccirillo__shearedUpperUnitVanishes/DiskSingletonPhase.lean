-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSingletonPhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointPhaseLaws

/-! When neither side closes a circle, a singleton ordinary coefficient is
one signed monomial. Its degree, black parity, and total sign determine all
four reduced Lee coefficients at once. -/
namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SingletonPhase

open DiskValue Vectors JointPhase ProductPhase

def equal (out old leaf : DiskForm) (f g : ℕ) : Bool :=
  let input := old.powers.add leaf.powers
  input.total == out.powers.total && input.black.1 == out.powers.black.1 &&
    ((old.dotted f ^^^ leaf.dotted 0) ^^^ input.black.2) == (out.dotted g ^^^ out.powers.black.2)

private theorem equal_at {d f g : ℕ} {out old leaf : DiskForm} {s u v : Signature}
    (ho : out.Reads d s) (hu : old.Reads d u) (hv : leaf.Reads d v)
    (oo : out.support.testBit d = true) (ou : old.support.testBit d = true)
    (ov : leaf.support.testBit d = true) (ok : equal out old leaf f g = true) :
    (s.atDots g).coefficients = ((u.atDots f).mul (v.atDots 0)).coefficients := by
  simp only [equal,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨power,parity,phase⟩ := ok
  have O := ho.supported oo
  have U := hu.supported ou
  have V := hv.supported ov
  have I := U.add V
  have total : s.base.white+s.base.black = (u.base.mul v.base).white+(u.base.mul v.base).black :=
    O.total.symm.trans (power.symm.trans I.total)
  have odd : low s.base.black = low (u.base.mul v.base).black :=
    O.black.1.symm.trans ((congrArg (fun m : ℕ => m.testBit d) parity.symm).trans I.black.1)
  have z : (s.atDots g).coeff * sign (high s.base.black) =
      ((u.atDots f).mul (v.atDots 0)).coeff * sign (high (u.base.mul v.base).black) := by
    have bits := congrArg (fun k : ℕ => sign (k.testBit d)) phase.symm
    simp only [Nat.testBit_xor,sign_xor] at bits
    simp only [Signature.atDots,Weight.mul,O.coefficient,U.coefficient,V.coefficient,mul_one]
    have ib : (old.powers.add leaf.powers).black.2.testBit d = high (u.base.black+v.base.black) := I.black.2
    rw [← ho.dotted oo g,← hu.dotted ou f,← hv.dotted ov 0,← O.black.2,← ib]
    exact bits
  rw [normalized,normalized]
  change component (s.base.white+s.base.black) (low s.base.black) _ =
    component ((u.base.mul v.base).white+(u.base.mul v.base).black) (low (u.base.mul v.base).black) _
  rw [total,odd]
  exact congrArg (component _ _) z

def check (w : ℕ) (P : Blocks) (f g : ℕ) : Bool :=
  let mask := ((P.same 0 0 &&& P.out.support) &&& (P.old 0).support) &&& (P.leaf 0).support
  mask == Parity.full w && equal P.out (P.old 0) (P.leaf 0) f g

private theorem unit_mul (a : Weight) : Weight.unit.mul a = a := by cases a; simp [Weight.unit,Weight.mul]

private theorem mul_unit (a : Weight) : a.mul Weight.unit = a := by cases a; simp [Weight.unit,Weight.mul]

private theorem total_one (c : Coefficients) : Coefficients.total [c] = c := by
  cases c; simp [Coefficients.total,Coefficients.add]

private theorem color {w d : ℕ} (hd : d < 2^w) {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (R : P.Reads d l a b r s A B φ)
    (ca : A.count = 0) (cb : B.count = 0) (f g y : ℕ) (ok : check w P f g = true) :
    Joint.colorCheck l a b r s f 0 y A B [(0,g,1)] φ = true := by
  obtain ⟨full,test⟩ := Bool.and_eq_true_iff.mp ok
  have bit := congrArg (fun k : ℕ => k.testBit d) (beq_iff_eq.mp full)
  have fw : (Parity.full w).testBit d = true := by simp [Parity.full,hd]
  simp only [Nat.testBit_and,fw,Bool.and_eq_true,and_assoc] at bit
  obtain ⟨common,oo,ou,ov⟩ := bit
  have eq := equal_at R.out (R.old 0 0 common) (R.leaf 0 0 common) oo ou ov test
  have sews := (R.same 0 0).symm.trans common
  let O := signature φ A.matching B.matching
  have out : Joint.outputWeight φ A B 0 [(0,g,1)] = O.atDots g := by
    simp [Joint.outputWeight_eq,ca,cb,Signature.combine,Signature.atDots,Weight.scaleBy,O]
  rw [signature_at (n := l.oldSize) (fun i => A.color φ 0 i.val) a b f,
    signature_at (n := l.size-l.oldSize) (fun i => A.color φ 0 (l.oldSize+i.val)) r s 0] at eq
  apply decide_eq_true
  simp only [ca,cb,pow_zero,List.range_one,List.flatMap_cons,List.flatMap_nil,List.map_cons,
    List.map_nil,List.append_nil,total_one,out]
  simpa only [Joint.summand,sews,ite_true,ca,cb,tensorWeight,List.range_zero,List.map_nil,
    List.foldr_nil,unit_mul,mul_unit] using eq

def quick (w : ℕ) (P : Blocks) (ac bc f x y : ℕ) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  if ac = 0 ∧ bc = 0 ∧ x = 0 then
    match ts with
    | [(0,g,1)] => check w P f g
    | _ => rowCheck w P ac bc f x y ts
  else rowCheck w P ac bc f x y ts

theorem quick_sound {w d : ℕ} (hd : d < 2^w) {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (R : P.Reads d l a b r s A B φ)
    (f x y : ℕ) (ts : List (ℕ × ℕ × ℤ)) (ok : quick w P A.count B.count f x y ts = true) :
    Joint.colorCheck l a b r s f x y A B ts φ = true := by
  unfold quick at ok
  split at ok
  · rename_i h
    obtain ⟨ca,cb,rfl⟩ := h
    split at ok
    · exact color hd R ca cb _ _ _ ok
    · exact rowCheck_sound hd R _ _ _ _ ok
  · exact rowCheck_sound hd R _ _ _ _ ok

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SingletonPhase
