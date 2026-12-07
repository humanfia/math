-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskTwoDotsPhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskOutgoingPhase

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.TwoDots

open DiskValue JointPhase ProductPhase

/-- The sum of two ordinary dot characters is twice the first character
on their equality mask and zero on its complement. -/
def check (w : ℕ) (P : Blocks) (f g k : ℕ) : Bool :=
  let m := P.same 0 0
  let z := OneOutput.base P 0
  let phase := OneOutput.dots P 0 f ^^^ z.black.2
  let dst := P.out.dotted g ^^^ P.out.powers.black.2
  ((P.out.support &&& (P.old 0).support) &&& (P.leaf 0).support) == Parity.full w &&
    m == (Parity.full w ^^^ (P.out.dotted g ^^^ P.out.dotted k)) &&
    z.total == P.out.powers.total+2 && (m &&& (z.black.1 ^^^ P.out.powers.black.1)) == 0 &&
    (m &&& (phase ^^^ dst)) == 0

private theorem add_one (a b : Weight) :
    ((Weight.unit.mul a).mul b).mul Weight.unit = a.mul b := by
  cases a; cases b; simp [Weight.unit,Weight.mul]

private theorem sum_one (z : Coefficients) : Coefficients.total [z] = z := by
  cases z; simp [Coefficients.total,Coefficients.add]

private theorem mask_agrees {m x y d : ℕ} (hm : m.testBit d = true)
    (h : (m &&& (x ^^^ y)) = 0) : x.testBit d = y.testBit d := by
  have eq := congrArg (fun k : ℕ => k.testBit d) h
  simp only [Nat.testBit_and,hm,Bool.true_and,Nat.testBit_xor,Nat.zero_testBit] at eq
  cases hx : x.testBit d <;> cases hy : y.testBit d <;> simp_all

theorem color {w d : ℕ} {P : Blocks} {l : Layout} {a b r s : ℕ} {A B : Joint.Side}
    {φ : Color l.outerPorts.length} (hd : d < 2^w) (R : P.Reads d l a b r s A B φ)
    (ca : A.count = 0) (cb : B.count = 0) (f g k y : ℕ) (ok : check w P f g k = true) :
    Joint.colorCheck l a b r s f 0 y A B [(0,g,1),(0,k,1)] φ = true := by
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨ports,support,deg,parity,phase⟩ := ok
  let S := signature φ A.matching B.matching
  let m := P.same 0 0
  have full : (Parity.full w).testBit d = true := by simp [Parity.full,hd]
  have bits := congrArg (fun n : ℕ => n.testBit d) ports
  simp only [Nat.testBit_and,full,Bool.and_eq_true,and_assoc] at bits
  obtain ⟨ho,ha,hb⟩ := bits
  have O := R.out.supported ho
  have supp := congrArg (fun n : ℕ => n.testBit d) support
  change m.testBit d = _ at supp
  simp only [Nat.testBit_xor,full,Bool.true_xor] at supp
  have sg := R.out.dotted ho g
  have sk := R.out.dotted ho k
  change _ = signsAt g S.signs at sg
  change _ = signsAt k S.signs at sk
  have dots : signsAt g S.signs + signsAt k S.signs = if m.testBit d then 2*signsAt g S.signs else 0 := by
    rw [← sg,← sk,supp]
    cases (P.out.dotted g).testBit d <;> cases (P.out.dotted k).testBit d <;> decide
  let out := Joint.outputWeight φ A B 0 [(0,g,1),(0,k,1)]
  have coeff : out.coeff = (signsAt g S.signs + signsAt k S.signs)*S.base.coeff := by
    simp [out,Joint.outputWeight_eq,ca,cb,S,Signature.combine,Weight.scaleBy]
  apply decide_eq_true
  simp only [ca,cb,pow_zero,List.range_one,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,List.append_nil,sum_one,Joint.summand,← R.same 0 0]
  cases hm : m.testBit d with
  | false =>
    have z : out.coeff = 0 := by simp [coeff,dots,hm]
    exact SignedPhase.coeff_zero z
  | true =>
    have eu : (P.same 0 0).testBit d = true := hm
    let u := signature (n := l.oldSize) (fun i => A.color φ 0 i.val) a b
    let v := signature (n := l.size-l.oldSize) (fun i => A.color φ 0 (l.oldSize+i.val)) r s
    let H := (u.atDots f).mul (v.atDots 0)
    have U := (R.old 0 0 eu).supported ha
    have V := (R.leaf 0 0 eu).supported hb
    have ut : Tracks (P.old 0).powers d (u.atDots f) := ⟨U.total,U.black⟩
    have vt : Tracks (P.leaf 0).powers d (v.atDots 0) := ⟨V.total,V.black⟩
    have T : Tracks (OneOutput.base P 0) d H := ut.mul vt
    have bp := mask_agrees eu parity
    have ep := mask_agrees eu phase
    have eq : (S.atDots g).scaleBy 2 = out := by
      have e : 2*(signsAt g S.signs*S.base.coeff) = out.coeff := by
        simp [coeff,dots,hm,mul_assoc]
      exact congrArg (fun z => Weight.mk z S.base.white S.base.black) e
    have signH : H.coeff * sign (high H.black) = signsAt g S.signs * sign (high S.base.black) := by
      have e := congrArg sign ep
      simp only [Nat.testBit_xor,sign_xor,T.bits.2,O.black.2,R.out.dotted ho] at e
      change (signsAt f u.signs*u.base.coeff)*(signsAt 0 v.signs*v.base.coeff)*sign (high H.black) = _
      rw [show u.base.coeff = 1 from U.coefficient,show v.base.coeff = 1 from V.coefficient]
      simpa only [OneOutput.dots,Nat.testBit_xor,sign_xor,(R.old 0 0 eu).dotted ha,(R.leaf 0 0 eu).dotted hb,
        mul_one,u,v,S] using e
    have result := OneInput.scaled (s := S) O.coefficient (T.total.symm.trans (deg.trans (congrArg (·+2) O.total)))
      (O.black.1.symm.trans (bp.symm.trans T.bits.1)) signH
    simp only [ite_true]
    change out.coefficients = _
    rw [← eq]
    have unitA : tensorWeight true 0 0 0 = Weight.unit := rfl
    have unitB : tensorWeight false 0 0 y = Weight.unit := rfl
    rw [unitA,unitB,add_one]
    simpa only [H,u,v,signature_at] using result

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.TwoDots
