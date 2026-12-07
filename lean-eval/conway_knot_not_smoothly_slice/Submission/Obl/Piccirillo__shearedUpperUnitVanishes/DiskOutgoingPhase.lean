-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskOutgoingPhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskIncomingPhase

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.OneOutput

open DiskValue JointPhase ProductPhase

/-- Select a bit from either of two columns, independently at every exterior coloring. -/
def select (m yes no : ℕ) := (m &&& yes) ^^^ (no ^^^ (m &&& no))

def blend (m : ℕ) (p q : Profile) : Profile :=
  ⟨p.total,select m q.black.1 p.black.1,select m q.black.2 p.black.2⟩

def base (P : Blocks) (u : ℕ) := (P.old u).powers.add (P.leaf u).powers

def dots (P : Blocks) (u f : ℕ) := (P.old u).dotted f ^^^ (P.leaf u).dotted 0

/-- One output label contributes the free color itself to the sign. The
other label has the same two powers and no extra sign. -/
def check (w : ℕ) (P : Blocks) (f g k : ℕ) : Bool :=
  let m := P.same 1 0
  let p := base P 0
  let q := base P 1
  let v := OneInput.augmented (blend m p q) m
  let phase := select m (dots P 1 f) (dots P 0 f)
  let pos := P.out.dotted k
  ((((P.out.support &&& (P.old 0).support) &&& (P.leaf 0).support) &&& (P.old 1).support)
    &&& (P.leaf 1).support) == Parity.full w &&
    P.same 0 0 == (Parity.full w ^^^ m) &&
    p.total == q.total && v.total == P.out.powers.total+2 &&
    v.black.1 == P.out.powers.black.1 && (phase ^^^ v.black.2) == (pos ^^^ P.out.powers.black.2) &&
    P.out.dotted g == (pos ^^^ m)

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.OneOutput

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.OneOutput

open DiskValue JointPhase ProductPhase

theorem select_at (m yes no d : ℕ) :
    (select m yes no).testBit d = if m.testBit d then yes.testBit d else no.testBit d := by
  cases h : m.testBit d <;> simp [select,Nat.testBit_xor,Nat.testBit_and,h]

theorem blend_at {m d : ℕ} {v : Weight} {p q : Profile} (degree : p.total = q.total)
    (T : Tracks (if m.testBit d then q else p) d v) : Tracks (blend m p q) d v := by
  cases h : m.testBit d <;> simp [h] at T
  · exact ⟨T.total,by simpa [blend,reads,select_at,h] using T.bits⟩
  · exact ⟨degree.trans T.total,by simpa [blend,reads,select_at,h] using T.bits⟩

private theorem tensor_dual (c label : Bool) :
    (tensorFactor true c label).coeff = if label then 1 else sign c := by
  cases c <;> cases label <;> decide

private theorem chosen_read {w d f g k : ℕ} {P : Blocks} {s a b : Signature}
    (hd : d < 2^w) (O : P.out.Reads d s) (label : Bool)
    (A : (P.old ((P.same 1 0).testBit d).toNat).Reads d a)
    (B : (P.leaf ((P.same 1 0).testBit d).toNat).Reads d b)
    (ok : check w P f g k = true) :
    ((s.atDots (if label then k else g)).scaleBy 2).coefficients =
      ((tensorFactor true ((P.same 1 0).testBit d) label).mul
        ((a.atDots f).mul (b.atDots 0))).coefficients := by
  let m := P.same 1 0
  let c := m.testBit d
  let v := OneInput.augmented (blend m (base P 0) (base P 1)) m
  let H := (tensorFactor true c label).mul ((a.atDots f).mul (b.atDots 0))
  change _ = H.coefficients
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at ok
  obtain ⟨full,_,deg,surplus,parity,phase,exch⟩ := ok
  have ports := congrArg (fun n : ℕ => n.testBit d) full
  simp only [Nat.testBit_and,show (Parity.full w).testBit d = true by simp [Parity.full,hd],
    Bool.and_eq_true,and_assoc] at ports
  obtain ⟨ho,ha₀,hb₀,ha₁,hb₁⟩ := ports
  have ha : (P.old c.toNat).support.testBit d = true := by cases e : c <;> simp_all
  have hb : (P.leaf c.toNat).support.testBit d = true := by cases e : c <;> simp_all
  have A' : (P.old c.toNat).Reads d a := A
  have B' : (P.leaf c.toNat).Reads d b := B
  have so := O.supported ho
  have sa := A.supported ha
  have sb := B.supported hb
  have sa' : Tracks (P.old c.toNat).powers d (a.atDots f) := ⟨sa.total,sa.black⟩
  have sb' : Tracks (P.leaf c.toNat).powers d (b.atDots 0) := ⟨sb.total,sb.black⟩
  have choice : base P c.toNat = (if m.testBit d then base P 1 else base P 0) := by
    change _ = if c then _ else _
    cases c <;> rfl
  have pair : Tracks (base P c.toNat) d ((a.atDots f).mul (b.atDots 0)) := sa'.mul sb'
  rw [choice] at pair
  have merged := blend_at deg pair
  have T : Tracks v d H := OneInput.aug_tracks merged true _
  apply OneInput.scaled so.coefficient (T.total.symm.trans (surplus.trans (congrArg (·+2) so.total)))
    (so.black.1.symm.trans ((congrArg (fun n : ℕ => n.testBit d) parity.symm).trans T.bits.1))
  have E := congrArg (fun n : ℕ => sign (n.testBit d)) phase
  have choiceDots : (select m (dots P 1 f) (dots P 0 f)).testBit d = (dots P c.toNat f).testBit d := by
    rw [select_at]
    change (if c then _ else _) = _
    cases c <;> rfl
  change sign (((select m (dots P 1 f) (dots P 0 f)) ^^^ v.black.2).testBit d) = _ at E
  simp only [Nat.testBit_xor,choiceDots] at E
  simp only [dots,Nat.testBit_xor,sign_xor,A'.dotted ha,B'.dotted hb,T.bits.2,
    O.dotted ho,so.black.2] at E
  have swap := congrArg (fun n : ℕ => sign (n.testBit d)) exch
  change sign ((P.out.dotted g).testBit d) = sign (((P.out.dotted k) ^^^ m).testBit d) at swap
  simp only [Nat.testBit_xor,sign_xor,O.dotted ho] at swap
  change signsAt g s.signs = signsAt k s.signs * sign c at swap
  change _ * sign (high H.black) = _
  simp only [show H.coeff = (if label then 1 else sign c)*(signsAt f a.signs*signsAt 0 b.signs) by
    simp [H,Weight.mul,Signature.atDots,tensor_dual,sa.coefficient,sb.coefficient]]
  cases label <;> simp only [ite_true,Bool.false_eq_true,ite_false,one_mul]
  · rw [swap,show sign c*(signsAt f a.signs*signsAt 0 b.signs)*sign (high H.black) =
        (signsAt f a.signs*signsAt 0 b.signs*sign (high H.black))*sign c by ring,E]
    ring
  · exact E

private theorem units (a b l : Weight) :
    ((Weight.unit.mul a).mul b).mul l = l.mul (a.mul b) := by
  cases a; cases b; cases l
  simp [Weight.mul,Weight.unit,mul_comm,add_comm]

theorem color {w d : ℕ} {P : Blocks} {l : Layout} {a b r s : ℕ} {A B : Joint.Side}
    {φ : Color l.outerPorts.length} (hd : d < 2^w) (R : P.Reads d l a b r s A B φ)
    (ca : A.count = 1) (cb : B.count = 0) (f g k y : ℕ) (tag : Bool) (ok : check w P f g k = true) :
    Joint.colorCheck l a b r s f tag.toNat y A B [(0,g,1),(1,k,1)] φ = true := by
  have tests := ok
  simp only [check,Bool.and_eq_true,beq_iff_eq,and_assoc] at tests
  have comp := congrArg (fun k : ℕ => k.testBit d) tests.2.1
  let c := (P.same 1 0).testBit d
  have h0 : (P.same 0 0).testBit d = !c := by
    simpa [c,Nat.testBit_xor,Parity.full,hd] using comp
  have chosen : (P.same c.toNat 0).testBit d = true := by
    cases e : c with
    | false => simpa [e] using h0
    | true => exact e
  have eq := chosen_read hd R.out tag (R.old c.toNat 0 chosen) (R.leaf c.toNat 0 chosen) ok
  let O := signature φ A.matching B.matching
  change ((O.atDots (if tag then k else g)).scaleBy 2).coefficients =
    ((tensorFactor true c tag).mul (((signature (n := l.oldSize) (fun i => A.color φ c.toNat i.val) a b).atDots f).mul
      ((signature (n := l.size-l.oldSize) (fun i => A.color φ c.toNat (l.oldSize+i.val)) r s).atDots 0))).coefficients at eq
  rw [signature_at (n := l.oldSize) (fun i => A.color φ c.toNat i.val) a b f,
    signature_at (n := l.size-l.oldSize) (fun i => A.color φ c.toNat (l.oldSize+i.val)) r s 0] at eq
  have out : Joint.outputWeight φ A B tag.toNat [(0,g,1),(1,k,1)] =
      (O.atDots (if tag then k else g)).scaleBy 2 := by
    cases tag <;> simp [Joint.outputWeight_eq,ca,cb,O,Weight.scaleBy,Signature.combine,Signature.atDots]
  apply decide_eq_true
  rw [out]
  have two : List.range (2^1) = [0,1] := by decide
  have bit : tag.toNat.testBit 0 = tag := by cases tag <;> rfl
  have tf0 : tensorWeight true 1 0 tag.toNat = tensorFactor true false tag :=
    (OneInput.tensor_one true false _).trans (congrArg (tensorFactor true false) bit)
  have tf1 : tensorWeight true 1 1 tag.toNat = tensorFactor true true tag :=
    (OneInput.tensor_one true true _).trans (congrArg (tensorFactor true true) bit)
  have tu : tensorWeight false 0 0 y = Weight.unit := rfl
  simp only [ca,cb,pow_zero,List.range_one,two,List.flatMap_cons,List.flatMap_nil,
    List.map_cons,List.map_nil,List.append_nil,List.cons_append,List.nil_append,Coefficients.total,
    List.foldr_cons,List.foldr_nil,OneInput.right_zero,Joint.summand,← R.same 0 0,← R.same 1 0,h0,tf0,tf1,tu,units]
  change _ = ((if !c then _ else Weight.zero).coefficients).add ((if c then _ else Weight.zero).coefficients)
  have z : Weight.zero.coefficients = {} := rfl
  cases e : c <;> simpa only [e,Bool.toNat_false,Bool.toNat_true,Bool.not_false,Bool.not_true,ite_true,
    Bool.false_eq_true,ite_false,z,OneInput.left_zero,OneInput.right_zero] using eq

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.OneOutput
