-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskCirclePhase.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSignedPhaseLaws

/- Adapted from this LOT tree, o103/x0220 at 1bc2dfed,
Assembly/Companion/Rank/CirclePhase.lean and SinglePhase.lean. -/

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.CirclePhase

open DiskValue JointPhase ProductPhase Vectors

private theorem undotted (labels : List ℕ) : signsAt 0 labels = 1 := by
  induction labels with
  | nil => rfl
  | cons i labels ih => simp [signsAt,ih]

private def dottedMask (D : DiskForm) (k : ℕ) : ℕ := if k = 0 then 0 else D.dotted k

private theorem read_mask {D : DiskForm} {d : ℕ} {s : Signature} (h : D.Reads d s)
    (supp : D.support.testBit d = true) (k : ℕ) :
    sign ((dottedMask D k).testBit d) = signsAt k s.signs := by
  by_cases hk : k = 0
  · simp [dottedMask,hk,sign,undotted]
  · simpa [dottedMask,hk] using h.dotted supp k

private def scale (z : ℤ) (v : Coefficients) : Coefficients :=
  ⟨z*v.unit,z*v.white,z*v.black,z*v.both⟩

private theorem scale_comp (r s : ℤ) (v : Coefficients) : scale r (scale s v) = scale (r*s) v := by
  cases v
  simp [scale,mul_assoc]

private theorem component_scale (k : ℕ) (b : Bool) (z r : ℤ) :
    component k b (r*z) = scale r (component k b z) := by
  unfold component
  cases b <;> cases low k <;> simp [channel,scale,mul_assoc]

private theorem physical_scale (v : Weight) (n : ℤ) :
    (v.scaleBy n).coefficients = scale n v.coefficients := by
  rw [normalized,normalized,← component_scale]
  simp [Weight.scaleBy,mul_assoc]

private theorem shift_white (v : Weight) :
    ({v with white := v.white+2} : Weight).coefficients = scale 2 v.coefficients := by
  by_cases hz : v.coeff = 0
  · simp [Weight.coefficients,Weight.reduce,hz,Weight.zero,scale]
  · have hm : (v.white+2)%2 = v.white%2 := by omega
    have hd : (v.white+2)/2 = v.white/2+1 := by omega
    by_cases hw : v.white%2=0 <;> by_cases hb : v.black%2=0 <;>
      simp [Weight.coefficients,Weight.reduce,hz,hw,hb,hm,hd,pow_succ,scale] <;> ring

private theorem shift_black (v : Weight) :
    ({v with black := v.black+2} : Weight).coefficients = scale (-2) v.coefficients := by
  by_cases hz : v.coeff = 0
  · simp [Weight.coefficients,Weight.reduce,hz,Weight.zero,scale]
  · have hm : (v.black+2)%2 = v.black%2 := by omega
    have hd : (v.black+2)/2 = v.black/2+1 := by omega
    by_cases hw : v.white%2=0 <;> by_cases hb : v.black%2=0 <;>
      simp [Weight.coefficients,Weight.reduce,hz,hw,hb,hm,hd,pow_succ,scale] <;> ring

private theorem tensor_pair (x y c : Bool) (U V : Weight) :
    ((((tensorFactor false c y).mul U).mul V).mul (tensorFactor true c x)).coefficients =
      scale (if c then 2*sign (xor x y) else 2) (U.mul V).coefficients := by
  cases c with
  | false =>
    have h : (((tensorFactor false false y).mul U).mul V).mul (tensorFactor true false x) =
        ({U.mul V with white := (U.mul V).white+2} : Weight) := by
      cases U; cases V; simp [tensorFactor,Weight.mul]; omega
    rw [h,shift_white]
    rfl
  | true =>
    have h : (((tensorFactor false true y).mul U).mul V).mul (tensorFactor true true x) =
        ({U.mul V with black := (U.mul V).black+2} : Weight).scaleBy (-sign (xor x y)) := by
      cases U; cases V; cases x <;> cases y <;>
        simp [tensorFactor,Weight.mul,Weight.scaleBy,sign] <;> omega
    rw [h,physical_scale,shift_black,scale_comp]
    congr 1
    simp
    ring

/-- The two disk weights differ from the outgoing weight by exactly the
specified character on the one internal circle. -/
def axis (w : ℕ) (O I L : DiskForm) (f g : ℕ) (flip : Bool) : Bool :=
  let R := I.powers.add L.powers
  decide (I.support = Parity.full w ∧ L.support = Parity.full w ∧
    O.powers.total = R.total ∧ O.powers.black.1 = R.black.1 ∧
    (dottedMask I f ^^^ R.black.2) =
      ((dottedMask O g ^^^ O.powers.black.2) ^^^ (if flip then Parity.full w else 0)))

def masks (w : ℕ) (P : Blocks) (f g k y : ℕ) : Bool :=
  decide (P.out.support = Parity.full w ∧ P.same 0 0 = Parity.full w ∧
    P.same 0 1 = 0 ∧ P.same 1 0 = 0 ∧ P.same 1 1 = Parity.full w) &&
    axis w P.out (P.old 0) (P.leaf 0) f g false &&
    axis w P.out (P.old 1) (P.leaf 1) f g (xor (k.testBit 0) (y.testBit 0))

private theorem relative {O I L : DiskForm} {o a b : Signature}
    {w d f g : ℕ} {flip : Bool} (hd : d < 2^w)
    (Oread : O.Reads d o) (Iread : I.Reads d a) (Lread : L.Reads d b)
    (so : O.support.testBit d = true) (ok : axis w O I L f g flip = true) :
    ((a.atDots f).mul (b.atDots 0)).coefficients = scale (sign flip) (o.atDots g).coefficients := by
  obtain ⟨fi,fl,ht,hb,hs⟩ := of_decide_eq_true ok
  have full : (Parity.full w).testBit d = true := by simp [Parity.full,hd]
  have si : I.support.testBit d = true := fi ▸ full
  have sl : L.support.testBit d = true := fl ▸ full
  have U := Oread.supported so
  have A := Iread.supported si
  have B := Lread.supported sl
  have C := A.add B
  have t : o.base.white+o.base.black = (a.base.mul b.base).white+(a.base.mul b.base).black :=
    U.total.symm.trans (ht.trans C.total)
  have p : low o.base.black = low (a.base.mul b.base).black :=
    U.black.1.symm.trans ((congrArg (fun n : ℕ => n.testBit d) hb).trans C.black.1)
  have flag : (if flip then Parity.full w else 0).testBit d = flip := by
    cases flip <;> simp [full]
  have signs := congrArg (fun n : ℕ => sign (n.testBit d)) hs
  simp only [Nat.testBit_xor,sign_xor,U.black.2,C.black.2,flag,
    read_mask Oread so,read_mask Iread si] at signs
  rw [normalized,normalized,← component_scale]
  change component ((a.base.mul b.base).white+(a.base.mul b.base).black)
      (low (a.base.mul b.base).black)
      (signsAt f a.signs * a.base.coeff * (signsAt 0 b.signs * b.base.coeff) *
        sign (high (a.base.mul b.base).black)) =
    component (o.base.white+o.base.black) (low o.base.black)
      (sign flip * (signsAt g o.signs * o.base.coeff * sign (high o.base.black)))
  simp only [t,p,A.coefficient,B.coefficient,U.coefficient,undotted,mul_one]
  exact congrArg _ (signs.trans (mul_comm _ _))

private theorem tensor_one (dual : Bool) (colors labels : ℕ) :
    tensorWeight dual 1 colors labels = tensorFactor dual (colors.testBit 0) (labels.testBit 0) := by
  change (tensorFactor dual (colors.testBit 0) (labels.testBit 0)).mul Weight.unit = _
  generalize tensorFactor dual (colors.testBit 0) (labels.testBit 0) = v
  cases v
  simp [Weight.unit,Weight.mul]

private theorem diagonal {w d : ℕ} {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (reading : P.Reads d l a b r s A B φ)
    (hd : d < 2^w) (ac : A.count = 1) (bc : B.count = 1)
    (f g x y u : ℕ) (flip : Bool) (so : P.out.support.testBit d = true)
    (com : (P.same u u).testBit d = true)
    (ok : axis w P.out (P.old u) (P.leaf u) f g flip = true) :
    (Joint.summand l a b r s f x y A B φ u u).coefficients =
      scale ((if u.testBit 0 then 2*sign (xor (x.testBit 0) (y.testBit 0)) else 2) * sign flip)
        ((signature φ A.matching B.matching).atDots g).coefficients := by
  have agree := (reading.same u u).symm.trans com
  have eq := relative hd reading.out (reading.old u u com) (reading.leaf u u com) so ok
  simp only [Joint.summand,agree,ite_true,ac,bc,tensor_one,← signature_at,tensor_pair,eq,scale_comp]

private theorem off {d : ℕ} {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (reading : P.Reads d l a b r s A B φ)
    (f x y u v : ℕ) (com : (P.same u v).testBit d = false) :
    (Joint.summand l a b r s f x y A B φ u v).coefficients = {} := by
  have agree := (reading.same u v).symm.trans com
  simp only [Joint.summand,agree,Bool.false_eq_true,ite_false]
  rfl

private theorem output_one {n : ℕ} (φ : Color n) (A B : Joint.Side) (ac : A.count = 1)
    (bc : B.count = 1) (x k g : ℕ) : (Joint.outputWeight φ A B x [(k,g,1)]).coefficients =
      scale (if k = x then 4 else 0) ((signature φ A.matching B.matching).atDots g).coefficients := by
  let o := signature φ A.matching B.matching
  have one : o.combine [(g,1)] = o.atDots g := by simp [Signature.combine,Signature.atDots]
  by_cases h : k = x
  · simp only [Joint.outputWeight_eq,ac,bc,List.filterMap_cons,List.filterMap_nil,h,ite_true]
    change ((o.combine [(g,1)]).scaleBy 4).coefficients = scale 4 (o.atDots g).coefficients
    rw [one,physical_scale]
  · simp [Joint.outputWeight_eq,h,Signature.combine,Weight.scaleBy,Weight.coefficients,Weight.reduce,
      Weight.zero,scale]

private theorem contract (x k y : ℕ) (hx : x < 2) (hk : k < 2) (v : Coefficients) :
    scale (if k = x then 4 else 0) v =
      (scale 2 v).add (({} : Coefficients).add (({} : Coefficients).add
        ((scale ((2 * sign (xor (x.testBit 0) (y.testBit 0))) *
          sign (xor (k.testBit 0) (y.testBit 0))) v).add {}))) := by
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl <;>
    rcases (show k=0 ∨ k=1 by omega) with rfl|rfl <;>
    cases y.testBit 0 <;> cases v <;> simp [scale,Coefficients.add,sign] <;>
    (repeat' apply And.intro) <;> ring

/-- Contracting the two colors on a single common internal circle gives the
ordinary identity entry or the ordinary label exchange recorded by the row. -/
theorem color {w d : ℕ} {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (reading : P.Reads d l a b r s A B φ)
    (hd : d < 2^w) (ac : A.count = 1) (bc : B.count = 1)
    (f g k x y : ℕ) (hk : k < 2) (hx : x < 2) (ok : masks w P f g k y = true) :
    Joint.colorCheck l a b r s f x y A B [(k,g,1)] φ = true := by
  obtain ⟨first,last⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨ports,zero⟩ := Bool.and_eq_true_iff.mp first
  obtain ⟨so,c00,c01,c10,c11⟩ := of_decide_eq_true ports
  have full : (Parity.full w).testBit d = true := by simp [Parity.full,hd]
  have s00 := diagonal reading hd ac bc f g x y 0 false (so ▸ full) (c00 ▸ full) zero
  have s11 := diagonal reading hd ac bc f g x y 1 _ (so ▸ full) (c11 ▸ full) last
  have s01 := off reading f x y 0 1 (by simp [c01])
  have s10 := off reading f x y 1 0 (by simp [c10])
  apply decide_eq_true
  rw [output_one φ A B ac bc x k g]
  rw [ac,bc]
  change _ = (Joint.summand _ _ _ _ _ _ _ _ _ _ _ 0 0).coefficients.add
    ((Joint.summand _ _ _ _ _ _ _ _ _ _ _ 0 1).coefficients.add
      ((Joint.summand _ _ _ _ _ _ _ _ _ _ _ 1 0).coefficients.add
        ((Joint.summand _ _ _ _ _ _ _ _ _ _ _ 1 1).coefficients.add {})))
  rw [s00,s01,s10,s11]
  simpa [sign] using contract x k y hx hk ((signature φ A.matching B.matching).atDots g).coefficients

private def unit (w : ℕ) (P : Blocks) (ac bc f y : ℕ) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  if ac = 1 ∧ bc = 1 then
    match ts with
    | [(k,g,1)] => k < 2 && masks w P f g k y
    | _ => false
  else false

/-- Contract a single common internal circle for all output labels together.
The signed comparison handles the other rows. -/
def checkRows (w : ℕ) (P : Blocks) (ac bc f y : ℕ) (ts : List (ℕ × ℕ × ℤ)) : Bool :=
  unit w P ac bc f y ts ||
    (List.range (2^ac)).all (fun x => SignedPhase.quick w P ac bc f x y ts)

theorem checkRows_sound {w d : ℕ} (hd : d < 2^w) {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (reading : P.Reads d l a b r s A B φ)
    (f x y : ℕ) (ts : List (ℕ × ℕ × ℤ)) (hx : x < 2^A.count)
    (ok : checkRows w P A.count B.count f y ts = true) :
    Joint.colorCheck l a b r s f x y A B ts φ = true := by
  rcases Bool.or_eq_true_iff.mp ok with fast | signed
  · unfold unit at fast
    split at fast
    · rename_i counts
      obtain ⟨ac,bc⟩ := counts
      split at fast
      · obtain ⟨bound,checked⟩ := Bool.and_eq_true_iff.mp fast
        exact color reading hd ac bc f _ _ x y (of_decide_eq_true bound) (by simpa [ac] using hx) checked
      · contradiction
    · contradiction
  · exact SignedPhase.quick_sound hd reading f x y ts (List.all_eq_true.mp signed x (List.mem_range.mpr hx))

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.CirclePhase
