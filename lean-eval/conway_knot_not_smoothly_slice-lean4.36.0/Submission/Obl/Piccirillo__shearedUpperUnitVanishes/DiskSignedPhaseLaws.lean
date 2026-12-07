-- Adapted from LOT o145, 15bdda61 at 15bdda615153, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/DiskSignedPhaseLaws.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskSignedPhase

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedPhase

open DiskValue JointPhase ProductPhase Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask

def coeffAt (v : Weight) (z : ℤ) : Coefficients := ({v with coeff := z} : Weight).coefficients

theorem coeff_zero {v : Weight} (h : v.coeff = 0) : v.coefficients = {} := by
  simp [Weight.coefficients,Weight.reduce,h,Weight.zero]

theorem at_zero (v : Weight) : coeffAt v 0 = {} := coeff_zero rfl

private theorem coeff_eq {a b : Weight} (h : a.reduce = b.reduce) : a.coefficients = b.coefficients := by
  unfold Weight.coefficients
  rw [h]

theorem align_at {d m phase : ℕ} {z : ℤ} {out src : Profile} {v a : Weight} {t : SignedTerm}
    (R : Tracks out d v) (T : m.testBit d = true → Tracks src d a)
    (C : m.testBit d = true → a.coeff = z*sign (phase.testBit d))
    (Z : m.testBit d = false → a.coeff = 0)
    (ok : align m phase z out src = some t) :
    coeffAt v (t.read d) = a.coefficients := by
  unfold align at ok
  split at ok
  · rename_i hm
    subst m
    cases ok
    rw [coeff_zero (Z (by simp))]
    simp [Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask.Term.read,at_zero]
  · dsimp only at ok
    split at ok
    · rename_i hv
      cases ok
      obtain ⟨total,mask⟩ := hv
      cases h : m.testBit d with
      | false => simp [Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask.Term.read,h,at_zero,coeff_zero (Z h)]
      | true =>
        have S := T h
        have eq := congrArg (fun k : ℕ => k.testBit d) mask
        simp only [Nat.testBit_and,Nat.testBit_xor,h,Bool.true_and,Nat.zero_testBit] at eq
        have parity : low v.black = low a.black := by
          rw [← R.bits.1,← S.bits.1]
          cases one : src.black.1.testBit d <;> cases two : out.black.1.testBit d <;> simp_all
        unfold coeffAt
        apply coeff_eq
        apply reduce_eq _ _ ((src.total-out.total)/2)
        · change a.white + a.black = v.white + v.black + _
          exact S.total.symm.trans (total.trans (congrArg (fun k => k+2*((src.total-out.total)/2)) R.total))
        · exact parity
        · change (⟨m,phase ^^^ (src.black.2 ^^^ out.black.2),(2:ℤ)^((src.total-out.total)/2)*z⟩ : SignedTerm).read d = _
          simp only [Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask.Term.read]
          rw [h,C h]
          have signed (k : ℤ) (b : Bool) : (if b then -k else k) = k*sign b := by
            cases b <;> simp [sign]
          simp only [ite_true,signed,Nat.testBit_xor,S.bits.2,R.bits.2,sign_xor]
          ring
    · contradiction

theorem common_bits {eq d : ℕ} {P Q : DiskForm} :
    (common eq P Q).testBit d = true ↔ eq.testBit d = true ∧
      P.support.testBit d = true ∧ Q.support.testBit d = true := by
  simp only [common,Nat.testBit_and,Bool.and_eq_true,and_assoc]

/-- Evaluate one ordinary-label summand using the sign relative to the
exterior signature. -/
theorem input_at {w d eq f : ℕ} {O P Q : DiskForm} {s a b : Signature}
    {left right : Weight} {t : SignedTerm} (hd : d < 2^w)
    (out : O.Reads d s) (supported : O.support.testBit d = true)
    (A : eq.testBit d = true → P.Reads d a) (B : eq.testBit d = true → Q.Reads d b)
    (ok : input w eq O P Q f left right = some t) :
    coeffAt s.base (t.read d) = (if eq.testBit d then
      (((left.mul (a.atDots f)).mul (b.atDots 0)).mul right) else Weight.zero).coefficients := by
  have X := out.supported supported
  apply align_at ⟨X.total,X.black⟩ _ _ _ ok
  · intro h
    obtain ⟨e,hp,hq⟩ := common_bits.mp h
    have U := (A e).supported hp
    have V := (B e).supported hq
    have u : Tracks P.powers d (a.atDots f) := ⟨U.total,U.black⟩
    have v : Tracks Q.powers d (b.atDots 0) := ⟨V.total,V.black⟩
    simpa only [e,ite_true,product] using (((fixed_at hd left).mul u).mul v).mul (fixed_at hd right)
  · intro h
    obtain ⟨e,hp,hq⟩ := common_bits.mp h
    simp only [e,ite_true,Weight.mul,Signature.atDots,((A e).supported hp).coefficient,
      ((B e).supported hq).coefficient,mul_one,Nat.testBit_xor,sign_xor,(A e).dotted hp,(B e).dotted hq]
    ring
  · intro h
    cases e : eq.testBit d with
    | false => rfl
    | true =>
      cases hp : P.support.testBit d with
      | false => simp [Weight.mul,Signature.atDots,(A e).zero hp]
      | true =>
        have hq : Q.support.testBit d = false := by
          simpa only [common,Nat.testBit_and,e,hp,Bool.true_and] using h
        simp [Weight.mul,Signature.atDots,(B e).zero hq]

theorem at_add (v : Weight) (x y : ℤ) :
    coeffAt v (x+y) = (coeffAt v x).add (coeffAt v y) := by
  simp only [coeffAt,normalized,component,channel]
  split <;> split <;> simp [Coefficients.add,add_mul]

theorem mapM_at {α : Type} {d : ℕ} {v : Weight} {f : α → Option SignedTerm} {g : α → Coefficients}
    (h : ∀ a t, f a = some t → coeffAt v (t.read d) = g a)
    (xs : List α) {ts : List SignedTerm} (ok : xs.mapM f = some ts) :
    coeffAt v ((ts.map fun t => t.read d).sum) = Coefficients.total (xs.map g) := by
  induction xs generalizing ts with
  | nil =>
    have e : [] = ts := Option.some.inj ok
    subst ts
    exact at_zero v
  | cons a xs ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons,ha] at ok
    | some t =>
      cases hxs : xs.mapM f with
      | none => simp [List.mapM_cons,ha,hxs] at ok
      | some us =>
        have e : t::us = ts := by simpa [List.mapM_cons,ha,hxs] using ok
        subst ts
        change coeffAt v (t.read d + _) = (g a).add _
        rw [at_add,h a t ha]
        exact congrArg (Coefficients.add (g a)) (ih hxs)

theorem inTerm_at {w d : ℕ} {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (hd : d < 2^w)
    (R : P.Reads d l a b r s A B φ) (out : P.out.support.testBit d = true)
    (f x y : ℕ) (q : ℕ × ℕ) (t : SignedTerm)
    (ok : inTerm w P A.count B.count f x y q = some t) :
    coeffAt (signature φ A.matching B.matching).base (t.read d) =
      (Joint.summand l a b r s f x y A B φ q.1 q.2).coefficients := by
  have E := input_at hd R.out out (R.old q.1 q.2) (R.leaf q.1 q.2) ok
  rw [R.same,signature_at,signature_at] at E
  exact E

theorem outTerms_at {w d : ℕ} {O : DiskForm} {s : Signature} (hd : d < 2^w)
    (R : O.Reads d s) (ho : O.support.testBit d = true) (factor : ℤ) (xs : List (ℕ × ℤ)) :
    ((xs.map (outTerm w O factor)).map fun t => t.read d).sum =
      -(factor*(xs.map fun q => q.2*signsAt q.1 s.signs).sum) := by
  induction xs with
  | nil => simp
  | cons q xs ih =>
    have dot := R.dotted ho q.1
    simp only [List.map_cons,List.sum_cons]
    rw [ih]
    simp only [outTerm,Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedMask.Term.read]
    simp only [show (Parity.full w).testBit d = true by simp [Parity.full,hd],ite_true]
    by_cases b : (O.dotted q.1).testBit d = true <;> simp [b,sign] at dot ⊢ <;> rw [← dot] <;> ring

theorem row_sound {w d : ℕ} {P : Blocks} {l : Layout} {a b r s : ℕ} {A B : Joint.Side}
    {φ : Color l.outerPorts.length} (hd : d < 2^w) (R : P.Reads d l a b r s A B φ)
    (f x y : ℕ) (ts : List (ℕ × ℕ × ℤ)) (ok : row w P A.count B.count f x y ts = true) :
    Joint.colorCheck l a b r s f x y A B ts φ = true := by
  let source := ts.filterMap fun (i,k,z) => if i = x then some (k,z) else none
  let factor := (2:ℤ)^(A.count+B.count)
  let S := signature φ A.matching B.matching
  let ps := (List.range (2^A.count)).flatMap fun u => (List.range (2^B.count)).map (Prod.mk u)
  have ⟨full,checked⟩ := Bool.and_eq_true_iff.mp ok
  have valid : (Parity.full w).testBit d = true := by simp [Parity.full,hd]
  have ho : P.out.support.testBit d = true := (beq_iff_eq.mp full) ▸ valid
  change (match ps.mapM (inTerm w P A.count B.count f x y) with
    | none => false
    | some ins => balanced (Parity.full w) 0 (source.map (outTerm w P.out factor) ++ ins)) = true at checked
  cases h : ps.mapM (inTerm w P A.count B.count f x y) with
  | none => simp [h] at checked
  | some ins =>
    rw [h] at checked
    have E := balanced_sound checked valid
    simp only [List.map_append,List.sum_append,zero_add,outTerms_at hd R.out ho] at E
    have scalar : factor*(source.map fun q => q.2*signsAt q.1 S.signs).sum =
        (ins.map fun t => t.read d).sum := by
      change -(factor*(source.map fun q => q.2*signsAt q.1 S.signs).sum) + (ins.map fun t => t.read d).sum = 0 at E
      omega
    have dst : (Joint.outputWeight φ A B x ts).coefficients =
        coeffAt S.base (factor*(source.map fun q => q.2*signsAt q.1 S.signs).sum) := by
      simp only [Joint.outputWeight_eq,source,factor,S,Signature.combine,Weight.scaleBy,coeffAt,
        (R.out.supported ho).coefficient,mul_one]
    have sum := mapM_at (inTerm_at hd R ho f x y) ps h
    apply decide_eq_true
    rw [dst,scalar]
    simpa only [ps,List.map_flatMap,List.map_map,Function.comp_def,S] using sum

theorem quick_sound {w d : ℕ} (hd : d < 2^w) {P : Blocks} {l : Layout} {a b r s : ℕ}
    {A B : Joint.Side} {φ : Color l.outerPorts.length} (R : P.Reads d l a b r s A B φ)
    (f x y : ℕ) (ts : List (ℕ × ℕ × ℤ)) (ok : quick w P A.count B.count f x y ts = true) :
    Joint.colorCheck l a b r s f x y A B ts φ = true := by
  unfold quick at ok
  split at ok
  · split at ok
    · exact SingletonPhase.quick_sound hd R _ _ _ _ ok
    · exact row_sound hd R _ _ _ _ ok
  · exact row_sound hd R _ _ _ _ ok

end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.DiskReplay.SignedPhase
