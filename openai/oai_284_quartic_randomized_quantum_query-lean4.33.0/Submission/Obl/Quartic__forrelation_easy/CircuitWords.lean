import Submission.Obl.Quartic__forrelation_easy.CircuitRipple
import Submission.Obl.Quartic__forrelation_easy.CircuitVectors

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy
namespace BooleanWords

open Submission.Lib.BooleanCircuit
open Submission.Lib.BooleanCircuit.Network
open Submission.Obl.Quartic__forrelation_easy.Network

variable {n w : ℕ}

/-- Bits are stored in increasing order of significance. -/
def bits (a : BitVec w) : Fin w → Bool := fun i => a.getLsbD i.val

/-- The low word of an addition with a selected carry-in bit. -/
def addCarry (a b : Fin w → Fin n) (c : Fin n) : Network n w :=
  (BooleanRipple.program BitVec.adcb w a b c).select Fin.castSucc

@[simp] theorem size_addCarry (a b : Fin w → Fin n) (c : Fin n) :
    (addCarry a b c).size = 10 * w := by simp [addCarry]

theorem eval_addCarry (a b : Fin w → Fin n) (c : Fin n) (x : Fin n → Bool)
    (A B : BitVec w) (ha : x ∘ a = bits A) (hb : x ∘ b = bits B) :
    (addCarry a b c).eval x = bits (A + B + BitVec.setWidth w (BitVec.ofBool (x c))) := by
  simp only [addCarry, eval_select, BooleanRipple.eval_program, ha, hb]
  ext i
  exact (congrFun (BooleanRipple.scan_add (Nat.le_refl w) A B (x c)) i.castSucc).trans
    (Fin.snoc_castSucc _ _ _)

/-- Ordinary word addition, with one shared constant-false carry gate. -/
def add (a b : Fin w → Fin n) (seed : Fin n) : Network n w :=
  (binary (fun _ _ => false) seed seed).retain.comp
    (addCarry (fun i => (a i).castSucc) (fun i => (b i).castSucc) (Fin.last n))

@[simp] theorem size_add (a b : Fin w → Fin n) (seed : Fin n) :
    (add a b seed).size = 1 + 10 * w := by simp [add]

theorem eval_add (a b : Fin w → Fin n) (seed : Fin n) (x : Fin n → Bool)
    (A B : BitVec w) (ha : x ∘ a = bits A) (hb : x ∘ b = bits B) :
    (add a b seed).eval x = bits (A + B) := by
  simp only [add, eval_comp, eval_retain]
  have ha' : Fin.append x ((binary (fun _ _ => false) seed seed).eval x) ∘
      (fun i => (a i).castSucc) = bits A := by
    ext i
    simpa only [Function.comp_apply, append_castSucc] using congrFun ha i
  have hb' : Fin.append x ((binary (fun _ _ => false) seed seed).eval x) ∘
      (fun i => (b i).castSucc) = bits B := by
    ext i
    simpa only [Function.comp_apply, append_castSucc] using congrFun hb i
  rw [eval_addCarry _ _ _ _ A B ha' hb']
  simp only [append_last, eval_binary, BitVec.ofBool_false]
  change bits (A + B + BitVec.setWidth w (0#1)) = bits (A + B)
  rw [BitVec.setWidth_zero w 1]
  exact congrArg bits (BitVec.add_zero _)


/-- An adder cell can complement its second argument to perform subtraction. -/
def subProgram (a b : Fin w → Fin n) (c : Fin n) : Network n (w + 1) :=
  BooleanRipple.program (fun x y z => BitVec.adcb x (!y) z) w a b c

@[simp] theorem size_subProgram (a b : Fin w → Fin n) (c : Fin n) :
    (subProgram a b c).size = 10 * w := by simp [subProgram]

theorem eval_subProgram (a b : Fin w → Fin n) (c : Fin n) (x : Fin n → Bool)
    (A B : BitVec w) (ha : x ∘ a = bits A) (hb : x ∘ b = bits B) :
    (subProgram a b c).eval x =
      Fin.snoc (bits (A + ~~~B + BitVec.setWidth w (BitVec.ofBool (x c))))
        (BitVec.carry w A (~~~B) (x c)) := by
  simp only [subProgram, BooleanRipple.eval_program, BooleanRipple.scan_map_right, ha, hb]
  have hnot : Bool.not ∘ bits B = bits (~~~B) := by
    ext i
    simp [bits, i.isLt]
  rw [hnot]
  exact BooleanRipple.scan_add (Nat.le_refl w) A (~~~B) (x c)

/-- Ordinary word subtraction, including a shared true carry-in. -/
def sub (a b : Fin w → Fin n) (seed : Fin n) : Network n w :=
  ((binary (fun _ _ => true) seed seed).retain.comp
    (subProgram (fun i => (a i).castSucc) (fun i => (b i).castSucc) (Fin.last n))).select
      Fin.castSucc

@[simp] theorem size_sub (a b : Fin w → Fin n) (seed : Fin n) :
    (sub a b seed).size = 1 + 10 * w := by simp [sub]

theorem eval_sub (a b : Fin w → Fin n) (seed : Fin n) (x : Fin n → Bool)
    (A B : BitVec w) (ha : x ∘ a = bits A) (hb : x ∘ b = bits B) :
    (sub a b seed).eval x = bits (A - B) := by
  simp only [sub, eval_select, eval_comp, eval_retain]
  have ha' : Fin.append x ((binary (fun _ _ => true) seed seed).eval x) ∘
      (fun i => (a i).castSucc) = bits A := by
    ext i
    simpa only [Function.comp_apply, append_castSucc] using congrFun ha i
  have hb' : Fin.append x ((binary (fun _ _ => true) seed seed).eval x) ∘
      (fun i => (b i).castSucc) = bits B := by
    ext i
    simpa only [Function.comp_apply, append_castSucc] using congrFun hb i
  rw [eval_subProgram _ _ _ _ A B ha' hb']
  ext i
  simp only [Function.comp_apply, Fin.snoc_castSucc, append_last, eval_binary,
    BitVec.ofBool_true]
  have hone : BitVec.setWidth w (1#1) = 1#w :=
    BitVec.setWidth_ofNat_one_eq_ofNat_one_of_lt (by decide)
  change bits (A + ~~~B + BitVec.setWidth w (1#1)) i = bits (A - B) i
  rw [hone]
  have hsub : A + ~~~B + 1#w = A - B := by
    rw [BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, BitVec.add_assoc]
  rw [hsub]



/-- Negation is subtraction from a shared zero word. -/
def neg (a : Fin w → Fin n) (seed : Fin n) : Network n w :=
  (constants seed (fun _ : Fin w => false)).retain.comp
    (sub (Fin.natAdd n) (fun i => Fin.castAdd w (a i)) (Fin.castAdd w seed))

@[simp] theorem size_neg (a : Fin w → Fin n) (seed : Fin n) :
    (neg a seed).size = 3 + 10 * w := by
  simp only [neg, size_comp, size_retain, size_constants, size_sub]
  omega

theorem eval_neg (a : Fin w → Fin n) (seed : Fin n) (x : Fin n → Bool)
    (A : BitVec w) (ha : x ∘ a = bits A) : (neg a seed).eval x = bits (-A) := by
  simp only [neg, eval_comp, eval_retain, eval_constants]
  have hzero : Fin.append x (fun _ : Fin w => false) ∘ Fin.natAdd n = bits (0 : BitVec w) := by
    ext i
    simp [bits]
  have ha' : Fin.append x (fun _ : Fin w => false) ∘
      (fun i => Fin.castAdd w (a i)) = bits A := by
    ext i
    simpa only [Function.comp_apply, Fin.append_left] using congrFun ha i
  rw [eval_sub _ _ _ _ 0 A hzero ha', zero_sub]

/-- Conditional sign changes take at most fifteen gates per word bit. -/
def conditionalNeg (a : Fin w → Fin n) (c seed : Fin n) : Network n w :=
  (neg a seed).retain.comp
    (BooleanVectors.mux (Fin.castAdd w c) (Fin.natAdd n) (fun i => Fin.castAdd w (a i)))

@[simp] theorem size_conditionalNeg (a : Fin w → Fin n) (c seed : Fin n) :
    (conditionalNeg a c seed).size = 3 + 15 * w := by
  simp [conditionalNeg, Nat.add_assoc]
  omega

theorem eval_conditionalNeg (a : Fin w → Fin n) (c seed : Fin n) (x : Fin n → Bool)
    (A : BitVec w) (ha : x ∘ a = bits A) :
    (conditionalNeg a c seed).eval x = bits (if x c then -A else A) := by
  simp only [conditionalNeg, eval_comp, eval_retain, BooleanVectors.eval_mux,
    eval_neg _ _ _ A ha]
  ext i
  simp only [Fin.append_left, Fin.append_right]
  rw [show x (a i) = bits A i from congrFun ha i]
  cases x c <;> rfl

/-- Signed comparison uses the subtraction carry and the two sign bits. -/
def less (hw : 0 < w) (a b : Fin w → Fin n) (seed : Fin n) : Network n 1 :=
  let top : Fin w := ⟨w - 1, Nat.sub_lt hw (by decide)⟩
  let setup :=  (binary (fun _ _ => true) seed seed).retain
  let subtract := subProgram (fun i => (a i).castSucc) (fun i => (b i).castSucc) (Fin.last n)
  (setup.comp subtract.retain).comp
    (ternary (fun p q c => (p == q) ^^ c)
      (Fin.castAdd (w + 1) (a top).castSucc)
      (Fin.castAdd (w + 1) (b top).castSucc)
      (Fin.natAdd (n + 1) (Fin.last w)))

@[simp] theorem size_less (hw : 0 < w) (a b : Fin w → Fin n) (seed : Fin n) :
    (less hw a b seed).size = 10 * w + 6 := by
  simp [less]
  omega

theorem eval_less (hw : 0 < w) (a b : Fin w → Fin n) (seed : Fin n) (x : Fin n → Bool)
    (A B : BitVec w) (ha : x ∘ a = bits A) (hb : x ∘ b = bits B) (j : Fin 1) :
    (less hw a b seed).eval x j = A.slt B := by
  let z := Fin.append x ((binary (fun _ _ => true) seed seed).eval x)
  have ha' : z ∘ (fun i => (a i).castSucc) = bits A := by
    ext i
    simpa only [z, Function.comp_apply, append_castSucc] using congrFun ha i
  have hb' : z ∘ (fun i => (b i).castSucc) = bits B := by
    ext i
    simpa only [z, Function.comp_apply, append_castSucc] using congrFun hb i
  have hc : z (Fin.last n) = true := by simp only [z, append_last, eval_binary]
  have hs := eval_subProgram (fun i => (a i).castSucc) (fun i => (b i).castSucc)
    (Fin.last n) z A B ha' hb'
  simp only [hc] at hs
  simp only [less, eval_comp, eval_retain, eval_ternary]
  change ((Fin.append z _ (Fin.castAdd (w + 1) (a ⟨w - 1, Nat.sub_lt hw (by decide)⟩).castSucc) ==
    Fin.append z _ (Fin.castAdd (w + 1) (b ⟨w - 1, Nat.sub_lt hw (by decide)⟩).castSucc)) ^^
      Fin.append z _ (Fin.natAdd (n + 1) (Fin.last w))) = A.slt B
  rw [hs]
  simp only [Fin.append_left, Fin.append_right, Fin.snoc_last, z, append_castSucc]
  rw [show x (a ⟨w - 1, Nat.sub_lt hw (by decide)⟩) = A.getLsbD (w - 1) from
    congrFun ha _, show x (b ⟨w - 1, Nat.sub_lt hw (by decide)⟩) = B.getLsbD (w - 1) from
    congrFun hb _]
  rw [← BitVec.msb_eq_getLsbD_last, ← BitVec.msb_eq_getLsbD_last]
  exact BitVec.slt_eq_not_carry.symm

end BooleanWords
end Submission.Obl.Quartic__forrelation_easy
