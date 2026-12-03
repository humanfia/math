import Submission.Obl.Quartic__forrelation_easy.CircuitBoolean
import Mathlib.Data.BitVec

set_option autoImplicit false

namespace Submission.Obl.Quartic__forrelation_easy
namespace BooleanRipple

open Submission.Lib.BooleanCircuit
open Submission.Lib.BooleanCircuit.Network
open Submission.Obl.Quartic__forrelation_easy.Network

variable {n : ℕ}

/-- A Boolean transducer scans pairs of bits from low to high, retaining its
one-bit state and every output bit. -/
def scan (step : Bool → Bool → Bool → Bool × Bool) :
    {w : ℕ} → (Fin w → Bool) → (Fin w → Bool) → Bool → Fin (w + 1) → Bool
  | 0, _, _, c => fun _ => c
  | w + 1, a, b, c =>
      let prev := scan step (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) c
      let next := step (a (Fin.last w)) (b (Fin.last w)) (prev (Fin.last w))
      Fin.snoc (Fin.snoc (fun i => prev i.castSucc) next.2) next.1


/-- A pointwise transformation of the second input may be absorbed into each
fixed transducer cell without additional gates. -/
theorem scan_map_right (step : Bool → Bool → Bool → Bool × Bool) (f : Bool → Bool)
    {w : ℕ} (a b : Fin w → Bool) (c : Bool) :
    scan (fun x y z => step x (f y) z) a b c = scan step a (f ∘ b) c := by
  induction w with
  | zero => rfl
  | succ w ih => simp only [scan, Function.comp_def, ih]

/-- Any fixed three-input/two-output Boolean transducer has a ten-gate-per-bit
ripple implementation. No input or preceding output needs to be copied. -/
def program (step : Bool → Bool → Bool → Bool × Bool) :
    (w : ℕ) → (Fin w → Fin n) → (Fin w → Fin n) → Fin n → Network n (w + 1)
  | 0, _, _, c => wire (fun _ => c)
  | w + 1, a, b, c =>
      let prev := program step w (a ∘ Fin.castSucc) (b ∘ Fin.castSucc) c
      let i := Fin.castAdd (w + 1) (a (Fin.last w))
      let j := Fin.castAdd (w + 1) (b (Fin.last w))
      let k := Fin.natAdd n (Fin.last w)
      let cell := (ternary (fun x y z => (step x y z).2) i j k).pair
        (ternary (fun x y z => (step x y z).1) i j k)
      (prev.retain.comp cell.retain).select
        (Fin.snoc
          (Fin.snoc
            (fun h : Fin w => Fin.castAdd 2 (Fin.natAdd n h.castSucc))
            (Fin.natAdd (n + (w + 1)) (Fin.castAdd 1 (0 : Fin 1))))
          (Fin.natAdd (n + (w + 1)) (Fin.natAdd 1 (0 : Fin 1))))

@[simp] theorem size_program (step : Bool → Bool → Bool → Bool × Bool) (w : ℕ)
    (a b : Fin w → Fin n) (c : Fin n) : (program step w a b c).size = 10 * w := by
  induction w with
  | zero => rfl
  | succ w ih => simp [program, ih, Nat.mul_add]

theorem eval_program (step : Bool → Bool → Bool → Bool × Bool) (w : ℕ)
    (a b : Fin w → Fin n) (c : Fin n) (x : Fin n → Bool) :
    (program step w a b c).eval x = scan step (x ∘ a) (x ∘ b) (x c) := by
  induction w with
  | zero => rfl
  | succ w ih =>
      ext h
      refine Fin.lastCases ?_ ?_ h
      · simp only [program, eval_select, eval_comp, eval_retain, eval_pair,
          Function.comp_apply, Fin.snoc_last, Fin.append_left, Fin.append_right,
          eval_ternary, ih, scan]
        rfl
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [program, eval_select, eval_comp, eval_retain, eval_pair,
            Function.comp_apply, Fin.snoc_castSucc, Fin.snoc_last, Fin.append_left,
            Fin.append_right, eval_ternary, ih, scan]
          rfl
        · intro i
          simp only [program, eval_select, eval_comp, eval_retain, eval_pair,
            Function.comp_apply, Fin.snoc_castSucc, Fin.append_left, Fin.append_right,
            ih, scan]
          rfl

/-- The ripple full adder computes exactly the bits of modular addition and its
last carry, including when only a prefix of the bits is requested. -/
theorem scan_add {W w : ℕ} (hw : w ≤ W) (x y : BitVec W) (c : Bool) :
    scan BitVec.adcb (fun i : Fin w => x.getLsbD i.val)
      (fun i : Fin w => y.getLsbD i.val) c =
    Fin.snoc (fun i : Fin w => (x + y + BitVec.setWidth W (BitVec.ofBool c)).getLsbD i.val)
      (BitVec.carry w x y c) := by
  induction w with
  | zero =>
      ext i
      have hi : i = Fin.last 0 := Fin.ext (by have := i.isLt; omega)
      subst i
      simp only [scan, Fin.snoc_last, BitVec.carry_zero]
  | succ w ih =>
      have ih' := ih (Nat.le_of_succ_le hw)
      ext i
      refine Fin.lastCases ?_ ?_ i
      · simp only [scan, Function.comp_def, Fin.val_castSucc, ih', Fin.snoc_last,
          Fin.val_last, BitVec.adcb, BitVec.carry_succ]
      · intro j
        refine Fin.lastCases ?_ ?_ j
        · simp only [scan, Function.comp_def, Fin.val_castSucc, ih', Fin.snoc_castSucc,
            Fin.snoc_last, Fin.val_last, BitVec.adcb]
          exact (BitVec.getLsbD_add_add_bool (Nat.lt_of_lt_of_le (Nat.lt_succ_self w) hw) x y c).symm
        · intro k
          simp only [scan, Function.comp_def, Fin.val_castSucc, ih', Fin.snoc_castSucc]

end BooleanRipple
end Submission.Obl.Quartic__forrelation_easy
