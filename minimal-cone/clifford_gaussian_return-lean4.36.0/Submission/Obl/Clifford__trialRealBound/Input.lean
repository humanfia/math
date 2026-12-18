import Submission.Obl.Clifford__trialGrowth.Join
import Submission.Obl.Clifford__trialGrowth.Repair.Result

/-! # Packing the rounded input rows for comparison with the cache

The growth proof has already checked the length of each row and all
coefficient bounds. This lets us add a uniform offset to the signed digits
and use just natural-number shifts and additions in the two Horner passes.
-/

set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Packed
open Rounded Series Tensor Pack

def cap := bit 256

open Repair.High in
theorem input_rows {k : ℕ} {L Q : Rows} (h : checkAll k L Q) :
    ∀ l ∈ L, l.length ≤ 301 ∧ ∀ x ∈ l, x.natAbs ≤ cap := by
  induction L generalizing k Q with
  | nil => simp
  | cons l L ih =>
    cases Q with
    | nil => simp [checkAll] at h
    | cons q Q =>
      rw [checkAll, Bool.and_eq_true] at h
      have hr := h.1
      simp only [checkRow, layout, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hr
      exact List.forall_mem_cons.mpr ⟨⟨hr.1.1.1.1.2, hr.1.1.1.2⟩, ih h.2⟩

theorem fits_input : fits g cap input :=
  fits_iff.mpr ⟨Repair.High.length_le Repair.High.checked, input_rows Repair.High.checked⟩

def stack (b : ℕ) : List ℤ → ℕ
  | [] => 0
  | Int.ofNat n :: l => (stack b l <<< b) + (cap + n)
  | Int.negSucc n :: l => (stack b l <<< b) + (cap - (n+1))

def half (b : ℕ) (l : List ℤ) : ℤ :=
  (stack b l : ℤ) - (cap * rep b l.length : ℕ)

theorem half_eq {b : ℕ} (hb : 0 < b) {l : List ℤ} (hc : ∀ x ∈ l, x.natAbs ≤ cap) :
    half b l = pile b l := by
  unfold half
  rw [← pack_const hb]
  induction l with
  | nil => simp [stack, pack, pile]
  | cons a l ih =>
    obtain ⟨ha,hl⟩ := List.forall_mem_cons.mp hc
    rw [List.length_cons, pack_succ, pile, ← ih hl]
    cases a with
    | ofNat n =>
      rw [stack, Nat.shiftLeft_eq]
      push_cast
      rw [Int.ofNat_eq_natCast]
      ring
    | negSucc n =>
      change n+1 ≤ cap at ha
      rw [stack, Nat.shiftLeft_eq, Nat.cast_add, Nat.cast_sub ha, Int.negSucc_eq]
      push_cast
      ring

def radial (l : List ℤ) : ℤ :=
  slide (584 * (300 - l.tail.length)) (half 584 l.tail.reverse +
    slide (584 * l.tail.length) (half 584 l))

theorem radial_eq {l : List ℤ} (hc : ∀ x ∈ l, x.natAbs ≤ cap) :
    radial l = assemble g.radix g.m l := by
  have ht : ∀ x ∈ l.tail.reverse, x.natAbs ≤ cap :=
    fun x hx => hc x (List.mem_of_mem_tail (List.mem_reverse.mp hx))
  change radial l = assemble 584 300 l
  rw [radial, half_eq (by decide) ht, half_eq (by decide) hc,
    assemble, collect_eq, pile_append, List.length_reverse, slide_eq, slide_eq, slide_eq, pow_mul 2 584 l.tail.length]

theorem radial_input : input.map radial = input.map (assemble g.radix g.m) :=
  List.map_congr_left fun l hl => radial_eq ((input_rows Repair.High.checked l hl).2)

end Submission.Obl.Clifford__trialRealBound.Packed
