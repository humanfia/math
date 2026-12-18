-- Adapted from o046 x0136:371041e, Clifford__stripDescent/Fast.lean
import Submission.Obl.Clifford__trialRealBound.Euler

/-! # Preparing the inputs to the large numerical certificate

A column of the tensor table is a single integer for all radial
derivatives. The angular derivatives then use the short list of
these integers.
-/
open Finset
set_option autoImplicit false
open Submission.Obl.Clifford__trialGrowth
namespace Submission.Obl.Clifford__trialRealBound.Fast
open Series Tensor Pack Euler

variable {r : Grid} {a i j k : ℕ} {L : Rows}

def changeRow (r : Grid) (k : ℕ) : ℕ → ℤ → ℤ
  | 0,z => z
  | i+1,z => different r.b k r.m (changeRow r k i z)

def inputs (r : Grid) (L : Rows) := L.map (assemble r.radix r.m)


/- The angular stride is already 701384 bits, and it doubles with each
round. Use shifts for these exact multiplications by powers of two. -/
def pairs (b : ℕ) : List ℤ → List ℤ
  | a::z::l => (a + slide b z) :: pairs b l
  | l => l

theorem pairs_eq (b : ℕ) (l : List ℤ) : pairs b l = combine b l := by
  match l with
  | [] => rfl
  | [_] => rfl
  | a::z::l =>
    rw [pairs, combine, pairs_eq b l, slide_eq, bit_eq, Nat.cast_pow, Nat.cast_ofNat]

def layers (b : ℕ) : ℕ → List ℤ → ℤ
  | 0, l => pile b l
  | _+1, [] => 0
  | _+1, [a] => a
  | k+1, a::z::l => layers (b+b) k (pairs b (a::z::l))

theorem layers_eq (b k : ℕ) (l : List ℤ) : layers b k l = collect b k l := by
  induction k generalizing b l with
  | zero => rfl
  | succ k ih =>
    match l with
    | [] => rfl
    | [_] => rfl
    | a::z::l => rw [layers, collect, ih, pairs_eq]

def join (b m : ℕ) (l : List ℤ) :=
  slide (b*(m-l.tail.length)) (layers b 16 (l.tail.reverse ++ l))

theorem join_eq (b m : ℕ) (l : List ℤ) : join b m l = assemble b m l := by
  rw [join, layers_eq, assemble]

def packed (r : Grid) (k : ℕ) (S : List ℤ) (i j : ℕ) :=
  join (r.radix*r.width) r.n (repeatDiff j (S.map (changeRow r k i)))

theorem term_bound {n : ℕ} {l : List ℤ} (hl : l.length ≤ n+1)
    (ha : ∀ x ∈ l, x.natAbs ≤ a) (i : ℕ) :
    ∀ x ∈ repeatDiff i l, |x| ≤ (diffSize n i a:ℤ) := by
  have h₁ : ∀ p ∈ l.map (Int.castRingHom Poly), Data p 0 0 a := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    change Data (x : Poly) 0 0 _
    rw [AddMonoidAlgebra.intCast_def,Int.cast_id]
    have h0 : (0 : Tensor.Index) ∈ box 0 0 := (mem_box ..).mpr ⟨le_rfl,le_rfl⟩
    exact (Data.single h0 x).widen le_rfl le_rfl (ha x hx)
  have h₂ : (l.map (Int.castRingHom Poly)).length ≤ n+1 := by simpa
  have h₃ := repeat_data h₂ h₁ i
  intro x hx
  have hx' := List.mem_map_of_mem (f := (Int.castRingHom Poly).toAddMonoidHom) hx
  rw [map_repeat] at hx'
  have ht := (h₃ _ hx').bound 0
  change |(x:Poly).coeff 0| ≤ _ at ht
  simpa only [AddMonoidAlgebra.intCast_def,Int.cast_id,AddMonoidAlgebra.coeff_single,
    Finsupp.single_eq_same] using ht

theorem change_eq {l : List ℤ} (hl : l.length ≤ r.m+1) (ha : ∀ x ∈ l, x.natAbs ≤ a)
    (hk : 2*r.m < 2^k) (i : ℕ) (hc : diffSize r.m i a < 2^(r.b+1)) :
    changeRow r k i (assemble r.radix r.m l) = place r.radix r.m (repeatDiff i l) := by
  induction i with
  | zero => exact assemble_eq _ _ hl
  | succ i ih =>
    have hd : diffSize r.m i a < 2^(r.b+1) := by
      refine lt_of_le_of_lt ?_ hc
      exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) (Nat.le_succ i))
    rw [changeRow,ih hd,repeatDiff]
    exact different_eq hk ((repeat_length _ _).trans hl) fun x hx =>
      lt_of_le_of_lt (term_bound hl ha i _ hx) (by exact_mod_cast hd)

theorem packed_eq (hf : fits r a L) (hk : 2*r.m < 2^k) (hc : diffSize r.m i a < 2^(r.b+1)) :
    packed r k (inputs r L) i j = number r i j L := by
  obtain ⟨hn,hm⟩ := fits_iff.mp hf
  rw [packed,join_eq,number,inputs,List.map_map,assemble_eq _ _ ((repeat_length _ _).trans (by simpa))]
  refine congrArg _ (congrArg (repeatDiff j) (List.map_congr_left fun l hl => ?_))
  exact change_eq (hm _ hl).1 (hm _ hl).2 hk i hc
