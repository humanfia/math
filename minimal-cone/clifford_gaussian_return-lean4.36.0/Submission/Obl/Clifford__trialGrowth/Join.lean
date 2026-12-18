import Submission.Obl.Clifford__trialGrowth.Arrays

/-! # Balanced assembly of the packed arrays

Form pairs of adjacent entries before doubling the radix. This avoids
creating full-size integers at every term of a long cosine series.
-/

set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Series
open Tensor Pack

def pile (b : ℕ) : List ℤ → ℤ
  | [] => 0
  | a::l => a + (2:ℤ)^b * pile b l

def combine (b : ℕ) : List ℤ → List ℤ
  | [] => []
  | [a] => [a]
  | a :: c :: l => (a + (bit b:ℤ)*c) :: combine b l

def collect (b : ℕ) : ℕ → List ℤ → ℤ
  | 0, l => pile b l
  | _+1, [] => 0
  | _+1, [a] => a
  | k+1, a::c::l => collect (b+b) k (combine b (a::c::l))

theorem pile_combine (b : ℕ) (l : List ℤ) :
    pile (b+b) (combine b l) = pile b l := by
  match l with
  | [] => rfl
  | [a] => simp [pile,combine]
  | a::c::l =>
    rw [combine,pile,pile_combine b l,pile,pile,bit_eq,pow_add]
    push_cast
    ring

theorem collect_eq (b k : ℕ) (l : List ℤ) : collect b k l = pile b l := by
  induction k generalizing b l with
  | zero => rfl
  | succ k ih =>
    match l with
    | [] => rfl
    | [a] => simp [collect,pile]
    | a::c::l => rw [collect,ih,pile_combine]

theorem pile_append (b : ℕ) (l u : List ℤ) :
    pile b (l++u) = pile b l + ((2:ℤ)^b)^l.length*pile b u := by
  induction l with
  | nil => simp [pile]
  | cons a l ih =>
    rw [List.cons_append,List.length_cons,pile,ih,pile,pow_succ]
    ring

theorem outer_pile {m i : ℕ} (b : ℕ) (l : List ℤ) (h : i+l.length ≤ m) :
    outer m ((2:ℤ)^b) i l = ((2:ℤ)^b)^(m-(i+l.length)) * pile b l.reverse +
      ((2:ℤ)^b)^(m+(i+1)) * pile b l := by
  induction l generalizing i with
  | nil => simp [outer,pile]
  | cons a l ih =>
    rw [List.length_cons] at h
    rw [outer,ih (by omega),List.reverse_cons,pile_append,List.length_reverse,pile,pile,pile,
      List.length_cons,show i+(l.length+1)=i+1+l.length by omega]
    have he : ((2:ℤ)^b)^(m-(i+1)) =
        ((2:ℤ)^b)^(m-(i+1+l.length))*((2:ℤ)^b)^l.length := by
      rw [←pow_add,show m-(i+1+l.length)+l.length=m-(i+1) by omega]
    rw [he,show m+(i+1+1)=m+(i+1)+1 by omega,pow_succ _ (m+(i+1))]
    ring

def assemble (b m : ℕ) (l : List ℤ) : ℤ :=
  slide (b*(m-l.tail.length)) (collect b 16 (l.tail.reverse ++ l))

theorem assemble_eq (b m : ℕ) {l : List ℤ} (h : l.length ≤ m+1) :
    assemble b m l = place b m l := by
  rw [assemble,slide_eq,pow_mul,collect_eq,pile_append,List.length_reverse,place_eq,sym]
  cases l with
  | nil => simp [outer,pile]
  | cons a l =>
    rw [List.length_cons] at h
    rw [List.tail_cons,List.headD_cons,pile,outer_pile _ _ (by omega),zero_add,
      mul_add,←mul_assoc _ _ (a+_),←pow_add,Nat.sub_add_cancel (by omega),pow_succ]
    ring

def code (r : Grid) (i j : ℕ) (L : Rows) :=
  assemble (r.radix*r.width) r.n
    (repeatDiff j (L.map (fun l => assemble r.radix r.m (repeatDiff i l))))

theorem code_eq {r : Grid} {a : ℕ} {L : Rows} (hf : fits r a L) (i j : ℕ) :
    code r i j L = number r i j L := by
  obtain ⟨hn,hm⟩ := fits_iff.mp hf
  rw [code,number,assemble_eq _ _ ((repeat_length _ _).trans (by simpa))]
  refine congrArg _ (congrArg (repeatDiff j) (List.map_congr_left fun l hl => ?_))
  exact assemble_eq _ _ ((repeat_length _ _).trans (hm l hl).1)


def inspect (r : Grid) (a : ℕ) (L : Rows) (i j : ℕ) : Bool :=
  decide (r.k ≤ r.b) && decide (height r a i j < bit r.b) &&
    check r.b ((2*r.n+1)*r.width) r.k (code r i j L)

theorem inspected {r : Grid} {a i j : ℕ} {L : Rows} (hf : fits r a L) (hc : inspect r a L i j) :
    checkArray r a L i j := by
  unfold inspect at hc
  rw [code_eq hf] at hc
  exact hc

end Submission.Obl.Clifford__trialGrowth.Series
