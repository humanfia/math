import Submission.Obl.Clifford__trialGrowth.Basis

open Set
open scoped ContDiff
set_option autoImplicit false
namespace Submission.Obl.Clifford__trialGrowth.Series
open Tensor Pack

abbrev Rows := List (List ℤ)

def repeatDiff {M : Type*} [AddCommGroup M] : ℕ → List M → List M
  | 0, l => l
  | i+1, l => diff (repeatDiff i l)

def number (r : Grid) (i j : ℕ) (L : Rows) : ℤ :=
  place (r.radix*r.width) r.n
    (repeatDiff j (L.map (fun l => place r.radix r.m (repeatDiff i l))))

section
variable {M N : Type*} [AddCommGroup M] [AddCommGroup N]

theorem repeat_length (i : ℕ) (l : List M) : (repeatDiff i l).length ≤ l.length := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [repeatDiff,length_diff]; omega

theorem map_repeat (f : M →+ N) (i : ℕ) (l : List M) :
    (repeatDiff i l).map f = repeatDiff i (l.map f) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [repeatDiff,map_diff,ih,repeatDiff]

end

noncomputable section

def row (m i : ℕ) (l : List ℤ) : Poly :=
  sym m (axis (1,0)) (repeatDiff i (l.map (Int.castRingHom Poly)))

def entry (r : Grid) (i j : ℕ) (L : Rows) : Poly :=
  sym r.n (axis (0,1)) (repeatDiff j (L.map (row r.m i)))

def scalar (i : ℕ) (l : List ℤ) (s : ℝ) :=
  run (repeatDiff i (l.map (Int.castRingHom ℝ))) s

def func (i j : ℕ) (L : Rows) (s t : ℝ) :=
  run (repeatDiff j (L.map (fun l => scalar i l s))) t

theorem number_eq (r : Grid) (i j : ℕ) (L : Rows) :
    enc r.radix r.width (entry r i j L) = number r i j L := by
  let f := (enc r.radix r.width).toRingHom
  have hv : f (axis (0,1)) = (2:ℤ)^(r.radix*r.width) := by
    change enc _ _ _ = _
    rw [axis,enc_single,loc]
    simp [pow_mul]
  have hu : f (axis (1,0)) = (2:ℤ)^r.radix := by
    change enc _ _ _ = _
    rw [axis,enc_single,loc]
    simp
  have hr (l : List ℤ) : f (row r.m i l) = place r.radix r.m (repeatDiff i l) := by
    rw [row,sym_map,hu,place_eq]
    congr 1
    change List.map f.toAddMonoidHom _ = _
    rw [map_repeat,List.map_map]
    change repeatDiff i (List.map (fun x : ℤ => f (x:Poly)) l) = _
    simp only [map_intCast,Int.cast_id]
    exact congrArg _ (List.map_id l)
  change f (entry r i j L) = _
  rw [entry,sym_map,hv,number,place_eq]
  congr 1
  change List.map f.toAddMonoidHom _ = _
  rw [map_repeat,List.map_map]
  exact congrArg (repeatDiff j) (List.map_congr_left fun l _ => hr l)

variable {m n a i j : ℕ} {L : Rows} {s t : ℝ}

theorem eval_row (i : ℕ) {l : List ℤ} (hl : l.length ≤ m+1)
    (hs : s ∈ Icc (0:ℝ) 1) (y : ℂ) :
    eval (wave s) y (row m i l) = wave s ^ m * (scalar i l s : ℂ) := by
  let f := (eval (wave s) y).toRingHom
  have he : f (axis (1,0)) = wave s := by
    change eval _ _ _ = _
    rw [axis,eval_single]
    simp
  change f (row _ _ _) = _
  have hc : List.map f.toAddMonoidHom (repeatDiff i (l.map (Int.castRingHom Poly))) =
      (repeatDiff i (l.map (Int.castRingHom ℝ))).map (castScale 1) := by
    rw [map_repeat,map_repeat,List.map_map,List.map_map]
    refine congrArg _ (List.map_congr_left fun a _ => ?_)
    simp [castScale]
  rw [row,sym_map,he]
  change sym _ _ (List.map f.toAddMonoidHom _) = _
  have hh := (repeat_length i (l.map (Int.castRingHom ℝ))).trans
    ((List.length_map (f := Int.castRingHom ℝ)).le.trans hl)
  rw [hc,sym_eq _ _ _ hs hh,mul_one]
  rfl

theorem eval_entry (r : Grid) (i j : ℕ) (L : Rows)
    (hn : L.length ≤ r.n+1) (hm : ∀ l ∈ L, l.length ≤ r.m+1)
    (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) :
    eval (wave s) (wave t) (entry r i j L) =
      wave s ^ r.m * wave t ^ r.n * (func i j L s t : ℂ) := by
  let f := (eval (wave s) (wave t)).toRingHom
  have he : f (axis (0,1)) = wave t := by
    change eval _ _ _ = _
    rw [axis,eval_single]
    simp
  change f (entry _ _ _ _) = _
  let u := L.map (fun l => scalar i l s)
  have hc : List.map f.toAddMonoidHom (repeatDiff j (L.map (row r.m i))) =
      (repeatDiff j u).map (castScale (wave s^r.m)) := by
    unfold u
    rw [map_repeat,map_repeat,List.map_map,List.map_map]
    exact congrArg _ (List.map_congr_left fun l hl => eval_row i (hm l hl) hs (wave t))
  rw [entry,sym_map,he]
  change sym _ _ (List.map f.toAddMonoidHom _) = _
  have hh : (repeatDiff j u).length ≤ r.n+1 := (repeat_length _ _).trans
    (by simpa [u] using hn)
  rw [hc,sym_eq _ _ _ ht hh,mul_comm (wave t^r.n)]
  rfl


end

def diffSize (n i a : ℕ) := ((n+1)*(4*(n+2)))^i*a

def oneSize (n i a : ℕ) := (2*n+1)*((2*n+1)*diffSize n i a)

def height (r : Grid) (a i j : ℕ) := oneSize r.n j (oneSize r.m i a)

def fits (r : Grid) (a : ℕ) (L : Rows) : Bool :=
  decide (L.length ≤ r.n+1) &&
    L.all (fun l => decide (l.length ≤ r.m+1) && l.all (fun x => x.natAbs ≤ a))

def checkArray (r : Grid) (a : ℕ) (L : Rows) (i j : ℕ) : Bool :=
  decide (r.k ≤ r.b) && decide (height r a i j < bit r.b) &&
    check r.b ((2*r.n+1)*r.width) r.k (number r i j L)

variable {r : Grid} {a : ℕ} {L : Rows}

theorem fits_iff :
    fits r a L ↔ L.length ≤ r.n+1 ∧
      ∀ l ∈ L, l.length ≤ r.m+1 ∧ ∀ x ∈ l, x.natAbs ≤ a := by
  simp [fits]

theorem repeat_data {u v n : ℕ} {l : List Poly}
    (hl : l.length ≤ n+1) (h : ∀ p ∈ l, Data p u v a) (i : ℕ) :
    ∀ p ∈ repeatDiff i l, Data p u v (diffSize n i a) := by
  induction i with
  | zero => simpa only [diffSize,pow_zero,one_mul,repeatDiff] using h
  | succ i ih =>
    have hh := diff_data ((repeat_length _ _).trans hl) ih
    simpa only [diffSize,pow_succ',mul_assoc,repeatDiff] using hh

theorem row_data {m : ℕ} {l : List ℤ} (i : ℕ) (hl : l.length ≤ m+1)
    (ha : ∀ x ∈ l, x.natAbs ≤ a) : Data (row m i l) (2*m) 0 (oneSize m i a) := by
  have h₁ : ∀ p ∈ l.map (Int.castRingHom Poly), Data p 0 0 a := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
    change Data (x : Poly) 0 0 _
    rw [AddMonoidAlgebra.intCast_def,Int.cast_id]
    have h0 : (0 : Tensor.Index) ∈ box 0 0 := (mem_box ..).mpr ⟨le_rfl,le_rfl⟩
    exact (Data.single h0 x).widen le_rfl le_rfl (ha x hx)
  have h₂ : (l.map (Int.castRingHom Poly)).length ≤ m+1 := by simpa
  have h₃ := sym_data (1,0) ((repeat_length i _).trans h₂) (repeat_data h₂ h₁ i)
  simpa only [oneSize,row,Series.size,mul_one,mul_zero,zero_add,add_zero,one_mul] using h₃

theorem entry_data (i j : ℕ) (hf : fits r a L) :
    Data (entry r i j L) (2*r.m) (2*r.n) (height r a i j) := by
  obtain ⟨hn,hm⟩ := fits_iff.mp hf
  have h₁ : ∀ p ∈ L.map (row r.m i), Data p (2*r.m) 0 (oneSize r.m i a) := by
    intro p hp
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hp
    exact row_data i (hm l hl).1 (hm l hl).2
  have h₂ : (L.map (row r.m i)).length ≤ r.n+1 := by simpa
  have h₃ := sym_data (0,1) ((repeat_length j _).trans h₂) (repeat_data h₂ h₁ j)
  simpa only [height,oneSize,entry,Series.size,mul_one,mul_zero,zero_add,add_zero,one_mul]
    using h₃

theorem entry_holds (i j : ℕ) (hf : fits r a L) (hc : checkArray r a L i j) :
    r.Holds (entry r i j L) (number r i j L) := by
  simp only [checkArray,Bool.and_eq_true,decide_eq_true_eq,bit_eq] at hc
  refine ⟨?_,number_eq ..⟩
  rw [Grid.size,bit_eq]
  exact (entry_data i j hf).refine (show 2*r.m < r.width by unfold Grid.width; omega)
    hc.1.1 hc.1.2 (by rw [show r.b+2=r.radix from rfl,number_eq]; exact hc.2)


end Submission.Obl.Clifford__trialGrowth.Series
