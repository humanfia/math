-- Adapted from: here:o055
import Submission.Lib.RectangularDiagrams
import Submission.Lib.InteriorStabilization

/-! Cyclic permutations of the rows of an oriented rectangular grid give
conjugations of its Artin braid reading. -/

namespace Submission.Lib.GridRowRotation

open Submission.Lib.ArtinMarkov Submission.Lib.RectangularDiagrams
open Submission.Lib.InteriorStabilization Submission.Lib.BraidBands

abbrev adjacent (n i : ℕ) := generator n (i+1)

def up (n i : ℕ) : ℕ → Braid n
  | 0 => 1
  | k+1 => (adjacent n i)⁻¹ * up n (i+1) k

theorem up_zero (n i : ℕ) : up n i 0 = 1 := rfl

theorem up_succ (n i k : ℕ) : up n i (k+1) = (adjacent n i)⁻¹ * up n (i+1) k := rfl

theorem adjacent_eq {n i : ℕ} (h : i+1 < n) :
    adjacent n i = crossing ⟨(i+1 : ℕ), Nat.succ_pos _, h⟩ := by
  delta adjacent generator
  exact dite_eq_left ⟨Nat.succ_pos _, h⟩

theorem adjacent_far {i j n : ℕ} (h : i+1 < j) : Commute (adjacent n i) (adjacent n j) := by
  delta adjacent generator
  split <;> split
  · exact crossing_far _ _ (by change i+1+1 < j+1; omega)
  · exact Commute.one_right _
  · exact Commute.one_left _
  · exact Commute.one_left _

theorem adjacent_three {i n : ℕ} (h : i+2 < n) :
    adjacent n i * adjacent n (i+1) * adjacent n i =
      adjacent n (i+1) * adjacent n i * adjacent n (i+1) := by
  let a : Letter n := ⟨(i+1 : ℕ), Nat.succ_pos _, by change i+1 < n; omega⟩
  let b : Letter n := ⟨(i+1+1 : ℕ), Nat.succ_pos _, h⟩
  have ha : adjacent n i = crossing a := adjacent_eq (by omega)
  have hb : adjacent n (i+1) = crossing b := adjacent_eq h
  rw [ha, hb]
  exact crossing_three _ _ (by change (0:ℤ) < (i+1 : ℕ); positivity) (by simp [a, b])

/-- Artin value at fixed index. Extending the value by one outside the generator
range lets the word formulas apply to sublists without transporting validity proofs. -/
def letter (n : ℕ) (g : ℤ) : Braid n :=
  if hg : 0 < g.natAbs ∧ g.natAbs < n then crossing ⟨g,hg⟩ else 1

def value (n : ℕ) (w : List ℤ) : Braid n := (w.map (letter n)).prod

theorem value_append (n : ℕ) (u v : List ℤ) : value n (u ++ v) = value n u * value n v := by
  simp only [value, List.map_append, List.prod_append]

theorem value_spell {n : ℕ} (w : Word n) : value n (spell w) = braidValue w := by
  change ((w.toList.map Subtype.val).map (letter n)).prod = FreeMonoid.lift crossing w
  rw [FreeMonoid.lift_apply, List.map_map]
  apply congrArg List.prod
  apply List.map_congr_left
  intro g hg
  change letter n g.val = crossing g
  exact dite_eq_left g.property

theorem value_valid {n : ℕ} (w : List ℤ) (hw : WordValid n w) :
    value n w = braidValue (readWord w hw) := by
  exact (congrArg (value n) (spell_readWord w hw).symm).trans (value_spell (readWord w hw))

theorem letter_nat (n i : ℕ) : letter n (i : ℤ) = generator n i := rfl

theorem letter_neg (n : ℕ) (g : ℤ) : letter n (-g) = (letter n g)⁻¹ := by
  by_cases hg : 0 < g.natAbs ∧ g.natAbs < n
  · have hn : 0 < (-g).natAbs ∧ (-g).natAbs < n := by simpa using hg
    delta letter
    rw [dite_eq_left hn, dite_eq_left hg]
    exact crossing_opposite ⟨g,hg⟩
  · have hn : ¬(0 < (-g).natAbs ∧ (-g).natAbs < n) := by simpa using hg
    delta letter
    rw [dite_eq_right hn, dite_eq_right hg, inv_one]

theorem value_inverse (n : ℕ) (w : List ℤ) : value n (inverseWord w) = (value n w)⁻¹ := by
  induction w with
  | nil => change (1 : Braid n) = 1⁻¹; rw [inv_one]
  | cons g w ih =>
    rw [inverseWord_cons, value_append, ih]
    simp [value, letter_neg]

theorem run_up (n i k : ℕ) :
    value n ((List.range' (i+1) k).map (fun j : ℕ => -(j : ℤ))) =
      up n i k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, up_succ]
    change letter n (-(i+1 : ℕ) : ℤ) * _ = _ * _
    rw [letter_neg, letter_nat, ← ih]
    rfl

theorem underpass_up (n i k : ℕ) :
    value n (Grid.underpass (i+1) (i+k+1)) = up n i k := by
  have h : i+1 ≤ i+k+1 := by omega
  delta Grid.underpass
  rw [ite_eq_left h, show i+k+1-(i+1) = k by omega, run_up]

theorem underpass_down (n i k : ℕ) :
    value n (Grid.underpass (i+k+1) (i+1)) = (up n i k)⁻¹ := by
  cases k with
  | zero => simpa only [Nat.add_zero, up_zero, inv_one] using underpass_up n i 0
  | succ k =>
    rw [← run_up, ← value_inverse]
    delta Grid.underpass inverseWord
    rw [ite_eq_right (by omega), show i+(k+1)+1-(i+1) = k+1 by omega, ← List.map_reverse, List.map_map]
    simp [Function.comp_def]

def path (n p q : ℕ) : Braid n := value n (Grid.underpass (p+1) (q+1))

def across (n : ℕ) : Braid n := up n 0 (n-1)

theorem up_add (n i k l : ℕ) : up n i (k+l) = up n i k * up n (i+k) l := by
  induction k generalizing i with
  | zero => simp only [Nat.zero_add, Nat.add_zero, up_zero, one_mul]
  | succ k ih =>
    rw [Nat.succ_add, up_succ, up_succ, ih, mul_assoc]
    rw [show i+1+k=i+(k+1) by omega]

theorem path_up (n i k : ℕ) : path n i (i+k) = up n i k := underpass_up ..
theorem path_down (n i k : ℕ) : path n (i+k) i = (up n i k)⁻¹ := underpass_down ..

theorem path_prefix (n p q : ℕ) :
    path n p q = (up n 0 p)⁻¹ * up n 0 q := by
  rcases le_total p q with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [path_up, up_add, Nat.zero_add]
    group
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [path_down, up_add, Nat.zero_add]
    group

theorem path_trans (n p q r : ℕ) : path n p q * path n q r = path n p r := by
  simp only [path_prefix]; group

theorem path_enter (n p : ℕ) : path n p 0 * across n = path n p (n-1) := by
  simpa only [path, across, Nat.zero_add] using
    (show path n p 0 * up n 0 (n-1) = path n p (n-1) by
      rw [← path_up, Nat.zero_add, path_trans])

theorem path_exit (n q : ℕ) : across n * path n (n-1) q = path n 0 q := by
  delta across
  rw [← path_up, Nat.zero_add, path_trans]

theorem up_far {n i j : ℕ} (h : j+1 < i) (k : ℕ) :
    Commute (adjacent n j)⁻¹ (up n i k) := by
  induction k generalizing i with
  | zero => exact Commute.one_right _
  | succ k ih =>
    rw [up_succ]
    exact (adjacent_far h).inv_left.inv_right.mul_right (ih (by omega))

theorem up_crossing {n i j k : ℕ} (hij : i ≤ j) (hjk : j+2 ≤ i+k) (hn : i+k < n) :
    (adjacent n (j+1))⁻¹ * up n i k = up n i k * (adjacent n j)⁻¹ := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rcases hij.eq_or_lt with rfl | hij
    · obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
      let x := (adjacent n i)⁻¹
      let y := (adjacent n (i+1))⁻¹
      let rest := up n (i+2) l
      have hxy : x*y*x=y*x*y := by
        simpa [x,y,mul_assoc] using congrArg Inv.inv (adjacent_three (n := n) (i := i) (by omega))
      have hrest : Commute x rest := up_far (by omega) _
      rw [up_succ, up_succ]
      change y * (x * (y * rest)) = (x * (y * rest)) * x
      calc
        _ = (y*x*y)*rest := by group
        _ = (x*y)*(x*rest) := by rw [← hxy]; group
        _ = _ := by rw [hrest.eq]; group
    · rw [up_succ]
      have hc := (adjacent_far (n := n) (show i+1 < j+1 by omega)).inv_left.inv_right.symm
      rw [← mul_assoc, hc.eq, mul_assoc, ih (i := i+1) (by omega) (by omega) (by omega), ← mul_assoc]

theorem up_shift {n i k : ℕ} (h : i+k+1 < n) :
    up n (i+1) k * across n = across n * up n i k := by
  induction k generalizing i with
  | zero => simp only [up_zero, one_mul, mul_one]
  | succ k ih =>
    rw [up_succ, up_succ n i, mul_assoc, ih (i := i+1) (by omega), ← mul_assoc]
    have hs : (adjacent n (i+1))⁻¹ * across n = across n * (adjacent n i)⁻¹ :=
      up_crossing (i := 0) (by omega) (by omega) (by omega)
    rw [hs, mul_assoc]

theorem path_shift {n p q : ℕ} (hp : p+1 < n) (hq : q+1 < n) :
    path n (p+1) (q+1) * across n = across n * path n p q := by
  rcases le_total p q with h | h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show p+k+1=p+1+k by omega, path_up, path_up]
    exact up_shift hq
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show q+k+1=q+1+k by omega, path_down, path_down]
    have he := up_shift (i := q) (k := k) hp
    calc
      _ = (up n (q+1) k)⁻¹ * (across n * up n q k) * (up n q k)⁻¹ := by group
      _ = _ := by rw [← he]; group

theorem eq_of_marks {G H : Grid} (hs : H.size = G.size)
    (hm : ∀ b, H.marks b = G.marks b) : H = G := by
  obtain ⟨n, x, o, h⟩ := G
  obtain ⟨m, y, p, h'⟩ := H
  change m = n at hs
  subst m
  have hmark (b : Bool) (c : Fin n.val) :
      (if b then y c else p c) = (if b then x c else o c) := by
    have hmem := (hm b).le (Set.mem_range_self c)
    obtain ⟨d, hd⟩ := hmem
    have hdc : d = c := Fin.ext (congrArg Prod.fst hd)
    subst d
    exact Fin.ext (congrArg Prod.snd hd).symm
  have hy : y = x := Equiv.ext (fun c => hmark true c)
  have hp : p = o := Equiv.ext (fun c => hmark false c)
  subst y
  subst p
  rfl

def inCut (a b k : ℕ) : Prop := if a < b then a < k ∧ k ≤ b else a < k ∨ k ≤ b

theorem mem_active (G : Grid) (r : G.Slot) (k : ℕ) :
    r ∈ G.active k ↔ inCut (G.xRow.symm r).val (G.oRow.symm r).val k := by
  delta Grid.active inCut
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]

def shift (m : ℕ+) (k : ℕ) : Equiv.Perm (Fin m.val) :=
  letI : NeZero m.val := ⟨m.property.ne'⟩
  Equiv.addRight (⟨k % m.val, Nat.mod_lt _ m.property⟩ : Fin m.val)

def top (m : ℕ+) : Fin m.val := ⟨m.val-1, Nat.sub_lt m.property (Nat.zero_lt_succ 0)⟩

theorem shift_val (m : ℕ+) (k : ℕ) (r : Fin m.val) :
    (shift m k r).val = (r.val+k)%m.val := Nat.add_mod_mod ..

theorem one_val (m : ℕ+) (r : Fin m.val) :
    (shift m 1 r).val = if r = top m then 0 else r.val+1 := by
  rw [shift_val]
  split_ifs with h
  · have : r.val+1 = m.val := by rw [h]; have := m.property; change m.val-1+1 = m.val; omega
    rw [this, Nat.mod_self]
  · have hne : r.val ≠ m.val-1 := fun e => h (Fin.ext e)
    rw [Nat.mod_eq_of_lt (by have := r.isLt; omega)]

def roll (G : Grid) (k : ℕ) : Grid where
  size := G.size
  xRow := G.xRow.trans (shift G.size k)
  oRow := G.oRow.trans (shift G.size k)
  separate c e := G.separate c ((shift G.size k).injective e)

theorem roll_x (G : Grid) (k : ℕ) (c : G.Slot) :
    (roll G k).xRow c = shift G.size k (G.xRow c) := rfl

theorem roll_o (G : Grid) (k : ℕ) (c : G.Slot) :
    (roll G k).oRow c = shift G.size k (G.oRow c) := rfl

theorem roll_mem (G : Grid) (k j : ℕ) (r : G.Slot) :
    r ∈ (roll G k).active j ↔ (shift G.size k).symm r ∈ G.active j := by
  erw [mem_active, mem_active G]
  rfl

theorem roll_active (G : Grid) (k j : ℕ) :
    (roll G k).active j = (G.active j).map (shift G.size k).toEmbedding := by
  ext r
  change r ∈ (roll G k).active j ↔ r ∈ (G.active j).map _
  erw [roll_mem, Finset.mem_map_equiv]
  rfl

theorem roll_index (G : Grid) (k : ℕ) : (roll G k).index = G.index := by
  delta Grid.index
  erw [roll_active, Finset.card_map]

theorem eq_grid {m : ℕ+} {x o y p : Equiv.Perm (Fin m.val)} {h h'}
    (hx : ∀ c, x c = y c) (ho : ∀ c, o c = p c) : (Grid.mk m x o h) = (Grid.mk m y p h') := by
  obtain rfl := Equiv.ext hx
  obtain rfl := Equiv.ext ho
  rfl

theorem roll_zero (G : Grid) : roll G 0 = G := by
  obtain ⟨m,x,o,h⟩ := G
  apply eq_grid <;> intro c <;> apply Fin.ext <;>
    exact (shift_val m 0 _).trans (by rw [Nat.add_zero, Nat.mod_eq_of_lt (Fin.isLt _) ]; rfl)

theorem shift_succ (m : ℕ+) (k : ℕ) (r : Fin m.val) :
    shift m 1 (shift m k r) = shift m (k+1) r := by
  apply Fin.ext
  rw [shift_val, shift_val, shift_val, Nat.mod_add_mod, Nat.add_assoc]

theorem roll_succ (G : Grid) (k : ℕ) : roll (roll G k) 1 = roll G (k+1) := by
  obtain ⟨m,x,o,h⟩ := G
  apply eq_grid <;> intro c <;> exact shift_succ m k _

theorem transpose_marks (G : Grid) (k : ℕ) (b : Bool) :
    (roll G k).transpose.marks b =
      (fun p : ℕ × ℕ => ((p.1+k)%G.size.val,p.2)) '' G.transpose.marks b := by
  ext p
  constructor
  · rintro ⟨r,rfl⟩
    refine ⟨_, ⟨(shift G.size k).symm r,rfl⟩, Prod.ext ?_ ?_⟩
    · exact (shift_val G.size k _).symm.trans (congrArg Fin.val ((shift G.size k).apply_symm_apply r))
    · cases b <;> rfl
  · rintro ⟨_, ⟨r,rfl⟩, rfl⟩
    refine ⟨shift G.size k r, Prod.ext (shift_val ..) ?_⟩
    cases b
    · change (G.oRow.symm ((shift G.size k).symm ((shift G.size k) r))).val = _
      erw [Equiv.symm_apply_apply]; rfl
    · change (G.xRow.symm ((shift G.size k).symm ((shift G.size k) r))).val = _
      erw [Equiv.symm_apply_apply]; rfl

theorem of_transpose_marks (G H : Grid) (k : ℕ) (size : H.transpose.size = G.transpose.size)
    (marks : ∀ b, H.transpose.marks b =
      (fun p : ℕ × ℕ => ((p.1 + k) % G.transpose.size.val, p.2)) '' G.transpose.marks b) :
    H = roll G k := by
  have e : H.transpose = (roll G k).transpose :=
    eq_of_marks size (fun b => (marks b).trans (transpose_marks G k b).symm)
  exact congrArg Grid.transpose e

def below {m : ℕ+} (s : Finset (Fin m.val)) (r : Fin m.val) := (s.filter (· < r)).card

theorem below_top {m : ℕ+} {s : Finset (Fin m.val)} (hs : top m ∉ s) : below s (top m) = s.card := by
  apply congrArg Finset.card (Finset.filter_true_of_mem _)
  intro x hx
  have h : x.val ≠ m.val-1 := fun e => hs ((show x = top m from Fin.ext e) ▸ hx)
  change x.val < m.val-1
  have := x.isLt
  omega

theorem below_one_top {m : ℕ+} (s : Finset (Fin m.val)) :
    below (s.map (shift m 1).toEmbedding) (shift m 1 (top m)) = 0 := by
  have h : (shift m 1 (top m)).val = 0 := by simp [one_val]
  simp only [below, Fin.lt_def, h, Nat.not_lt_zero, Finset.filter_false, Finset.card_empty]

theorem below_one_other {m : ℕ+} (s : Finset (Fin m.val)) {r : Fin m.val} (hr : r ≠ top m) :
    below (s.map (shift m 1).toEmbedding) (shift m 1 r) =
      below s r + (if top m ∈ s then 1 else 0) := by
  have htop : ¬ (top m < r) := by change ¬(m.val-1 < r.val); have := r.isLt; omega
  have hcmp (x : Fin m.val) : shift m 1 x < shift m 1 r ↔ x = top m ∨ x < r := by
    rw [Fin.lt_def, one_val, one_val, ite_eq_right hr]
    by_cases hx : x = top m
    · simp [hx]
    · simp only [hx, ↓reduceIte, Nat.add_lt_add_iff_right, false_or, Fin.lt_def]
  have hset : s.filter (fun x => shift m 1 x < shift m 1 r) =
      (if top m ∈ s then insert (top m) (s.filter (· < r)) else s.filter (· < r)) := by
    ext x
    by_cases hx : x = top m
    · subst x; split_ifs <;> simp_all
    · split_ifs <;> simp [hcmp, hx]
  change ((s.map (shift m 1).toEmbedding).filter _).card = _
  rw [Finset.filter_map, Finset.card_map]
  change (s.filter (fun x => shift m 1 x < shift m 1 r)).card = _
  rw [hset]
  split_ifs <;> simp [below, Finset.card_insert_of_notMem, htop]

theorem gauge_update {n : ℕ} {m : ℕ+} (s : Finset (Fin m.val)) (u v : Fin m.val)
    (hu : u ∉ s) (hv : v ∉ s) (huv : u ≠ v) (hn : s.card+1 = n) :
    let e := shift m 1
    let t := s.map e.toEmbedding
    path n (below t (e u)) (below t (e v)) *
        (if top m ∈ insert v s then across n else 1) =
      (if top m ∈ insert u s then across n else 1) * path n (below s u) (below s v) := by
  dsimp only
  have hsize : s.card = n-1 := by omega
  by_cases hut : u = top m
  · subst u
    have hvt : v ≠ top m := huv.symm
    rw [below_one_top, below_one_other s hvt, ite_eq_right hu, Nat.add_zero, below_top hu, hsize,
      ite_eq_left (Finset.mem_insert_self ..), ite_eq_right (by simp [Ne.symm hvt, hu]), mul_one]
    exact (path_exit ..).symm
  by_cases hvt : v = top m
  · subst v
    rw [below_one_top, below_one_other s hut, ite_eq_right hv, Nat.add_zero, below_top hv, hsize,
      ite_eq_left (Finset.mem_insert_self ..), ite_eq_right (by simp [Ne.symm hut, hv]), one_mul]
    exact path_enter ..
  rw [below_one_other s hut, below_one_other s hvt]
  by_cases ht : top m ∈ s
  · have bound (r : Fin m.val) : below s r+1 < n := by
      have htop : ¬ (top m < r) := by change ¬(m.val-1 < r.val); have := r.isLt; omega
      have hlt : below s r < s.card := Finset.card_lt_card (Finset.filter_ssubset.mpr ⟨_,ht,htop⟩)
      omega
    simpa [ht] using path_shift (bound u) (bound v)
  · simp [ht, Ne.symm hvt, Ne.symm hut]

def gauge (G : Grid) (j : ℕ) : Braid G.index :=
  if top G.size ∈ G.active j then across G.index else 1

theorem column_step (G : Grid) (c : G.Slot) :
    value G.index ((roll G 1).columnWord c) * gauge G (c.val+1) =
      gauge G c.val * value G.index (G.columnWord c) := by
  let s := (G.active c.val).erase (G.oRow c)
  let e := shift G.size 1
  have hu : G.oRow c ∉ s := by simp [s]
  have hv : G.xRow c ∉ s := fun h => G.xRow_notMem_active c (Finset.mem_of_mem_erase h)
  have hn : s.card+1 = G.index := by
    dsimp [s]
    rw [Finset.card_erase_of_mem (G.oRow_mem_active c), G.active_card _ c.isLt.le]
    have := G.index_pos
    omega
  have hold : insert (G.oRow c) s = G.active c.val := Finset.insert_erase (G.oRow_mem_active c)
  have hnew : insert (G.xRow c) s = G.active (c.val+1) := (G.active_succ c).symm
  have he := gauge_update s (G.oRow c) (G.xRow c) hu hv (G.separate c).symm hn
  dsimp only at he
  rw [hold,hnew] at he
  have hs : ((roll G 1).active c.val).erase ((roll G 1).oRow c) = s.map e.toEmbedding := by
    erw [roll_active, roll_o, Finset.map_erase]
    rfl
  have eval (K : Grid) (i : K.Slot) (n : ℕ) :
      value n (K.columnWord i) =
        path n (below ((K.active i.val).erase (K.oRow i)) (K.oRow i))
          (below ((K.active i.val).erase (K.oRow i)) (K.xRow i)) := rfl
  erw [eval (roll G 1), eval G, hs, roll_o, roll_x]
  exact he

theorem telescope {M : Type*} [Monoid M] {m : ℕ} (f g : Fin m → M) (t : ℕ → M)
    (h : ∀ i, f i * t (i.val+1) = t i.val * g i) :
    (List.ofFn f).prod * t m = t 0 * (List.ofFn g).prod := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ' f, List.ofFn_succ' g, List.prod_concat, List.prod_concat, mul_assoc]
    have he : f (Fin.last m) * t (m+1) = t m * g (Fin.last m) := h (Fin.last m)
    rw [he, ← mul_assoc]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc) (fun i => h i.castSucc), mul_assoc]

theorem value_blocks {α : Type*} (n : ℕ) (cs : List α) (f : α → List ℤ) :
    value n (cs.flatMap f) = (cs.map (fun c => value n (f c))).prod := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [List.flatMap_cons, value_append, ih, List.map_cons, List.prod_cons]

theorem gauge_wrap (G : Grid) : gauge G G.size.val = gauge G 0 := by
  have h (r : G.Slot) : r ∈ G.active G.size.val ↔ r ∈ G.active 0 := by
    rw [mem_active, mem_active, inCut, inCut]
    have := (G.xRow.symm r).isLt
    have := (G.oRow.symm r).isLt
    split_ifs <;> omega
  unfold gauge
  exact if_congr (h _) rfl rfl

theorem markov_of_conjugate_value {d e : Submission.Lib.RibbonPresentation.Diagram}
    (hd : d.Valid) (he : e.Valid) (hs : d.strands = e.strands)
    (hw : IsConj (value d.strands d.word) (value d.strands e.word)) :
    MarkovStep (toBraid d hd) (toBraid e he) := by
  obtain ⟨n,w⟩ := d
  obtain ⟨m,v⟩ := e
  change n = m at hs
  subst m
  change IsConj (value n w) (value n v) at hw
  rw [value_valid w hd.2, value_valid v he.2] at hw
  exact .conjugate _ hw

theorem one_step (G : Grid) : MarkovStep G.value (roll G 1).value := by
  apply markov_of_conjugate_value
  · exact (roll_index G 1).symm
  · have h := telescope (m := G.size.val) (fun c : G.Slot => value G.index ((roll G 1).columnWord c))
        (fun c => value G.index (G.columnWord c)) (gauge G) (column_step G)
    change IsConj (value G.index ((List.finRange G.size.val).flatMap G.columnWord))
      (value G.index ((List.finRange G.size.val).flatMap (roll G 1).columnWord))
    simp only [List.ofFn_eq_map, gauge_wrap] at h
    erw [← value_blocks G.index (List.finRange G.size.val) (roll G 1).columnWord,
      ← value_blocks G.index (List.finRange G.size.val) G.columnWord] at h
    apply isConj_iff.mpr
    refine ⟨gauge G 0, ?_⟩
    change gauge G 0 * value G.index ((List.finRange G.size.val).flatMap G.columnWord) * _ = _
    rw [← h, mul_inv_cancel_right]
    rfl

theorem roll_chain (G : Grid) (k : ℕ) : Relation.EqvGen BraidMove G.value (roll G k).value := by
  induction k with
  | zero => rw [roll_zero]; exact .refl _
  | succ k ih =>
    rw [← roll_succ G k]
    exact .trans _ _ _ ih (.rel _ _ (.markov (one_step _)))

theorem row_cycle (G H : Grid) (k : ℕ) (size : H.transpose.size = G.transpose.size)
    (marks : ∀ b, H.transpose.marks b =
      (fun p : ℕ × ℕ => ((p.1 + k) % G.transpose.size.val, p.2)) '' G.transpose.marks b) :
    Relation.EqvGen BraidMove G.value H.value := by
  rw [of_transpose_marks G H k size marks]
  exact roll_chain G k

end Submission.Lib.GridRowRotation
