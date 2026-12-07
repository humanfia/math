-- Adapted from: here:o080
import Submission.Lib.RectangularDiagrams

namespace Submission.Lib.GridMoveCalculus

open Equiv Function

/-- An adjacent exchange of ranks. The relation on labels specifies which ordered
pairs may cross during the reordering. -/
inductive Exchange {ι : Type*} {n : ℕ} [DecidableEq ι] (allowed : ι → ι → Prop)
    (rank : ι ≃ Fin n) : (ι ≃ Fin n) → Prop where
  | adjacent (a b : ι) (next : (rank a).val + 1 = (rank b).val) (ok : allowed a b) :
      Exchange allowed rank ((swap a b).trans rank)

private theorem inversion_of_ne {ι : Type*} {n : ℕ} (p q : ι ≃ Fin n) (hne : p ≠ q) :
    ∃ a b, (p a).val + 1 = (p b).val ∧ q b < q a := by
  cases n with
  | zero => exact (hne (Subsingleton.elim ..)).elim
  | succ n =>
    by_contra! h
    let f := p.symm.trans q
    have hm : StrictMono f := by
      apply Fin.strictMono_iff_lt_succ.mpr
      intro i
      have hle := h (p.symm i.castSucc) (p.symm i.succ) (by simp)
      apply lt_of_le_of_ne hle
      exact fun e => Fin.castSucc_lt_succ.ne (f.injective e)
    have he := hm.range_inj_of_wellFoundedLT (strictMono_id (α := Fin (n+1)))
    have hf : (⇑f) = id := he.mp (by rw [f.surjective.range_eq, Set.range_id])
    apply hne
    apply Equiv.ext
    intro a
    have := congrFun hf (p a)
    simpa [f] using this.symm

/-- Reversing two adjacent ranks creates no inversion except between those two ranks. -/
private theorem old_lt_of_new_lt {ι : Type*} [DecidableEq ι] {n : ℕ} (p : ι ≃ Fin n)
    {a b s t : ι} (next : (p a).val + 1 = (p b).val)
    (h : p (swap a b s) < p (swap a b t)) (except : s ≠ b ∨ t ≠ a) :
    p s < p t := by
  have ne : a ≠ b := by rintro rfl; omega
  let k (x : ι) := (p x).val
  have inj : Injective k := Fin.val_injective.comp p.injective
  change k a + 1 = k b at next
  change k (swap a b s) < k (swap a b t) at h
  change k s < k t
  simp only [swap_apply_def] at h
  split_ifs at h <;> subst_vars <;> simp_all only [ne_eq, not_true_eq_false, false_or,
    or_false] <;> grind [Injective.eq_iff inj]

private noncomputable def inversions {ι : Type*} [Fintype ι] {n : ℕ} (p q : ι ≃ Fin n) :
    Finset (ι × ι) :=
  Finset.univ.filter fun u => p u.1 < p u.2 ∧ q u.2 < q u.1

/-- Every inversion can be removed with adjacent exchanges, crossing only pairs
whose relative order is different at the two ends. -/
theorem exchanges_of_inversions {ι : Type*} [DecidableEq ι] {n : ℕ}
    (allowed : ι → ι → Prop) (p q : ι ≃ Fin n)
    (ok : ∀ a b, p a < p b → q b < q a → allowed a b) :
    Relation.EqvGen (Exchange allowed) p q := by
  let : Fintype ι := Fintype.ofEquiv _ p.symm
  suffices ∀ k, ∀ r : ι ≃ Fin n, (inversions r q).card = k →
      (∀ a b, r a < r b → q b < q a → allowed a b) →
      Relation.EqvGen (Exchange allowed) r q by
    exact this _ p rfl ok
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hk hr
    by_cases eq : r = q
    · subst q; exact .refl _
    obtain ⟨a, b, next, hab⟩ := inversion_of_ne r q eq
    have lt : r a < r b := by change (r a).val < (r b).val; omega
    let s := (swap a b).trans r
    have old (x y : ι) (hxy : s x < s y) (hyx : q y < q x) : r x < r y := by
      apply old_lt_of_new_lt r next hxy
      by_contra! he
      exact hyx.asymm (he.1 ▸ he.2 ▸ hab)
    have hsub : inversions s q ⊂ inversions r q := by
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro u hu
        simp only [inversions, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        exact ⟨old _ _ hu.1 hu.2, hu.2⟩
      · intro e
        have hm : (a,b) ∈ inversions r q := by simp [inversions, lt, hab]
        rw [← e] at hm
        have hbad := (Finset.mem_filter.mp hm).2.1
        simp [s, not_lt_of_gt lt] at hbad
    apply Relation.EqvGen.trans _ s _
      (.rel _ _ (.adjacent a b next (hr a b lt hab)))
    exact ih _ (hk ▸ Finset.card_lt_card hsub) s rfl
      (fun x y hxy hyx => hr x y (old x y hxy hyx) hyx)

end Submission.Lib.GridMoveCalculus

namespace Submission.Lib.GridMoveCalculus

open Equiv Submission.Lib.RectangularDiagrams

/-- Incidence data of a grid before the rows and columns are ranked. -/
structure Incidence (C R : Type*) where
  x : C ≃ R
  o : C ≃ R
  separate : ∀ c, x c ≠ o c

namespace Incidence

variable {C R : Type*} (D : Incidence C R) {n : ℕ+}

def grid (col : C ≃ Fin n.val) (row : R ≃ Fin n.val) : Grid where
  size := n
  xRow := (col.symm.trans D.x).trans row
  oRow := (col.symm.trans D.o).trans row
  separate _ := fun e => D.separate _ (row.injective e)

def transpose : Incidence R C where
  x := D.x.symm
  o := D.o.symm
  separate r := by
    intro h
    apply D.separate (D.x.symm r)
    rw [D.x.apply_symm_apply, h, D.o.apply_symm_apply]

theorem grid_transpose (col : C ≃ Fin n.val) (row : R ≃ Fin n.val) :
    (D.grid col row).transpose = D.transpose.grid row col := rfl

def markRow (b : Bool) : C ≃ R := if b then D.x else D.o

theorem marks_grid (col : C ≃ Fin n.val) (row : R ≃ Fin n.val) (b : Bool) :
    (D.grid col row).marks b =
      Set.range (fun c => ((col c).val, (row (D.markRow b c)).val)) := by
  have rep : (D.grid col row).marks b =
      Set.range (fun i : Fin n.val => (i.val, (row (D.markRow b (col.symm i))).val)) := by
    cases b <;> rfl
  rw [rep]
  ext p
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨col.symm i, by simp only [apply_symm_apply]⟩
  · rintro ⟨c, rfl⟩
    exact ⟨col c, by simp only [symm_apply_apply]⟩

/-- Two columns can exchange with the given row ranking. -/
def compatible (row : R ≃ Fin n.val) (a b : C) : Prop :=
  noninterleaved (row (D.x a)).val (row (D.o a)).val
    (row (D.x b)).val (row (D.o b)).val

private theorem swap_val [DecidableEq C] (col : C ≃ Fin n.val) (a b c : C) :
    (col (swap a b c)).val = swap (col a).val (col b).val (col c).val := by
  by_cases h : c = a
  · subst c; simp
  by_cases h' : c = b
  · subst c; simp
  have ka : (col c).val ≠ (col a).val := fun e => h (col.injective (Fin.ext e))
  have kb : (col c).val ≠ (col b).val := fun e => h' (col.injective (Fin.ext e))
  rw [swap_apply_of_ne_of_ne h h', swap_apply_of_ne_of_ne ka kb]

theorem exchange_column [DecidableEq C] (row : R ≃ Fin n.val) {s t : C ≃ Fin n.val}
    (h : Exchange (D.compatible row) s t) : ColumnMove (D.grid s row) (D.grid t row) := by
  obtain ⟨a,b,next,ok⟩ := h
  refine ColumnMove.commute (G := D.grid s row) (H := D.grid _ row)
    (s a) (s b) next ?_ rfl ?_
  · change noninterleaved (row (D.x (s.symm (s a)))).val (row (D.o (s.symm (s a)))).val
      (row (D.x (s.symm (s b)))).val (row (D.o (s.symm (s b)))).val
    simpa only [compatible, symm_apply_apply] using ok
  · intro color
    rw [D.marks_grid, D.marks_grid, ← Set.range_comp]
    apply congrArg Set.range
    funext c
    exact Prod.ext (swap_val s a b c) rfl

private theorem map_chain {A B : Type*} {r : A → A → Prop} {s : B → B → Prop}
    (f : A → B) (step : ∀ a b, r a b → s (f a) (f b)) {a b : A}
    (h : Relation.EqvGen r a b) : Relation.EqvGen s (f a) (f b) := by
  induction h with
  | rel a b h => exact .rel _ _ (step a b h)
  | refl _ => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ h₁ h₂ => exact .trans _ _ _ h₁ h₂

/-- Change the linear order of all columns at once. Only the pairs that
reverse order have to satisfy the noninterleaving test. -/
theorem reorder_columns (c d : C ≃ Fin n.val) (r : R ≃ Fin n.val)
    (ok : ∀ a b, c a < c b → d b < d a → D.compatible r a b) :
    Relation.EqvGen Move (D.grid c r) (D.grid d r) := by
  classical
  exact map_chain (fun k => D.grid k r) (fun _ _ h => .columns (D.exchange_column r h))
    (exchanges_of_inversions _ c d ok)

theorem reorder_rows (c : C ≃ Fin n.val) (r s : R ≃ Fin n.val)
    (ok : ∀ a b, r a < r b → s b < s a → D.transpose.compatible c a b) :
    Relation.EqvGen Move (D.grid c r) (D.grid c s) := by
  classical
  exact map_chain (D.grid c) (fun _ _ h => .rows (D.transpose.exchange_column c h))
    (exchanges_of_inversions _ r s ok)

end Incidence

end Submission.Lib.GridMoveCalculus
