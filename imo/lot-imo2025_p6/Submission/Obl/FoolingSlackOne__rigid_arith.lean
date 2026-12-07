import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_arith`

Arithmetic core of the rigid-chain argument: the two counting conditions
(CI) and (CD) force both chains to have length at least `4`.

Write `c_i` for the cells of the increasing chain and `e_j` for those of the
decreasing chain.  Around a cell `c_i` the `D` cells of the decreasing chain
split into five classes: above-left (`U`), above-right (`A`), below-left
(`B`), below-right (`V`), and the (at most one) cell sharing the row of
`c_i` (`M`).  Hence `D ≤ U + A + B + V + M`.  At an index `i` with
`i ≤ 1` and `L - 2 ≤ i` we have `U = V = 0` by (CI.1), (CI.2), while
`A + B ≤ D - 2` by (CI.3) and `M ≤ 1` because the rows of the decreasing
chain are distinct.  So `L ≤ 3` forces `D ≤ 1`.  Symmetrically `D ≤ 3`
forces `L ≤ 1`.  If both were `≤ 1`, then `n = 2` and two distinct black
cells would form an increasing or decreasing chain of length `2`,
contradicting maximality.  Hence `4 ≤ L` and `4 ≤ D`.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_arith

/-- An injective map hits any value at most once. -/
lemma card_filter_eq_le_one {D n : ℕ} (f : Fin D → Fin n)
    (hf : Function.Injective f) (y : Fin n) :
    (Finset.univ.filter (fun j : Fin D => f j = y)).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro a ha b hb
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  exact hf (ha.trans hb.symm)

/-- In a chain of length `m ≤ 3`, some index is both `≤ 1` and `≥ m - 2`. -/
lemma exists_overlap_index (m : ℕ) (h1 : 1 ≤ m) (h3 : m ≤ 3) :
    ∃ i : Fin m, i.val ≤ 1 ∧ m - 2 ≤ i.val := by
  have hm : m = 1 ∨ m = 2 ∨ m = 3 := by omega
  rcases hm with h | h | h
  · subst h; refine ⟨⟨0, by omega⟩, ?_, ?_⟩ <;> simp
  · subst h; refine ⟨⟨1, by omega⟩, ?_, ?_⟩ <;> simp
  · subst h; refine ⟨⟨1, by omega⟩, ?_, ?_⟩ <;> simp

/-- Five-way split of two pairs of natural numbers: if equal columns force
equal rows, then two cells are related in one of the five relative positions. -/
lemma five_way {a r c s : ℕ} (h : c = s → a = r) :
    (a < r ∧ c < s) ∨ (a < r ∧ s < c) ∨ (r < a ∧ c < s) ∨ (r < a ∧ s < c) ∨ (a = r) := by
  rcases lt_trichotomy a r with hr | hr | hr
  · rcases lt_trichotomy c s with hc | hc | hc
    · exact Or.inl ⟨hr, hc⟩
    · exact absurd (h hc) (by omega)
    · exact Or.inr (Or.inl ⟨hr, hc⟩)
  · exact Or.inr (Or.inr (Or.inr (Or.inr hr)))
  · rcases lt_trichotomy c s with hc | hc | hc
    · exact Or.inr (Or.inr (Or.inl ⟨hr, hc⟩))
    · exact absurd (h hc) (by omega)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hr, hc⟩)))

/-- There is no strict inequality between two elements of `Fin 1`. -/
lemma fin_one_not_lt (i j : Fin 1) : ¬ (i < j) := by
  intro h
  have hij : i = j := Subsingleton.elim i j
  rw [hij] at h
  exact lt_irrefl j h

/-- Two black cells with increasing rows and increasing columns give an
increasing chain of length `2`. -/
lemma exists_inc_pair {n : ℕ} {B : Finset (Imo2025P6.Point n)}
    {p q : Imo2025P6.Point n} (hp : p ∈ B) (hq : q ∈ B)
    (hr : p.1.val < q.1.val) (hc : p.2.val < q.2.val) :
    ∃ (r c : Fin 2 → Fin n), (∀ i, (r i, c i) ∈ B) ∧
      (∀ i j : Fin 2, i < j → r i < r j) ∧
      (∀ i j : Fin 2, i < j → c i < c j) := by
  classical
  refine ⟨fun t => if (t : ℕ) = 0 then p.1 else q.1,
          fun t => if (t : ℕ) = 0 then p.2 else q.2, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hp, hq]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

/-- Two black cells with increasing rows and decreasing columns give a
decreasing chain of length `2`. -/
lemma exists_dec_pair {n : ℕ} {B : Finset (Imo2025P6.Point n)}
    {p q : Imo2025P6.Point n} (hp : p ∈ B) (hq : q ∈ B)
    (hr : p.1.val < q.1.val) (hc : q.2.val < p.2.val) :
    ∃ (r c : Fin 2 → Fin n), (∀ i, (r i, c i) ∈ B) ∧
      (∀ i j : Fin 2, i < j → r i < r j) ∧
      (∀ i j : Fin 2, i < j → c j < c i) := by
  classical
  refine ⟨fun t => if (t : ℕ) = 0 then p.1 else q.1,
          fun t => if (t : ℕ) = 0 then p.2 else q.2, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [hp, hq]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all

end Submission.Obl.FoolingSlackOne__rigid_arith


open Submission.Obl.FoolingSlackOne__rigid_arith

theorem Submission.FoolingSlackOne.rigid_arith : ∀ (n : ℕ), 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → ((∀ i : Fin L, i.val ≤ 1 → (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val ∧ (col2 j).val < (col i).val)).card = 0) ∧ (∀ i : Fin L, L - 2 ≤ i.val → (Finset.univ.filter (fun j : Fin D => (row i).val < (row2 j).val ∧ (col i).val < (col2 j).val)).card = 0) ∧ (∀ i : Fin L, (Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val ∧ (col i).val < (col2 j).val)).card + (Finset.univ.filter (fun j : Fin D => (row i).val < (row2 j).val ∧ (col2 j).val < (col i).val)).card ≤ D - 2)) → ((∀ j : Fin D, j.val ≤ 1 → (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val ∧ (col2 j).val < (col i).val)).card = 0) ∧ (∀ j : Fin D, D - 2 ≤ j.val → (Finset.univ.filter (fun i : Fin L => (row2 j).val < (row i).val ∧ (col i).val < (col2 j).val)).card = 0) ∧ (∀ j : Fin D, (Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val ∧ (col i).val < (col2 j).val)).card + (Finset.univ.filter (fun i : Fin L => (row2 j).val < (row i).val ∧ (col2 j).val < (col i).val)).card ≤ L - 2)) → 4 ≤ L ∧ 4 ≤ D := by
  intro n hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hmem1 hrowinc hcolinc hmem2 hrow2inc hcol2dec hLmax hDmax hLD hEss hCI hCD
  classical
  have hrow2inj : Function.Injective row2 := StrictMono.injective hrow2inc
  have hrowinj' : Function.Injective row := StrictMono.injective hrowinc
  -- The board is non-empty, hence both chains have length at least one.
  have hBpos : 0 < all_black.card := by omega
  obtain ⟨p0, hp0⟩ := Finset.card_pos.mp hBpos
  have hL1 : 1 ≤ L :=
    hLmax 1 (fun _ => p0.1) (fun _ => p0.2) (fun _ => hp0)
      (fun i j hij => absurd hij (fin_one_not_lt i j))
      (fun i j hij => absurd hij (fin_one_not_lt i j))
  have hD1 : 1 ≤ D :=
    hDmax 1 (fun _ => p0.1) (fun _ => p0.2) (fun _ => hp0)
      (fun i j hij => absurd hij (fin_one_not_lt i j))
      (fun i j hij => absurd hij (fin_one_not_lt i j))
  -- The five classes of decreasing-chain cells relative to `c_i`.
  let Us : Fin L → Finset (Fin D) := fun i =>
    Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val ∧ (col2 j).val < (col i).val)
  let As : Fin L → Finset (Fin D) := fun i =>
    Finset.univ.filter (fun j : Fin D => (row2 j).val < (row i).val ∧ (col i).val < (col2 j).val)
  let Bs : Fin L → Finset (Fin D) := fun i =>
    Finset.univ.filter (fun j : Fin D => (row i).val < (row2 j).val ∧ (col2 j).val < (col i).val)
  let Vs : Fin L → Finset (Fin D) := fun i =>
    Finset.univ.filter (fun j : Fin D => (row i).val < (row2 j).val ∧ (col i).val < (col2 j).val)
  let Ms : Fin L → Finset (Fin D) := fun i =>
    Finset.univ.filter (fun j : Fin D => (row2 j).val = (row i).val)
  -- Equal columns force equal rows (both cells are black).
  have hrow_eq_of_col_eq : ∀ (i : Fin L) (j : Fin D),
      (col2 j).val = (col i).val → (row2 j).val = (row i).val := by
    intro i j h
    have hp : ((row2 j, col2 j) : Imo2025P6.Point n) = (row i, col i) :=
      hcolinj (row2 j, col2 j) (hmem2 j) (row i, col i) (hmem1 i) h
    exact congrArg (fun x : Imo2025P6.Point n => x.1.val) hp
  -- The five classes cover every cell of the decreasing chain.
  have hcover : ∀ i : Fin L,
      (Finset.univ : Finset (Fin D)) ⊆ Us i ∪ As i ∪ Bs i ∪ Vs i ∪ Ms i := by
    intro i j _
    have hd := five_way (a := (row2 j).val) (r := (row i).val) (c := (col2 j).val)
      (s := (col i).val) (hrow_eq_of_col_eq i j)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Us, As, Bs, Vs, Ms]
    tauto
  have hD_le : ∀ i : Fin L, D ≤ (Us i).card + (As i).card + (Bs i).card + (Vs i).card + (Ms i).card := by
    intro i
    have h1 : (Finset.univ : Finset (Fin D)).card ≤ (Us i ∪ As i ∪ Bs i ∪ Vs i ∪ Ms i).card :=
      Finset.card_le_card (hcover i)
    have h2 : (Us i ∪ As i ∪ Bs i ∪ Vs i ∪ Ms i).card ≤
        (Us i).card + (As i).card + (Bs i).card + (Vs i).card + (Ms i).card := by
      have a1 := Finset.card_union_le (Us i ∪ As i ∪ Bs i ∪ Vs i) (Ms i)
      have a2 := Finset.card_union_le (Us i ∪ As i ∪ Bs i) (Vs i)
      have a3 := Finset.card_union_le (Us i ∪ As i) (Bs i)
      have a4 := Finset.card_union_le (Us i) (As i)
      omega
    calc D = (Finset.univ : Finset (Fin D)).card := by simp
      _ ≤ (Us i ∪ As i ∪ Bs i ∪ Vs i ∪ Ms i).card := h1
      _ ≤ (Us i).card + (As i).card + (Bs i).card + (Vs i).card + (Ms i).card := h2
  -- At most one decreasing-chain cell shares the row of `c_i`.
  have hMle : ∀ i : Fin L, (Ms i).card ≤ 1 := by
    intro i
    exact card_filter_eq_le_one row2 hrow2inj (row i)
  -- `L ≤ 3` forces `D ≤ 1`.
  have keyL : L ≤ 3 → D ≤ 1 := by
    intro hL3
    obtain ⟨i, hi1, hi2⟩ := exists_overlap_index L hL1 hL3
    have hU : (Us i).card = 0 := hCI.1 i hi1
    have hV : (Vs i).card = 0 := hCI.2.1 i hi2
    have hAB : (As i).card + (Bs i).card ≤ D - 2 := hCI.2.2 i
    have hM : (Ms i).card ≤ 1 := hMle i
    have hc := hD_le i
    omega
  -- The five classes of increasing-chain cells relative to `e_j`.
  let ALs : Fin D → Finset (Fin L) := fun j =>
    Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val ∧ (col i).val < (col2 j).val)
  let ARs : Fin D → Finset (Fin L) := fun j =>
    Finset.univ.filter (fun i : Fin L => (row i).val < (row2 j).val ∧ (col2 j).val < (col i).val)
  let BLs : Fin D → Finset (Fin L) := fun j =>
    Finset.univ.filter (fun i : Fin L => (row2 j).val < (row i).val ∧ (col i).val < (col2 j).val)
  let BRs : Fin D → Finset (Fin L) := fun j =>
    Finset.univ.filter (fun i : Fin L => (row2 j).val < (row i).val ∧ (col2 j).val < (col i).val)
  let MMs : Fin D → Finset (Fin L) := fun j =>
    Finset.univ.filter (fun i : Fin L => (row i).val = (row2 j).val)
  -- Equal columns force equal rows (both cells are black).
  have hcol_eq_of_row_eq : ∀ (j : Fin D) (i : Fin L),
      (col i).val = (col2 j).val → (row i).val = (row2 j).val := by
    intro j i h
    have hp : ((row i, col i) : Imo2025P6.Point n) = (row2 j, col2 j) :=
      hcolinj (row i, col i) (hmem1 i) (row2 j, col2 j) (hmem2 j) h
    exact congrArg (fun x : Imo2025P6.Point n => x.1.val) hp
  have hcoverD : ∀ j : Fin D,
      (Finset.univ : Finset (Fin L)) ⊆ ALs j ∪ ARs j ∪ BLs j ∪ BRs j ∪ MMs j := by
    intro j i _
    have hd := five_way (a := (row i).val) (r := (row2 j).val) (c := (col i).val)
      (s := (col2 j).val) (hcol_eq_of_row_eq j i)
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      ALs, ARs, BLs, BRs, MMs]
    tauto
  have hL_le : ∀ j : Fin D, L ≤ (ALs j).card + (ARs j).card + (BLs j).card + (BRs j).card + (MMs j).card := by
    intro j
    have h1 : (Finset.univ : Finset (Fin L)).card ≤ (ALs j ∪ ARs j ∪ BLs j ∪ BRs j ∪ MMs j).card :=
      Finset.card_le_card (hcoverD j)
    have h2 : (ALs j ∪ ARs j ∪ BLs j ∪ BRs j ∪ MMs j).card ≤
        (ALs j).card + (ARs j).card + (BLs j).card + (BRs j).card + (MMs j).card := by
      have a1 := Finset.card_union_le (ALs j ∪ ARs j ∪ BLs j ∪ BRs j) (MMs j)
      have a2 := Finset.card_union_le (ALs j ∪ ARs j ∪ BLs j) (BRs j)
      have a3 := Finset.card_union_le (ALs j ∪ ARs j) (BLs j)
      have a4 := Finset.card_union_le (ALs j) (ARs j)
      omega
    calc L = (Finset.univ : Finset (Fin L)).card := by simp
      _ ≤ (ALs j ∪ ARs j ∪ BLs j ∪ BRs j ∪ MMs j).card := h1
      _ ≤ (ALs j).card + (ARs j).card + (BLs j).card + (BRs j).card + (MMs j).card := h2
  -- At most one increasing-chain cell shares the row of `e_j`.
  have hMMle : ∀ j : Fin D, (MMs j).card ≤ 1 := by
    intro j
    exact card_filter_eq_le_one row hrowinj' (row2 j)
  -- `D ≤ 3` forces `L ≤ 1`.
  have keyD : D ≤ 3 → L ≤ 1 := by
    intro hD3
    obtain ⟨j, hj1, hj2⟩ := exists_overlap_index D hD1 hD3
    have hAR : (ARs j).card = 0 := hCD.1 j hj1
    have hBL : (BLs j).card = 0 := hCD.2.1 j hj2
    have hAB : (ALs j).card + (BRs j).card ≤ L - 2 := hCD.2.2 j
    have hM : (MMs j).card ≤ 1 := hMMle j
    have hc := hL_le j
    omega
  -- If both chains were short, `n = 2` and two black cells would form a
  -- two-cell chain, contradicting maximality.
  have special : L ≤ 1 → D ≤ 1 → False := by
    intro hLle hDle
    have hLeq : L = 1 := by omega
    have hDeq : D = 1 := by omega
    have hn2 : n = 2 := by omega
    have htwo : ∃ p ∈ all_black, ∃ q ∈ all_black, p ≠ q := by
      apply Finset.one_lt_card.mp
      rw [hcard, hn2]
      norm_num
    obtain ⟨p, hp, q, hq, hpq⟩ := htwo
    have hrne : p.1.val ≠ q.1.val := fun h => hpq (hrowinj p hp q hq h)
    have hcne : p.2.val ≠ q.2.val := fun h => hpq (hcolinj p hp q hq h)
    rcases lt_or_gt_of_ne hrne with hr | hr
    · rcases lt_or_gt_of_ne hcne with hc | hc
      · obtain ⟨r, c, hmem, hri, hci⟩ := exists_inc_pair hp hq hr hc
        have h2 : 2 ≤ L := hLmax 2 r c hmem hri hci
        omega
      · obtain ⟨r, c, hmem, hri, hci⟩ := exists_dec_pair hp hq hr hc
        have h2 : 2 ≤ D := hDmax 2 r c hmem hri hci
        omega
    · rcases lt_or_gt_of_ne hcne with hc | hc
      · obtain ⟨r, c, hmem, hri, hci⟩ := exists_dec_pair hq hp hr hc
        have h2 : 2 ≤ D := hDmax 2 r c hmem hri hci
        omega
      · obtain ⟨r, c, hmem, hri, hci⟩ := exists_inc_pair hq hp hr hc
        have h2 : 2 ≤ L := hLmax 2 r c hmem hri hci
        omega
  constructor
  · by_contra hcon
    have hL3 : L ≤ 3 := by omega
    exact special (keyD (by omega)) (keyL hL3)
  · by_contra hcon
    have hD3 : D ≤ 3 := by omega
    exact special (keyD hD3) (keyL (by omega))
