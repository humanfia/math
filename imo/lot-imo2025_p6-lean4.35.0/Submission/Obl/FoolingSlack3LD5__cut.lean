import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlack3LD5__cut.Cross
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlack3LD5.cut`

Existence of an admissible cut for two disjoint chains, one increasing and one decreasing,
on a permutation board.

The proof is the crossing argument.  Write `P(u)` for the number of cells of the increasing
chain `I` in rows `< u`, `R(u)` for the number of cells of the decreasing chain `J` in rows
`< u`, `Q(v)` for the number of `I`-cells in columns `< v` and `T(v)` for the number of
`J`-cells in columns `≥ v`.  Both `u ↦ (P u, R u)` and `v ↦ (Q v, T v)` trace lattice paths
that move by one step per row respectively per column; the first joins `(0,0)` to `(L,D)` and
the second `(0,D)` to `(L,0)`, so the two must meet.  A meeting point `(p,q)` gives the cut:
the `p`-th index of `I` separates the rows and the columns, and `q` counts the `J`-cells
above the cut and to its right.

The switch index `K` is the number of `I`-indices `i` at which the number of `J`-cells above
`row i` is at most the number of `J`-cells right of `col i`.  Maximality of `I` forces `K ≥ 1`
(otherwise a `J`-cell above and to the left of the first `I`-cell could be prepended to `I`),
and the discrete intermediate value lemma then produces the two cut coordinates.
-/

open Finset

theorem Submission.FoolingSlack3LD5.cut : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → 5 ≤ L → 5 ≤ D → ∃ u v : ℕ, 1 ≤ u ∧ u ≤ n ∧ 1 ≤ v ∧ v ≤ n ∧ (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) ∧ (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) := by
  intro n _ hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLD1 hLD2 hdisj hrigid hL5 hD5
  classical
  have hrow_ne : ∀ (i : Fin L) (j : Fin D), row i ≠ row2 j := by
    intro i j h
    have hcells : (row i, col i) = (row2 j, col2 j) :=
      hrowinj (row i, col i) (hI i) (row2 j, col2 j) (hJ j) (congrArg Fin.val h)
    exact hdisj i j hcells
  have hcol_ne : ∀ (i : Fin L) (j : Fin D), col i ≠ col2 j := by
    intro i j h
    have hcells : (row i, col i) = (row2 j, col2 j) :=
      hcolinj (row i, col i) (hI i) (row2 j, col2 j) (hJ j) (congrArg Fin.val h)
    exact hdisj i j hcells
  have hLpos : 0 < L := by omega
  have hDpos : 0 < D := by omega
  have hkpos : 1 ≤ Submission.Obl.FoolingSlack3LD5__cut.K row row2 col col2 :=
    Submission.Obl.FoolingSlack3LD5__cut.K_pos hI hIrow hIcol hJ hrow_ne hcol_ne hLmax hLpos
  have hkle : Submission.Obl.FoolingSlack3LD5__cut.K row row2 col col2 ≤ L :=
    Submission.Obl.FoolingSlack3LD5__cut.K_le hDpos
  obtain ⟨kk, hkk1, hkkL, hkiff⟩ : ∃ kk : ℕ, 1 ≤ kk ∧ kk ≤ L ∧
      (∀ i : Fin (L + 1), (Submission.Obl.FoolingSlack3LD5__cut.Aext row row2 i
        ≤ Submission.Obl.FoolingSlack3LD5__cut.Bext col col2 i) ↔ i.val < kk) :=
    ⟨Submission.Obl.FoolingSlack3LD5__cut.K row row2 col col2, hkpos, hkle,
      fun i => Submission.Obl.FoolingSlack3LD5__cut.K_iff hIrow hIcol i⟩
  have hk1lt : kk - 1 < L := by omega
  let i0 : Fin (L + 1) := ⟨kk - 1, by omega⟩
  let i1 : Fin (L + 1) := ⟨kk, by omega⟩
  have hi0val : i0.val = kk - 1 := rfl
  have hi1val : i1.val = kk := rfl
  have hgood0 : Submission.Obl.FoolingSlack3LD5__cut.Aext row row2 i0
      ≤ Submission.Obl.FoolingSlack3LD5__cut.Bext col col2 i0 :=
    (hkiff i0).mpr (by rw [hi0val]; omega)
  have hnotgood1 : ¬ (Submission.Obl.FoolingSlack3LD5__cut.Aext row row2 i1
      ≤ Submission.Obl.FoolingSlack3LD5__cut.Bext col col2 i1) := by
    intro h
    have := (hkiff i1).mp h
    rw [hi1val] at this
    omega
  set a : ℕ := (row ⟨kk - 1, hk1lt⟩).val + 1 with ha
  set b : ℕ := Submission.Obl.FoolingSlack3LD5__cut.rowExt row i1 with hb
  set va : ℕ := (col ⟨kk - 1, hk1lt⟩).val + 1 with hva
  set vb : ℕ := Submission.Obl.FoolingSlack3LD5__cut.colExt col i1 with hvb
  set q : ℕ := max (Submission.Obl.FoolingSlack3LD5__cut.Aext row row2 i0)
    (Submission.Obl.FoolingSlack3LD5__cut.Bext col col2 i1) with hq
  have hi01 : i0 ≤ i1 := by
    rw [Fin.le_def, hi0val, hi1val]
    omega
  have hrowExt_i0 : Submission.Obl.FoolingSlack3LD5__cut.rowExt row i0
      = (row ⟨kk - 1, hk1lt⟩).val := by
    have h : i0.val < L := by rw [hi0val]; omega
    rw [Submission.Obl.FoolingSlack3LD5__cut.rowExt_apply (row := row) (i := i0) h]
  have hcolExt_i0 : Submission.Obl.FoolingSlack3LD5__cut.colExt col i0
      = (col ⟨kk - 1, hk1lt⟩).val := by
    have h : i0.val < L := by rw [hi0val]; omega
    rw [Submission.Obl.FoolingSlack3LD5__cut.colExt_apply (col := col) (i := i0) h]
  have hFa : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) a
      = Submission.Obl.FoolingSlack3LD5__cut.Aext row row2 i0 := by
    rw [ha]
    unfold Submission.Obl.FoolingSlack3LD5__cut.Aext
    rw [hrowExt_i0]
    exact Submission.Obl.FoolingSlack3LD5__cut.cntLt_succ_eq
      (fun j h => hrow_ne ⟨kk - 1, hk1lt⟩ j (Fin.ext h).symm)
  have hFb : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) b
      = Submission.Obl.FoolingSlack3LD5__cut.Aext row row2 i1 := by
    rw [hb]
    unfold Submission.Obl.FoolingSlack3LD5__cut.Aext
    rfl
  have hGva : Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) va
      = Submission.Obl.FoolingSlack3LD5__cut.Bext col col2 i0 := by
    rw [hva]
    unfold Submission.Obl.FoolingSlack3LD5__cut.Bext
    rw [hcolExt_i0]
  have hGvb : Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) vb
      = Submission.Obl.FoolingSlack3LD5__cut.Bext col col2 i1 := by
    rw [hvb]
    unfold Submission.Obl.FoolingSlack3LD5__cut.Bext
    exact Submission.Obl.FoolingSlack3LD5__cut.cntGe_eq_of_ne (fun j h => by
      by_cases hk : kk < L
      · have hx : Submission.Obl.FoolingSlack3LD5__cut.colExt col i1 = (col ⟨kk, hk⟩).val := by
          simp [Submission.Obl.FoolingSlack3LD5__cut.colExt, i1, hk]
        rw [hx] at h
        exact hcol_ne ⟨kk, hk⟩ j (Fin.ext h).symm
      · have hx : Submission.Obl.FoolingSlack3LD5__cut.colExt col i1 = n := by
          simp [Submission.Obl.FoolingSlack3LD5__cut.colExt, i1, hk]
        rw [hx] at h
        exact (col2 j).isLt.ne h)
  have hqa : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) a ≤ q := by
    rw [hFa, hq]
    exact le_max_left _ _
  have hqb : Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) vb ≤ q := by
    rw [hGvb, hq]
    exact le_max_right _ _
  have hqc : q ≤ Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) va := by
    rw [hq, hGva]
    apply max_le
    · exact hgood0
    · exact Submission.Obl.FoolingSlack3LD5__cut.Bext_anti (col := col) (col2 := col2) hIcol i0 i1 hi01
  have hqd : q ≤ Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) b := by
    rw [hq, hFb]
    apply max_le
    · exact Submission.Obl.FoolingSlack3LD5__cut.Aext_mono (row := row) (row2 := row2) hIrow i0 i1 hi01
    · exact le_of_lt (not_le.mp hnotgood1)
  have hab : a ≤ b := by
    rw [ha, hb]
    by_cases hk : kk < L
    · have hx : Submission.Obl.FoolingSlack3LD5__cut.rowExt row i1 = (row ⟨kk, hk⟩).val := by
        simp [Submission.Obl.FoolingSlack3LD5__cut.rowExt, i1, hk]
      rw [hx]
      have := hIrow ⟨kk - 1, hk1lt⟩ ⟨kk, hk⟩ (by rw [Fin.lt_def]; omega)
      omega
    · have hx : Submission.Obl.FoolingSlack3LD5__cut.rowExt row i1 = n := by
        simp [Submission.Obl.FoolingSlack3LD5__cut.rowExt, i1, hk]
      rw [hx]
      have := (row ⟨kk - 1, hk1lt⟩).isLt
      omega
  have havb : va ≤ vb := by
    rw [hva, hvb]
    by_cases hk : kk < L
    · have hx : Submission.Obl.FoolingSlack3LD5__cut.colExt col i1 = (col ⟨kk, hk⟩).val := by
        simp [Submission.Obl.FoolingSlack3LD5__cut.colExt, i1, hk]
      rw [hx]
      have := hIcol ⟨kk - 1, hk1lt⟩ ⟨kk, hk⟩ (by rw [Fin.lt_def]; omega)
      omega
    · have hx : Submission.Obl.FoolingSlack3LD5__cut.colExt col i1 = n := by
        simp [Submission.Obl.FoolingSlack3LD5__cut.colExt, i1, hk]
      rw [hx]
      have := (col ⟨kk - 1, hk1lt⟩).isLt
      omega
  have hrow2_inj : Function.Injective (fun j : Fin D => (row2 j).val) :=
    fun i j h => Submission.Obl.FoolingSlack3LD5__cut.injective_of_lt hJrow (Fin.ext h)
  have hcol2_inj : Function.Injective (fun j : Fin D => (col2 j).val) := by
    intro i j h
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact absurd h.symm (ne_of_lt (hJcol i j hlt))
    · exact absurd h (ne_of_lt (hJcol j i hgt))
  obtain ⟨u, hau, hub, huq⟩ :=
    Submission.Obl.FoolingSlack3LD5__cut.exists_eq_of_step_le
      (F := fun t => Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) t)
      (fun t => Submission.Obl.FoolingSlack3LD5__cut.cntLt_step _ hrow2_inj t) hab hqa hqd
  obtain ⟨v, hvau, hvub, hvq⟩ :=
    Submission.Obl.FoolingSlack3LD5__cut.exists_eq_of_step_ge
      (G := fun t => Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) t)
      (fun t => Submission.Obl.FoolingSlack3LD5__cut.cntGe_step _ hcol2_inj t) havb hqc hqb
  have hua_cnt : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) a = kk := by
    rw [ha]
    have h1 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_succ_self
      (f := fun i : Fin L => (row i).val) (fun i j h => hIrow i j h) ⟨kk - 1, hk1lt⟩
    rw [h1]
    simp only [Fin.val_mk]
    omega
  have hub_cnt : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) b = kk := by
    rw [hb]
    by_cases hk : kk < L
    · have hx : Submission.Obl.FoolingSlack3LD5__cut.rowExt row i1 = (row ⟨kk, hk⟩).val := by
        simp [Submission.Obl.FoolingSlack3LD5__cut.rowExt, i1, hk]
      rw [hx]
      have h1 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_self
        (f := fun i : Fin L => (row i).val) (fun i j h => hIrow i j h) ⟨kk, hk⟩
      rw [h1]
    · have hx : Submission.Obl.FoolingSlack3LD5__cut.rowExt row i1 = n := by
        simp [Submission.Obl.FoolingSlack3LD5__cut.rowExt, i1, hk]
      rw [hx]
      have h2 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_eq_card
        (f := fun i : Fin L => (row i).val) (t := n) (fun i => (row i).isLt)
      rw [h2]
      omega
  have hva_cnt : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) va = kk := by
    rw [hva]
    have h1 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_succ_self
      (f := fun i : Fin L => (col i).val) (fun i j h => hIcol i j h) ⟨kk - 1, hk1lt⟩
    rw [h1]
    simp only [Fin.val_mk]
    omega
  have hvb_cnt : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) vb = kk := by
    rw [hvb]
    by_cases hk : kk < L
    · have hx : Submission.Obl.FoolingSlack3LD5__cut.colExt col i1 = (col ⟨kk, hk⟩).val := by
        simp [Submission.Obl.FoolingSlack3LD5__cut.colExt, i1, hk]
      rw [hx]
      have h1 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_self
        (f := fun i : Fin L => (col i).val) (fun i j h => hIcol i j h) ⟨kk, hk⟩
      rw [h1]
    · have hx : Submission.Obl.FoolingSlack3LD5__cut.colExt col i1 = n := by
        simp [Submission.Obl.FoolingSlack3LD5__cut.colExt, i1, hk]
      rw [hx]
      have h2 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_eq_card
        (f := fun i : Fin L => (col i).val) (t := n) (fun i => (col i).isLt)
      rw [h2]
      omega
  have hu_eq : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) u = kk := by
    have h1 : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) a
        ≤ Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) u :=
      Submission.Obl.FoolingSlack3LD5__cut.cntLt_mono _ hau
    have h2 : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) u
        ≤ Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) b :=
      Submission.Obl.FoolingSlack3LD5__cut.cntLt_mono _ hub
    rw [hua_cnt] at h1
    rw [hub_cnt] at h2
    omega
  have hv_eq : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) v = kk := by
    have h1 : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) va
        ≤ Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) v :=
      Submission.Obl.FoolingSlack3LD5__cut.cntLt_mono _ hvau
    have h2 : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) v
        ≤ Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) vb :=
      Submission.Obl.FoolingSlack3LD5__cut.cntLt_mono _ hvub
    rw [hva_cnt] at h1
    rw [hvb_cnt] at h2
    omega
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ a := by rw [ha]; omega
    omega
  · have h1 : b ≤ n := Submission.Obl.FoolingSlack3LD5__cut.rowExt_le i1
    omega
  · have h1 : 1 ≤ va := by rw [hva]; omega
    omega
  · have h1 : vb ≤ n := Submission.Obl.FoolingSlack3LD5__cut.colExt_le i1
    omega
  · intro i
    rw [Submission.Obl.FoolingSlack3LD5__cut.cntLt_index_iff
        (f := fun i : Fin L => (row i).val) (fun i j h => hIrow i j h) u i, hu_eq,
      Submission.Obl.FoolingSlack3LD5__cut.cntLt_index_iff
        (f := fun i : Fin L => (col i).val) (fun i j h => hIcol i j h) v i, hv_eq]
  · intro j
    rw [Submission.Obl.FoolingSlack3LD5__cut.cntLt_index_iff
        (f := fun j : Fin D => (row2 j).val) (fun i j h => hJrow i j h) u j, huq,
      Submission.Obl.FoolingSlack3LD5__cut.cntGe_index_iff
        (f := fun j : Fin D => (col2 j).val) (fun i j h => hJcol i j h) v j, hvq]
