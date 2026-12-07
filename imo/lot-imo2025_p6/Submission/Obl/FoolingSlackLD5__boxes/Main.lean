import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__boxes.Basic
set_option linter.unusedVariables false

/-!
# The boxes of the quadrant structure

Given the count identities, the level facts and the four cross inequalities, the two quadrant
equivalences `i < k ↔ (a_i < u ∧ p_i < v)` and `j < m ↔ (b_j < u ∧ v ≤ q_j)` hold for
`u = k + m`, `v = k + (D - m)`, and `1 ≤ u, v ≤ n`.
-/

namespace Submission.Obl.FoolingSlackLD5__boxes

open Finset Imo2025P6

variable {n : ℕ}

/-- The level data and the cross inequalities of `FoolingSlackLD5.boxes`. -/
structure Quad {n : ℕ} (c : Ctx n) where
  k : ℕ
  m : ℕ
  u : ℕ
  v : ℕ
  hu : u = k + m
  hv : v = k + (c.D - m)
  hne_d : ∀ i : Fin c.L, (c.row i).val + (c.col i).val ≠ c.D + 2 * i.val
  hne_e : ∀ j : Fin c.D, (c.row2 j).val + c.D - 1 ≠ (c.col2 j).val + 2 * j.val
  hk : ∀ i : Fin c.L, (i.val < k ↔ (c.row i).val + (c.col i).val < c.D + 2 * i.val)
  hm : ∀ j : Fin c.D, (j.val < m ↔ (c.row2 j).val + c.D - 1 < (c.col2 j).val + 2 * j.val)
  hA_up : ∀ i : Fin c.L, ∀ j : Fin c.D, k ≤ i.val → j.val < m → (c.row2 j).val < (c.row i).val
  hB_up : ∀ i : Fin c.L, ∀ j : Fin c.D, i.val < k → m ≤ j.val → (c.row i).val < (c.row2 j).val
  hC_up : ∀ i : Fin c.L, ∀ j : Fin c.D, k ≤ i.val → m ≤ j.val → (c.col2 j).val < (c.col i).val
  hD_up : ∀ i : Fin c.L, ∀ j : Fin c.D, i.val < k → j.val < m → (c.col i).val < (c.col2 j).val

namespace Quad

variable {c : Ctx n} (q : Quad c)

/-- The level inequality at `i` gives `A i < Bc i`. -/
lemma A_lt_Bc {i : Fin c.L}
    (h : (c.row i).val + (c.col i).val < c.D + 2 * i.val) : c.A i < c.Bc i := by
  have hr := c.rank_row i
  have hB := c.Bc_eq i
  have hle : i.val ≤ (c.col i).val := le_val_of_strictMono c.hIcol i.val i.isLt
  omega

/-- The level inequality at `j` gives `Cc j < Dc j`. -/
lemma Cc_lt_Dc {j : Fin c.D}
    (h : (c.row2 j).val + c.D - 1 < (c.col2 j).val + 2 * j.val) : c.Cc j < c.Dc j := by
  have hr := c.rank_row2 j
  have hD := c.rank_col2 j
  omega

end Quad

/-! ## Extending a chain past its end -/

/-- Appending a black cell above and right of every cell of `I` gives a longer increasing chain. -/
lemma exists_longer_inc (c : Ctx n) {ry cy : Fin n} (hB : (ry, cy) ∈ c.black)
    (hrow : ∀ i : Fin c.L, (c.row i).val < ry.val)
    (hcol : ∀ i : Fin c.L, (c.col i).val < cy.val) : c.L + 1 ≤ c.L := by
  refine c.hLmax (c.L + 1) (fun t => if h : t.val < c.L then c.row ⟨t.val, h⟩ else ry)
    (fun t => if h : t.val < c.L then c.col ⟨t.val, h⟩ else cy) ?_ ?_ ?_
  · intro t
    by_cases ht : t.val < c.L
    · have h1 : (if h : t.val < c.L then c.row ⟨t.val, h⟩ else ry) = c.row ⟨t.val, ht⟩ :=
        dif_pos ht
      have h2 : (if h : t.val < c.L then c.col ⟨t.val, h⟩ else cy) = c.col ⟨t.val, ht⟩ :=
        dif_pos ht
      rw [h1, h2]
      exact c.hI ⟨t.val, ht⟩
    · have hLt : t.val = c.L := by omega
      have h1 : (if h : t.val < c.L then c.row ⟨t.val, h⟩ else ry) = ry := dif_neg ht
      have h2 : (if h : t.val < c.L then c.col ⟨t.val, h⟩ else cy) = cy := dif_neg ht
      rw [h1, h2]
      exact hB
  · exact strictMono_append c.hIrow hrow
  · exact strictMono_append c.hIcol hcol

/-- Appending a black cell below and left of every cell of `J` gives a longer decreasing chain. -/
lemma exists_longer_dec (c : Ctx n) {ry cy : Fin n} (hB : (ry, cy) ∈ c.black)
    (hrow : ∀ j : Fin c.D, (c.row2 j).val < ry.val)
    (hcol : ∀ j : Fin c.D, cy.val < (c.col2 j).val) : c.D + 1 ≤ c.D := by
  refine c.hDmax (c.D + 1) (fun t => if h : t.val < c.D then c.row2 ⟨t.val, h⟩ else ry)
    (fun t => if h : t.val < c.D then c.col2 ⟨t.val, h⟩ else cy) ?_ ?_ ?_
  · intro t
    by_cases ht : t.val < c.D
    · have h1 : (if h : t.val < c.D then c.row2 ⟨t.val, h⟩ else ry) = c.row2 ⟨t.val, ht⟩ :=
        dif_pos ht
      have h2 : (if h : t.val < c.D then c.col2 ⟨t.val, h⟩ else cy) = c.col2 ⟨t.val, ht⟩ :=
        dif_pos ht
      rw [h1, h2]
      exact c.hJ ⟨t.val, ht⟩
    · have hLt : t.val = c.D := by omega
      have h1 : (if h : t.val < c.D then c.row2 ⟨t.val, h⟩ else ry) = ry := dif_neg ht
      have h2 : (if h : t.val < c.D then c.col2 ⟨t.val, h⟩ else cy) = cy := dif_neg ht
      rw [h1, h2]
      exact hB
  · exact strictMono_append c.hJrow hrow
  · exact strictAnti_append c.hJcol hcol

/-- Prepending a black cell below and left of every cell of `I` gives a longer increasing chain. -/
lemma exists_longer_inc_pre (c : Ctx n) {ry cy : Fin n} (hB : (ry, cy) ∈ c.black)
    (hrow : ∀ i : Fin c.L, ry.val < (c.row i).val)
    (hcol : ∀ i : Fin c.L, cy.val < (c.col i).val) : c.L + 1 ≤ c.L := by
  refine c.hLmax (c.L + 1)
    (fun t => if h : t.val = 0 then ry else c.row ⟨t.val - 1, by omega⟩)
    (fun t => if h : t.val = 0 then cy else c.col ⟨t.val - 1, by omega⟩) ?_ ?_ ?_
  · intro t
    by_cases ht : t.val = 0
    · have h1 : (if h : t.val = 0 then ry else c.row ⟨t.val - 1, by omega⟩) = ry := dif_pos ht
      have h2 : (if h : t.val = 0 then cy else c.col ⟨t.val - 1, by omega⟩) = cy := dif_pos ht
      rw [h1, h2]
      exact hB
    · have hpos : 0 < t.val := by omega
      have h1 : (if h : t.val = 0 then ry else c.row ⟨t.val - 1, by omega⟩)
          = c.row ⟨t.val - 1, by omega⟩ := dif_neg ht
      have h2 : (if h : t.val = 0 then cy else c.col ⟨t.val - 1, by omega⟩)
          = c.col ⟨t.val - 1, by omega⟩ := dif_neg ht
      rw [h1, h2]
      exact c.hI ⟨t.val - 1, by omega⟩
  · exact strictMono_prepend c.hIrow hrow
  · exact strictMono_prepend c.hIcol hcol

/-- Prepending a black cell above and left of every cell of `J` gives a longer decreasing
chain. -/
lemma exists_longer_dec_pre (c : Ctx n) {ry cy : Fin n} (hB : (ry, cy) ∈ c.black)
    (hrow : ∀ j : Fin c.D, ry.val < (c.row2 j).val)
    (hcol : ∀ j : Fin c.D, (c.col2 j).val < cy.val) : c.D + 1 ≤ c.D := by
  refine c.hDmax (c.D + 1)
    (fun t => if h : t.val = 0 then ry else c.row2 ⟨t.val - 1, by omega⟩)
    (fun t => if h : t.val = 0 then cy else c.col2 ⟨t.val - 1, by omega⟩) ?_ ?_ ?_
  · intro t
    by_cases ht : t.val = 0
    · have h1 : (if h : t.val = 0 then ry else c.row2 ⟨t.val - 1, by omega⟩) = ry := dif_pos ht
      have h2 : (if h : t.val = 0 then cy else c.col2 ⟨t.val - 1, by omega⟩) = cy := dif_pos ht
      rw [h1, h2]
      exact hB
    · have hpos : 0 < t.val := by omega
      have h1 : (if h : t.val = 0 then ry else c.row2 ⟨t.val - 1, by omega⟩)
          = c.row2 ⟨t.val - 1, by omega⟩ := dif_neg ht
      have h2 : (if h : t.val = 0 then cy else c.col2 ⟨t.val - 1, by omega⟩)
          = c.col2 ⟨t.val - 1, by omega⟩ := dif_neg ht
      rw [h1, h2]
      exact c.hJ ⟨t.val - 1, by omega⟩
  · exact strictMono_prepend c.hJrow hrow
  · exact strictAnti_prepend c.hJcol hcol

/-! ## The boxes -/

lemma boxes_main (c : Ctx n) (q : Quad c) :
    ((1 ≤ q.u ∧ q.u ≤ n ∧ 1 ≤ q.v ∧ q.v ≤ n) ∧
      (∀ i : Fin c.L, (i.val < q.k ↔ (c.row i).val < q.u ∧ (c.col i).val < q.v)) ∧
      (∀ j : Fin c.D, (j.val < q.m ↔ (c.row2 j).val < q.u ∧ q.v ≤ (c.col2 j).val))) := by
  classical
  haveI : NeZero n := ⟨by have h := c.hn; omega⟩
  haveI hLne : NeZero c.L := ⟨by have h := c.h5.1; omega⟩
  haveI hDne : NeZero c.D := ⟨by have h := c.h5.2; omega⟩
  have hD5 : 5 ≤ c.D := c.h5.2
  have hL5 : 5 ≤ c.L := c.h5.1
  -- ## `k ≤ L - 1`
  have hkL : q.k ≤ c.L - 1 := by
    by_contra hcon
    have hLk : c.L ≤ q.k := by omega
    have hi0lt : c.L - 1 < c.L := by omega
    set i0 : Fin c.L := ⟨c.L - 1, hi0lt⟩ with hi0
    have hi0val : i0.val = c.L - 1 := by rw [hi0]
    have hlev : (c.row i0).val + (c.col i0).val < c.D + 2 * i0.val := by
      apply (q.hk i0).mp
      show i0.val < q.k
      omega
    have hAB : c.A i0 < c.Bc i0 := Quad.A_lt_Bc hlev
    have hAD : c.A i0 < c.D := lt_of_lt_of_le hAB (c.Bc_le i0)
    set j0 : Fin c.D := ⟨c.A i0, hAD⟩ with hj0
    have hj0val : j0.val = c.A i0 := by rw [hj0]
    have hq : (c.col i0).val < (c.col2 j0).val := by
      have hmem : c.col i0 < c.col2 j0 :=
        (c.mem_B_iff (i := i0) (j := j0)).mpr (by rw [hj0val]; exact hAB)
      exact hmem
    have hr2 : (c.row i0).val < (c.row2 j0).val := by
      have hnot : ¬ ((c.row2 j0).val < (c.row i0).val) := by
        intro h
        have h' : j0.val < c.A i0 := (c.mem_A_iff (i := i0) (j := j0)).mp h
        rw [hj0val] at h'
        omega
      have hne : (c.row i0).val ≠ (c.row2 j0).val := by
        intro h
        exact c.row_ne i0 j0 (Fin.ext h)
      omega
    have hlong := exists_longer_inc c (c.hJ j0) (by
      intro i
      have hii : i ≤ i0 := by
        rw [Fin.le_def]
        show i.val ≤ c.L - 1
        omega
      exact lt_of_le_of_lt (le_val_of_le c.hIrow hii) hr2) (by
      intro i
      have hii : i ≤ i0 := by
        rw [Fin.le_def]
        show i.val ≤ c.L - 1
        omega
      exact lt_of_le_of_lt (le_val_of_le c.hIcol hii) hq)
    omega
  -- ## `m ≤ D - 1`
  have hmD : q.m ≤ c.D - 1 := by
    by_contra hcon
    have hDm : c.D ≤ q.m := by omega
    have hj0lt : c.D - 1 < c.D := by omega
    set j0 : Fin c.D := ⟨c.D - 1, hj0lt⟩ with hj0
    have hj0val : j0.val = c.D - 1 := by rw [hj0]
    have hlev : (c.row2 j0).val + c.D - 1 < (c.col2 j0).val + 2 * j0.val := by
      apply (q.hm j0).mp
      show j0.val < q.m
      omega
    have hCD : c.Cc j0 < c.Dc j0 := Quad.Cc_lt_Dc hlev
    have hCL : c.Cc j0 < c.L := lt_of_lt_of_le hCD (c.Dc_le j0)
    set i0 : Fin c.L := ⟨c.Cc j0, hCL⟩ with hi0
    have hi0val : i0.val = c.Cc j0 := by rw [hi0]
    have hq : (c.col i0).val < (c.col2 j0).val := by
      have hmem : c.col i0 < c.col2 j0 :=
        (c.mem_D_iff (i := i0) (j := j0)).mpr (by rw [hi0val]; exact hCD)
      exact hmem
    have hr2 : (c.row2 j0).val < (c.row i0).val := by
      have hnot : ¬ ((c.row i0).val < (c.row2 j0).val) := by
        intro h
        have h' : i0.val < c.Cc j0 := (c.mem_C_iff (i := i0) (j := j0)).mp h
        rw [hi0val] at h'
        omega
      have hne : (c.row2 j0).val ≠ (c.row i0).val := by
        intro h
        exact c.row_ne i0 j0 (Fin.ext h.symm)
      omega
    have hlong := exists_longer_dec c (c.hI i0) (by
      intro j
      have hjj : j ≤ j0 := by
        rw [Fin.le_def]
        show j.val ≤ c.D - 1
        omega
      exact lt_of_le_of_lt (le_val_of_le c.hJrow hjj) hr2) (by
      intro j
      have hjj : j ≤ j0 := by
        rw [Fin.le_def]
        show j.val ≤ c.D - 1
        omega
      exact lt_of_lt_of_le hq (le_val_of_le_anti c.hJcol hjj))
    omega
  -- ## not both `k` and `m` vanish
  have hkm : ¬ (q.k = 0 ∧ q.m = 0) := by
    rintro ⟨hk0, hm0⟩
    obtain ⟨s, hs⟩ := Submission.Lib.FoolingStructure.exists_black_row c.hcard
      (fun p hp q hq h => c.hrowuniq p hp q hq (by rw [h])) 0
    rcases c.hcover (0, s) hs with ⟨i, hi⟩ | ⟨j, hj⟩
    · -- the black cell of row `0` is `x_i` with `a_i = 0`, so `i = 0`
      have hai : (c.row i).val = 0 := by
        have h := congrArg (fun p : Point n => p.1.val) hi
        simpa using h
      have hii : i.val = 0 := by
        have h1 : i.val ≤ (c.row i).val := le_val_of_strictMono c.hIrow i.val i.isLt
        omega
      have hi0 : i = 0 := Fin.ext hii
      subst hi0
      have hlong := exists_longer_dec_pre c (c.hI 0) (by
        intro j'
        have hne : (c.row 0).val ≠ (c.row2 j').val := by
          intro h
          exact c.row_ne 0 j' (Fin.ext h)
        omega) (by
        intro j'
        exact q.hC_up 0 j' (by omega) (by omega))
      omega
    · -- the black cell of row `0` is `y_j` with `b_j = 0`, so `j = 0`
      have hbj : (c.row2 j).val = 0 := by
        have h := congrArg (fun p : Point n => p.1.val) hj
        simpa using h
      have hjj : j.val = 0 := by
        have h1 : j.val ≤ (c.row2 j).val := le_val_of_strictMono c.hJrow j.val j.isLt
        omega
      have hj0 : j = 0 := Fin.ext hjj
      subst hj0
      have hlong := exists_longer_inc_pre c (c.hJ 0) (by
        intro i'
        have hne : (c.row2 0).val ≠ (c.row i').val := by
          intro h
          exact c.row_ne i' 0 (Fin.ext h.symm)
        omega) (by
        intro i'
        exact q.hC_up i' 0 (by omega) (by omega))
      omega
  -- ## the bounds on `u` and `v`
  have hu1 : 1 ≤ q.u := by have h := q.hu; omega
  have hu2 : q.u ≤ n := by have h1 := q.hu; have h2 := c.hsum; omega
  have hv1 : 1 ≤ q.v := by have h := q.hv; omega
  have hv2 : q.v ≤ n := by have h1 := q.hv; have h2 := c.hsum; omega
  -- ## the four row claims
  have hlt_row : ∀ i : Fin c.L, i.val < q.k → (c.row i).val < q.u := by
    intro i hi
    have hAle : c.A i ≤ q.m := by
      have hsub : (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)) ⊆
          (univ.filter (fun j : Fin c.D => j.val < q.m)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hnot
        rw [not_lt] at hnot
        exact absurd hj (not_lt.mpr (le_of_lt (q.hB_up i j hi hnot)))
      calc c.A i = (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)).card := rfl
        _ ≤ (univ.filter (fun j : Fin c.D => j.val < q.m)).card := Finset.card_le_card hsub
        _ = q.m := card_filter_val_lt c.D q.m (by omega)
    have hr := c.rank_row i
    have hu := q.hu
    omega
  have hge_row : ∀ i : Fin c.L, q.k ≤ i.val → q.u ≤ (c.row i).val := by
    intro i hi
    have hAge : q.m ≤ c.A i := by
      have hsub : (univ.filter (fun j : Fin c.D => j.val < q.m)) ⊆
          (univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact q.hA_up i j hi hj
      calc q.m = (univ.filter (fun j : Fin c.D => j.val < q.m)).card :=
            (card_filter_val_lt c.D q.m (by omega)).symm
        _ ≤ c.A i := Finset.card_le_card hsub
    have hr := c.rank_row i
    have hu := q.hu
    omega
  have hlt_row2 : ∀ j : Fin c.D, j.val < q.m → (c.row2 j).val < q.u := by
    intro j hj
    have hCle : c.Cc j ≤ q.k := by
      have hsub : (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)) ⊆
          (univ.filter (fun i : Fin c.L => i.val < q.k)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hnot
        rw [not_lt] at hnot
        exact absurd hi (not_lt.mpr (le_of_lt (q.hA_up i j hnot hj)))
      calc c.Cc j = (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)).card := rfl
        _ ≤ (univ.filter (fun i : Fin c.L => i.val < q.k)).card := Finset.card_le_card hsub
        _ = q.k := card_filter_val_lt c.L q.k (by omega)
    have hr := c.rank_row2 j
    have hu := q.hu
    omega
  have hge_row2 : ∀ j : Fin c.D, q.m ≤ j.val → q.u ≤ (c.row2 j).val := by
    intro j hj
    have hCge : q.k ≤ c.Cc j := by
      have hsub : (univ.filter (fun i : Fin c.L => i.val < q.k)) ⊆
          (univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact q.hB_up i j hi hj
      calc q.k = (univ.filter (fun i : Fin c.L => i.val < q.k)).card :=
            (card_filter_val_lt c.L q.k (by omega)).symm
        _ ≤ c.Cc j := Finset.card_le_card hsub
    have hr := c.rank_row2 j
    have hu := q.hu
    omega
  -- ## the four column claims
  have hlt_col : ∀ i : Fin c.L, i.val < q.k → (c.col i).val < q.v := by
    intro i hi
    have hlev : (c.row i).val + (c.col i).val < c.D + 2 * i.val := (q.hk i).mp hi
    have hBge : q.m ≤ c.Bc i := by
      have hsub : (univ.filter (fun j : Fin c.D => j.val < q.m)) ⊆
          (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact q.hD_up i j hi hj
      calc q.m = (univ.filter (fun j : Fin c.D => j.val < q.m)).card :=
            (card_filter_val_lt c.D q.m (by omega)).symm
        _ ≤ c.Bc i := Finset.card_le_card hsub
    have hB := c.Bc_eq i
    have hr := c.rank_row i
    have hle : i.val ≤ (c.col i).val := le_val_of_strictMono c.hIcol i.val i.isLt
    have hv := q.hv
    omega
  have hge_col : ∀ i : Fin c.L, q.k ≤ i.val → q.v ≤ (c.col i).val := by
    intro i hi
    have hBle : c.Bc i ≤ q.m := by
      have hsub : (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)) ⊆
          (univ.filter (fun j : Fin c.D => j.val < q.m)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hnot
        rw [not_lt] at hnot
        exact absurd hj (not_lt.mpr (le_of_lt (q.hC_up i j hi hnot)))
      calc c.Bc i = (univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)).card := rfl
        _ ≤ (univ.filter (fun j : Fin c.D => j.val < q.m)).card := Finset.card_le_card hsub
        _ = q.m := card_filter_val_lt c.D q.m (by omega)
    have hB := c.Bc_eq i
    have hle : i.val ≤ (c.col i).val := le_val_of_strictMono c.hIcol i.val i.isLt
    have hv := q.hv
    omega
  have hge_col2 : ∀ j : Fin c.D, j.val < q.m → q.v ≤ (c.col2 j).val := by
    intro j hj
    have hDge : q.k ≤ c.Dc j := by
      have hsub : (univ.filter (fun i : Fin c.L => i.val < q.k)) ⊆
          (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact q.hD_up i j hi hj
      calc q.k = (univ.filter (fun i : Fin c.L => i.val < q.k)).card :=
            (card_filter_val_lt c.L q.k (by omega)).symm
        _ ≤ c.Dc j := Finset.card_le_card hsub
    have hD := c.rank_col2 j
    have hv := q.hv
    omega
  have hlt_col2 : ∀ j : Fin c.D, q.m ≤ j.val → (c.col2 j).val < q.v := by
    intro j hj
    have hDle : c.Dc j ≤ q.k := by
      have hsub : (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)) ⊆
          (univ.filter (fun i : Fin c.L => i.val < q.k)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hnot
        rw [not_lt] at hnot
        exact absurd hi (not_lt.mpr (le_of_lt (q.hC_up i j hnot hj)))
      calc c.Dc j = (univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)).card := rfl
        _ ≤ (univ.filter (fun i : Fin c.L => i.val < q.k)).card := Finset.card_le_card hsub
        _ = q.k := card_filter_val_lt c.L q.k (by omega)
    have hD := c.rank_col2 j
    have hv := q.hv
    omega
  -- ## assembly
  refine ⟨⟨hu1, hu2, hv1, hv2⟩, ?_, ?_⟩
  · intro i
    constructor
    · intro hi
      exact ⟨hlt_row i hi, hlt_col i hi⟩
    · rintro ⟨h1, h2⟩
      by_contra hcon
      rw [not_lt] at hcon
      exact absurd h1 (not_lt.mpr (hge_row i hcon))
  · intro j
    constructor
    · intro hj
      exact ⟨hlt_row2 j hj, hge_col2 j hj⟩
    · rintro ⟨h1, h2⟩
      by_contra hcon
      rw [not_lt] at hcon
      exact absurd h1 (not_lt.mpr (hge_row2 j hcon))

end Submission.Obl.FoolingSlackLD5__boxes
