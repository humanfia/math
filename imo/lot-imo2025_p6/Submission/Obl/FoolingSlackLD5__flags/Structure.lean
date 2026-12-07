import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackLD5__boxes
set_option linter.unusedVariables false

/-!
# The strong quadrant structure

Given the context `Ctx` of the boxes theorem (the frozen hypotheses and the four count
identities) and the level data `Quad` (`u = k + m`, `v = k + (D - m)`, the non-vanishing of
the two levels and their sign equivalences, and the four cross inequalities), this file proves
the strict version of the quadrant structure:

* `i < k ↔ a_i < u` and `i < k ↔ p_i < v`;
* `j < m ↔ b_j < u` and `j < m ↔ v ≤ q_j`.

The proof first shows `k < L` and `m < D` with the insertion lemmas of the boxes development
(a cell of the opposite chain that would extend the increasing chain past its end), and then
reads the four equivalences off the rank identities `a_i = A i + i`, `p_i = D - Bc i + i`,
`b_j = Cc j + j`, `q_j = Dc j + (D - 1 - j)`.
-/

namespace Submission.Obl.FoolingSlackLD5__flags

open Imo2025P6
open Submission.Obl.FoolingSlackLD5__boxes

variable {n : ℕ}

/-! ## Injectivity of the two chains -/

lemma row_injective (c : Ctx n) : Function.Injective c.row := by
  intro a b h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h' := c.hIrow a b hlt; rw [h] at h'; exact absurd h' (lt_irrefl _)
  · exact heq
  · have h' := c.hIrow b a hgt; rw [h] at h'; exact absurd h' (lt_irrefl _)

lemma col_injective (c : Ctx n) : Function.Injective c.col := by
  intro a b h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h' := c.hIcol a b hlt; rw [h] at h'; exact absurd h' (lt_irrefl _)
  · exact heq
  · have h' := c.hIcol b a hgt; rw [h] at h'; exact absurd h' (lt_irrefl _)

lemma row2_injective (c : Ctx n) : Function.Injective c.row2 := by
  intro a b h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h' := c.hJrow a b hlt; rw [h] at h'; exact absurd h' (lt_irrefl _)
  · exact heq
  · have h' := c.hJrow b a hgt; rw [h] at h'; exact absurd h' (lt_irrefl _)

lemma col2_injective (c : Ctx n) : Function.Injective c.col2 := by
  intro a b h
  rcases lt_trichotomy a b with hlt | heq | hgt
  · have h' := c.hJcol a b hlt; rw [h] at h'; exact absurd h' (lt_irrefl _)
  · exact heq
  · have h' := c.hJcol b a hgt; rw [h] at h'; exact absurd h' (lt_irrefl _)

/-! ## `k < L` and `m < D` -/

/-- `k` is strictly below `L`: otherwise the last `I`-cell carries a negative level and the
`J`-cell just after its rank gap extends the increasing chain. -/
lemma k_lt_L (c : Ctx n) (q : Quad c) : q.k < c.L := by
  have hL5 : 5 ≤ c.L := c.h5.1
  by_contra hcon
  push_neg at hcon
  let i0 : Fin c.L := ⟨c.L - 1, by omega⟩
  have hi0 : i0.val = c.L - 1 := rfl
  have hlev : (c.row i0).val + (c.col i0).val < c.D + 2 * i0.val := by
    rw [← q.hk i0]
    show i0.val < q.k
    omega
  have hAB : c.A i0 < c.Bc i0 := Quad.A_lt_Bc hlev
  have hAD : c.A i0 < c.D := lt_of_lt_of_le hAB (c.Bc_le i0)
  let j0 : Fin c.D := ⟨c.A i0, hAD⟩
  have hj0 : j0.val = c.A i0 := rfl
  have hrowlt : (c.row i0).val < (c.row2 j0).val := by
    have hnot : ¬ (c.row2 j0 < c.row i0) := by
      intro hlt
      have h' := (c.mem_A_iff (i := i0) (j := j0)).mp hlt
      rw [hj0] at h'
      omega
    have hne : c.row i0 ≠ c.row2 j0 := c.row_ne i0 j0
    have hne' : (c.row i0).val ≠ (c.row2 j0).val := fun h => hne (Fin.ext h)
    have hnot' : ¬ ((c.row2 j0).val < (c.row i0).val) := by
      intro h; exact hnot (Fin.lt_def.mpr h)
    omega
  have hcollt : (c.col i0).val < (c.col2 j0).val := by
    have h' := (c.mem_B_iff (i := i0) (j := j0)).mpr (by rw [hj0]; exact hAB)
    exact h'
  have hlong := exists_longer_inc c (c.hJ j0)
    (by
      intro i
      have hile : i ≤ i0 := by
        rw [Fin.le_def]; show i.val ≤ c.L - 1; have := i.isLt; omega
      have h' := le_val_of_le c.hIrow hile
      omega)
    (by
      intro i
      have hile : i ≤ i0 := by
        rw [Fin.le_def]; show i.val ≤ c.L - 1; have := i.isLt; omega
      have h' := le_val_of_le c.hIcol hile
      omega)
  omega

/-- `m` is strictly below `D`: symmetric to `k_lt_L`, with a `J`-cell and the increasing chain. -/
lemma m_lt_D (c : Ctx n) (q : Quad c) : q.m < c.D := by
  have hD5 : 5 ≤ c.D := c.h5.2
  by_contra hcon
  push_neg at hcon
  let j0 : Fin c.D := ⟨c.D - 1, by omega⟩
  have hj0 : j0.val = c.D - 1 := rfl
  have hlev : (c.row2 j0).val + c.D - 1 < (c.col2 j0).val + 2 * j0.val := by
    rw [← q.hm j0]
    show j0.val < q.m
    omega
  have hCD : c.Cc j0 < c.Dc j0 := Quad.Cc_lt_Dc hlev
  have hCL : c.Cc j0 < c.L := lt_of_lt_of_le hCD (c.Dc_le j0)
  let i0 : Fin c.L := ⟨c.Cc j0, hCL⟩
  have hi0 : i0.val = c.Cc j0 := rfl
  have hrowlt : (c.row2 j0).val < (c.row i0).val := by
    have hnot : ¬ (c.row i0 < c.row2 j0) := by
      intro hlt
      have h' := (c.mem_C_iff (i := i0) (j := j0)).mp hlt
      rw [hi0] at h'
      omega
    have hne : c.row2 j0 ≠ c.row i0 := (c.row_ne i0 j0).symm
    have hne' : (c.row2 j0).val ≠ (c.row i0).val := fun h => hne (Fin.ext h)
    have hnot' : ¬ ((c.row i0).val < (c.row2 j0).val) := by
      intro h; exact hnot (Fin.lt_def.mpr h)
    omega
  have hcollt : (c.col i0).val < (c.col2 j0).val := by
    have h' := (c.mem_D_iff (i := i0) (j := j0)).mpr (by rw [hi0]; exact hCD)
    exact h'
  have hlong := exists_longer_dec c (c.hI i0)
    (by
      intro j
      have hjj : j ≤ j0 := by
        rw [Fin.le_def]; show j.val ≤ c.D - 1; have := j.isLt; omega
      have h' := le_val_of_le c.hJrow hjj
      omega)
    (by
      intro j
      have hjj : j ≤ j0 := by
        rw [Fin.le_def]; show j.val ≤ c.D - 1; have := j.isLt; omega
      have h' := le_val_of_le_anti c.hJcol hjj
      omega)
  omega

lemma k_le_L (c : Ctx n) (q : Quad c) : q.k ≤ c.L := le_of_lt (k_lt_L c q)
lemma m_le_D (c : Ctx n) (q : Quad c) : q.m ≤ c.D := le_of_lt (m_lt_D c q)

lemma u_lt_n (c : Ctx n) (q : Quad c) : q.u < n := by
  have h1 : q.k < c.L := k_lt_L c q
  have h2 : q.m < c.D := m_lt_D c q
  have h3 : c.L + c.D = n := c.hsum
  have h4 : q.u = q.k + q.m := q.hu
  omega

lemma v_lt_n (c : Ctx n) (q : Quad c) : q.v < n := by
  have h1 : q.k < c.L := k_lt_L c q
  have h3 : c.L + c.D = n := c.hsum
  have h4 : q.v = q.k + (c.D - q.m) := q.hv
  have h5 : q.m ≤ c.D := le_of_lt (m_lt_D c q)
  omega

/-! ## The strict quadrant structure -/

lemma row_lt_u_iff (c : Ctx n) (q : Quad c) (i : Fin c.L) :
    i.val < q.k ↔ (c.row i).val < q.u := by
  have hkL : q.k ≤ c.L := k_le_L c q
  have hmD : q.m ≤ c.D := m_le_D c q
  constructor
  · intro hi
    have hAle : c.A i ≤ q.m := by
      have hsub : (Finset.univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)) ⊆
          (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hnot
        rw [not_lt] at hnot
        exact absurd hj (not_lt.mpr (le_of_lt (q.hB_up i j hi hnot)))
      calc c.A i = (Finset.univ.filter (fun j : Fin c.D =>
              (c.row2 j).val < (c.row i).val)).card := rfl
        _ ≤ (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).card := Finset.card_le_card hsub
        _ = q.m := card_filter_val_lt c.D q.m hmD
    have hr := c.rank_row i
    have hu := q.hu
    omega
  · intro hrow
    by_contra hcon
    rw [not_lt] at hcon
    have hAge : q.m ≤ c.A i := by
      have hsub : (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)) ⊆
          (Finset.univ.filter (fun j : Fin c.D => (c.row2 j).val < (c.row i).val)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact q.hA_up i j hcon hj
      calc q.m = (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).card :=
            (card_filter_val_lt c.D q.m hmD).symm
        _ ≤ c.A i := Finset.card_le_card hsub
    have hr := c.rank_row i
    have hu := q.hu
    omega

lemma row2_lt_u_iff (c : Ctx n) (q : Quad c) (j : Fin c.D) :
    j.val < q.m ↔ (c.row2 j).val < q.u := by
  have hkL : q.k ≤ c.L := k_le_L c q
  have hmD : q.m ≤ c.D := m_le_D c q
  constructor
  · intro hj
    have hCle : c.Cc j ≤ q.k := by
      have hsub : (Finset.univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)) ⊆
          (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hnot
        rw [not_lt] at hnot
        exact absurd hi (not_lt.mpr (le_of_lt (q.hA_up i j hnot hj)))
      calc c.Cc j = (Finset.univ.filter (fun i : Fin c.L =>
              (c.row i).val < (c.row2 j).val)).card := rfl
        _ ≤ (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).card := Finset.card_le_card hsub
        _ = q.k := card_filter_val_lt c.L q.k hkL
    have hr := c.rank_row2 j
    have hu := q.hu
    omega
  · intro hrow
    by_contra hcon
    rw [not_lt] at hcon
    have hCge : q.k ≤ c.Cc j := by
      have hsub : (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)) ⊆
          (Finset.univ.filter (fun i : Fin c.L => (c.row i).val < (c.row2 j).val)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact q.hB_up i j hi hcon
      calc q.k = (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).card :=
            (card_filter_val_lt c.L q.k hkL).symm
        _ ≤ c.Cc j := Finset.card_le_card hsub
    have hr := c.rank_row2 j
    have hu := q.hu
    omega

lemma col_lt_v_iff (c : Ctx n) (q : Quad c) (i : Fin c.L) :
    i.val < q.k ↔ (c.col i).val < q.v := by
  have hkL : q.k ≤ c.L := k_le_L c q
  have hmD : q.m ≤ c.D := m_le_D c q
  constructor
  · intro hi
    have hlev : (c.row i).val + (c.col i).val < c.D + 2 * i.val := (q.hk i).mp hi
    have hBge : q.m ≤ c.Bc i := by
      have hsub : (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)) ⊆
          (Finset.univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact q.hD_up i j hi hj
      calc q.m = (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).card :=
            (card_filter_val_lt c.D q.m hmD).symm
        _ ≤ c.Bc i := Finset.card_le_card hsub
    have hB := c.Bc_eq i
    have hr := c.rank_row i
    have hle : i.val ≤ (c.col i).val := le_val_of_strictMono c.hIcol i.val i.isLt
    have hv := q.hv
    omega
  · intro hcol
    by_contra hcon
    rw [not_lt] at hcon
    have hBle : c.Bc i ≤ q.m := by
      have hsub : (Finset.univ.filter (fun j : Fin c.D => (c.col i).val < (c.col2 j).val)) ⊆
          (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)) := by
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hnot
        rw [not_lt] at hnot
        exact absurd hj (not_lt.mpr (le_of_lt (q.hC_up i j hcon hnot)))
      calc c.Bc i = (Finset.univ.filter (fun j : Fin c.D =>
              (c.col i).val < (c.col2 j).val)).card := rfl
        _ ≤ (Finset.univ.filter (fun j : Fin c.D => j.val < q.m)).card := Finset.card_le_card hsub
        _ = q.m := card_filter_val_lt c.D q.m hmD
    have hB := c.Bc_eq i
    have hle : i.val ≤ (c.col i).val := le_val_of_strictMono c.hIcol i.val i.isLt
    have hv := q.hv
    omega

lemma col2_ge_v_iff (c : Ctx n) (q : Quad c) (j : Fin c.D) :
    j.val < q.m ↔ q.v ≤ (c.col2 j).val := by
  have hkL : q.k ≤ c.L := k_le_L c q
  have hmD : q.m ≤ c.D := m_le_D c q
  constructor
  · intro hj
    have hDge : q.k ≤ c.Dc j := by
      have hsub : (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)) ⊆
          (Finset.univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        exact q.hD_up i j hi hj
      calc q.k = (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).card :=
            (card_filter_val_lt c.L q.k hkL).symm
        _ ≤ c.Dc j := Finset.card_le_card hsub
    have hD := c.rank_col2 j
    have hv := q.hv
    omega
  · intro hcol
    by_contra hcon
    rw [not_lt] at hcon
    have hDle : c.Dc j ≤ q.k := by
      have hsub : (Finset.univ.filter (fun i : Fin c.L => (c.col i).val < (c.col2 j).val)) ⊆
          (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)) := by
        intro i hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
        by_contra hnot
        rw [not_lt] at hnot
        exact absurd hi (not_lt.mpr (le_of_lt (q.hC_up i j hnot hcon)))
      calc c.Dc j = (Finset.univ.filter (fun i : Fin c.L =>
              (c.col i).val < (c.col2 j).val)).card := rfl
        _ ≤ (Finset.univ.filter (fun i : Fin c.L => i.val < q.k)).card := Finset.card_le_card hsub
        _ = q.k := card_filter_val_lt c.L q.k hkL
    have hD := c.rank_col2 j
    have hv := q.hv
    omega

end Submission.Obl.FoolingSlackLD5__flags
