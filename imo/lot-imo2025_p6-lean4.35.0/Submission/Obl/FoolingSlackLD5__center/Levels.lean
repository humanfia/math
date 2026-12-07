import Submission.Obl.FoolingSlackLD5__center.Basic

/-!
# Level functions for `FoolingSlackLD5.center`

This file proves the counting facts behind the level functions
`d_i = a_i + p_i - (D + 2i)`, `e_j = q_j + 2j - (b_j + D - 1)` and the quadrant structure
theorem (the four cross inequalities), together with the row and column parts

`i < k ↔ a_i < u`, `j < m ↔ b_j < u`, `i < k ↔ p_i < v`, `j < m ↔ v ≤ q_j`

from the hypotheses of the frozen statement of `Submission.FoolingSlackLD5.center`.
-/

namespace Submission.Obl.FoolingSlackLD5__center

open Finset

variable {n L D : ℕ} {all_black : Finset (Imo2025P6.Point n)}
  {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
  {k m u v : ℕ}

/-- The level data `k, m, u, v` of the frozen statement. -/
structure LevelData (S : ChainSetup n all_black L D row col row2 col2) (k m u v : ℕ) : Prop where
  hu : u = k + m
  hv : v = k + (D - m)
  h1u : 1 ≤ u
  hun : u ≤ n
  h1v : 1 ≤ v
  hvn : v ≤ n
  hidxI : ∀ i : Fin L, i.val < k ↔ (row i).val + (col i).val < D + 2 * i.val
  hidxJ : ∀ j : Fin D, j.val < m ↔ (row2 j).val + D - 1 < (col2 j).val + 2 * j.val
  hQI : ∀ i : Fin L, i.val < k ↔ ((row i).val < u ∧ (col i).val < v)
  hQJ : ∀ j : Fin D, j.val < m ↔ ((row2 j).val < u ∧ v ≤ (col2 j).val)

/-- `A(a_i)`: the number of cells of the decreasing chain strictly above the row of `x_i`. -/
def AI (row : Fin L → Fin n) (row2 : Fin D → Fin n) (i : Fin L) : ℕ :=
  (univ.filter (fun j : Fin D => (row2 j).val < (row i).val)).card

/-- `P(p_i)`: the number of cells of the decreasing chain strictly right of the column of `x_i`. -/
def PI (col : Fin L → Fin n) (col2 : Fin D → Fin n) (i : Fin L) : ℕ :=
  (univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card

/-- `A'(b_j)`: the number of cells of the increasing chain strictly above the row of `y_j`. -/
def AJ (row : Fin L → Fin n) (row2 : Fin D → Fin n) (j : Fin D) : ℕ :=
  (univ.filter (fun i : Fin L => (row i).val < (row2 j).val)).card

/-- `P'(q_j)`: the number of cells of the increasing chain strictly left of the column of `y_j`. -/
def PJ (col : Fin L → Fin n) (col2 : Fin D → Fin n) (j : Fin D) : ℕ :=
  (univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card

/-- The two chains are disjoint as finite sets. -/
lemma ChainSetup.I_disjoint_J (S : ChainSetup n all_black L D row col row2 col2) : Disjoint (univ.image (fun i : Fin L => (row i, col i)))
    (univ.image (fun j : Fin D => (row2 j, col2 j))) := by
  rw [Finset.disjoint_left]
  intro x hxI hxJ
  rcases mem_image.mp hxI with ⟨i, -, hi⟩
  rcases mem_image.mp hxJ with ⟨j, -, hj⟩
  exact ChainSetup.chains_ne S i j (hi.trans hj.symm)

/-- `A(a_i) = a_i - i`. -/
lemma ChainSetup.AI_eq (S : ChainSetup n all_black L D row col row2 col2) (i : Fin L) :
    AI row row2 i + i.val = (row i).val := by
  set I : Finset (Imo2025P6.Point n) := univ.image (fun i : Fin L => (row i, col i)) with hI
  set J : Finset (Imo2025P6.Point n) := univ.image (fun j : Fin D => (row2 j, col2 j)) with hJ
  have hIJ : all_black = I ∪ J := by rw [hI, hJ]; exact (ChainSetup.union_eq S).symm
  have hdisj : Disjoint (I.filter (fun p : Imo2025P6.Point n => p.1.val < (row i).val))
      (J.filter (fun p : Imo2025P6.Point n => p.1.val < (row i).val)) :=
    (ChainSetup.I_disjoint_J S).mono (filter_subset _ _) (filter_subset _ _)
  have hsplit : (all_black.filter (fun p : Imo2025P6.Point n => p.1.val < (row i).val)).card
      = (I.filter (fun p : Imo2025P6.Point n => p.1.val < (row i).val)).card
        + (J.filter (fun p : Imo2025P6.Point n => p.1.val < (row i).val)).card := by
    rw [hIJ, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have hIcard : (I.filter (fun p : Imo2025P6.Point n => p.1.val < (row i).val)).card = i.val := by
    rw [hI, Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.I_inj S)]
    have hset : (univ.filter (fun a : Fin L => (row a).val < (row i).val)) = Finset.Iio i := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      exact (show StrictMono row from S.hIrow).lt_iff_lt
    rw [hset, Fin.card_Iio]
  have hJcard : (J.filter (fun p : Imo2025P6.Point n => p.1.val < (row i).val)).card
      = AI row row2 i := by
    rw [hJ, Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.J_inj S)]
    rfl
  have hBcard := ChainSetup.filter_row_card S (row i)
  rw [hBcard] at hsplit
  omega

/-- `P(p_i) = D + i - p_i`. -/
lemma ChainSetup.PI_eq (S : ChainSetup n all_black L D row col row2 col2) (i : Fin L) :
    PI col col2 i + (L - 1 - i.val) = n - 1 - (col i).val := by
  set I : Finset (Imo2025P6.Point n) := univ.image (fun i : Fin L => (row i, col i)) with hI
  set J : Finset (Imo2025P6.Point n) := univ.image (fun j : Fin D => (row2 j, col2 j)) with hJ
  have hIJ : all_black = I ∪ J := by rw [hI, hJ]; exact (ChainSetup.union_eq S).symm
  have hdisj : Disjoint (I.filter (fun p : Imo2025P6.Point n => (col i).val < p.2.val))
      (J.filter (fun p : Imo2025P6.Point n => (col i).val < p.2.val)) :=
    (ChainSetup.I_disjoint_J S).mono (filter_subset _ _) (filter_subset _ _)
  have hsplit : (all_black.filter (fun p : Imo2025P6.Point n => (col i).val < p.2.val)).card
      = (I.filter (fun p : Imo2025P6.Point n => (col i).val < p.2.val)).card
        + (J.filter (fun p : Imo2025P6.Point n => (col i).val < p.2.val)).card := by
    rw [hIJ, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have hIcard : (I.filter (fun p : Imo2025P6.Point n => (col i).val < p.2.val)).card
      = L - 1 - i.val := by
    rw [hI, Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.I_inj S)]
    have hset : (univ.filter (fun a : Fin L => (col i).val < (col a).val)) = Finset.Ioi i := by
      ext a
      simp only [mem_filter, mem_univ, true_and, mem_Ioi]
      exact (show StrictMono col from S.hIcol).lt_iff_lt
    rw [hset, Fin.card_Ioi]
  have hJcard : (J.filter (fun p : Imo2025P6.Point n => (col i).val < p.2.val)).card
      = PI col col2 i := by
    rw [hJ, Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.J_inj S)]
    rfl
  have hBcard := ChainSetup.filter_col_card S (col i)
  rw [hBcard] at hsplit
  omega

/-- `A'(b_j) = b_j - j`. -/
lemma ChainSetup.AJ_eq (S : ChainSetup n all_black L D row col row2 col2) (j : Fin D) :
    AJ row row2 j + j.val = (row2 j).val := by
  set I : Finset (Imo2025P6.Point n) := univ.image (fun i : Fin L => (row i, col i)) with hI
  set J : Finset (Imo2025P6.Point n) := univ.image (fun j : Fin D => (row2 j, col2 j)) with hJ
  have hIJ : all_black = I ∪ J := by rw [hI, hJ]; exact (ChainSetup.union_eq S).symm
  have hdisj : Disjoint (I.filter (fun p : Imo2025P6.Point n => p.1.val < (row2 j).val))
      (J.filter (fun p : Imo2025P6.Point n => p.1.val < (row2 j).val)) :=
    (ChainSetup.I_disjoint_J S).mono (filter_subset _ _) (filter_subset _ _)
  have hsplit : (all_black.filter (fun p : Imo2025P6.Point n => p.1.val < (row2 j).val)).card
      = (I.filter (fun p : Imo2025P6.Point n => p.1.val < (row2 j).val)).card
        + (J.filter (fun p : Imo2025P6.Point n => p.1.val < (row2 j).val)).card := by
    rw [hIJ, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have hIcard : (I.filter (fun p : Imo2025P6.Point n => p.1.val < (row2 j).val)).card
      = AJ row row2 j := by
    rw [hI, Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.I_inj S)]
    rfl
  have hJcard : (J.filter (fun p : Imo2025P6.Point n => p.1.val < (row2 j).val)).card = j.val := by
    rw [hJ, Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.J_inj S)]
    have hset : (univ.filter (fun b : Fin D => (row2 b).val < (row2 j).val)) = Finset.Iio j := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_Iio]
      exact (show StrictMono row2 from S.hJrow).lt_iff_lt
    rw [hset, Fin.card_Iio]
  have hBcard := ChainSetup.filter_row_card S (row2 j)
  rw [hBcard] at hsplit
  omega

/-- `P'(q_j) = q_j - (D-1-j)`. -/
lemma ChainSetup.PJ_eq (S : ChainSetup n all_black L D row col row2 col2) (j : Fin D) :
    PJ col col2 j + (D - 1 - j.val) = (col2 j).val := by
  set I : Finset (Imo2025P6.Point n) := univ.image (fun i : Fin L => (row i, col i)) with hI
  set J : Finset (Imo2025P6.Point n) := univ.image (fun j : Fin D => (row2 j, col2 j)) with hJ
  have hIJ : all_black = I ∪ J := by rw [hI, hJ]; exact (ChainSetup.union_eq S).symm
  have hdisj : Disjoint (I.filter (fun p : Imo2025P6.Point n => p.2.val < (col2 j).val))
      (J.filter (fun p : Imo2025P6.Point n => p.2.val < (col2 j).val)) :=
    (ChainSetup.I_disjoint_J S).mono (filter_subset _ _) (filter_subset _ _)
  have hsplit : (all_black.filter (fun p : Imo2025P6.Point n => p.2.val < (col2 j).val)).card
      = (I.filter (fun p : Imo2025P6.Point n => p.2.val < (col2 j).val)).card
        + (J.filter (fun p : Imo2025P6.Point n => p.2.val < (col2 j).val)).card := by
    rw [hIJ, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  have hIcard : (I.filter (fun p : Imo2025P6.Point n => p.2.val < (col2 j).val)).card
      = PJ col col2 j := by
    rw [hI, Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.I_inj S)]
    rfl
  have hJcard : (J.filter (fun p : Imo2025P6.Point n => p.2.val < (col2 j).val)).card
      = D - 1 - j.val := by
    rw [hJ, Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.J_inj S)]
    have hset : (univ.filter (fun b : Fin D => (col2 b).val < (col2 j).val)) = Finset.Ioi j := by
      ext b
      simp only [mem_filter, mem_univ, true_and, mem_Ioi]
      constructor
      · intro h
        by_contra hbj
        have hle : col2 j ≤ col2 b := (show StrictAnti col2 from S.hJcol).antitone (not_lt.mp hbj)
        exact absurd h (not_lt.mpr hle)
      · intro hbj
        exact (show StrictAnti col2 from S.hJcol) hbj
    rw [hset, Fin.card_Ioi]
  have hBcard := ChainSetup.filter_col_lt_card S (col2 j)
  rw [hBcard] at hsplit
  omega


/-- A strictly monotone map `Fin L → Fin n` satisfies `i ≤ f i` (at the level of values). -/
lemma le_of_strictMono {L n : ℕ} {f : Fin L → Fin n}
    (hf : ∀ i j : Fin L, i < j → f i < f j) (i : Fin L) : i.val ≤ (f i).val := by
  have hmono : StrictMono f := hf
  have hsub : (Finset.Iic i).image f ⊆ Finset.Iic (f i) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨j, hj, rfl⟩
    simp only [Finset.mem_Iic] at hj ⊢
    exact hmono.monotone hj
  have hcard : ((Finset.Iic i).image f).card = i.val + 1 := by
    rw [Finset.card_image_of_injective _ hmono.injective, Fin.card_Iic]
  have := Finset.card_le_card hsub
  rw [hcard, Fin.card_Iic] at this
  omega

/-- Split a filter of the board into its increasing-chain and decreasing-chain parts. -/
lemma ChainSetup.card_filter_split (S : ChainSetup n all_black L D row col row2 col2)
    (P : Imo2025P6.Point n → Prop) [DecidablePred P] :
    (all_black.filter P).card
      = (univ.filter (fun i : Fin L => P (row i, col i))).card
        + (univ.filter (fun j : Fin D => P (row2 j, col2 j))).card := by
  have hIJ : all_black = univ.image (fun i : Fin L => (row i, col i)) ∪
      univ.image (fun j : Fin D => (row2 j, col2 j)) := (ChainSetup.union_eq S).symm
  have hdisj : Disjoint ((univ.image (fun i : Fin L => (row i, col i))).filter P)
      ((univ.image (fun j : Fin D => (row2 j, col2 j))).filter P) :=
    (ChainSetup.I_disjoint_J S).mono (filter_subset _ _) (filter_subset _ _)
  rw [hIJ, Finset.filter_union, Finset.card_union_of_disjoint hdisj]
  congr 1
  · rw [Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.I_inj S)]
  · rw [Finset.filter_image, Finset.card_image_of_injective _ (ChainSetup.J_inj S)]

/-- `i < k` implies `d_i < 0`, i.e. `A(a_i) < P(p_i)`. -/
lemma ChainSetup.AI_lt_PI (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (i : Fin L) (h : i.val < k) :
    AI row row2 i < PI col col2 i := by
  have h1 := ChainSetup.AI_eq S i
  have h2 := ChainSetup.PI_eq S i
  have h3 := (Lv.hidxI i).mp h
  have h4 := S.hLD
  omega

/-- `k ≤ i` implies `d_i ≥ 0`, i.e. `P(p_i) ≤ A(a_i)`. -/
lemma ChainSetup.PI_le_AI (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (i : Fin L) (h : k ≤ i.val) :
    PI col col2 i ≤ AI row row2 i := by
  have h1 := ChainSetup.AI_eq S i
  have h2 := ChainSetup.PI_eq S i
  have h3 : ¬ (i.val < k) := not_lt.mpr h
  have h4 : ¬ ((row i).val + (col i).val < D + 2 * i.val) := (Lv.hidxI i).not.mp h3
  have h5 := S.hLD
  omega

/-- `j < m` implies `e_j > 0`, i.e. `A'(b_j) < P'(q_j)`. -/
lemma ChainSetup.AJ_lt_PJ (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (j : Fin D) (h : j.val < m) :
    AJ row row2 j < PJ col col2 j := by
  have h1 := ChainSetup.AJ_eq S j
  have h2 := ChainSetup.PJ_eq S j
  have h3 := (Lv.hidxJ j).mp h
  omega

/-- `m ≤ j` implies `e_j ≤ 0`, i.e. `P'(q_j) ≤ A'(b_j)`. -/
lemma ChainSetup.PJ_le_AJ (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (j : Fin D) (h : m ≤ j.val) :
    PJ col col2 j ≤ AJ row row2 j := by
  have h1 := ChainSetup.AJ_eq S j
  have h2 := ChainSetup.PJ_eq S j
  have h3 : ¬ (j.val < m) := not_lt.mpr h
  have h4 : ¬ ((row2 j).val + D - 1 < (col2 j).val + 2 * j.val) := (Lv.hidxJ j).not.mp h3
  omega

/-- If `x_i` is above `y_j` then `A(a_i) ≤ j`. -/
lemma ChainSetup.AI_le_of_lt (S : ChainSetup n all_black L D row col row2 col2)
    (i : Fin L) (j : Fin D) (h : (row i).val < (row2 j).val) :
    AI row row2 i ≤ j.val := by
  unfold AI
  have hsub : (univ.filter (fun j' : Fin D => (row2 j').val < (row i).val)) ⊆ Finset.Iio j := by
    intro j' hj'
    simp only [mem_filter, mem_univ, true_and, mem_Iio] at hj' ⊢
    by_contra hle
    have hmono : Monotone row2 := (show StrictMono row2 from S.hJrow).monotone
    have := hmono (not_lt.mp hle)
    omega
  calc (univ.filter (fun j' : Fin D => (row2 j').val < (row i).val)).card
      ≤ (Finset.Iio j).card := Finset.card_le_card hsub
    _ = j.val := Fin.card_Iio j

/-- If `y_j` is above `x_i` then `j + 1 ≤ A(a_i)`. -/
lemma ChainSetup.AI_ge_of_lt (S : ChainSetup n all_black L D row col row2 col2)
    (i : Fin L) (j : Fin D) (h : (row2 j).val < (row i).val) :
    j.val + 1 ≤ AI row row2 i := by
  unfold AI
  have hsub : Finset.Iic j ⊆ (univ.filter (fun j' : Fin D => (row2 j').val < (row i).val)) := by
    intro j' hj'
    simp only [mem_Iic] at hj'
    simp only [mem_filter, mem_univ, true_and]
    have hmono : Monotone row2 := (show StrictMono row2 from S.hJrow).monotone
    have := hmono hj'
    omega
  calc j.val + 1 = (Finset.Iic j).card := (Fin.card_Iic j).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- If `x_i` is above `y_j` then `A'(b_j) ≤ i`. -/
lemma ChainSetup.AJ_le_of_lt (S : ChainSetup n all_black L D row col row2 col2)
    (i : Fin L) (j : Fin D) (h : (row2 j).val < (row i).val) :
    AJ row row2 j ≤ i.val := by
  unfold AJ
  have hsub : (univ.filter (fun i' : Fin L => (row i').val < (row2 j).val)) ⊆ Finset.Iio i := by
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and, mem_Iio] at hi' ⊢
    by_contra hle
    have hmono : Monotone row := (show StrictMono row from S.hIrow).monotone
    have := hmono (not_lt.mp hle)
    omega
  calc (univ.filter (fun i' : Fin L => (row i').val < (row2 j).val)).card
      ≤ (Finset.Iio i).card := Finset.card_le_card hsub
    _ = i.val := Fin.card_Iio i

/-- If `x_i` is above `y_j` then `i + 1 ≤ A'(b_j)`. -/
lemma ChainSetup.AJ_ge_of_lt (S : ChainSetup n all_black L D row col row2 col2)
    (i : Fin L) (j : Fin D) (h : (row i).val < (row2 j).val) :
    i.val + 1 ≤ AJ row row2 j := by
  unfold AJ
  have hsub : Finset.Iic i ⊆ (univ.filter (fun i' : Fin L => (row i').val < (row2 j).val)) := by
    intro i' hi'
    simp only [mem_Iic] at hi'
    simp only [mem_filter, mem_univ, true_and]
    have hmono : Monotone row := (show StrictMono row from S.hIrow).monotone
    have := hmono hi'
    omega
  calc i.val + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- If `x_i` is left of `y_j` then `P(p_i) ≤ j`. -/
lemma ChainSetup.PI_le_of_lt (S : ChainSetup n all_black L D row col row2 col2)
    (i : Fin L) (j : Fin D) (h : (col2 j).val < (col i).val) :
    PI col col2 i ≤ j.val := by
  unfold PI
  have hsub : (univ.filter (fun j' : Fin D => (col i).val < (col2 j').val)) ⊆ Finset.Iio j := by
    intro j' hj'
    simp only [mem_filter, mem_univ, true_and, mem_Iio] at hj' ⊢
    by_contra hle
    have hanti : Antitone col2 := (show StrictAnti col2 from S.hJcol).antitone
    have := hanti (not_lt.mp hle)
    omega
  calc (univ.filter (fun j' : Fin D => (col i).val < (col2 j').val)).card
      ≤ (Finset.Iio j).card := Finset.card_le_card hsub
    _ = j.val := Fin.card_Iio j

/-- If `x_i` is left of `y_j` then `j + 1 ≤ P(p_i)`. -/
lemma ChainSetup.PI_ge_of_lt (S : ChainSetup n all_black L D row col row2 col2)
    (i : Fin L) (j : Fin D) (h : (col i).val < (col2 j).val) :
    j.val + 1 ≤ PI col col2 i := by
  unfold PI
  have hsub : Finset.Iic j ⊆ (univ.filter (fun j' : Fin D => (col i).val < (col2 j').val)) := by
    intro j' hj'
    simp only [mem_Iic] at hj'
    simp only [mem_filter, mem_univ, true_and]
    have hanti : Antitone col2 := (show StrictAnti col2 from S.hJcol).antitone
    have := hanti hj'
    omega
  calc j.val + 1 = (Finset.Iic j).card := (Fin.card_Iic j).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- If `x_i` is right of `y_j` then `P'(q_j) ≤ i`. -/
lemma ChainSetup.PJ_le_of_lt (S : ChainSetup n all_black L D row col row2 col2)
    (i : Fin L) (j : Fin D) (h : (col2 j).val < (col i).val) :
    PJ col col2 j ≤ i.val := by
  unfold PJ
  have hsub : (univ.filter (fun i' : Fin L => (col i').val < (col2 j).val)) ⊆ Finset.Iio i := by
    intro i' hi'
    simp only [mem_filter, mem_univ, true_and, mem_Iio] at hi' ⊢
    by_contra hle
    have hmono : Monotone col := (show StrictMono col from S.hIcol).monotone
    have := hmono (not_lt.mp hle)
    omega
  calc (univ.filter (fun i' : Fin L => (col i').val < (col2 j).val)).card
      ≤ (Finset.Iio i).card := Finset.card_le_card hsub
    _ = i.val := Fin.card_Iio i

/-- If `x_i` is left of `y_j` then `i + 1 ≤ P'(q_j)`. -/
lemma ChainSetup.PJ_ge_of_lt (S : ChainSetup n all_black L D row col row2 col2)
    (i : Fin L) (j : Fin D) (h : (col i).val < (col2 j).val) :
    i.val + 1 ≤ PJ col col2 j := by
  unfold PJ
  have hsub : Finset.Iic i ⊆ (univ.filter (fun i' : Fin L => (col i').val < (col2 j).val)) := by
    intro i' hi'
    simp only [mem_Iic] at hi'
    simp only [mem_filter, mem_univ, true_and]
    have hmono : Monotone col := (show StrictMono col from S.hIcol).monotone
    have := hmono hi'
    omega
  calc i.val + 1 = (Finset.Iic i).card := (Fin.card_Iic i).symm
    _ ≤ _ := Finset.card_le_card hsub

/-- Cross inequality (i): if `i ≥ k` and `j < m` then `b_j < a_i`. -/
lemma ChainSetup.cross_i (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (i : Fin L) (j : Fin D)
    (hik : k ≤ i.val) (hjm : j.val < m) : (row2 j).val < (row i).val := by
  have hne : (row2 j).val ≠ (row i).val := by
    intro hh
    exact ChainSetup.row_ne S i j (Fin.ext hh.symm)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exfalso
    have hAIle : AI row row2 i ≤ j.val := ChainSetup.AI_le_of_lt S i j hgt
    have hPIle : PI col col2 i ≤ AI row row2 i := ChainSetup.PI_le_AI S Lv i hik
    have hPIle' : PI col col2 i ≤ j.val := le_trans hPIle hAIle
    have hpne : (col i).val ≠ (col2 j).val := by
      intro hh
      exact ChainSetup.col_ne S i j (Fin.ext hh)
    rcases Nat.lt_or_gt_of_ne hpne with hpq | hqp
    · have hge := ChainSetup.PI_ge_of_lt S i j hpq
      omega
    · have hPJle : PJ col col2 j ≤ i.val := ChainSetup.PJ_le_of_lt S i j hqp
      have hAJge : i.val + 1 ≤ AJ row row2 j := ChainSetup.AJ_ge_of_lt S i j hgt
      have he := ChainSetup.AJ_lt_PJ S Lv j hjm
      omega

/-- Cross inequality (ii): if `i < k` and `j ≥ m` then `a_i < b_j`. -/
lemma ChainSetup.cross_ii (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (i : Fin L) (j : Fin D)
    (hik : i.val < k) (hjm : m ≤ j.val) : (row i).val < (row2 j).val := by
  have hne : (row i).val ≠ (row2 j).val := by
    intro hh
    exact ChainSetup.row_ne S i j (Fin.ext hh)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · exfalso
    have hpne : (col i).val ≠ (col2 j).val := by
      intro hh
      exact ChainSetup.col_ne S i j (Fin.ext hh)
    rcases Nat.lt_or_gt_of_ne hpne with hpq | hqp
    · have hPJge : i.val + 1 ≤ PJ col col2 j := ChainSetup.PJ_ge_of_lt S i j hpq
      have hAJle : AJ row row2 j ≤ i.val := ChainSetup.AJ_le_of_lt S i j hgt
      have he : PJ col col2 j ≤ AJ row row2 j := ChainSetup.PJ_le_AJ S Lv j hjm
      omega
    · have hPIle : PI col col2 i ≤ j.val := ChainSetup.PI_le_of_lt S i j hqp
      have hAIge : j.val + 1 ≤ AI row row2 i := ChainSetup.AI_ge_of_lt S i j hgt
      have hd := ChainSetup.AI_lt_PI S Lv i hik
      omega

/-- Cross inequality (iii): if `i ≥ k` and `j ≥ m` then `q_j < p_i`. -/
lemma ChainSetup.cross_iii (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (i : Fin L) (j : Fin D)
    (hik : k ≤ i.val) (hjm : m ≤ j.val) : (col2 j).val < (col i).val := by
  have hpne : (col2 j).val ≠ (col i).val := by
    intro hh
    exact ChainSetup.col_ne S i j (Fin.ext hh.symm)
  rcases Nat.lt_or_gt_of_ne hpne with hlt | hgt
  · exact hlt
  · exfalso
    have hPIge : j.val + 1 ≤ PI col col2 i := ChainSetup.PI_ge_of_lt S i j hgt
    have hPIle : PI col col2 i ≤ AI row row2 i := ChainSetup.PI_le_AI S Lv i hik
    have hAIge : j.val + 1 ≤ AI row row2 i := le_trans hPIge hPIle
    have hne : (row i).val ≠ (row2 j).val := by
      intro hh
      exact ChainSetup.row_ne S i j (Fin.ext hh)
    have hlt2 : (row2 j).val < (row i).val := by
      rcases Nat.lt_or_gt_of_ne hne with h2 | h2
      · exfalso
        have hAIle : AI row row2 i ≤ j.val := ChainSetup.AI_le_of_lt S i j h2
        omega
      · exact h2
    have hAJle : AJ row row2 j ≤ i.val := ChainSetup.AJ_le_of_lt S i j hlt2
    have hPJge : i.val + 1 ≤ PJ col col2 j := ChainSetup.PJ_ge_of_lt S i j hgt
    have he : PJ col col2 j ≤ AJ row row2 j := ChainSetup.PJ_le_AJ S Lv j hjm
    omega

/-- Cross inequality (iv): if `i < k` and `j < m` then `p_i < q_j`. -/
lemma ChainSetup.cross_iv (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (i : Fin L) (j : Fin D)
    (hik : i.val < k) (hjm : j.val < m) : (col i).val < (col2 j).val := by
  have hpne : (col i).val ≠ (col2 j).val := by
    intro hh
    exact ChainSetup.col_ne S i j (Fin.ext hh)
  rcases Nat.lt_or_gt_of_ne hpne with hlt | hgt
  · exact hlt
  · exfalso
    have hPIle : PI col col2 i ≤ j.val := ChainSetup.PI_le_of_lt S i j hgt
    have hd := ChainSetup.AI_lt_PI S Lv i hik
    have hne : (row i).val ≠ (row2 j).val := by
      intro hh
      exact ChainSetup.row_ne S i j (Fin.ext hh)
    have hlt2 : (row i).val < (row2 j).val := by
      rcases Nat.lt_or_gt_of_ne hne with h2 | h2
      · exact h2
      · exfalso
        have hAIge : j.val + 1 ≤ AI row row2 i := ChainSetup.AI_ge_of_lt S i j h2
        omega
    have hAJge : i.val + 1 ≤ AJ row row2 j := ChainSetup.AJ_ge_of_lt S i j hlt2
    have hPJle : PJ col col2 j ≤ i.val := ChainSetup.PJ_le_of_lt S i j hgt
    have he := ChainSetup.AJ_lt_PJ S Lv j hjm
    omega

/-- `k ≤ L`. -/
lemma ChainSetup.k_le_L (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) : k ≤ L := by
  by_contra h
  have hLk : L < k := Nat.lt_of_not_le h
  have hall : ∀ i : Fin L, i.val < k := fun i => lt_trans i.isLt hLk
  have hBcard : (all_black.filter (fun p : Imo2025P6.Point n => p.2.val < v)).card = v :=
    ChainSetup.filter_col_lt_card_gen S v Lv.hvn
  have hsplit := ChainSetup.card_filter_split S (fun p : Imo2025P6.Point n => p.2.val < v)
  rw [hBcard] at hsplit
  have hIpart : (univ.filter (fun i : Fin L => (col i).val < v)).card = L := by
    rw [Finset.filter_true_of_mem (fun i _ => ((Lv.hQI i).mp (hall i)).2)]
    simp
  have hJle : (univ.filter (fun j : Fin D => (col2 j).val < v)).card ≤ D - m := by
    have hsub : (univ.filter (fun j : Fin D => (col2 j).val < v)) ⊆
        (univ.filter (fun j : Fin D => m ≤ j.val)) := by
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      by_contra hjm
      have hjm' : j.val < m := not_le.mp hjm
      exact absurd hj (not_lt.mpr (((Lv.hQJ j).mp hjm').2))
    calc (univ.filter (fun j : Fin D => (col2 j).val < v)).card
        ≤ (univ.filter (fun j : Fin D => m ≤ j.val)).card := Finset.card_le_card hsub
      _ = D - m := ChainSetup.card_filter_val_le_any D m
  rw [hIpart] at hsplit
  have hv := Lv.hv
  have h2 : k + (D - m) ≤ L + (D - m) := by
    rw [← hv, hsplit]
    exact Nat.add_le_add_left hJle L
  omega

/-- `m ≤ D`.  Uses maximality of the decreasing chain through an explicit insertion. -/
lemma ChainSetup.m_le_D (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (hkL : k ≤ L) (hD5 : 5 ≤ D)
    (hmaxD : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ all_black) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) : m ≤ D := by
  by_contra h
  have hmD : D < m := Nat.lt_of_not_le h
  have hallj : ∀ j : Fin D, j.val < m := fun j => lt_trans j.isLt hmD
  have hvk : v = k := by have := Lv.hv; omega
  have hkLt : k < L := by
    have h1 := Lv.hun; have h2 := S.hLD; have h3 := Lv.hu; omega
  -- the I-rows with index below `k` are all at rows `< D + i`
  have ha : ∀ i : Fin L, i.val < k → (row i).val < D + i.val := by
    intro i hi
    have h1 := (Lv.hidxI i).mp hi
    have hpge : i.val ≤ (col i).val := le_of_strictMono S.hIcol i
    omega
  -- all J-rows are above `a_k`
  have hbk : ∀ j : Fin D, (row2 j).val < (row ⟨k, hkLt⟩).val :=
    fun j => ChainSetup.cross_i S Lv ⟨k, hkLt⟩ j (le_refl k) (hallj j)
  have hAID : AI row row2 ⟨k, hkLt⟩ = D := by
    unfold AI
    rw [Finset.filter_true_of_mem (fun j _ => hbk j)]
    simp
  have hak : (row ⟨k, hkLt⟩).val = D + k := by
    have h1 := ChainSetup.AI_eq S ⟨k, hkLt⟩
    rw [Fin.val_mk hkLt] at h1
    omega
  -- rows below `a_k` are exactly the `k` I-rows of index `< k` and the `D` J-rows
  have hI_below : ∀ i : Fin L, (row i).val < (row ⟨k, hkLt⟩).val → i.val < k := by
    intro i hi
    by_contra hik
    have hki : k ≤ i.val := not_lt.mp hik
    have hle : (⟨k, hkLt⟩ : Fin L) ≤ i := Fin.le_iff_val_le_val.mpr hki
    have := (show StrictMono row from S.hIrow).monotone hle
    omega
  -- row `D + k - 1` is a J-row
  have hr : (D + k - 1) + 1 = D + k := Nat.sub_add_cancel (by omega)
  have hrlt : D + k - 1 < (row ⟨k, hkLt⟩).val := by rw [hak]; omega
  have hJrow : ∃ j : Fin D, (row2 j).val = D + k - 1 := by
    obtain ⟨c, hc⟩ := ChainSetup.exists_black_row S (⟨D + k - 1, by omega⟩ : Fin n)
    rcases S.hcover (⟨D + k - 1, by omega⟩, c) hc with ⟨i, hi⟩ | ⟨j, hj⟩
    · exfalso
      have h1 : (row i).val = D + k - 1 := congrArg (fun p : Imo2025P6.Point n => p.1.val) hi
      have h2 : (row i).val < (row ⟨k, hkLt⟩).val := by rw [h1]; exact hrlt
      have h3 := hI_below i h2
      have h4 := ha i h3
      omega
    · exact ⟨j, congrArg (fun p : Imo2025P6.Point n => p.1.val) hj⟩
  have hbD : (row2 ⟨D - 1, by omega⟩).val = D + k - 1 := by
    have hmax : ∀ j : Fin D, j ≤ ⟨D - 1, by omega⟩ :=
      fun j => Fin.le_iff_val_le_val.mpr (by show j.val ≤ D - 1; have := j.isLt; omega)
    have hmono : Monotone row2 := (show StrictMono row2 from S.hJrow).monotone
    obtain ⟨j, hj⟩ := hJrow
    have h1 : (row2 j).val ≤ (row2 ⟨D - 1, by omega⟩).val := hmono (hmax j)
    have h2 : (row2 ⟨D - 1, by omega⟩).val < (row ⟨k, hkLt⟩).val := hbk _
    rw [hak] at h2
    omega
  -- hence every J-column is `> k`
  have hqD : k < (col2 ⟨D - 1, by omega⟩).val := by
    have h1 := (Lv.hidxJ ⟨D - 1, by omega⟩).mp (by show (D - 1) < m; omega)
    rw [hbD, Nat.add_sub_assoc (by omega : 1 ≤ D)] at h1
    have hD1 : (D - 1) + 1 = D := Nat.sub_add_cancel (by omega)
    omega
  have hqall : ∀ j : Fin D, k < (col2 j).val := by
    intro j
    have hanti : Antitone col2 := (show StrictAnti col2 from S.hJcol).antitone
    have hle : j ≤ ⟨D - 1, by omega⟩ :=
      Fin.le_iff_val_le_val.mpr (by show j.val ≤ D - 1; have := j.isLt; omega)
    have := hanti hle
    omega
  -- hence column `k` is an I-column, and it is the one of index `k`
  have hpk : (col ⟨k, hkLt⟩).val = k := by
    obtain ⟨r, hr⟩ := ChainSetup.exists_black_col S (⟨k, by omega⟩ : Fin n)
    have hI : ∃ i : Fin L, (col i).val = k := by
      rcases S.hcover (r, ⟨k, by omega⟩) hr with ⟨i, hi⟩ | ⟨j, hj⟩
      · exact ⟨i, congrArg (fun p : Imo2025P6.Point n => p.2.val) hi⟩
      · exfalso
        have h1 : (col2 j).val = k := congrArg (fun p : Imo2025P6.Point n => p.2.val) hj
        have h2 := hqall j
        omega
    obtain ⟨i, hi⟩ := hI
    have hik : i.val = k := by
      have h1 : i.val ≤ (col i).val := le_of_strictMono S.hIcol i
      rw [hi] at h1
      have h2 : k ≤ i.val := by
        by_contra hlt
        have hlt' : i.val < k := not_le.mp hlt
        have h3 := ((Lv.hQI i).mp hlt').2
        omega
      omega
    have hieq : i = ⟨k, hkLt⟩ := Fin.ext hik
    rw [← hieq]
    exact hi
  -- append `x_k` to the decreasing chain: a decreasing chain of length `D + 1`
  let row' : Fin (D + 1) → Fin n := Fin.snoc row2 (row ⟨k, hkLt⟩)
  let col' : Fin (D + 1) → Fin n := Fin.snoc col2 (col ⟨k, hkLt⟩)
  have hmem : ∀ i : Fin (D + 1), (row' i, col' i) ∈ all_black := by
    intro i
    cases i using Fin.lastCases with
    | last => simpa [row', col'] using S.hI ⟨k, hkLt⟩
    | cast i => simpa [row', col'] using S.hJ i
  have hrowmono : ∀ i j : Fin (D + 1), i < j → row' i < row' j := by
    intro a b hab
    cases a using Fin.lastCases with
    | last => exact absurd hab (not_lt.mpr (Fin.le_last b))
    | cast a =>
      cases b using Fin.lastCases with
      | last =>
        simp only [row', Fin.snoc_castSucc, Fin.snoc_last]
        have hmono : Monotone row2 := (show StrictMono row2 from S.hJrow).monotone
        have hle : a ≤ ⟨D - 1, by omega⟩ :=
          Fin.le_iff_val_le_val.mpr (by show a.val ≤ D - 1; have := a.isLt; omega)
        have h1 := hmono hle
        have h2 : (row2 ⟨D - 1, by omega⟩).val < (row ⟨k, hkLt⟩).val := hbk _
        omega
      | cast b =>
        simp only [row', Fin.snoc_castSucc]
        exact S.hJrow a b (by simpa using hab)
  have hcolmono : ∀ i j : Fin (D + 1), i < j → col' j < col' i := by
    intro a b hab
    cases a using Fin.lastCases with
    | last => exact absurd hab (not_lt.mpr (Fin.le_last b))
    | cast a =>
      cases b using Fin.lastCases with
      | last =>
        simp only [col', Fin.snoc_castSucc, Fin.snoc_last]
        show (col ⟨k, hkLt⟩).val < (col2 a).val
        rw [hpk]
        exact hqall a
      | cast b =>
        simp only [col', Fin.snoc_castSucc]
        exact S.hJcol a b (by simpa using hab)
  have := hmaxD (D + 1) row' col' hmem hrowmono hcolmono
  omega

/-- Row part for the increasing chain: `i < k ↔ a_i < u`. -/
lemma ChainSetup.row_part_I (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (hmD : m ≤ D) (i : Fin L) :
    i.val < k ↔ (row i).val < u := by
  constructor
  · intro h
    exact ((Lv.hQI i).mp h).1
  · intro h
    by_contra hk
    have hik : k ≤ i.val := not_lt.mp hk
    have hAIge : m ≤ AI row row2 i := by
      have hsub : (univ.filter (fun j : Fin D => j.val < m)) ⊆
          (univ.filter (fun j : Fin D => (row2 j).val < (row i).val)) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        exact ChainSetup.cross_i S Lv i j hik hj
      calc m = (univ.filter (fun j : Fin D => j.val < m)).card :=
            (card_filter_val_lt D m hmD).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h1 := ChainSetup.AI_eq S i
    have h2 := Lv.hu
    omega

/-- Row part for the decreasing chain: `j < m ↔ b_j < u`. -/
lemma ChainSetup.row_part_J (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (hkL : k ≤ L) (j : Fin D) :
    j.val < m ↔ (row2 j).val < u := by
  constructor
  · intro h
    exact ((Lv.hQJ j).mp h).1
  · intro h
    by_contra hj
    have hjm : m ≤ j.val := not_lt.mp hj
    have hAJge : k ≤ AJ row row2 j := by
      have hsub : (univ.filter (fun i : Fin L => i.val < k)) ⊆
          (univ.filter (fun i : Fin L => (row i).val < (row2 j).val)) := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        exact ChainSetup.cross_ii S Lv i j hi hjm
      calc k = (univ.filter (fun i : Fin L => i.val < k)).card :=
            (card_filter_val_lt L k hkL).symm
        _ ≤ _ := Finset.card_le_card hsub
    have h1 := ChainSetup.AJ_eq S j
    have h2 := Lv.hu
    omega

/-- Column part for the increasing chain: `i < k ↔ p_i < v`. -/
lemma ChainSetup.col_part_I (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (hmD : m ≤ D) (i : Fin L) :
    i.val < k ↔ (col i).val < v := by
  constructor
  · intro h
    exact ((Lv.hQI i).mp h).2
  · intro h
    by_contra hk
    have hik : k ≤ i.val := not_lt.mp hk
    have hPIle : PI col col2 i ≤ m := by
      have hsub : (univ.filter (fun j : Fin D => (col i).val < (col2 j).val)) ⊆
          (univ.filter (fun j : Fin D => j.val < m)) := by
        intro j hj
        simp only [mem_filter, mem_univ, true_and] at hj ⊢
        by_contra hjm
        have hjm' : m ≤ j.val := not_lt.mp hjm
        have hc := ChainSetup.cross_iii S Lv i j hik hjm'
        omega
      calc (univ.filter (fun j : Fin D => (col i).val < (col2 j).val)).card
          ≤ (univ.filter (fun j : Fin D => j.val < m)).card := Finset.card_le_card hsub
        _ = m := card_filter_val_lt D m hmD
    have h1 := ChainSetup.PI_eq S i
    have h2 := Lv.hv
    have h3 := S.hLD
    omega

/-- Column part for the decreasing chain: `j < m ↔ v ≤ q_j`. -/
lemma ChainSetup.col_part_J (S : ChainSetup n all_black L D row col row2 col2)
    (Lv : LevelData S k m u v) (hkL : k ≤ L) (j : Fin D) :
    j.val < m ↔ v ≤ (col2 j).val := by
  constructor
  · intro h
    exact ((Lv.hQJ j).mp h).2
  · intro h
    by_contra hj
    have hjm : m ≤ j.val := not_lt.mp hj
    have hPJle : PJ col col2 j ≤ k := by
      have hsub : (univ.filter (fun i : Fin L => (col i).val < (col2 j).val)) ⊆
          (univ.filter (fun i : Fin L => i.val < k)) := by
        intro i hi
        simp only [mem_filter, mem_univ, true_and] at hi ⊢
        by_contra hik
        have hik' : k ≤ i.val := not_lt.mp hik
        have hc := ChainSetup.cross_iii S Lv i j hik' hjm
        omega
      calc (univ.filter (fun i : Fin L => (col i).val < (col2 j).val)).card
          ≤ (univ.filter (fun i : Fin L => i.val < k)).card := Finset.card_le_card hsub
        _ = k := card_filter_val_lt L k hkL
    have h1 := ChainSetup.PJ_eq S j
    have h2 := Lv.hv
    omega

end Submission.Obl.FoolingSlackLD5__center
