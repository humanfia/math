import Mathlib
import ChallengeDeps

/-!
# Counting and lattice-crossing helpers for `FoolingSlack3LD5.cut`

This file supplies the elementary combinatorial tools used to prove that the two chains of
`FoolingSlack3LD5.cut` yields an admissible cut:

* `cntLt f t` and `cntGe f t`, the number of indices with `f i < t` respectively `t ≤ f i`;
* their index characterisations: for a strictly increasing `f`, `f i < t ↔ i < cntLt f t`,
  and dually for a strictly decreasing `f`;
* a discrete intermediate value lemma for sequences that move by at most one per step;
* the "extended chain" `rowExt`/`colExt` and the switch index `K` at which the row count and
  the column count of the decreasing chain swap order.
-/

namespace Submission.Obl.FoolingSlack3LD5__cut

open Finset

variable {m : ℕ}

/-! ## Counting indices below / above a threshold -/

/-- `cntLt f t` is the number of indices `i` with `f i < t`. -/
def cntLt (f : Fin m → ℕ) (t : ℕ) : ℕ := (univ.filter fun i => f i < t).card

/-- `cntGe f t` is the number of indices `i` with `t ≤ f i`. -/
def cntGe (f : Fin m → ℕ) (t : ℕ) : ℕ := (univ.filter fun i => t ≤ f i).card

lemma cntLt_mono (f : Fin m → ℕ) {s t : ℕ} (h : s ≤ t) : cntLt f s ≤ cntLt f t := by
  unfold cntLt
  exact card_le_card (fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega)

lemma cntGe_anti (f : Fin m → ℕ) {s t : ℕ} (h : s ≤ t) : cntGe f t ≤ cntGe f s := by
  unfold cntGe
  exact card_le_card (fun i hi => by
    simp only [mem_filter, mem_univ, true_and] at hi ⊢
    omega)

lemma cntLt_step (f : Fin m → ℕ) (hf : Function.Injective f) (t : ℕ) :
    cntLt f (t + 1) ≤ cntLt f t + 1 := by
  unfold cntLt
  have hunion : univ.filter (fun i => f i < t + 1)
      = (univ.filter fun i => f i = t) ∪ (univ.filter fun i => f i < t) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  have hdisj : Disjoint (univ.filter fun i => f i = t) (univ.filter fun i => f i < t) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_filter, mem_univ, true_and] at hi hj
    omega
  have hcard : (univ.filter fun i => f i = t).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact hf (ha.trans hb.symm)
  rw [hunion, card_union_of_disjoint hdisj]
  omega

lemma cntGe_step (f : Fin m → ℕ) (hf : Function.Injective f) (t : ℕ) :
    cntGe f t ≤ cntGe f (t + 1) + 1 := by
  unfold cntGe
  have hunion : univ.filter (fun i => t ≤ f i)
      = (univ.filter fun i => f i = t) ∪ (univ.filter fun i => t + 1 ≤ f i) := by
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  have hdisj : Disjoint (univ.filter fun i => f i = t) (univ.filter fun i => t + 1 ≤ f i) := by
    rw [disjoint_left]
    intro i hi hj
    simp only [mem_filter, mem_univ, true_and] at hi hj
    omega
  have hcard : (univ.filter fun i => f i = t).card ≤ 1 := by
    rw [card_le_one]
    intro a ha b hb
    simp only [mem_filter, mem_univ, true_and] at ha hb
    exact hf (ha.trans hb.symm)
  rw [hunion, card_union_of_disjoint hdisj]
  omega

/-! ## Index characterisations -/

/-- For a strictly increasing `f`, the indices with `f i < t` are exactly the indices below
`cntLt f t`. -/
lemma cntLt_index_iff {f : Fin m → ℕ} (hf : ∀ i j, i < j → f i < f j) (t : ℕ) (i : Fin m) :
    f i < t ↔ i.val < cntLt f t := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ univ.filter (fun k => f k < t) := by
      intro k hk
      rw [mem_Iic] at hk
      simp only [mem_filter, mem_univ, true_and]
      rcases lt_or_eq_of_le hk with h | h
      · exact lt_trans (hf k i h) hi
      · rw [h]; exact hi
    have hc := card_le_card hsub
    rw [Fin.card_Iic] at hc
    unfold cntLt
    omega
  · intro hi
    by_contra hcon
    push_neg at hcon
    have hsub : univ.filter (fun k => f k < t) ⊆ Finset.Iio i := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      rw [mem_Iio, Fin.lt_def]
      by_contra hik
      push_neg at hik
      rcases lt_or_eq_of_le hik with h | h
      · have hlt : i < k := by rw [Fin.lt_def]; exact h
        exact absurd (lt_of_lt_of_le hk hcon) (not_lt.mpr (le_of_lt (hf i k hlt)))
      · have hki : k = i := Fin.ext h.symm
        rw [hki] at hk
        omega
    have hc := card_le_card hsub
    rw [Fin.card_Iio] at hc
    unfold cntLt at hi
    omega

/-- For a strictly decreasing `f`, the indices with `t ≤ f i` are exactly the indices below
`cntGe f t`. -/
lemma cntGe_index_iff {f : Fin m → ℕ} (hf : ∀ i j, i < j → f j < f i) (t : ℕ) (i : Fin m) :
    t ≤ f i ↔ i.val < cntGe f t := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ univ.filter (fun k => t ≤ f k) := by
      intro k hk
      rw [mem_Iic] at hk
      simp only [mem_filter, mem_univ, true_and]
      rcases lt_or_eq_of_le hk with h | h
      · exact le_trans hi (le_of_lt (hf k i h))
      · rw [h]; exact hi
    have hc := card_le_card hsub
    rw [Fin.card_Iic] at hc
    unfold cntGe
    omega
  · intro hi
    by_contra hcon
    push_neg at hcon
    have hsub : univ.filter (fun k => t ≤ f k) ⊆ Finset.Iio i := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      rw [mem_Iio, Fin.lt_def]
      by_contra hik
      push_neg at hik
      rcases lt_or_eq_of_le hik with h | h
      · have hlt : i < k := by rw [Fin.lt_def]; exact h
        exact absurd hk (not_le.mpr (lt_trans (hf i k hlt) hcon))
      · have hki : k = i := Fin.ext h.symm
        rw [hki] at hk
        omega
    have hc := card_le_card hsub
    rw [Fin.card_Iio] at hc
    unfold cntGe at hi
    omega

/-- The count of entries strictly below `f i` is the index `i`. -/
lemma cntLt_self {f : Fin m → ℕ} (hf : ∀ i j, i < j → f i < f j) (i : Fin m) :
    cntLt f (f i) = i.val := by
  have hset : univ.filter (fun k => f k < f i) = Finset.Iio i := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_Iio, Fin.lt_def]
    constructor
    · intro hk
      by_contra hki
      push_neg at hki
      rcases lt_or_eq_of_le hki with h | h
      · have hlt : i < k := by rw [Fin.lt_def]; exact h
        exact absurd hk (not_lt.mpr (le_of_lt (hf i k hlt)))
      · have hki' : k = i := Fin.ext h.symm
        rw [hki'] at hk
        exact lt_irrefl _ hk
    · intro hk
      exact hf k i hk
  unfold cntLt
  rw [hset, Fin.card_Iio]

/-- The count of entries at most `f i` is the index `i` plus one. -/
lemma cntLt_succ_self {f : Fin m → ℕ} (hf : ∀ i j, i < j → f i < f j) (i : Fin m) :
    cntLt f (f i + 1) = i.val + 1 := by
  have hset : univ.filter (fun k => f k < f i + 1) = Finset.Iic i := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_Iic, Fin.le_def]
    constructor
    · intro hk
      by_contra hki
      push_neg at hki
      have hlt : i < k := by rw [Fin.lt_def]; exact hki
      have := hf i k hlt
      omega
    · intro hk
      rcases lt_or_eq_of_le hk with h | h
      · have hlt : k < i := by rw [Fin.lt_def]; exact h
        have := hf k i hlt
        omega
      · have hki' : k = i := Fin.ext h
        rw [hki']
        exact Nat.lt_succ_self _
  unfold cntLt
  rw [hset, Fin.card_Iic]

/-- If every entry is below `t`, then `cntLt f t` is the full index count. -/
lemma cntLt_eq_card {f : Fin m → ℕ} {t : ℕ} (h : ∀ i, f i < t) : cntLt f t = m := by
  have hset : univ.filter (fun i => f i < t) = univ := by
    ext i; simp [h i]
  unfold cntLt
  rw [hset]
  simp

/-- If every entry is below `t`, then `cntGe f t` vanishes. -/
lemma cntGe_eq_zero {f : Fin m → ℕ} {t : ℕ} (h : ∀ i, f i < t) : cntGe f t = 0 := by
  have hset : univ.filter (fun i => t ≤ f i) = ∅ := by
    ext i; simp [not_le.mpr (h i)]
  unfold cntGe
  rw [hset, card_empty]

/-- Adding one to the threshold does not change `cntLt` when no entry equals the threshold. -/
lemma cntLt_succ_eq {f : Fin m → ℕ} {t : ℕ} (h : ∀ i, f i ≠ t) :
    cntLt f (t + 1) = cntLt f t := by
  unfold cntLt
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  have := h i
  omega

/-- Adding one to the threshold does not change `cntGe` when no entry equals the threshold. -/
lemma cntGe_eq_of_ne {f : Fin m → ℕ} {t : ℕ} (h : ∀ i, f i ≠ t) :
    cntGe f t = cntGe f (t + 1) := by
  unfold cntGe
  congr 1
  ext i
  simp only [mem_filter, mem_univ, true_and]
  have := h i
  omega

/-! ## A discrete intermediate value lemma -/

/-- A sequence that grows by at most one per step hits every intermediate value. -/
lemma exists_eq_of_step_le {F : ℕ → ℕ} (hstep : ∀ t, F (t + 1) ≤ F t + 1)
    {a b q : ℕ} (hab : a ≤ b) (h1 : F a ≤ q) (h2 : q ≤ F b) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ F u = q := by
  classical
  set S : Finset ℕ := (Finset.Icc a b).filter (fun t => F t ≤ q) with hS
  have hne : S.Nonempty := ⟨a, by simp [hS, hab, h1]⟩
  set u : ℕ := S.max' hne with hu
  have huS : u ∈ S := by rw [hu]; exact max'_mem S hne
  rw [hS] at huS
  simp only [mem_filter, mem_Icc] at huS
  obtain ⟨⟨hau, hub⟩, huq⟩ := huS
  refine ⟨u, hau, hub, ?_⟩
  by_cases hb : u = b
  · rw [hb] at huq ⊢
    omega
  · have hnot : u + 1 ∉ S := by
      intro hmem
      have hle : u + 1 ≤ u := by simpa [hu] using le_max' S (u + 1) hmem
      omega
    have hnot' : ¬ (a ≤ u + 1 ∧ u + 1 ≤ b ∧ F (u + 1) ≤ q) := by
      simpa [hS, mem_filter, mem_Icc] using hnot
    have hq' : q < F (u + 1) := by
      by_contra hc
      push_neg at hc
      exact hnot' ⟨by omega, by omega, hc⟩
    have := hstep u
    omega

/-- A sequence that decreases by at most one per step hits every intermediate value. -/
lemma exists_eq_of_step_ge {G : ℕ → ℕ} (hstep : ∀ t, G t ≤ G (t + 1) + 1)
    {a b q : ℕ} (hab : a ≤ b) (h1 : q ≤ G a) (h2 : G b ≤ q) :
    ∃ u, a ≤ u ∧ u ≤ b ∧ G u = q := by
  classical
  set S : Finset ℕ := (Finset.Icc a b).filter (fun t => q ≤ G t) with hS
  have hne : S.Nonempty := ⟨a, by simp [hS, hab, h1]⟩
  set u : ℕ := S.max' hne with hu
  have huS : u ∈ S := by rw [hu]; exact max'_mem S hne
  rw [hS] at huS
  simp only [mem_filter, mem_Icc] at huS
  obtain ⟨⟨hau, hub⟩, huq⟩ := huS
  refine ⟨u, hau, hub, ?_⟩
  by_cases hb : u = b
  · rw [hb] at huq ⊢
    omega
  · have hnot : u + 1 ∉ S := by
      intro hmem
      have hle : u + 1 ≤ u := by simpa [hu] using le_max' S (u + 1) hmem
      omega
    have hnot' : ¬ (a ≤ u + 1 ∧ u + 1 ≤ b ∧ q ≤ G (u + 1)) := by
      simpa [hS, mem_filter, mem_Icc] using hnot
    have hq' : G (u + 1) < q := by
      by_contra hc
      push_neg at hc
      exact hnot' ⟨by omega, by omega, hc⟩
    have := hstep u
    omega

/-! ## Monotonicity of chains as functions -/

/-- A strictly increasing function on `Fin M` is monotone. -/
lemma apply_le_apply {M N : ℕ} {f : Fin M → Fin N} (hf : ∀ i j, i < j → f i < f j)
    {i j : Fin M} (h : i ≤ j) : f i ≤ f j := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact le_of_lt (hf i j h')
  · rw [h']

/-- A strictly increasing function on `Fin M` is injective. -/
lemma injective_of_lt {M N : ℕ} {f : Fin M → Fin N} (hf : ∀ i j, i < j → f i < f j) :
    Function.Injective f := by
  intro i j h
  by_contra hij
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact absurd h (ne_of_lt (hf i j hlt))
  · exact absurd h.symm (ne_of_lt (hf j i hgt))


/-! ## Downward closed predicates on `Fin M` -/

/-- For a downward closed predicate on `Fin M`, membership is equivalent to the index being
below the cardinality of the filtered set. -/
lemma mem_filter_iff_val_lt_card {M : ℕ} {p : Fin M → Prop} [DecidablePred p]
    (hdown : ∀ i, p i → ∀ i' : Fin M, i' ≤ i → p i') (i : Fin M) :
    p i ↔ i.val < (univ.filter p).card := by
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ univ.filter p := by
      intro k hk
      rw [mem_Iic] at hk
      simp only [mem_filter, mem_univ, true_and]
      exact hdown i hi k hk
    have hc := card_le_card hsub
    rw [Fin.card_Iic] at hc
    omega
  · intro hi
    by_contra hpi
    have hsub : univ.filter p ⊆ Finset.Iio i := by
      intro k hk
      simp only [mem_filter, mem_univ, true_and] at hk
      rw [mem_Iio, Fin.lt_def]
      by_contra hik
      push_neg at hik
      exact hpi (hdown k hk i hik)
    have hc := card_le_card hsub
    rw [Fin.card_Iio] at hc
    omega

section Data

variable {n L D : ℕ}

/-- The rows of the increasing chain, with a sentinel value `n` appended at index `L`. -/
def rowExt (row : Fin L → Fin n) (i : Fin (L + 1)) : ℕ :=
  if h : i.val < L then (row ⟨i.val, h⟩).val else n

/-- The columns of the increasing chain, with a sentinel value `n` appended at index `L`. -/
def colExt (col : Fin L → Fin n) (i : Fin (L + 1)) : ℕ :=
  if h : i.val < L then (col ⟨i.val, h⟩).val else n

lemma rowExt_apply {row : Fin L → Fin n} {i : Fin (L + 1)} (h : i.val < L) :
    rowExt row i = (row ⟨i.val, h⟩).val := by
  simp [rowExt, h]

lemma colExt_apply {col : Fin L → Fin n} {i : Fin (L + 1)} (h : i.val < L) :
    colExt col i = (col ⟨i.val, h⟩).val := by
  simp [colExt, h]

lemma rowExt_last {row : Fin L → Fin n} :
    rowExt row (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = n := by
  simp [rowExt]

lemma colExt_last {col : Fin L → Fin n} :
    colExt col (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = n := by
  simp [colExt]

lemma rowExt_le {row : Fin L → Fin n} (i : Fin (L + 1)) : rowExt row i ≤ n := by
  unfold rowExt
  by_cases h : i.val < L
  · rw [dif_pos h]; exact le_of_lt (row ⟨i.val, h⟩).isLt
  · rw [dif_neg h]

lemma colExt_le {col : Fin L → Fin n} (i : Fin (L + 1)) : colExt col i ≤ n := by
  unfold colExt
  by_cases h : i.val < L
  · rw [dif_pos h]; exact le_of_lt (col ⟨i.val, h⟩).isLt
  · rw [dif_neg h]

lemma rowExt_mono {row : Fin L → Fin n} (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    ∀ i j : Fin (L + 1), i ≤ j → rowExt row i ≤ rowExt row j := by
  intro i j hij
  by_cases hj : j.val < L
  · have hi : i.val < L := lt_of_le_of_lt (Fin.le_def.mp hij) hj
    rw [rowExt_apply (row := row) hi, rowExt_apply (row := row) hj]
    rcases lt_or_eq_of_le hij with h | h
    · exact le_of_lt (hrow ⟨i.val, hi⟩ ⟨j.val, hj⟩ h)
    · subst h; exact le_rfl
  · have hj' : rowExt row j = n := by simp [rowExt, hj]
    rw [hj']
    exact rowExt_le i

lemma colExt_mono {col : Fin L → Fin n} (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    ∀ i j : Fin (L + 1), i ≤ j → colExt col i ≤ colExt col j := by
  intro i j hij
  by_cases hj : j.val < L
  · have hi : i.val < L := lt_of_le_of_lt (Fin.le_def.mp hij) hj
    rw [colExt_apply (col := col) hi, colExt_apply (col := col) hj]
    rcases lt_or_eq_of_le hij with h | h
    · exact le_of_lt (hcol ⟨i.val, hi⟩ ⟨j.val, hj⟩ h)
    · subst h; exact le_rfl
  · have hj' : colExt col j = n := by simp [colExt, hj]
    rw [hj']
    exact colExt_le i

/-- `Aext i = #{j : row2 j < row i}` for `i < L`, and `Aext L = D`. -/
def Aext (row : Fin L → Fin n) (row2 : Fin D → Fin n) (i : Fin (L + 1)) : ℕ :=
  cntLt (fun j : Fin D => (row2 j).val) (rowExt row i)

/-- `Bext i = #{j : col i < col2 j}` for `i < L`, and `Bext L = 0`. -/
def Bext (col : Fin L → Fin n) (col2 : Fin D → Fin n) (i : Fin (L + 1)) : ℕ :=
  cntGe (fun j : Fin D => (col2 j).val) (colExt col i + 1)

/-- The number of indices `i` at which `Aext i ≤ Bext i`. -/
def K (row : Fin L → Fin n) (row2 : Fin D → Fin n) (col : Fin L → Fin n)
    (col2 : Fin D → Fin n) : ℕ :=
  (univ.filter fun i : Fin (L + 1) => Aext row row2 i ≤ Bext col col2 i).card

lemma Aext_mono {row : Fin L → Fin n} {row2 : Fin D → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    ∀ i j : Fin (L + 1), i ≤ j → Aext row row2 i ≤ Aext row row2 j :=
  fun i j hij => cntLt_mono _ (rowExt_mono hrow i j hij)

lemma Bext_anti {col : Fin L → Fin n} {col2 : Fin D → Fin n}
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    ∀ i j : Fin (L + 1), i ≤ j → Bext col col2 j ≤ Bext col col2 i := by
  intro i j hij
  exact cntGe_anti _ (by have := colExt_mono hcol i j hij; omega)

lemma good_down {row : Fin L → Fin n} {row2 : Fin D → Fin n} {col : Fin L → Fin n}
    {col2 : Fin D → Fin n} (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin (L + 1)} (hij : j ≤ i) (hi : Aext row row2 i ≤ Bext col col2 i) :
    Aext row row2 j ≤ Bext col col2 j :=
  le_trans (Aext_mono hrow j i hij) (le_trans hi (Bext_anti hcol j i hij))

lemma K_iff {row : Fin L → Fin n} {row2 : Fin D → Fin n} {col : Fin L → Fin n}
    {col2 : Fin D → Fin n} (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j) (i : Fin (L + 1)) :
    (Aext row row2 i ≤ Bext col col2 i) ↔ i.val < K row row2 col col2 := by
  have hdown : ∀ i : Fin (L + 1), (Aext row row2 i ≤ Bext col col2 i) →
      ∀ i' : Fin (L + 1), i' ≤ i → (Aext row row2 i' ≤ Bext col col2 i') :=
    fun i hi i' hi' => good_down hrow hcol hi' hi
  exact mem_filter_iff_val_lt_card hdown i

lemma Aext_last {row : Fin L → Fin n} {row2 : Fin D → Fin n} :
    Aext row row2 (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = D := by
  unfold Aext
  rw [rowExt_last]
  exact cntLt_eq_card (fun j => (row2 j).isLt)

lemma Bext_last {col : Fin L → Fin n} {col2 : Fin D → Fin n} :
    Bext col col2 (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) = 0 := by
  unfold Bext
  rw [colExt_last]
  apply cntGe_eq_zero
  intro j
  exact Nat.lt_succ_of_lt (col2 j).isLt

lemma K_le {row : Fin L → Fin n} {row2 : Fin D → Fin n} {col : Fin L → Fin n}
    {col2 : Fin D → Fin n} (hD : 0 < D) : K row row2 col col2 ≤ L := by
  have hlast : ¬ (Aext row row2 (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1))
      ≤ Bext col col2 (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1))) := by
    rw [Aext_last, Bext_last]
    intro h
    omega
  have hsub : univ.filter (fun i : Fin (L + 1) => Aext row row2 i ≤ Bext col col2 i)
      ⊆ Finset.Iio (⟨L, Nat.lt_succ_self L⟩ : Fin (L + 1)) := by
    intro i hi
    simp only [mem_filter, mem_univ, true_and] at hi
    rw [mem_Iio]
    by_contra hlt
    push_neg at hlt
    have hge : L ≤ i.val := by
      have := Fin.le_def.mp hlt
      simpa using this
    have hislt : i.val < L + 1 := i.isLt
    have hiL : i.val = L := by omega
    have hieq : i = ⟨L, Nat.lt_succ_self L⟩ := Fin.ext hiL
    rw [hieq] at hi
    exact hlast hi
  have hc := card_le_card hsub
  rw [Fin.card_Iio] at hc
  exact hc

/-- At the first index where `Bext` overtakes `Aext`, the index is at least one: otherwise a
`J`-cell above and to the left of the first `I`-cell could be prepended to the increasing
chain, contradicting its maximality. -/
lemma K_pos {row : Fin L → Fin n} {row2 : Fin D → Fin n} {col : Fin L → Fin n}
    {col2 : Fin D → Fin n} {all_black : Finset (Imo2025P6.Point n)}
    (hI : ∀ i : Fin L, (row i, col i) ∈ all_black)
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ all_black)
    (hrow_ne : ∀ (i : Fin L) (j : Fin D), row i ≠ row2 j)
    (hcol_ne : ∀ (i : Fin L) (j : Fin D), col i ≠ col2 j)
    (hLmax : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ all_black) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L)
    (hL : 0 < L) : 1 ≤ K row row2 col col2 := by
  have hgood : Aext row row2 (⟨0, Nat.succ_pos L⟩ : Fin (L + 1))
      ≤ Bext col col2 (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) := by
    by_contra hle
    push_neg at hle
    have hA0 : Aext row row2 (⟨0, Nat.succ_pos L⟩ : Fin (L + 1))
        = cntLt (fun j : Fin D => (row2 j).val) ((row ⟨0, hL⟩).val) := by
      unfold Aext
      rw [rowExt_apply (row := row) (i := (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)))
        (h := by simpa using hL)]
    have hB0 : Bext col col2 (⟨0, Nat.succ_pos L⟩ : Fin (L + 1))
        = cntGe (fun j : Fin D => (col2 j).val) ((col ⟨0, hL⟩).val + 1) := by
      unfold Bext
      rw [colExt_apply (col := col) (i := (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)))
        (h := by simpa using hL)]
    rw [hA0, hB0] at hle
    have hnotsub : ¬ (univ.filter (fun j : Fin D => (row2 j).val < (row ⟨0, hL⟩).val))
        ⊆ (univ.filter (fun j : Fin D => (col ⟨0, hL⟩).val < (col2 j).val)) := by
      intro hsub
      have hc := card_le_card hsub
      have hc' : (univ.filter (fun j : Fin D => (col ⟨0, hL⟩).val < (col2 j).val)).card
          = (univ.filter (fun j : Fin D => (col ⟨0, hL⟩).val + 1 ≤ (col2 j).val)).card := by
        have hset : univ.filter (fun j : Fin D => (col ⟨0, hL⟩).val < (col2 j).val)
            = univ.filter (fun j : Fin D => (col ⟨0, hL⟩).val + 1 ≤ (col2 j).val) := by
          ext j
          simp only [mem_filter, mem_univ, true_and]
          omega
        rw [hset]
      simp only [cntLt, cntGe] at hle
      omega
    obtain ⟨j, hjP, hjQ⟩ := not_subset.mp hnotsub
    simp only [mem_filter, mem_univ, true_and] at hjP hjQ
    have hjQ' : (col2 j).val < (col ⟨0, hL⟩).val := by
      have hne : (col2 j).val ≠ (col ⟨0, hL⟩).val := by
        intro h
        exact hcol_ne ⟨0, hL⟩ j (Fin.ext h.symm)
      omega
    let row' : Fin (L + 1) → Fin n := Fin.cons (row2 j) row
    let col' : Fin (L + 1) → Fin n := Fin.cons (col2 j) col
    have hmem : ∀ i : Fin (L + 1), (row' i, col' i) ∈ all_black := by
      intro i
      induction i using Fin.cases with
      | zero => simpa [row', col'] using hJ j
      | succ i => simpa [row', col'] using hI i
    have hrows : ∀ a b : Fin (L + 1), a < b → row' a < row' b := by
      intro a b hab
      induction a using Fin.cases with
      | zero =>
          induction b using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ b =>
              simp only [row', Fin.cons_zero, Fin.cons_succ]
              exact lt_of_lt_of_le hjP (apply_le_apply (f := row) (fun i j h => hIrow i j h) (by rw [Fin.le_def]; simp))
      | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ b =>
              simp only [row', Fin.cons_succ]
              exact hIrow a b (by simpa using hab)
    have hcols : ∀ a b : Fin (L + 1), a < b → col' a < col' b := by
      intro a b hab
      induction a using Fin.cases with
      | zero =>
          induction b using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ b =>
              simp only [col', Fin.cons_zero, Fin.cons_succ]
              exact lt_of_lt_of_le hjQ' (apply_le_apply (f := col) (fun i j h => hIcol i j h) (by rw [Fin.le_def]; simp))
      | succ a =>
          induction b using Fin.cases with
          | zero => exact absurd hab (Fin.not_lt_zero _)
          | succ b =>
              simp only [col', Fin.cons_succ]
              exact hIcol a b (by simpa using hab)
    have := hLmax (L + 1) row' col' hmem hrows hcols
    omega
  have hmem0 : (⟨0, Nat.succ_pos L⟩ : Fin (L + 1)) ∈
      univ.filter (fun i : Fin (L + 1) => Aext row row2 i ≤ Bext col col2 i) := by
    exact mem_filter.mpr ⟨mem_univ _, hgood⟩
  have hpos := card_pos.mpr ⟨_, hmem0⟩
  unfold K
  omega

end Data

end Submission.Obl.FoolingSlack3LD5__cut
