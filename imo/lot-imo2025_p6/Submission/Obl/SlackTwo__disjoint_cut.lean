import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlack3LD5__cut
import Submission.Obl.monotone_chains
set_option linter.unusedVariables false

/-!
# `Submission.SlackTwo.disjoint_cut`

Given a permutation board (`n` black cells, no two in a row or column), a maximal increasing
chain `I` of length `L`, a maximal decreasing chain `J` of length `D` with `L + D = n - 1`,
and `I`, `J` disjoint, there is a cut `(u,v)` with `1 ≤ u, v ≤ n-1` such that every cell of `I`
is north-west or south-east of it (`row < u ↔ col < v`) and every cell of `J` is north-east or
south-west of it (`row < u ↔ v ≤ col`).

The proof is the lattice-crossing argument.  For an `I`-cell at index `i` compare two counts:
`Aext i`, the number of `J`-cells strictly above it, and `Bext i`, the number of `J`-cells
strictly to its right.  The predicate `Aext i ≤ Bext i` is downward closed, and its cardinality
`K` is the switch index.  Maximality of `I` gives `K ≥ 1` (otherwise a `J`-cell north-west of
the first `I`-cell could be prepended to `I`, contradicting the maximal length), and maximality
of the two chains gives `K ≤ L - 1` (the last `I`-cell has more `J`-cells above than to its
right: any `J`-cell to its right and not above it could be appended to `I`, and if the two
counts were equal the last `I`-cell itself could be inserted into `J`).  The cells of indices
`K-1` and `K` then bracket the cut, and a discrete intermediate value argument produces it.
-/

namespace Submission.Obl.SlackTwo__disjoint_cut

open Finset
open Imo2025P6
open Submission.Obl.FoolingSlack3LD5__cut

variable {n L D : ℕ}

/-- `Aext i` is the number of cells of the decreasing chain `J` strictly above the `i`-th cell
of the increasing chain `I`. -/
def Aext (row : Fin L → Fin n) (row2 : Fin D → Fin n) (i : Fin L) : ℕ :=
  cntLt (fun j : Fin D => (row2 j).val) (row i).val

/-- `Bext i` is the number of cells of the decreasing chain `J` strictly to the right of the
`i`-th cell of the increasing chain `I`. -/
def Bext (col : Fin L → Fin n) (col2 : Fin D → Fin n) (i : Fin L) : ℕ :=
  cntGe (fun j : Fin D => (col2 j).val) ((col i).val + 1)

/-- The switch index `K`: the number of `I`-indices at which `J` is not more to the right than
above. -/
def Kc (row : Fin L → Fin n) (row2 : Fin D → Fin n) (col : Fin L → Fin n)
    (col2 : Fin D → Fin n) : ℕ :=
  (univ.filter fun i : Fin L => Aext row row2 i ≤ Bext col col2 i).card

lemma Aext_mono {row : Fin L → Fin n} {row2 : Fin D → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    ∀ i j : Fin L, i ≤ j → Aext row row2 i ≤ Aext row row2 j := by
  intro i j hij
  simp only [Aext]
  refine cntLt_mono _ ?_
  rcases lt_or_eq_of_le hij with h | h
  · exact le_of_lt (hrow i j h)
  · rw [h]

lemma Bext_anti {col : Fin L → Fin n} {col2 : Fin D → Fin n}
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    ∀ i j : Fin L, i ≤ j → Bext col col2 j ≤ Bext col col2 i := by
  intro i j hij
  simp only [Bext]
  refine cntGe_anti _ ?_
  rcases lt_or_eq_of_le hij with h | h
  · have h' : (col i).val < (col j).val := hcol i j h
    omega
  · rw [h]

lemma good_down {row : Fin L → Fin n} {row2 : Fin D → Fin n} {col : Fin L → Fin n}
    {col2 : Fin D → Fin n} (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    {i j : Fin L} (hji : j ≤ i) (hi : Aext row row2 i ≤ Bext col col2 i) :
    Aext row row2 j ≤ Bext col col2 j :=
  le_trans (Aext_mono hrow j i hji) (le_trans hi (Bext_anti hcol j i hji))

lemma Kc_iff {row : Fin L → Fin n} {row2 : Fin D → Fin n} {col : Fin L → Fin n}
    {col2 : Fin D → Fin n} (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j) (i : Fin L) :
    (Aext row row2 i ≤ Bext col col2 i) ↔ i.val < Kc row row2 col col2 :=
  mem_filter_iff_val_lt_card (p := fun i : Fin L => Aext row row2 i ≤ Bext col col2 i)
    (fun i hi i' hi' => good_down hrow hcol hi' hi) i

/-- A strictly increasing chain is monotone on values. -/
lemma val_le_of_le {M : ℕ} {f : Fin M → Fin n} (hf : ∀ i j : Fin M, i < j → f i < f j)
    {i j : Fin M} (h : i ≤ j) : (f i).val ≤ (f j).val := by
  rcases lt_or_eq_of_le h with h' | h'
  · exact le_of_lt (hf i j h')
  · rw [h']

/-- The first index is below every index. -/
lemma fin_zero_le {M : ℕ} (hM : 0 < M) (i : Fin M) : (⟨0, hM⟩ : Fin M) ≤ i := by
  rw [Fin.le_def]; exact Nat.zero_le _

lemma pair_inj_inc {row : Fin L → Fin n} {col : Fin L → Fin n}
    (hrow : ∀ i j : Fin L, i < j → row i < row j) :
    Function.Injective (fun i : Fin L => (row i, col i)) := by
  intro a b h
  exact injective_of_lt (f := row) (fun i j hij => hrow i j hij) (congrArg Prod.fst h)

lemma pair_inj_dec {row2 : Fin D → Fin n} {col2 : Fin D → Fin n}
    (hrow : ∀ i j : Fin D, i < j → row2 i < row2 j) :
    Function.Injective (fun j : Fin D => (row2 j, col2 j)) := by
  intro a b h
  exact injective_of_lt (f := row2) (fun i j hij => hrow i j hij) (congrArg Prod.fst h)

lemma Kc_pos {row : Fin L → Fin n} {row2 : Fin D → Fin n} {col : Fin L → Fin n}
    {col2 : Fin D → Fin n} {all_black : Finset (Point n)}
    (hI : ∀ i : Fin L, (row i, col i) ∈ all_black)
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ all_black)
    (hrowinj : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q)
    (hrow_ne : ∀ (i : Fin L) (j : Fin D), row i ≠ row2 j)
    (hcol_ne : ∀ (i : Fin L) (j : Fin D), col i ≠ col2 j)
    (hLmax : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ all_black) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L)
    (hLpos : 0 < L) : 1 ≤ Kc row row2 col col2 := by
  have hgood0 : Aext row row2 ⟨0, hLpos⟩ ≤ Bext col col2 ⟨0, hLpos⟩ := by
    by_contra hcon
    push_neg at hcon
    have hA0 : Aext row row2 ⟨0, hLpos⟩
        = (univ.filter fun j : Fin D => (row2 j).val < (row ⟨0, hLpos⟩).val).card := rfl
    have hB0 : Bext col col2 ⟨0, hLpos⟩
        = (univ.filter fun j : Fin D => (col ⟨0, hLpos⟩).val + 1 ≤ (col2 j).val).card := rfl
    rw [hA0, hB0] at hcon
    have hsub : ¬ ((univ.filter fun j : Fin D => (row2 j).val < (row ⟨0, hLpos⟩).val)
        ⊆ (univ.filter fun j : Fin D => (col ⟨0, hLpos⟩).val + 1 ≤ (col2 j).val)) := by
      intro hs
      have hc := card_le_card hs
      omega
    obtain ⟨j, hjP, hjQ⟩ := not_subset.mp hsub
    simp only [mem_filter, mem_univ, true_and] at hjP hjQ
    -- the `J`-cell is north-west of the first `I`-cell
    have hjQ' : (col2 j).val < (col ⟨0, hLpos⟩).val := by
      have hne : (col2 j).val ≠ (col ⟨0, hLpos⟩).val :=
        fun h => hcol_ne ⟨0, hLpos⟩ j (Fin.ext h.symm)
      omega
    -- it can be prepended to `I`
    set img : Finset (Point n) := univ.image (fun i : Fin L => (row i, col i)) with himg
    have hcard_img : img.card = L := by
      rw [himg]
      rw [card_image_of_injective univ (pair_inj_inc hIrow)]
      simp
    have hp0notin : (row2 j, col2 j) ∉ img := by
      intro hp
      obtain ⟨i, -, hi⟩ := mem_image.mp hp
      exact hrow_ne i j (congrArg Prod.fst hi)
    have hCcard : (img ∪ {(row2 j, col2 j)}).card = L + 1 := by
      rw [card_union_of_disjoint
        (disjoint_singleton_right.mpr hp0notin), hcard_img, card_singleton]
    have hCsub : img ∪ {(row2 j, col2 j)} ⊆ all_black := by
      intro p hp
      simp only [himg, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hp
      obtain ⟨i, hi⟩ | hp0' := hp
      · rw [← hi]; exact hI i
      · rw [hp0']; exact hJ j
    have hCchain : Submission.Obl.monotone_chains.IsIncChain (img ∪ {(row2 j, col2 j)}) := by
      intro p hp q hq hpq
      simp only [himg, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hp hq
      obtain ⟨i, hi⟩ | hp0' := hp
      · rw [← hi] at hpq ⊢
        obtain ⟨i', hi'⟩ | hq0' := hq
        · rw [← hi'] at hpq ⊢
          dsimp only at hpq ⊢
          have hii : i < i' := by
            rcases lt_trichotomy i i' with h | h | h
            · exact h
            · rw [h] at hpq; exact absurd hpq (lt_irrefl _)
            · exact absurd hpq (by have h2 : (row i').val < (row i).val := hIrow i' i h; omega)
          exact hIcol i i' hii
        · rw [hq0'] at hpq ⊢
          dsimp only at hpq ⊢
          -- `row i < row2 j < row 0` is impossible
          have hlt0 : (row i).val < (row ⟨0, hLpos⟩).val := lt_trans hpq hjP
          have himposs : row i < row ⟨0, hLpos⟩ := hlt0
          rcases Nat.eq_zero_or_pos i.val with h | h
          · have hie : i = ⟨0, hLpos⟩ := Fin.ext h
            rw [hie] at himposs
            exact absurd himposs (lt_irrefl _)
          · have hlt2 : row ⟨0, hLpos⟩ < row i :=
              hIrow ⟨0, hLpos⟩ i (by rw [Fin.lt_def]; exact h)
            have h1 : (row i).val < (row ⟨0, hLpos⟩).val := himposs
            have h2 : (row ⟨0, hLpos⟩).val < (row i).val := hlt2
            omega
      · rw [hp0'] at hpq ⊢
        dsimp only at hpq ⊢
        obtain ⟨i', hi'⟩ | hq0' := hq
        · rw [← hi'] at hpq ⊢
          dsimp only at hpq ⊢
          exact lt_of_lt_of_le hjQ' (val_le_of_le hIcol (fin_zero_le hLpos i'))
        · rw [hq0'] at hpq
          exact absurd hpq (lt_irrefl _)
    obtain ⟨row', col', hmem', hrow'mono, hcol'mono⟩ :=
      Submission.Obl.monotone_chains.chain_to_functions_inc all_black hCcard hCsub hCchain
        hrowinj
    have := hLmax (L + 1) row' col' hmem' hrow'mono hcol'mono
    omega
  have hmem0 : (⟨0, hLpos⟩ : Fin L)
      ∈ univ.filter (fun i : Fin L => Aext row row2 i ≤ Bext col col2 i) :=
    mem_filter.mpr ⟨mem_univ _, hgood0⟩
  have hpos : 0 < (univ.filter (fun i : Fin L => Aext row row2 i ≤ Bext col col2 i)).card :=
    card_pos.mpr ⟨_, hmem0⟩
  simp only [Kc]
  omega

/-- The last `I`-cell has strictly more `J`-cells above it than to its right.  Otherwise a
`J`-cell to its right and not above could be appended to `I`, and if the two counts were equal
the last `I`-cell could be inserted into `J`; both contradict maximality. -/
lemma Kc_lt {row : Fin L → Fin n} {row2 : Fin D → Fin n} {col : Fin L → Fin n}
    {col2 : Fin D → Fin n} {all_black : Finset (Point n)}
    (hI : ∀ i : Fin L, (row i, col i) ∈ all_black)
    (hIrow : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ all_black)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hrowinj : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q)
    (hrow_ne : ∀ (i : Fin L) (j : Fin D), row i ≠ row2 j)
    (hcol_ne : ∀ (i : Fin L) (j : Fin D), col i ≠ col2 j)
    (hLmax : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ all_black) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L)
    (hDmax : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ all_black) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D)
    (hLpos : 0 < L) : Kc row row2 col col2 ≤ L - 1 := by
  have hL1 : L - 1 < L := by omega
  set iL : Fin L := ⟨L - 1, hL1⟩ with hiL
  have hnotgood : ¬ (Aext row row2 iL ≤ Bext col col2 iL) := by
    intro hle
    -- every `J`-cell right of the last `I`-cell is above it
    have hstep1 : ∀ j : Fin D, (col iL).val < (col2 j).val → (row2 j).val < (row iL).val := by
      intro j hcj
      by_contra hcon
      push_neg at hcon
      have hne : (row2 j).val ≠ (row iL).val := fun h => hrow_ne iL j (Fin.ext h.symm)
      have hlt : (row iL).val < (row2 j).val := by omega
      -- append the `J`-cell to `I`
      set imgI : Finset (Point n) := univ.image (fun i : Fin L => (row i, col i)) with himgI
      have hcard_img : imgI.card = L := by
        rw [himgI]
        rw [card_image_of_injective univ (pair_inj_inc hIrow)]
        simp
      have hp0notin : (row2 j, col2 j) ∉ imgI := by
        intro hp
        obtain ⟨i, -, hi⟩ := mem_image.mp hp
        exact hrow_ne i j (congrArg Prod.fst hi)
      have hCcard : (imgI ∪ {(row2 j, col2 j)}).card = L + 1 := by
        rw [card_union_of_disjoint
          (disjoint_singleton_right.mpr hp0notin), hcard_img, card_singleton]
      have hCsub : imgI ∪ {(row2 j, col2 j)} ⊆ all_black := by
        intro p hp
        simp only [himgI, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hp
        obtain ⟨i, hi⟩ | hp0' := hp
        · rw [← hi]; exact hI i
        · rw [hp0']; exact hJ j
      have hCchain : Submission.Obl.monotone_chains.IsIncChain (imgI ∪ {(row2 j, col2 j)}) := by
        intro p hp q hq hpq
        simp only [himgI, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hp hq
        obtain ⟨i, hi⟩ | hp0' := hp
        · rw [← hi] at hpq ⊢
          dsimp only at hpq ⊢
          obtain ⟨i', hi'⟩ | hq0' := hq
          · rw [← hi'] at hpq ⊢
            dsimp only at hpq ⊢
            have hii : i < i' := by
              rcases lt_trichotomy i i' with h | h | h
              · exact h
              · rw [h] at hpq; exact absurd hpq (lt_irrefl _)
              · exact absurd hpq (by have h2 : (row i').val < (row i).val := hIrow i' i h; omega)
            exact hIcol i i' hii
          · rw [hq0'] at hpq ⊢
            dsimp only at hpq ⊢
            have hile : i ≤ iL := by
              rw [Fin.le_def]
              have hiv := i.isLt
              have hlv : iL.val = L - 1 := rfl
              omega
            have hcol' : (col i).val ≤ (col iL).val := val_le_of_le hIcol hile
            omega
        · rw [hp0'] at hpq ⊢
          dsimp only at hpq ⊢
          obtain ⟨i, hi⟩ | hq0' := hq
          · rw [← hi] at hpq ⊢
            dsimp only at hpq ⊢
            have hile : i ≤ iL := by
              rw [Fin.le_def]
              have hiv := i.isLt
              have hlv : iL.val = L - 1 := rfl
              omega
            have hrow' : (row i).val ≤ (row iL).val := val_le_of_le hIrow hile
            omega
          · rw [hq0'] at hpq
            exact absurd hpq (lt_irrefl _)
      obtain ⟨row', col', hmem', hrow'mono, hcol'mono⟩ :=
        Submission.Obl.monotone_chains.chain_to_functions_inc all_black hCcard hCsub hCchain
          hrowinj
      have := hLmax (L + 1) row' col' hmem' hrow'mono hcol'mono
      omega
    -- hence the count of `J`-cells to the right is at most the count above
    have hBA : Bext col col2 iL ≤ Aext row row2 iL := by
      have hA : Aext row row2 iL
          = (univ.filter fun j : Fin D => (row2 j).val < (row iL).val).card := rfl
      have hB : Bext col col2 iL
          = (univ.filter fun j : Fin D => (col iL).val + 1 ≤ (col2 j).val).card := rfl
      rw [hA, hB]
      refine card_le_card ?_
      intro j hj
      simp only [mem_filter, mem_univ, true_and] at hj ⊢
      exact hstep1 j (by omega)
    have hAeq : Aext row row2 iL = Bext col col2 iL := le_antisymm hle hBA
    -- the two conditions coincide for every `J`-cell
    have hrow_iff : ∀ j : Fin D, ((row2 j).val < (row iL).val ↔ j.val < Aext row row2 iL) :=
      fun j => cntLt_index_iff hJrow (row iL).val j
    have hcol_iff : ∀ j : Fin D,
        ((col iL).val + 1 ≤ (col2 j).val ↔ j.val < Bext col col2 iL) :=
      fun j => cntGe_index_iff hJcol ((col iL).val + 1) j
    have hequiv : ∀ j : Fin D,
        ((row2 j).val < (row iL).val ↔ (col iL).val + 1 ≤ (col2 j).val) := by
      intro j
      rw [hrow_iff j, hcol_iff j, hAeq]
    -- insert the last `I`-cell into `J`
    set imgJ : Finset (Point n) := univ.image (fun j : Fin D => (row2 j, col2 j)) with himgJ
    have hcard_imgJ : imgJ.card = D := by
      rw [himgJ]
      rw [card_image_of_injective univ (pair_inj_dec hJrow)]
      simp
    have hxnotin : (row iL, col iL) ∉ imgJ := by
      intro hp
      obtain ⟨j, -, hj⟩ := mem_image.mp hp
      exact hrow_ne iL j (congrArg Prod.fst hj).symm
    have hCcard : (imgJ ∪ {(row iL, col iL)}).card = D + 1 := by
      rw [card_union_of_disjoint
        (disjoint_singleton_right.mpr hxnotin), hcard_imgJ, card_singleton]
    have hCsub : imgJ ∪ {(row iL, col iL)} ⊆ all_black := by
      intro p hp
      simp only [himgJ, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hp
      obtain ⟨j, hj⟩ | hx' := hp
      · rw [← hj]; exact hJ j
      · rw [hx']; exact hI iL
    have hCchain : Submission.Obl.monotone_chains.IsDecChain (imgJ ∪ {(row iL, col iL)}) := by
      intro p hp q hq hpq
      simp only [himgJ, mem_union, mem_image, mem_univ, true_and, mem_singleton] at hp hq
      obtain ⟨j, hj⟩ | hp' := hp
      · rw [← hj] at hpq ⊢
        obtain ⟨j', hj'⟩ | hq' := hq
        · rw [← hj'] at hpq ⊢
          dsimp only at hpq ⊢
          have hjj : j < j' := by
            rcases lt_trichotomy j j' with h | h | h
            · exact h
            · rw [h] at hpq; exact absurd hpq (lt_irrefl _)
            · exact absurd hpq (by have h2 : (row2 j').val < (row2 j).val := hJrow j' j h; omega)
          exact hJcol j j' hjj
        · rw [hq'] at hpq ⊢
          dsimp only at hpq ⊢
          have hq'eq : (col iL).val + 1 ≤ (col2 j).val := (hequiv j).mp hpq
          omega
      · rw [hp'] at hpq ⊢
        dsimp only at hpq ⊢
        obtain ⟨j', hj'⟩ | hq' := hq
        · rw [← hj'] at hpq ⊢
          dsimp only at hpq ⊢
          have hnot : ¬ ((row2 j').val < (row iL).val) := by omega
          have hnot2 : ¬ ((col iL).val + 1 ≤ (col2 j').val) := fun h => hnot ((hequiv j').mpr h)
          have hne : (col2 j').val ≠ (col iL).val :=
            fun h => hcol_ne iL j' (Fin.ext h.symm)
          omega
        · rw [hq'] at hpq
          exact absurd hpq (lt_irrefl _)
    obtain ⟨row', col', hmem', hrow'mono, hcol'mono⟩ :=
      Submission.Obl.monotone_chains.chain_to_functions_dec all_black hCcard hCsub hCchain
        hrowinj
    have := hDmax (D + 1) row' col' hmem' hrow'mono hcol'mono
    omega
  -- a non-good last index bounds the switch index
  have hiff := Kc_iff (row := row) (row2 := row2) (col := col) (col2 := col2) hIrow hIcol iL
  have hiLval : iL.val = L - 1 := rfl
  rw [hiff, hiLval] at hnotgood
  omega

end Submission.Obl.SlackTwo__disjoint_cut

open Imo2025P6

theorem Submission.SlackTwo.disjoint_cut : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D = n - 1 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∃ (u v : ℕ), 1 ≤ u ∧ u ≤ n - 1 ∧ 1 ≤ v ∧ v ≤ n - 1 ∧ (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) ∧ (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) := by
  intro n _ hn all_black hcard hrowinj hcolinj L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hLmax hDmax hLDle hLDeq hdisj
  classical
  -- rows and columns of `I` and of `J` are pairwise distinct
  have hrow_ne : ∀ (i : Fin L) (j : Fin D), row i ≠ row2 j := by
    intro i j h
    exact hdisj i j (hrowinj (row i, col i) (hI i) (row2 j, col2 j) (hJ j) (congrArg Fin.val h))
  have hcol_ne : ∀ (i : Fin L) (j : Fin D), col i ≠ col2 j := by
    intro i j h
    exact hdisj i j (hcolinj (row i, col i) (hI i) (row2 j, col2 j) (hJ j) (congrArg Fin.val h))
  -- the board is nonempty, so both chains have positive length
  have hne : all_black.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    rw [hempty] at hcard
    simp at hcard
    omega
  obtain ⟨p0, hp0⟩ := hne
  have hLpos : 0 < L := by
    have h := hLmax 1 (fun _ => p0.1) (fun _ => p0.2) (fun _ => hp0)
      (fun i j hij => absurd hij (by have := i.isLt; have := j.isLt; omega))
      (fun i j hij => absurd hij (by have := i.isLt; have := j.isLt; omega))
    omega
  have hDpos : 0 < D := by
    have h := hDmax 1 (fun _ => p0.1) (fun _ => p0.2) (fun _ => hp0)
      (fun i j hij => absurd hij (by have := i.isLt; have := j.isLt; omega))
      (fun i j hij => absurd hij (by have := i.isLt; have := j.isLt; omega))
    omega
  -- the switch index
  have hkpos : 1 ≤ Submission.Obl.SlackTwo__disjoint_cut.Kc row row2 col col2 :=
    Submission.Obl.SlackTwo__disjoint_cut.Kc_pos hI hIrow hIcol hJ hrowinj hrow_ne hcol_ne
      hLmax hLpos
  have hklt : Submission.Obl.SlackTwo__disjoint_cut.Kc row row2 col col2 ≤ L - 1 :=
    Submission.Obl.SlackTwo__disjoint_cut.Kc_lt hI hIrow hIcol hJ hJrow hJcol hrowinj hrow_ne
      hcol_ne hLmax hDmax hLpos
  have hkiff : ∀ i : Fin L,
      (Submission.Obl.SlackTwo__disjoint_cut.Aext row row2 i
        ≤ Submission.Obl.SlackTwo__disjoint_cut.Bext col col2 i)
      ↔ i.val < Submission.Obl.SlackTwo__disjoint_cut.Kc row row2 col col2 :=
    fun i => Submission.Obl.SlackTwo__disjoint_cut.Kc_iff hIrow hIcol i
  set kk : ℕ := Submission.Obl.SlackTwo__disjoint_cut.Kc row row2 col col2 with hkk
  have hk1 : kk - 1 < L := by omega
  have hk2 : kk < L := by omega
  let i0 : Fin L := ⟨kk - 1, hk1⟩
  let i1 : Fin L := ⟨kk, hk2⟩
  have hi0val : i0.val = kk - 1 := rfl
  have hi1val : i1.val = kk := rfl
  have hi0good : Submission.Obl.SlackTwo__disjoint_cut.Aext row row2 i0
      ≤ Submission.Obl.SlackTwo__disjoint_cut.Bext col col2 i0 :=
    (hkiff i0).mpr (by rw [hi0val]; omega)
  have hi1bad : ¬ (Submission.Obl.SlackTwo__disjoint_cut.Aext row row2 i1
      ≤ Submission.Obl.SlackTwo__disjoint_cut.Bext col col2 i1) := by
    intro h
    have := (hkiff i1).mp h
    rw [hi1val] at this
    omega
  -- the cut candidates and the target count
  set a : ℕ := (row i0).val + 1 with ha
  set b : ℕ := (row i1).val with hb
  set va : ℕ := (col i0).val + 1 with hva
  set vb : ℕ := (col i1).val with hvb
  set q : ℕ := max (Submission.Obl.SlackTwo__disjoint_cut.Aext row row2 i0)
    (Submission.Obl.SlackTwo__disjoint_cut.Bext col col2 i1) with hq
  have hi01 : i0 ≤ i1 := by
    rw [Fin.le_def, hi0val, hi1val]
    omega
  -- the four counts at `a`, `b`, `va`, `vb`
  have hFa : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) a
      = Submission.Obl.SlackTwo__disjoint_cut.Aext row row2 i0 := by
    rw [ha]
    simp only [Submission.Obl.SlackTwo__disjoint_cut.Aext]
    exact Submission.Obl.FoolingSlack3LD5__cut.cntLt_succ_eq
      (fun j hj => hrow_ne i0 j (Fin.ext hj.symm))
  have hFb : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) b
      = Submission.Obl.SlackTwo__disjoint_cut.Aext row row2 i1 := by
    rw [hb]
    simp only [Submission.Obl.SlackTwo__disjoint_cut.Aext]
  have hGva : Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) va
      = Submission.Obl.SlackTwo__disjoint_cut.Bext col col2 i0 := by
    rw [hva]
    simp only [Submission.Obl.SlackTwo__disjoint_cut.Bext]
  have hGvb : Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) vb
      = Submission.Obl.SlackTwo__disjoint_cut.Bext col col2 i1 := by
    rw [hvb]
    simp only [Submission.Obl.SlackTwo__disjoint_cut.Bext]
    exact Submission.Obl.FoolingSlack3LD5__cut.cntGe_eq_of_ne
      (fun j hj => hcol_ne i1 j (Fin.ext hj.symm))
  -- the bracketing inequalities
  have hqa : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) a ≤ q := by
    rw [hFa, hq]
    exact le_max_left _ _
  have hqb : Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) vb ≤ q := by
    rw [hGvb, hq]
    exact le_max_right _ _
  have hqc : q ≤ Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) va := by
    rw [hq, hGva]
    refine max_le hi0good ?_
    exact Submission.Obl.SlackTwo__disjoint_cut.Bext_anti hIcol i0 i1 hi01
  have hqd : q ≤ Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) b := by
    rw [hq, hFb]
    refine max_le ?_ (le_of_lt (not_le.mp hi1bad))
    exact Submission.Obl.SlackTwo__disjoint_cut.Aext_mono hIrow i0 i1 hi01
  have hab : a ≤ b := by
    rw [ha, hb]
    have h' : (row i0).val < (row i1).val :=
      hIrow i0 i1 (by rw [Fin.lt_def, hi0val, hi1val]; omega)
    omega
  have havb : va ≤ vb := by
    rw [hva, hvb]
    have h' : (col i0).val < (col i1).val :=
      hIcol i0 i1 (by rw [Fin.lt_def, hi0val, hi1val]; omega)
    omega
  -- integer injectivity of the two decreasing chains
  have hrow2_inj : Function.Injective (fun j : Fin D => (row2 j).val) := by
    intro i j h
    exact Submission.Obl.FoolingSlack3LD5__cut.injective_of_lt
      (f := row2) (fun a b hab => hJrow a b hab) (Fin.ext h)
  have hcol2_inj : Function.Injective (fun j : Fin D => (col2 j).val) := by
    intro i j h
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact absurd h.symm (ne_of_lt (hJcol i j hlt))
    · exact absurd h (ne_of_lt (hJcol j i hgt))
  -- the two discrete intermediate value arguments
  obtain ⟨u, hau, hub, huq⟩ :=
    Submission.Obl.FoolingSlack3LD5__cut.exists_eq_of_step_le
      (F := fun t => Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun j : Fin D => (row2 j).val) t)
      (fun t => Submission.Obl.FoolingSlack3LD5__cut.cntLt_step _ hrow2_inj t) hab hqa hqd
  obtain ⟨v, hvau, hvub, hvq⟩ :=
    Submission.Obl.FoolingSlack3LD5__cut.exists_eq_of_step_ge
      (G := fun t => Submission.Obl.FoolingSlack3LD5__cut.cntGe (fun j : Fin D => (col2 j).val) t)
      (fun t => Submission.Obl.FoolingSlack3LD5__cut.cntGe_step _ hcol2_inj t) havb hqc hqb
  -- the counts at `a`, `b`, `va`, `vb` of the increasing chain
  have hua_cnt : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) a = kk := by
    rw [ha]
    rw [Submission.Obl.FoolingSlack3LD5__cut.cntLt_succ_self
      (f := fun i : Fin L => (row i).val) (fun i j h => hIrow i j h) i0]
    rw [hi0val]
    omega
  have hub_cnt : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) b = kk := by
    rw [hb]
    exact Submission.Obl.FoolingSlack3LD5__cut.cntLt_self
      (f := fun i : Fin L => (row i).val) (fun i j h => hIrow i j h) i1
  have hva_cnt : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) va = kk := by
    rw [hva]
    rw [Submission.Obl.FoolingSlack3LD5__cut.cntLt_succ_self
      (f := fun i : Fin L => (col i).val) (fun i j h => hIcol i j h) i0]
    rw [hi0val]
    omega
  have hvb_cnt : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) vb = kk := by
    rw [hvb]
    exact Submission.Obl.FoolingSlack3LD5__cut.cntLt_self
      (f := fun i : Fin L => (col i).val) (fun i j h => hIcol i j h) i1
  have hu_eq : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (row i).val) u = kk := by
    have h1 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_mono
      (f := fun i : Fin L => (row i).val) hau
    have h2 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_mono
      (f := fun i : Fin L => (row i).val) hub
    rw [hua_cnt] at h1
    rw [hub_cnt] at h2
    omega
  have hv_eq : Submission.Obl.FoolingSlack3LD5__cut.cntLt (fun i : Fin L => (col i).val) v = kk := by
    have h1 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_mono
      (f := fun i : Fin L => (col i).val) hvau
    have h2 := Submission.Obl.FoolingSlack3LD5__cut.cntLt_mono
      (f := fun i : Fin L => (col i).val) hvub
    rw [hva_cnt] at h1
    rw [hvb_cnt] at h2
    omega
  refine ⟨u, v, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : 1 ≤ a := by rw [ha]; omega
    omega
  · have hb_le : b < n := (row i1).isLt
    omega
  · have h1 : 1 ≤ va := by rw [hva]; omega
    omega
  · have hvb_le : vb < n := (col i1).isLt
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
