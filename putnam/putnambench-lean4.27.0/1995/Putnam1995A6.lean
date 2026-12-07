import Mathlib

set_option maxHeartbeats 2000000

open Filter Topology Real
open scoped BigOperators

namespace Putnam1995A6

private abbrev Row := Fin 3
private abbrev Col := Equiv.Perm Row
private abbrev Block := Fin 3 → Col

private def intOfRow (i : Row) : ℤ := (i.val : ℤ) + 1

private def rowOfInt (z : ℤ) : Row :=
  if z = 1 then ⟨0, by omega⟩ else if z = 2 then ⟨1, by omega⟩ else ⟨2, by omega⟩

private lemma rowOfInt_intOfRow (i : Row) : rowOfInt (intOfRow i) = i := by
  fin_cases i <;> simp [rowOfInt, intOfRow]

private lemma intOfRow_injective : Function.Injective intOfRow := by
  intro a b h
  have := congrArg rowOfInt h
  simpa [rowOfInt_intOfRow] using this

private lemma intOfRow_rowOfInt {z : ℤ} (hz : z ∈ ({1, 2, 3} : Set ℤ)) :
    intOfRow (rowOfInt z) = z := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl <;> simp [rowOfInt, intOfRow]

private noncomputable def colPermOfValid (v : Row → ℤ)
    (hv : Set.range v = ({1, 2, 3} : Set ℤ)) : Col :=
  Equiv.ofBijective (fun i => rowOfInt (v i)) <| by
    have hsurj : Function.Surjective (fun i : Row => rowOfInt (v i)) := by
      intro k
      have hk : intOfRow k ∈ Set.range v := by
        rw [hv]
        fin_cases k <;> simp [intOfRow]
      rcases hk with ⟨i, hi⟩
      refine ⟨i, ?_⟩
      change rowOfInt (v i) = k
      rw [hi, rowOfInt_intOfRow]
    have hinj : Function.Injective (fun i : Row => rowOfInt (v i)) :=
      (Finite.injective_iff_surjective (α := Row)).mpr hsurj
    exact ⟨hinj, hsurj⟩

private lemma colPermOfValid_apply_val (v : Row → ℤ)
    (hv : Set.range v = ({1, 2, 3} : Set ℤ)) (i : Row) :
    intOfRow (colPermOfValid v hv i) = v i := by
  unfold colPermOfValid
  rw [Equiv.ofBijective_apply]
  exact intOfRow_rowOfInt (by rw [← hv]; exact ⟨i, rfl⟩)

private def devOfCol (c : Col) (i : Row) : ℤ := intOfRow (c i) - 2

private lemma col_range (c : Col) : Set.range (fun i : Row => intOfRow (c i)) = ({1, 2, 3} : Set ℤ) := by
  ext z
  constructor
  · rintro ⟨i, rfl⟩
    generalize hci : c i = ci
    fin_cases ci <;> simp [intOfRow, hci]
  · intro hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨c.symm ⟨0, by omega⟩, by simp [intOfRow]⟩
    · exact ⟨c.symm ⟨1, by omega⟩, by simp [intOfRow]⟩
    · exact ⟨c.symm ⟨2, by omega⟩, by simp [intOfRow]⟩

private def blockSum (b : Block) (i : Row) : ℤ := ∑ j : Fin 3, devOfCol (b j) i

private def diffVec (u v : Row → ℤ) : Row → ℤ := fun i => u i - v i

private def isRootVec (v : Row → ℤ) : Prop := ∃ c : Col, ∀ i : Row, v i = devOfCol c i

private instance (v : Row → ℤ) : Decidable (isRootVec v) := by
  unfold isRootVec
  infer_instance

private lemma block_card_bound_for_witness (b0 : Block) :
    Fintype.card (Fin 4 × {b : Block // blockSum b = blockSum b0}) ≤
      Fintype.card {b : Block // isRootVec (diffVec (blockSum b) (blockSum b0))} := by
  native_decide +revert

private noncomputable def blockEmbeddingRaw (s : Row → ℤ) :
    (Fin 4 × {b : Block // blockSum b = s}) ↪
      {b : Block // isRootVec (diffVec (blockSum b) s)} := by
  classical
  by_cases hs : ∃ b : Block, blockSum b = s
  · let b0 : Block := Classical.choose hs
    have hb0 : blockSum b0 = s := Classical.choose_spec hs
    have hcard : Fintype.card (Fin 4 × {b : Block // blockSum b = s}) ≤
        Fintype.card {b : Block // isRootVec (diffVec (blockSum b) s)} := by
      simpa [hb0] using block_card_bound_for_witness b0
    exact Classical.choice (Function.Embedding.nonempty_of_card_le hcard)
  · refine ⟨fun x => False.elim ?_, ?_⟩
    · exact hs ⟨x.2.1, x.2.2⟩
    · intro x _ _
      exact False.elim (hs ⟨x.2.1, x.2.2⟩)

private lemma blockEmbeddingRaw_cast_apply {s t : Row → ℤ} (h : s = t)
    (tag : Fin 4) (b : Block) (hb : blockSum b = s) :
    ((blockEmbeddingRaw t) ⟨tag, ⟨b, hb.trans h⟩⟩).1 =
      ((blockEmbeddingRaw s) ⟨tag, ⟨b, hb⟩⟩).1 := by
  cases h
  rfl

private lemma blockSum_total_zero (b : Block) : ∑ i : Row, blockSum b i = 0 := by
  native_decide +revert

private lemma root_set_eq (K : ℤ) (c : Col) :
    ({K + devOfCol c i | i : Row} : Set ℤ) = {K - 1, K, K + 1} := by
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    generalize hci : c i = ci
    fin_cases ci
    · simp [devOfCol, intOfRow, hci]
      ring
    · simp [devOfCol, intOfRow, hci]
    · simp [devOfCol, intOfRow, hci]
  · intro hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl | rfl
    · refine ⟨c.symm ⟨0, by omega⟩, ?_⟩
      simp [devOfCol, intOfRow]
      ring
    · refine ⟨c.symm ⟨1, by omega⟩, ?_⟩
      simp [devOfCol, intOfRow]
    · refine ⟨c.symm ⟨2, by omega⟩, ?_⟩
      simp [devOfCol, intOfRow]

private lemma three_consecutive_encard (K : ℤ) :
    ({K - 1, K, K + 1} : Set ℤ).encard = 3 := by
  rw [Set.encard_eq_three]
  exact ⟨K - 1, K, K + 1, by omega, by omega, by omega, rfl⟩

private abbrev N : ℕ := 1995

private def firstCol (k : Fin 3) : Fin N := ⟨k.val, by fin_cases k <;> norm_num [N]⟩

private lemma firstCol_injective : Function.Injective firstCol := by
  intro a b h
  have hv : (firstCol a).val = (firstCol b).val := congrArg (fun x : Fin N => x.val) h
  exact Fin.ext hv

private def firstColEmb : Fin 3 ↪ Fin N := ⟨firstCol, firstCol_injective⟩

private def firstCols : Finset (Fin N) := (Finset.univ : Finset (Fin 3)).map firstColEmb

private lemma firstCols_eq : firstCols = {firstCol 0, firstCol 1, firstCol 2} := by
  ext j
  constructor
  · intro hj
    simp [firstCols, firstColEmb] at hj
    rcases hj with ⟨k, rfl⟩
    fin_cases k <;> simp
  · intro hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl | rfl <;> simp [firstCols, firstColEmb]

private lemma mem_firstCols {j : Fin N} : j ∈ firstCols ↔ ∃ k : Fin 3, firstCol k = j := by
  simp [firstCols, firstColEmb]

private def deltaAt (B : Block) (M : Matrix Row (Fin N) ℤ) (i : Row) (j : Fin N) : ℤ :=
  if j = firstCol 0 then intOfRow (B 0 i) - M i (firstCol 0)
  else if j = firstCol 1 then intOfRow (B 1 i) - M i (firstCol 1)
  else if j = firstCol 2 then intOfRow (B 2 i) - M i (firstCol 2)
  else 0

private def replaceFirstBlock (B : Block) (M : Matrix Row (Fin N) ℤ) :
    Matrix Row (Fin N) ℤ :=
  fun i j => M i j + deltaAt B M i j

private lemma replaceFirstBlock_first (B : Block) (M : Matrix Row (Fin N) ℤ)
    (i : Row) (k : Fin 3) :
    replaceFirstBlock B M i (firstCol k) = intOfRow (B k i) := by
  fin_cases k <;> simp [replaceFirstBlock, deltaAt, firstCol]

private lemma deltaAt_not_first {B : Block} {M : Matrix Row (Fin N) ℤ} {i : Row} {j : Fin N}
    (hj : j ∉ firstCols) : deltaAt B M i j = 0 := by
  have h0 : j ≠ firstCol 0 := by
    intro h
    exact hj ((mem_firstCols).2 ⟨0, h.symm⟩)
  have h1 : j ≠ firstCol 1 := by
    intro h
    exact hj ((mem_firstCols).2 ⟨1, h.symm⟩)
  have h2 : j ≠ firstCol 2 := by
    intro h
    exact hj ((mem_firstCols).2 ⟨2, h.symm⟩)
  simp [deltaAt, h0, h1, h2]

private lemma replaceFirstBlock_not_first {B : Block} {M : Matrix Row (Fin N) ℤ}
    {i : Row} {j : Fin N} (hj : j ∉ firstCols) :
    replaceFirstBlock B M i j = M i j := by
  simp [replaceFirstBlock, deltaAt_not_first (B := B) (M := M) (i := i) hj]

private lemma sum_deltaAt (B : Block) (M : Matrix Row (Fin N) ℤ) (i : Row) :
    (∑ j : Fin N, deltaAt B M i j) =
      (intOfRow (B 0 i) - M i (firstCol 0)) +
        (intOfRow (B 1 i) - M i (firstCol 1)) +
          (intOfRow (B 2 i) - M i (firstCol 2)) := by
  rw [← Finset.sum_subset (Finset.subset_univ firstCols)
    (fun j _ hj => deltaAt_not_first (B := B) (M := M) (i := i) hj)]
  rw [firstCols_eq]
  simp [deltaAt, firstCol]
  ring

private lemma rowSum_replaceFirstBlock (B b : Block) (M : Matrix Row (Fin N) ℤ)
    (hblock : ∀ k i, intOfRow (b k i) = M i (firstCol k)) (i : Row) :
    (∑ j : Fin N, replaceFirstBlock B M i j) =
      (∑ j : Fin N, M i j) + diffVec (blockSum B) (blockSum b) i := by
  simp [replaceFirstBlock, Finset.sum_add_distrib, sum_deltaAt, diffVec, blockSum,
    devOfCol, hblock]
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  ring

private lemma eq_of_range_encard_one {f : Row → ℤ} (h : (Set.range f).encard = 1) :
    ∀ i : Row, f i = f 0 := by
  intro i
  have hle : (Set.range f).encard ≤ 1 := by rw [h]
  exact (Set.encard_le_one_iff.mp hle) (f i) (f 0) ⟨i, rfl⟩ ⟨0, rfl⟩

private lemma valid_columns_of_mem {n : ℕ}
    {SM : (n : ℕ) → Set (Matrix (Fin 3) (Fin n) ℤ)}
    (hSM : ∀ n, SM n = {M : Matrix (Fin 3) (Fin n) ℤ | ∀ j : Fin n,
      {M i j | i : Fin 3} = ({1, 2, 3} : Set ℤ)})
    {M : Matrix Row (Fin n) ℤ} (hM : M ∈ SM n) :
    ∀ j : Fin n, Set.range (fun i : Row => M i j) = ({1, 2, 3} : Set ℤ) := by
  have hmem : M ∈ {M : Matrix Row (Fin n) ℤ | ∀ j : Fin n,
      {M i j | i : Row} = ({1, 2, 3} : Set ℤ)} := by
    simpa [Row] using (by simpa [hSM n] using hM)
  intro j
  simpa [Set.range] using hmem j

private lemma rowSum_range_encard_one {n : ℕ}
    {Srowsums : (n : ℕ) → Matrix (Fin 3) (Fin n) ℤ → Set ℤ}
    (hSrowsums : ∀ n M, Srowsums n M = {∑ j : Fin n, M i j | i : Fin 3})
    {M : Matrix Row (Fin n) ℤ} (h : (Srowsums n M).encard = 1) :
    (Set.range (fun i : Row => ∑ j : Fin n, M i j)).encard = 1 := by
  simpa [Set.range, Row, hSrowsums n M] using h

end Putnam1995A6

open Putnam1995A6

/--
Suppose that each of $n$ people writes down the numbers $1,2,3$ in random order in one column of a $3 \times n$ matrix, with all orders equally likely and with the orders for different columns independent of each other. Let the row sums $a,b,c$ of the resulting matrix be rearranged (if necessary) so that $a \leq b \leq c$. Show that for some $n \geq 1995$, it is at least four times as likely that both $b=a+1$ and $c=a+2$ as that $a=b=c$.
-/
theorem putnam_1995_a6
(SM : (n : ℕ) → Set (Matrix (Fin 3) (Fin n) ℤ))
(Srowsums : (n : ℕ) → Matrix (Fin 3) (Fin n) ℤ → Set ℤ)
(sumsprog : (Set ℤ) → Prop)
(hSM : ∀ n, SM n = {M : Matrix (Fin 3) (Fin n) ℤ | ∀ j : Fin n, {M i j | i : Fin 3} = {1, 2, 3}})
(hSrowsums : ∀ n M, Srowsums n M = {∑ j : Fin n, M i j | i : Fin 3})
(hsumsprog : ∀ sums, sumsprog sums ↔ sums.encard = 3 ∧ (∃ a b c : ℤ, {a, b, c} = sums ∧ b = a + 1 ∧ c = a + 2))
: ∃ n ≥ 1995, {M : (SM n) | sumsprog (Srowsums n M)}.encard ≥ 4 * {M : (SM n) | (Srowsums n M).encard = 1}.encard :=
by
  classical
  use N
  constructor
  · norm_num [N]
  · let Eset : Set (SM N) := {M : (SM N) | (Srowsums N M).encard = 1}
    let Pset : Set (SM N) := {M : (SM N) | sumsprog (Srowsums N M)}
    let EmbDom := Fin 4 × {M : (SM N) // M ∈ Eset}
    let EmbCod := {M : (SM N) // M ∈ Pset}
    have emb : EmbDom ↪ EmbCod := by
      refine ⟨?toFun, ?inj⟩
      · intro x
        let tag : Fin 4 := x.1
        let Msub : SM N := x.2.1
        let M : Matrix Row (Fin N) ℤ := Msub.1
        have hMmem : M ∈ SM N := Msub.2
        have hvalid : ∀ j : Fin N, Set.range (fun i : Row => M i j) = ({1, 2, 3} : Set ℤ) := by
          exact valid_columns_of_mem hSM hMmem
        let b : Block := fun k => colPermOfValid (fun i : Row => M i (firstCol k))
          (hvalid (firstCol k))
        have hbval : ∀ k i, intOfRow (b k i) = M i (firstCol k) := by
          intro k i
          simp [b, colPermOfValid_apply_val]
        let bp : Block := ((blockEmbeddingRaw (blockSum b)) ⟨tag, ⟨b, rfl⟩⟩).1
        let M' : Matrix Row (Fin N) ℤ := replaceFirstBlock bp M
        have hM'mem : M' ∈ SM N := by
          rw [hSM N]
          intro j
          by_cases hj : j ∈ firstCols
          · rcases (mem_firstCols.mp hj) with ⟨k, rfl⟩
            simpa [M', Set.range, replaceFirstBlock_first] using col_range (bp k)
          · simpa [M', Set.range, replaceFirstBlock_not_first (B := bp) (M := M) (j := j) hj]
              using hvalid j
        have hrowEnc : (Set.range (fun i : Row => ∑ j : Fin N, M i j)).encard = 1 := by
          exact rowSum_range_encard_one hSrowsums x.2.2
        have hrowEq : ∀ i : Row, (∑ j : Fin N, M i j) = ∑ j : Fin N, M 0 j :=
          eq_of_range_encard_one hrowEnc
        have hroot : isRootVec (diffVec (blockSum bp) (blockSum b)) := by
          exact ((blockEmbeddingRaw (blockSum b)) ⟨tag, ⟨b, rfl⟩⟩).2
        let c : Col := Classical.choose hroot
        have hc : ∀ i : Row, diffVec (blockSum bp) (blockSum b) i = devOfCol c i :=
          Classical.choose_spec hroot
        let K : ℤ := ∑ j : Fin N, M 0 j
        have hrows : ∀ i : Row, (∑ j : Fin N, M' i j) = K + devOfCol c i := by
          intro i
          calc
            (∑ j : Fin N, M' i j) =
                (∑ j : Fin N, M i j) + (blockSum bp i - blockSum b i) := by
              simpa [M'] using rowSum_replaceFirstBlock bp b M hbval i
            _ = K + diffVec (blockSum bp) (blockSum b) i := by
              rw [hrowEq i]
              simp [K, diffVec]
            _ = K + devOfCol c i := by rw [hc i]
        have hrowSet : Srowsums N M' = ({K + devOfCol c i | i : Row} : Set ℤ) := by
          rw [hSrowsums N M']
          ext z
          simp only [Set.mem_setOf_eq]
          constructor
          · rintro ⟨i, hi⟩
            exact ⟨i, (hrows i).symm.trans hi⟩
          · rintro ⟨i, hi⟩
            exact ⟨i, (hrows i).trans hi⟩
        have hprog : sumsprog (Srowsums N M') := by
          rw [hsumsprog (Srowsums N M')]
          constructor
          · rw [hrowSet, root_set_eq K c]
            exact three_consecutive_encard K
          · refine ⟨K - 1, K, K + 1, ?_, by ring, by ring⟩
            rw [hrowSet, root_set_eq K c]
        exact ⟨⟨M', hM'mem⟩, hprog⟩
      · intro x y hxy
        let tagx : Fin 4 := x.1
        let tagy : Fin 4 := y.1
        let Xsub : SM N := x.2.1
        let Ysub : SM N := y.2.1
        let X : Matrix Row (Fin N) ℤ := Xsub.1
        let Y : Matrix Row (Fin N) ℤ := Ysub.1
        have hXvalid : ∀ j : Fin N, Set.range (fun i : Row => X i j) = ({1, 2, 3} : Set ℤ) := by
          exact valid_columns_of_mem hSM Xsub.2
        have hYvalid : ∀ j : Fin N, Set.range (fun i : Row => Y i j) = ({1, 2, 3} : Set ℤ) := by
          exact valid_columns_of_mem hSM Ysub.2
        let bx : Block := fun k => colPermOfValid (fun i : Row => X i (firstCol k))
          (hXvalid (firstCol k))
        let byBlock : Block := fun k => colPermOfValid (fun i : Row => Y i (firstCol k))
          (hYvalid (firstCol k))
        have hbxval : ∀ k i, intOfRow (bx k i) = X i (firstCol k) := by
          intro k i
          simp [bx, colPermOfValid_apply_val]
        have hbyval : ∀ k i, intOfRow (byBlock k i) = Y i (firstCol k) := by
          intro k i
          simp [byBlock, colPermOfValid_apply_val]
        let sx : Row → ℤ := blockSum bx
        let sy : Row → ℤ := blockSum byBlock
        let bpx : Block := ((blockEmbeddingRaw sx) ⟨tagx, ⟨bx, rfl⟩⟩).1
        let bpy : Block := ((blockEmbeddingRaw sy) ⟨tagy, ⟨byBlock, rfl⟩⟩).1
        let X' : Matrix Row (Fin N) ℤ := replaceFirstBlock bpx X
        let Y' : Matrix Row (Fin N) ℤ := replaceFirstBlock bpy Y
        have hmat : X' = Y' := by
          exact congrArg (fun z : EmbCod => (z.1 : SM N).1) hxy
        have hbp : bpx = bpy := by
          funext k
          apply Equiv.ext
          intro i
          apply intOfRow_injective
          calc
            intOfRow (bpx k i) = X' i (firstCol k) :=
              (replaceFirstBlock_first bpx X i k).symm
            _ = Y' i (firstCol k) := by rw [hmat]
            _ = intOfRow (bpy k i) := replaceFirstBlock_first bpy Y i k
        have hXrowEnc : (Set.range (fun i : Row => ∑ j : Fin N, X i j)).encard = 1 := by
          exact rowSum_range_encard_one hSrowsums x.2.2
        have hYrowEnc : (Set.range (fun i : Row => ∑ j : Fin N, Y i j)).encard = 1 := by
          exact rowSum_range_encard_one hSrowsums y.2.2
        have hXrowEq : ∀ i : Row, (∑ j : Fin N, X i j) = ∑ j : Fin N, X 0 j :=
          eq_of_range_encard_one hXrowEnc
        have hYrowEq : ∀ i : Row, (∑ j : Fin N, Y i j) = ∑ j : Fin N, Y 0 j :=
          eq_of_range_encard_one hYrowEnc
        let Kx : ℤ := ∑ j : Fin N, X 0 j
        let Ky : ℤ := ∑ j : Fin N, Y 0 j
        have hconst : ∀ i : Row, blockSum bx i - blockSum byBlock i = Kx - Ky := by
          intro i
          have hout : (∑ j : Fin N, X' i j) = ∑ j : Fin N, Y' i j := by
            rw [hmat]
          have hXsum :
              (∑ j : Fin N, X' i j) =
                (∑ j : Fin N, X i j) + diffVec (blockSum bpx) (blockSum bx) i := by
            simpa [X'] using rowSum_replaceFirstBlock bpx bx X hbxval i
          have hYsum :
              (∑ j : Fin N, Y' i j) =
                (∑ j : Fin N, Y i j) + diffVec (blockSum bpy) (blockSum byBlock) i := by
            simpa [Y'] using rowSum_replaceFirstBlock bpy byBlock Y hbyval i
          rw [hXsum, hYsum, hXrowEq i, hYrowEq i] at hout
          simp [diffVec, hbp] at hout
          linarith
        have hK : Kx = Ky := by
          have hsum : (∑ i : Row, (blockSum bx i - blockSum byBlock i)) =
              ∑ i : Row, (Kx - Ky) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hconst i
          rw [Finset.sum_sub_distrib, blockSum_total_zero bx, blockSum_total_zero byBlock,
            sub_self, Fin.sum_univ_three] at hsum
          linarith
        have hblockSum : blockSum bx = blockSum byBlock := by
          funext i
          have hi := hconst i
          rw [hK] at hi
          linarith
        have hblockSum' : blockSum byBlock = blockSum bx := hblockSum.symm
        have hcod :
            (blockEmbeddingRaw (blockSum bx)) ⟨tagx, ⟨bx, rfl⟩⟩ =
              (blockEmbeddingRaw (blockSum bx))
                ⟨tagy, ⟨byBlock, rfl.trans hblockSum'⟩⟩ := by
          apply Subtype.ext
          have hbp0 :
              ((blockEmbeddingRaw (blockSum bx)) ⟨tagx, ⟨bx, rfl⟩⟩).1 =
                ((blockEmbeddingRaw (blockSum byBlock)) ⟨tagy, ⟨byBlock, rfl⟩⟩).1 := by
            simpa [bpx, bpy, sx, sy] using hbp
          exact hbp0.trans (blockEmbeddingRaw_cast_apply hblockSum' tagy byBlock rfl).symm
        have hdom := (blockEmbeddingRaw (blockSum bx)).injective hcod
        have htag : tagx = tagy :=
          congrArg (fun p : Fin 4 × {b : Block // blockSum b = blockSum bx} => p.1) hdom
        have hblock : bx = byBlock := by
          have hsub :
              (⟨bx, rfl⟩ : {b : Block // blockSum b = blockSum bx}) =
                ⟨byBlock, rfl.trans hblockSum'⟩ :=
            congrArg (fun p : Fin 4 × {b : Block // blockSum b = blockSum bx} => p.2) hdom
          exact congrArg Subtype.val hsub
        have hXY : X = Y := by
          funext i j
          by_cases hj : j ∈ firstCols
          · rcases (mem_firstCols.mp hj) with ⟨k, rfl⟩
            calc
              X i (firstCol k) = intOfRow (bx k i) := (hbxval k i).symm
              _ = intOfRow (byBlock k i) := by rw [hblock]
              _ = Y i (firstCol k) := hbyval k i
          · calc
              X i j = X' i j :=
                (replaceFirstBlock_not_first (B := bpx) (M := X) (i := i) (j := j) hj).symm
              _ = Y' i j := by rw [hmat]
              _ = Y i j :=
                replaceFirstBlock_not_first (B := bpy) (M := Y) (i := i) (j := j) hj
        have hsub : Xsub = Ysub := by
          exact Subtype.ext hXY
        apply Prod.ext
        · simpa [tagx, tagy] using htag
        · apply Subtype.ext
          simpa [Xsub, Ysub] using hsub
    have hle : ENat.card EmbDom ≤ ENat.card EmbCod :=
      ENat.card_le_card_of_injective emb.injective
    simpa [Eset, Pset, EmbDom, EmbCod, Set.encard_univ, ENat.card_prod,
      Fintype.card_fin, N, mul_comm, mul_left_comm, mul_assoc] using hle
