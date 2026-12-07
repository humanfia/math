import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.geom_bins`

The piece lengths of `A_n ∪ B` are regrouped into the `n+1` geometric bins: the
`j`-th list `G j` consists of the gaps inside the interval
`((2^j-1)/D, (2^(j+1)-1)/D)` (with `D = 2^(n+1)-1`).  Concatenated in bin order
these gaps are exactly `pieceLengths (A_n ∪ B)`, so the first-player shares
agree; each bin sums to its length `2^j/D`; every gap is positive; and the total
number of pieces is `|A_n| + |B| + 1 = n + |B| + 1 ≤ 2(n+1) - 1`.
-/

namespace Submission.Obl.geom_bins

noncomputable section

open LiuBangXiangYu

/-! ## Consecutive differences of a list -/

/-- The list of consecutive differences of `l`; for `l = 0 :: S.sort ++ [1]`
this is `pieceLengths S`. -/
def diffList (l : List ℝ) : List ℝ := List.zipWith (fun a b => b - a) l l.tail

@[simp] lemma diffList_nil : diffList ([] : List ℝ) = [] := rfl

lemma diffList_cons_cons (a b : ℝ) (t : List ℝ) :
    diffList (a :: b :: t) = (b - a) :: diffList (b :: t) := rfl

lemma pieceLengths_eq_diffList (S : Finset ℝ) :
    pieceLengths S = diffList (0 :: ((S.sort (· ≤ ·)) ++ [1])) := rfl

/-- Splitting a list at an element `b` splits its difference list. -/
lemma diffList_append_cons_aux : ∀ (p : List ℝ) (b : ℝ) (rest : List ℝ) (h : ℝ),
    diffList (h :: (p ++ b :: rest)) = diffList (h :: (p ++ [b])) ++ diffList (b :: rest)
  | [], b, rest, h => by simp [diffList]
  | c :: p, b, rest, h => by
      rw [List.cons_append, List.cons_append, diffList_cons_cons, diffList_cons_cons,
        diffList_append_cons_aux p b rest c]
      simp

lemma diffList_append_cons (p : List ℝ) (b : ℝ) (rest : List ℝ) :
    diffList (p ++ b :: rest) = diffList (p ++ [b]) ++ diffList (b :: rest) := by
  match p with
  | [] => simp [diffList]
  | h :: p' => exact diffList_append_cons_aux p' b rest h

/-- The sum of the consecutive differences telescopes. -/
lemma sum_diffList_getD : ∀ (l : List ℝ),
    (diffList l).sum = l.getLast?.getD 0 - l.head?.getD 0
  | [] => by simp [diffList]
  | [x] => by simp [diffList]
  | x :: y :: t => by
      rw [diffList_cons_cons, List.sum_cons, sum_diffList_getD (y :: t)]
      have hgl : (x :: y :: t).getLast? = (y :: t).getLast? := by
        cases t with
        | nil => simp
        | cons z t' => simp [List.getLast?_cons]
      rw [hgl]
      simp

lemma length_diffList : ∀ (l : List ℝ), (diffList l).length = l.length - 1
  | [] => rfl
  | [x] => rfl
  | x :: y :: t => by
      rw [diffList_cons_cons, List.length_cons, length_diffList (y :: t)]
      simp only [List.length_cons]
      omega

/-- A strictly increasing list has positive consecutive differences. -/
lemma diffList_pos : ∀ (l : List ℝ), l.SortedLT → ∀ x ∈ diffList l, 0 < x
  | [], _ => by simp [diffList]
  | [a], _ => by simp [diffList]
  | a :: b :: t, h => by
      rw [diffList_cons_cons]
      intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl | hx
      · have hab : a < b := (List.sortedLT_cons.mp h).1 b (by simp)
        linarith
      · exact diffList_pos (b :: t) (List.sortedLT_cons.mp h).2 x hx

lemma diffList_eq_nil_of_length_le_one (l : List ℝ) (h : l.length ≤ 1) : diffList l = [] := by
  rw [← List.length_eq_zero_iff, length_diffList]
  omega

/-! ## `takeWhile` / `dropWhile` on a strictly increasing list -/

lemma sortedLT_takeWhile {l : List ℝ} (p : ℝ → Bool) (h : l.SortedLT) :
    (l.takeWhile p).SortedLT := by
  rw [List.sortedLT_iff_pairwise] at h ⊢
  exact h.sublist (List.takeWhile_sublist p)

lemma sortedLT_dropWhile {l : List ℝ} (p : ℝ → Bool) (h : l.SortedLT) :
    (l.dropWhile p).SortedLT := by
  rw [List.sortedLT_iff_pairwise] at h ⊢
  exact h.sublist (List.dropWhile_sublist p)

lemma head?_takeWhile_of_head? {l : List ℝ} {p : ℝ → Bool} {a : ℝ}
    (h : l.head? = some a) (hp : p a = true) : (l.takeWhile p).head? = some a := by
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.mp h
  rw [List.takeWhile_cons_of_pos hp]
  rfl

lemma mem_dropWhile_of_mem_of_not {l : List ℝ} {p : ℝ → Bool} {x : ℝ}
    (hx : x ∈ l) (hp : ¬ p x = true) : x ∈ l.dropWhile p := by
  induction l with
  | nil => simp at hx
  | cons a t ih =>
      by_cases hpa : p a = true
      · rw [List.dropWhile_cons_of_pos hpa]
        exact ih (by
          rcases List.mem_cons.mp hx with rfl | hx'
          · exact absurd hpa hp
          · exact hx')
      · rw [List.dropWhile_cons_of_neg hpa]
        exact hx

/-- In a strictly increasing list, `dropWhile (· < c)` starts exactly at `c`. -/
lemma head?_dropWhile_lt : ∀ (l : List ℝ) (c : ℝ), l.SortedLT → c ∈ l →
    (l.dropWhile (fun x => x < c)).head? = some c
  | [], c, _, hc => by simp at hc
  | a :: t, c, h, hc => by
      by_cases hac : a < c
      · rw [List.dropWhile_cons_of_pos (by simpa using hac)]
        refine head?_dropWhile_lt t c (List.sortedLT_cons.mp h).2 ?_
        rcases List.mem_cons.mp hc with heq | hc'
        · exfalso
          rw [heq] at hac
          exact absurd hac (lt_irrefl a)
        · exact hc'
      · rw [List.dropWhile_cons_of_neg (by simpa using hac)]
        have hle : a ≤ c := by
          rcases List.mem_cons.mp hc with heq | hc'
          · rw [heq]
          · exact le_of_lt ((List.sortedLT_cons.mp h).1 c hc')
        have hca : c ≤ a := le_of_not_gt hac
        have hEq : a = c := le_antisymm hle hca
        rw [hEq]
        rfl

/-- Every element of `l.dropWhile (· < c)` is at least `c`, for `l` increasing. -/
lemma le_of_mem_dropWhile_lt : ∀ (l : List ℝ) (c x : ℝ), l.SortedLT →
    x ∈ l.dropWhile (fun y => y < c) → c ≤ x
  | [], c, x, _, hx => by simp at hx
  | a :: t, c, x, h, hx => by
      by_cases hac : a < c
      · rw [List.dropWhile_cons_of_pos (by simpa using hac)] at hx
        exact le_of_mem_dropWhile_lt t c x (List.sortedLT_cons.mp h).2 hx
      · rw [List.dropWhile_cons_of_neg (by simpa using hac)] at hx
        have hca : c ≤ a := le_of_not_gt hac
        rcases List.mem_cons.mp hx with rfl | hx'
        · exact hca
        · exact hca.trans (le_of_lt ((List.sortedLT_cons.mp h).1 x hx'))

lemma eq_singleton_or_nil_of_nodup_forall_eq {l : List ℝ} {c : ℝ} (hnd : l.Nodup)
    (h : ∀ x ∈ l, x = c) : l = [] ∨ l = [c] := by
  match l with
  | [] => exact Or.inl rfl
  | a :: t =>
      refine Or.inr ?_
      have ha : a = c := h a (by simp)
      have ht : t = [] := by
        match t with
        | [] => rfl
        | b :: t' =>
            have hb : b = c := h b (by simp)
            have hab : a = b := by rw [ha, hb]
            have hmem : a ∈ b :: t' := by rw [hab]; simp
            exact absurd hmem (List.nodup_cons.mp hnd).1
      rw [ht, ha]

/-! ## The bins -/

/-- `remN E L j` is the part of the increasing list `L` left after removing the
boundaries `E 1, …, E j` from the front: it starts at `E j`. -/
def remN (E : ℕ → ℝ) (L : List ℝ) : ℕ → List ℝ
  | 0 => L
  | (j + 1) => (remN E L j).dropWhile (fun x => x < E (j + 1))

/-- The points of the `j`-th bin, from its left endpoint `E j` up to and
including its right endpoint `E (j+1)`. -/
def chunkN (E : ℕ → ℝ) (L : List ℝ) (j : ℕ) : List ℝ :=
  (remN E L j).takeWhile (fun x => x < E (j + 1)) ++ [E (j + 1)]

/-- The gaps inside the `j`-th bin: the `j`-th output list `G j`. -/
def piecesN (E : ℕ → ℝ) (L : List ℝ) (j : ℕ) : List ℝ := diffList (chunkN E L j)

/-- All the bin gap lists `0, …, j-1`. -/
def piecesAllN (E : ℕ → ℝ) (L : List ℝ) : ℕ → List (List ℝ)
  | 0 => []
  | (j + 1) => piecesAllN E L j ++ [piecesN E L j]

/-- The invariant kept by the remainder lists: `remN E L j` is a nonempty
strictly increasing suffix of `L` starting at `E j`, all its points are `≥ E j`,
and it still contains all later boundaries `E i`, `j ≤ i ≤ M+1`. -/
def RemGood (E : ℕ → ℝ) (L : List ℝ) (M j : ℕ) : Prop :=
  (remN E L j ≠ []) ∧
  (remN E L j).head? = some (E j) ∧
  (remN E L j).SortedLT ∧
  (∀ x ∈ remN E L j, E j ≤ x) ∧
  (∀ i, j ≤ i → i ≤ M + 1 → E i ∈ remN E L j) ∧
  List.Sublist (remN E L j) L

lemma remGood_zero {E : ℕ → ℝ} {L : List ℝ} {M : ℕ} (hne : L ≠ [])
    (hhead : L.head? = some (E 0)) (hsorted : L.SortedLT)
    (hlow : ∀ x ∈ L, E 0 ≤ x) (hmem : ∀ i, i ≤ M + 1 → E i ∈ L) :
    RemGood E L M 0 := by
  refine ⟨hne, hhead, hsorted, hlow, ?_, List.Sublist.refl L⟩
  intro i _ hi
  exact hmem i hi

lemma remGood_succ {E : ℕ → ℝ} {L : List ℝ} {M j : ℕ} (hE : StrictMono E)
    (h : RemGood E L M j) (hj : j + 1 ≤ M + 1) : RemGood E L M (j + 1) := by
  unfold RemGood at h ⊢
  obtain ⟨hne, hhead, hsorted, hlow, hmem, hsub⟩ := h
  have hb : E (j + 1) ∈ remN E L j := hmem (j + 1) (Nat.le_succ j) hj
  have hstep : remN E L (j + 1) = (remN E L j).dropWhile (fun x => x < E (j + 1)) := rfl
  rw [hstep]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro hnil
    have hsurv : E (j + 1) ∈ (remN E L j).dropWhile (fun x => decide (x < E (j + 1))) :=
      mem_dropWhile_of_mem_of_not hb (by simp)
    rw [hnil] at hsurv
    simp at hsurv
  · exact head?_dropWhile_lt _ _ hsorted hb
  · exact sortedLT_dropWhile _ hsorted
  · intro x hx
    exact le_of_mem_dropWhile_lt _ _ x hsorted hx
  · intro i hi hij
    have hlt : ¬ E i < E (j + 1) := by
      have hmono : E (j + 1) ≤ E i := hE.monotone hi
      exact not_lt.mpr hmono
    exact mem_dropWhile_of_mem_of_not (hmem i (le_trans (Nat.le_succ j) hi) hij)
      (by simpa using hlt)
  · exact (List.dropWhile_sublist (fun x => x < E (j + 1))).trans hsub

/-! ## Properties of the chunks -/

lemma chunkN_head {E : ℕ → ℝ} {L : List ℝ} {M j : ℕ} (hE : StrictMono E)
    (h : RemGood E L M j) : (chunkN E L j).head? = some (E j) := by
  have hlt : E j < E (j + 1) := hE (Nat.lt_succ_self j)
  have hp : (fun x : ℝ => decide (x < E (j + 1))) (E j) = true := by
    simp [hlt]
  have htake : ((remN E L j).takeWhile (fun x => decide (x < E (j + 1)))).head? = some (E j) :=
    head?_takeWhile_of_head? h.2.1 hp
  have hunfold : chunkN E L j =
      (remN E L j).takeWhile (fun x => decide (x < E (j + 1))) ++ [E (j + 1)] := rfl
  rw [hunfold, List.head?_append, htake]
  rfl

lemma chunkN_getLast {E : ℕ → ℝ} {L : List ℝ} {j : ℕ} :
    (chunkN E L j).getLast? = some (E (j + 1)) := by
  unfold chunkN
  rw [List.getLast?_append, List.getLast?_singleton]
  rfl

lemma chunkN_sorted {E : ℕ → ℝ} {L : List ℝ} {M j : ℕ} (hE : StrictMono E)
    (h : RemGood E L M j) : (chunkN E L j).SortedLT := by
  unfold chunkN
  refine List.sortedLT_append.mpr ⟨sortedLT_takeWhile _ h.2.2.1, ?_, ?_⟩
  · refine List.sortedLT_cons.mpr ⟨?_, List.sortedLT_nil⟩
    simp
  · intro a ha b hb
    rw [List.mem_singleton] at hb
    subst hb
    have := List.mem_takeWhile_imp ha
    simpa using this

lemma piecesN_sum {E : ℕ → ℝ} {L : List ℝ} {M j : ℕ} (hE : StrictMono E)
    (h : RemGood E L M j) : (piecesN E L j).sum = E (j + 1) - E j := by
  unfold piecesN
  rw [sum_diffList_getD, chunkN_head hE h, chunkN_getLast]
  simp

lemma piecesN_pos {E : ℕ → ℝ} {L : List ℝ} {M j : ℕ} (hE : StrictMono E)
    (h : RemGood E L M j) : ∀ x ∈ piecesN E L j, 0 < x := by
  unfold piecesN
  exact diffList_pos _ (chunkN_sorted hE h)

/-! ## The concatenation of the bins is the whole piece list -/

lemma flatten_piecesAllN {E : ℕ → ℝ} {L : List ℝ} {M : ℕ}
    (hgood : ∀ j, j ≤ M + 1 → RemGood E L M j) (hhigh : ∀ x ∈ L, x ≤ E (M + 1)) :
    (piecesAllN E L (M + 1)).flatten = diffList L := by
  have hmain : ∀ j, j ≤ M + 1 →
      diffList L = (piecesAllN E L j).flatten ++ diffList (remN E L j) := by
    intro j
    induction j with
    | zero => intro _; simp [piecesAllN, remN]
    | succ k ih =>
        intro hk
        rw [ih (by omega)]
        have hk' : k + 1 ≤ M + 1 := hk
        have hgoodk1 := hgood (k + 1) hk'
        obtain ⟨hne1, hhead1, _, _, _, _⟩ := hgoodk1
        obtain ⟨rest, hrest⟩ := List.head?_eq_some_iff.mp hhead1
        have hstep : diffList (remN E L k) =
            piecesN E L k ++ diffList (remN E L (k + 1)) := by
          have htw : remN E L k = (remN E L k).takeWhile (fun x => x < E (k + 1)) ++
              (remN E L k).dropWhile (fun x => x < E (k + 1)) :=
            (List.takeWhile_append_dropWhile).symm
          have hdrop : (remN E L k).dropWhile (fun x => x < E (k + 1)) =
              E (k + 1) :: rest := by
            rw [show (remN E L k).dropWhile (fun x => x < E (k + 1)) =
              remN E L (k + 1) from rfl]
            exact hrest
          rw [htw, hdrop, diffList_append_cons, hrest]
          rfl
        rw [hstep, ← List.append_assoc]
        simp [piecesAllN, List.flatten_append]
  have hlast := hmain (M + 1) (le_refl _)
  have hgoodLast := hgood (M + 1) (le_refl _)
  obtain ⟨hne, hhead, hsorted, hlow, _, hsub⟩ := hgoodLast
  have hEqAll : ∀ x ∈ remN E L (M + 1), x = E (M + 1) := by
    intro x hx
    have h1 : E (M + 1) ≤ x := hlow x hx
    have h2 : x ≤ E (M + 1) := hhigh x (hsub.subset hx)
    exact le_antisymm h2 h1
  have hlen : (remN E L (M + 1)).length ≤ 1 := by
    rcases eq_singleton_or_nil_of_nodup_forall_eq hsorted.nodup hEqAll with h | h <;> rw [h] <;> simp
  rw [hlast, diffList_eq_nil_of_length_le_one _ hlen, List.append_nil]

/-! ## Bridging to `List.ofFn` -/

lemma ofFn_piecesN (E : ℕ → ℝ) (L : List ℝ) (M : ℕ) :
    (List.ofFn fun j : Fin (M + 1) => piecesN E L (j : ℕ)) = piecesAllN E L (M + 1) := by
  induction M with
  | zero => simp [piecesAllN]
  | succ m ih =>
      rw [List.ofFn_succ']
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih, List.concat_eq_append]
      simp [piecesAllN]

/-! ## The general bin decomposition -/

/-- Given strictly increasing bin boundaries `E 0 < E 1 < … < E (M+1)` with
`E 0 = 0` and `E (M+1) = 1`, and a finite `B ⊆ (0,1)` disjoint from
`A = {E 1, …, E M}`, the piece lengths of `A ∪ B` split into the `M+1` bins. -/
lemma exists_bin_lists (M : ℕ) (E : ℕ → ℝ) (hE : StrictMono E) (h0 : E 0 = 0)
    (hlast : E (M + 1) = 1) (B : Finset ℝ) (hB : ↑B ⊆ Set.Ioo (0 : ℝ) 1)
    (A : Finset ℝ) (hA : A = (Finset.range M).image (fun k => E (k + 1)))
    (hdisj : Disjoint A B) :
    ∃ G : Fin (M + 1) → List ℝ,
      (∀ j : Fin (M + 1), (G j).sum = E ((j : ℕ) + 1) - E (j : ℕ)) ∧
      (∀ (j : Fin (M + 1)) (x : ℝ), x ∈ G j → 0 < x) ∧
      (List.ofFn G).flatten.length = M + B.card + 1 ∧
      (List.ofFn G).flatten = pieceLengths (A ∪ B) := by
  -- facts about the two point sets
  have hBpos : ∀ x ∈ B, 0 < x := fun x hx => (Set.mem_Ioo.mp (hB hx)).1
  have hBone : ∀ x ∈ B, x < 1 := fun x hx => (Set.mem_Ioo.mp (hB hx)).2
  have hApos : ∀ x ∈ A, 0 < x := by
    intro x hx
    rw [hA, Finset.mem_image] at hx
    obtain ⟨k, -, rfl⟩ := hx
    calc (0 : ℝ) = E 0 := h0.symm
      _ < E (k + 1) := hE (Nat.succ_pos k)
  have hAone : ∀ x ∈ A, x < 1 := by
    intro x hx
    rw [hA, Finset.mem_image] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    have hk' := Finset.mem_range.mp hk
    calc E (k + 1) < E (M + 1) := hE (by omega)
      _ = 1 := hlast
  have hAcard : A.card = M := by
    rw [hA]
    rw [Finset.card_image_of_injective]
    · simp
    · intro a b hab
      have := hE.injective hab
      omega
  -- the sorted point list
  set s : List ℝ := (A ∪ B).sort (· ≤ ·) with hs
  set L : List ℝ := 0 :: (s ++ [1]) with hL
  have hs_sorted : s.SortedLT := by rw [hs]; exact Finset.sortedLT_sort _
  have hs_pos : ∀ x ∈ s, 0 < x := by
    intro x hx
    rw [hs] at hx
    rw [Finset.mem_sort] at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hApos x h
    · exact hBpos x h
  have hs_one : ∀ x ∈ s, x < 1 := by
    intro x hx
    rw [hs] at hx
    rw [Finset.mem_sort] at hx
    rcases Finset.mem_union.mp hx with h | h
    · exact hAone x h
    · exact hBone x h
  have hLsort : L.SortedLT := by
    rw [hL]
    refine List.sortedLT_cons.mpr ⟨?_, ?_⟩
    · intro x hx
      rcases List.mem_append.mp hx with h | h
      · exact hs_pos x h
      · rw [List.mem_singleton] at h; subst h; norm_num
    · refine List.sortedLT_append.mpr ⟨hs_sorted, ?_, ?_⟩
      · refine List.sortedLT_cons.mpr ⟨?_, List.sortedLT_nil⟩
        simp
      · intro a ha b hb
        rw [List.mem_singleton] at hb
        subst hb
        exact hs_one a ha
  have hLhead : L.head? = some (E 0) := by
    rw [hL, h0]
    exact List.head?_eq_some_iff.mpr ⟨s ++ [1], rfl⟩
  have hLgetLast : L.getLast? = some (E (M + 1)) := by
    rw [hL, hlast]
    exact List.getLast?_eq_some_iff.mpr ⟨0 :: s, rfl⟩
  have hLlow : ∀ x ∈ L, E 0 ≤ x := by
    intro x hx
    rw [h0]
    rw [hL] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    rcases List.mem_append.mp hx with h | h
    · exact le_of_lt (hs_pos x h)
    · rw [List.mem_singleton] at h; subst h; norm_num
  have hLhigh : ∀ x ∈ L, x ≤ E (M + 1) := by
    intro x hx
    rw [hlast]
    rw [hL] at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · norm_num
    rcases List.mem_append.mp hx with h | h
    · exact le_of_lt (hs_one x h)
    · rw [List.mem_singleton] at h; subst h; rfl
  have hLmem : ∀ i, i ≤ M + 1 → E i ∈ L := by
    intro i hi
    rcases Nat.eq_zero_or_pos i with h | h
    · rw [h, h0]; rw [hL]; simp
    · rcases Nat.eq_or_lt_of_le hi with hM | hlt
      · rw [hM, hlast]; rw [hL]; simp
      · have hk : i - 1 < M := by omega
        have hEi : E ((i - 1) + 1) = E i := by rw [show i - 1 + 1 = i by omega]
        have hmemA : E i ∈ A := by
          rw [hA, Finset.mem_image]
          exact ⟨i - 1, Finset.mem_range.mpr hk, hEi⟩
        have hmems : E i ∈ s := by
          rw [hs]
          exact (Finset.mem_sort (· ≤ ·)).mpr (Finset.mem_union.mpr (Or.inl hmemA))
        rw [hL]
        exact List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl hmems)))
  have hLne : L ≠ [] := by rw [hL]; simp
  -- the invariant at every index
  have hgood : ∀ j, j ≤ M + 1 → RemGood E L M j := by
    intro j
    induction j with
    | zero => intro _; exact remGood_zero hLne hLhead hLsort hLlow hLmem
    | succ k ih => intro hk; exact remGood_succ hE (ih (by omega)) hk
  -- the output lists
  let G : Fin (M + 1) → List ℝ := fun j => piecesN E L (j : ℕ)
  have hG : (List.ofFn G) = piecesAllN E L (M + 1) := ofFn_piecesN E L M
  have hfl : (List.ofFn G).flatten = pieceLengths (A ∪ B) := by
    rw [hG, flatten_piecesAllN hgood hLhigh, pieceLengths_eq_diffList, ← hs, hL]
  refine ⟨G, ?_, ?_, ?_, hfl⟩
  · intro j
    exact piecesN_sum hE (hgood (j : ℕ) (by omega))
  · intro j x hx
    exact piecesN_pos hE (hgood (j : ℕ) (by omega)) x hx
  · rw [hfl, pieceLengths_eq_diffList, length_diffList, ← hs]
    have hlen : (0 :: (s ++ [1]) : List ℝ).length = A.card + B.card + 2 := by
      rw [List.length_cons, List.length_append, List.length_singleton]
      have hslen : s.length = (A ∪ B).card := by rw [hs]; exact Finset.length_sort _
      rw [hslen, Finset.card_union_of_disjoint hdisj]
    rw [hlen, hAcard]
    omega

end

end Submission.Obl.geom_bins

open Submission.Obl.geom_bins

/-! ## The main theorem -/

set_option maxHeartbeats 1000000 in
theorem Submission.geom_bins : ∀ (n : ℕ) (hn : 0 < n) (B : Finset ℝ), (↑B ⊆ Set.Ioo (0 : ℝ) 1) → Disjoint ((Finset.range n).image (fun k => ((2 : ℝ) ^ (k + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1))) B → B.card ≤ n → ∃ (G : Fin (n + 1) → List ℝ), (∀ (j : Fin (n + 1)), (G j).sum = (2 : ℝ) ^ (j : ℕ) / ((2 : ℝ) ^ (n + 1) - 1)) ∧ (∀ (j : Fin (n + 1)) (x : ℝ), x ∈ G j → 0 < x) ∧ (List.ofFn G).flatten.length ≤ 2 * (n + 1) - 1 ∧ LiuBangXiangYu.firstPlayerShare (LiuBangXiangYu.pieceLengths (((Finset.range n).image (fun k => ((2 : ℝ) ^ (k + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1))) ∪ B)) = LiuBangXiangYu.firstPlayerShare (List.ofFn G).flatten := by
  intro n hn B hB hdisj hcard
  have hDpos : 0 < (2 : ℝ) ^ (n + 1) - 1 := by
    have h2 : (1 : ℝ) < (2 : ℝ) ^ (n + 1) := by
      calc (1 : ℝ) = 2 ^ 0 := by norm_num
        _ < 2 ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
    linarith
  obtain ⟨G, hsum, hpos, hlen, hfl⟩ :=
    exists_bin_lists n (fun j => ((2 : ℝ) ^ j - 1) / ((2 : ℝ) ^ (n + 1) - 1))
      (by
        intro i j hij
        have h2 : (2 : ℝ) ^ i < (2 : ℝ) ^ j := pow_lt_pow_right₀ (by norm_num) hij
        exact div_lt_div_of_pos_right (by linarith) hDpos)
      (by simp)
      (by
        have h1 : ((2 : ℝ) ^ (n + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1) = 1 :=
          div_self (ne_of_gt hDpos)
        exact h1)
      B hB ((Finset.range n).image (fun k => ((2 : ℝ) ^ (k + 1) - 1) / ((2 : ℝ) ^ (n + 1) - 1)))
      rfl hdisj
  refine ⟨G, ?_, hpos, ?_, ?_⟩
  · intro j
    rw [hsum j]
    have hp : (2 : ℝ) ^ ((j : ℕ) + 1) = 2 * (2 : ℝ) ^ (j : ℕ) := by
      rw [pow_succ]; ring
    rw [div_sub_div_same, hp]
    have harith : 2 * (2 : ℝ) ^ (j : ℕ) - 1 - ((2 : ℝ) ^ (j : ℕ) - 1) = (2 : ℝ) ^ (j : ℕ) := by
      ring
    rw [harith]
  · rw [hlen]
    omega
  · rw [hfl]
