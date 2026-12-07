import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.extend_row`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.extend_row`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/extend_row/` belong
to this obligation.
-/

namespace Submission.Obl.extend_row

variable {a b : ℕ}

/-! ## The word-level data of the new row -/

/-- The set of columns where the row word `q` is `false`. -/
private def qfalse (q : Fin b → Bool) : Finset (Fin b) :=
  Finset.univ.filter (fun j => q j = false)

private lemma mem_qfalse {q : Fin b → Bool} {j : Fin b} :
    j ∈ qfalse q ↔ q j = false := by
  simp [qfalse]

/-- The set of columns `< n` where `q` is `true`. -/
private noncomputable def Tset (q : Fin b → Bool) (n : ℕ) : Finset (Fin b) :=
  Finset.univ.filter (fun j => (j : ℕ) < n ∧ q j = true)

private lemma mem_Tset {q : Fin b → Bool} {n : ℕ} {j : Fin b} :
    j ∈ Tset q n ↔ (j : ℕ) < n ∧ q j = true := by
  simp [Tset]

private lemma Tset_succ_of_false {q : Fin b → Bool} {n : ℕ} (hn : n < b)
    (h : q ⟨n, hn⟩ = false) : Tset q (n + 1) = Tset q n := by
  ext j
  simp only [mem_Tset]
  constructor
  · rintro ⟨hlt, hq⟩
    by_cases hjn : (j : ℕ) = n
    · exfalso
      have : j = ⟨n, hn⟩ := by apply Fin.ext; simpa using hjn
      subst this
      simp [h] at hq
    · exact ⟨by omega, hq⟩
  · rintro ⟨hlt, hq⟩
    exact ⟨by omega, hq⟩

private lemma Tset_succ_of_true {q : Fin b → Bool} {n : ℕ} (hn : n < b)
    (h : q ⟨n, hn⟩ = true) : Tset q (n + 1) = insert ⟨n, hn⟩ (Tset q n) := by
  ext j
  simp only [mem_Tset, Finset.mem_insert]
  constructor
  · rintro ⟨hlt, hq⟩
    by_cases hjn : (j : ℕ) = n
    · left; apply Fin.ext; simpa using hjn
    · right; exact ⟨by omega, hq⟩
  · rintro (heq | ⟨hlt, hq⟩)
    · subst heq
      exact ⟨by simp, h⟩
    · exact ⟨by omega, hq⟩

private lemma Tset_max'_lt {q : Fin b → Bool} (j : Fin b)
    (h : (Tset q j.val).Nonempty) : ((Tset q j.val).max' h).val < j.val := by
  have hm := Finset.max'_mem (Tset q j.val) h
  exact (mem_Tset.mp hm).1

private lemma Tset_max'_lt_b {q : Fin b → Bool} (j : Fin b)
    (h : (Tset q j.val).Nonempty) : ((Tset q j.val).max' h).val + 1 < b := by
  have := Tset_max'_lt j h
  have := j.isLt
  omega

/-- The starting column of the maximal `q`-`false` run containing `j`
(assuming `q j = false`), as a natural number. -/
private noncomputable def runStartNat (q : Fin b → Bool) (n : ℕ) : ℕ :=
  if h : (Tset q n).Nonempty then ((Tset q n).max' h).val + 1 else 0

private lemma runStartNat_lt {q : Fin b → Bool} (j : Fin b) (hj : q j = false) :
    runStartNat q j.val < b := by
  unfold runStartNat
  split_ifs with h
  · exact Tset_max'_lt_b j h
  · have := j.isLt; omega

/-- The starting column of the maximal `q`-`false` run containing `j`
(assuming `q j = false`). -/
private noncomputable def runStart (q : Fin b → Bool) (j : Fin b) (hj : q j = false) : Fin b :=
  ⟨runStartNat q j.val, runStartNat_lt j hj⟩

@[simp] private lemma runStart_val {q : Fin b → Bool} (j : Fin b) (hj : q j = false) :
    (runStart q j hj).val = runStartNat q j.val := rfl

private lemma runStart_le {q : Fin b → Bool} (j : Fin b) (hj : q j = false) :
    (runStart q j hj).val ≤ j.val := by
  rw [runStart_val]
  unfold runStartNat
  split_ifs with h
  · have := Tset_max'_lt j h; omega
  · omega

private lemma runStart_range {q : Fin b → Bool} (j : Fin b) (hj : q j = false) :
    ∀ k : Fin b, (runStart q j hj).val ≤ k.val → k.val ≤ j.val → q k = false := by
  intro k hks hkj
  rw [runStart_val] at hks
  by_contra hk
  have hkq : q k = true := by simpa using hk
  unfold runStartNat at hks
  split_ifs at hks with hne
  · have hmax_lt : ((Tset q j.val).max' hne).val < j.val := Tset_max'_lt j hne
    have hkj' : k.val < j.val := by
      rcases Nat.eq_or_lt_of_le hkj with heq | hlt
      · exfalso
        have : k = j := Fin.ext heq
        subst this
        simpa [hj] using hkq
      · exact hlt
    have hk_mem : k ∈ Tset q j.val := mem_Tset.mpr ⟨hkj', hkq⟩
    have hle : k.val ≤ ((Tset q j.val).max' hne).val := Finset.le_max' _ _ hk_mem
    omega
  · have hkj' : k.val < j.val := by
      rcases Nat.eq_or_lt_of_le hkj with heq | hlt
      · exfalso
        have : k = j := Fin.ext heq
        subst this
        simpa [hj] using hkq
      · exact hlt
    have hk_mem : k ∈ Tset q j.val := mem_Tset.mpr ⟨hkj', hkq⟩
    exact hne ⟨k, hk_mem⟩

private lemma runStart_q_false {q : Fin b → Bool} (j : Fin b) (hj : q j = false) :
    q (runStart q j hj) = false :=
  runStart_range j hj _ le_rfl (runStart_le j hj)

private lemma runStart_zero_or_pred {q : Fin b → Bool} (j : Fin b) (hj : q j = false) :
    (runStart q j hj).val = 0 ∨
      ∃ s' : Fin b, (s' : ℕ) + 1 = (runStart q j hj).val ∧ q s' = true := by
  rw [runStart_val]
  unfold runStartNat
  split_ifs with hne
  · right
    refine ⟨(Tset q j.val).max' hne, ?_, ?_⟩
    · simp
    · exact (mem_Tset.mp (Finset.max'_mem _ _)).2
  · left; rfl

private lemma runStartNat_eq_of_succ {q : Fin b → Bool} (j j' : Fin b)
    (hj : q j = false) (hj' : q j' = false) (hval : (j' : ℕ) = (j : ℕ) + 1) :
    runStartNat q j'.val = runStartNat q j.val := by
  have hT : Tset q j'.val = Tset q j.val := by
    rw [hval]
    have h' : q (⟨j.val, j.isLt⟩ : Fin b) = false := by simpa using hj
    exact Tset_succ_of_false j.isLt h'
  unfold runStartNat
  rw [hT]

private lemma runStart_eq_of_succ {q : Fin b → Bool} (j j' : Fin b)
    (hj : q j = false) (hj' : q j' = false) (hval : (j' : ℕ) = (j : ℕ) + 1) :
    runStart q j' hj' = runStart q j hj := by
  apply Fin.ext
  rw [runStart_val, runStart_val, runStartNat_eq_of_succ j j' hj hj' hval]

private lemma runStartNat_eq_of_pred {q : Fin b → Bool} (j j' : Fin b)
    (hj : q j = false) (hj' : q j' = false) (hval : (j : ℕ) = (j' : ℕ) + 1) :
    runStartNat q j'.val = runStartNat q j.val := by
  have hT : Tset q j.val = Tset q j'.val := by
    rw [hval]
    have h' : q (⟨j'.val, j'.isLt⟩ : Fin b) = false := by simpa using hj'
    exact Tset_succ_of_false j'.isLt h'
  unfold runStartNat
  rw [hT]

private lemma runStart_eq_of_pred {q : Fin b → Bool} (j j' : Fin b)
    (hj : q j = false) (hj' : q j' = false) (hval : (j : ℕ) = (j' : ℕ) + 1) :
    runStart q j' hj' = runStart q j hj := by
  apply Fin.ext
  rw [runStart_val, runStart_val, runStartNat_eq_of_pred j j' hj hj' hval]



/-! ## The `E3` hypothesis and the root of a run -/

/-- Condition (E3) of the statement, packaged. -/
private def E3Cond (p q : Fin b → Bool) : Prop :=
  ∀ s : Fin b, q s = false →
    ((s : ℕ) = 0 ∨ ∃ s' : Fin b, (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true) →
    ∃! j : Fin b, p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧
      ∀ k : Fin b, (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false

/-- The unique `p`-`false` column of the `q`-`false` run containing `j`. -/
private noncomputable def root (p q : Fin b → Bool) (hE3 : E3Cond p q)
    (j : Fin b) (hj : q j = false) : Fin b :=
  Classical.choose (hE3 (runStart q j hj) (runStart_q_false j hj) (runStart_zero_or_pred j hj))

private lemma root_spec {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) :
    p (root p q hE3 j hj) = false ∧
      (runStart q j hj).val ≤ (root p q hE3 j hj).val ∧
      ∀ k : Fin b, (runStart q j hj).val ≤ k.val →
        k.val ≤ (root p q hE3 j hj).val → q k = false := by
  unfold root
  exact (Classical.choose_spec
    (hE3 (runStart q j hj) (runStart_q_false j hj) (runStart_zero_or_pred j hj))).1

private lemma root_p_false {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) : p (root p q hE3 j hj) = false :=
  (root_spec j hj).1

private lemma root_ge {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) :
    (runStart q j hj).val ≤ (root p q hE3 j hj).val :=
  (root_spec j hj).2.1

private lemma root_q_false_range {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) :
    ∀ k : Fin b, (runStart q j hj).val ≤ k.val →
      k.val ≤ (root p q hE3 j hj).val → q k = false :=
  (root_spec j hj).2.2

private lemma root_q_false {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) : q (root p q hE3 j hj) = false :=
  root_q_false_range j hj _ (root_ge j hj) le_rfl

private lemma root_unique {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) {k : Fin b}
    (hkp : p k = false) (hks : (runStart q j hj).val ≤ k.val)
    (hkq : ∀ k' : Fin b, (runStart q j hj).val ≤ k'.val → k'.val ≤ k.val → q k' = false) :
    k = root p q hE3 j hj := by
  unfold root
  exact (Classical.choose_spec
    (hE3 (runStart q j hj) (runStart_q_false j hj) (runStart_zero_or_pred j hj))).2
    k ⟨hkp, hks, hkq⟩

private lemma root_eq_self_of_p_false {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) (hpj : p j = false) :
    root p q hE3 j hj = j := by
  have h := root_unique (p := p) (q := q) (hE3 := hE3) j hj hpj (runStart_le j hj)
    (fun k' h1 h2 => runStart_range j hj k' h1 (le_trans h2 le_rfl))
  exact h.symm

private lemma p_true_of_root_ne {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) (hne : root p q hE3 j hj ≠ j) : p j = true := by
  by_contra h
  have hpj : p j = false := by simpa using h
  exact hne (root_eq_self_of_p_false j hj hpj)

private lemma root_eq_of_adj {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j j' : Fin b} (hj : q j = false) (hj' : q j' = false)
    (hadj : Nat.dist (j : ℕ) (j' : ℕ) = 1) :
    root p q hE3 j hj = root p q hE3 j' hj' := by
  have hcases : (j' : ℕ) = (j : ℕ) + 1 ∨ (j : ℕ) = (j' : ℕ) + 1 := by
    unfold Nat.dist at hadj; omega
  rcases hcases with h | h
  · have hS : runStart q j' hj' = runStart q j hj := runStart_eq_of_succ j j' hj hj' h
    have hs' := root_spec (p := p) (q := q) (hE3 := hE3) j' hj'
    have hk : root p q hE3 j' hj' = root p q hE3 j hj :=
      root_unique j hj hs'.1 (by rw [← hS]; exact hs'.2.1)
        (by intro k' h1 h2; exact hs'.2.2 k' (by rw [hS]; exact h1) h2)
    exact hk.symm
  · have hS : runStart q j' hj' = runStart q j hj := runStart_eq_of_pred j j' hj hj' h
    have hs' := root_spec (p := p) (q := q) (hE3 := hE3) j' hj'
    have hk : root p q hE3 j' hj' = root p q hE3 j hj :=
      root_unique j hj hs'.1 (by rw [← hS]; exact hs'.2.1)
        (by intro k' h1 h2; exact hs'.2.2 k' (by rw [hS]; exact h1) h2)
    exact hk.symm

/-- Total version of `root` (junk value `j` when `q j = true`). -/
private noncomputable def rootOf (p q : Fin b → Bool) (hE3 : E3Cond p q) (j : Fin b) : Fin b :=
  if h : q j = false then root p q hE3 j h else j

private lemma rootOf_eq_root {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) :
    rootOf p q hE3 j = root p q hE3 j hj := by
  unfold rootOf
  exact dif_pos hj

private lemma rootOf_q_false {p q : Fin b → Bool} {hE3 : E3Cond p q}
    (j : Fin b) (hj : q j = false) : q (rootOf p q hE3 j) = false := by
  rw [rootOf_eq_root j hj]; exact root_q_false j hj

private lemma rootOf_eq_root_of_adj {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j j' : Fin b} (hj : q j = false) (hj' : q j' = false)
    (hadj : Nat.dist (j : ℕ) (j' : ℕ) = 1) :
    rootOf p q hE3 j = rootOf p q hE3 j' := by
  rw [rootOf_eq_root j hj, rootOf_eq_root j' hj', root_eq_of_adj hj hj' hadj]

/-! ## The rank of a `q`-false column -/

/-- The `q`-`false` columns, as a subtype. -/
private abbrev qfalseSub (q : Fin b → Bool) : Type := {j : Fin b // j ∈ qfalse q}

/-- A numeric rank encoding `(root, side, distance to root, column)`. -/
private noncomputable def rank (p q : Fin b → Bool) (hE3 : E3Cond p q)
    (x : qfalseSub q) : ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) :=
  let j : Fin b := x.1
  let r : Fin b := rootOf p q hE3 j
  toLex ((r : ℕ),
    toLex ((if (r : ℕ) ≤ (j : ℕ) then 0 else 1),
      toLex (Nat.dist (r : ℕ) (j : ℕ), (j : ℕ))))

private lemma rank_inj (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    Function.Injective (rank p q hE3) := by
  intro x y h
  have hx : (ofLex (ofLex (ofLex (rank p q hE3 x)).2).2).2 = (x.1 : ℕ) := rfl
  have hy : (ofLex (ofLex (ofLex (rank p q hE3 y)).2).2).2 = (y.1 : ℕ) := rfl
  have hlast : (x.1 : ℕ) = (y.1 : ℕ) := by
    have h' := congrArg (fun z : ℕ ×ₗ (ℕ ×ₗ (ℕ ×ₗ ℕ)) =>
      (ofLex (ofLex (ofLex z).2).2).2) h
    rw [hx, hy] at h'
    exact h'
  exact Subtype.ext (Fin.ext hlast)

private lemma rank_of (p q : Fin b → Bool) (hE3 : E3Cond p q)
    (j : Fin b) (hj : q j = false) :
    rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ =
      toLex ((rootOf p q hE3 j).val,
        toLex ((if (rootOf p q hE3 j).val ≤ j.val then 0 else 1),
          toLex (Nat.dist (rootOf p q hE3 j).val j.val, j.val))) := rfl

private lemma rank_lt_iff_of_adj {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j k : Fin b} (hj : q j = false) (hk : q k = false)
    (hroot : rootOf p q hE3 k = rootOf p q hE3 j)
    (hadj : Nat.dist (j : ℕ) (k : ℕ) = 1) :
    rank p q hE3 ⟨k, mem_qfalse.mpr hk⟩ < rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ ↔
      Nat.dist (k : ℕ) (rootOf p q hE3 j).val < Nat.dist (j : ℕ) (rootOf p q hE3 j).val := by
  rw [rank_of p q hE3 k hk, rank_of p q hE3 j hj, hroot]
  simp only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and]
  unfold Nat.dist at hadj ⊢
  split_ifs with h1 h2 <;> omega


/-! ## The sorted list of `q`-false columns -/

/-- The rank order on `q`-false columns. -/
private noncomputable def rankRel (p q : Fin b → Bool) (hE3 : E3Cond p q) (x y : qfalseSub q) : Prop :=
  rank p q hE3 x ≤ rank p q hE3 y

noncomputable local instance rankRelDecidable (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    DecidableRel (rankRel p q hE3) :=
  fun x y => inferInstanceAs (Decidable (rank p q hE3 x ≤ rank p q hE3 y))

local instance rankRelTrans (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    IsTrans (qfalseSub q) (rankRel p q hE3) :=
  ⟨fun _ _ _ hab hbc => le_trans hab hbc⟩

local instance rankRelAntisymm (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    Std.Antisymm (rankRel p q hE3) :=
  ⟨fun _ _ hab hba => rank_inj p q hE3 (le_antisymm hab hba)⟩

local instance rankRelTotal (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    Std.Total (rankRel p q hE3) :=
  ⟨fun a b => le_total (rank p q hE3 a) (rank p q hE3 b)⟩

/-- The `q`-`false` columns sorted by rank. -/
private noncomputable def sortedList (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    List (qfalseSub q) :=
  (qfalse q).attach.sort (rankRel p q hE3)

private lemma sortedList_nodup (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    (sortedList p q hE3).Nodup :=
  Finset.sort_nodup _ _

private lemma sortedList_pairwise (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    (sortedList p q hE3).Pairwise (rankRel p q hE3) :=
  Finset.pairwise_sort _ _

private lemma mem_sortedList (p q : Fin b → Bool) (hE3 : E3Cond p q) (x : qfalseSub q) :
    x ∈ sortedList p q hE3 := by
  rw [sortedList, Finset.mem_sort]
  exact Finset.mem_attach _ x

/-- In the rank-sorted list, the elements before `l[t]` are exactly those of smaller rank. -/
private lemma sortedList_mem_take_iff (p q : Fin b → Bool) (hE3 : E3Cond p q)
    {t : ℕ} {x : qfalseSub q} (ht : t < (sortedList p q hE3).length)
    (hx : (sortedList p q hE3)[t] = x) (y : qfalseSub q) :
    y ∈ (sortedList p q hE3).take t ↔ rank p q hE3 y < rank p q hE3 x := by
  have hy : y ∈ sortedList p q hE3 := mem_sortedList p q hE3 y
  have hnd := sortedList_nodup p q hE3
  have hpw := sortedList_pairwise p q hE3
  have hiy : (sortedList p q hE3).idxOf y < (sortedList p q hE3).length :=
    List.idxOf_lt_length_iff.mpr hy
  have hgly : (sortedList p q hE3)[(sortedList p q hE3).idxOf y] = y :=
    List.getElem_idxOf hiy
  have hxt : (sortedList p q hE3).idxOf x = t := by
    have h1 := hnd.idxOf_getElem (xs := sortedList p q hE3) (i := t) ht
    rwa [hx] at h1
  rw [List.mem_take_iff_idxOf_lt hy]
  constructor
  · intro hi
    have hr := hpw.rel_get_of_lt (a := ⟨(sortedList p q hE3).idxOf y, hiy⟩)
      (b := ⟨t, ht⟩) hi
    have hr' : rankRel p q hE3 ((sortedList p q hE3)[(sortedList p q hE3).idxOf y])
        ((sortedList p q hE3)[t]) := hr
    rw [hgly, hx] at hr'
    rcases lt_or_eq_of_le hr' with h | h
    · exact h
    · exfalso
      have hyx : y = x := rank_inj p q hE3 h
      have h1 : (sortedList p q hE3).idxOf y = (sortedList p q hE3).idxOf x := by rw [hyx]
      omega
  · intro hlt
    by_contra hcon
    have htle : t ≤ (sortedList p q hE3).idxOf y := by omega
    rcases Nat.eq_or_lt_of_le htle with heq | hlt'
    · have h2 : (sortedList p q hE3)[(sortedList p q hE3).idxOf y] = (sortedList p q hE3)[t] :=
        hnd.getElem_inj_iff.mpr heq.symm
      rw [hgly, hx] at h2
      rw [h2] at hlt
      exact lt_irrefl _ hlt
    · have hr := hpw.rel_get_of_lt (a := ⟨t, ht⟩)
        (b := ⟨(sortedList p q hE3).idxOf y, hiy⟩) hlt'
      have hr' : rankRel p q hE3 ((sortedList p q hE3)[t])
          ((sortedList p q hE3)[(sortedList p q hE3).idxOf y]) := hr
      rw [hgly, hx] at hr'
      exact absurd hlt (not_lt.mpr hr')

/-! ## The new cells -/

/-- The list of new cells (in the new row) that are not in `S'`. -/
private noncomputable def newCells (a : ℕ) (p q : Fin b → Bool) (hE3 : E3Cond p q) :
    List (Fin (a + 1) × Fin b) :=
  (sortedList p q hE3).map (fun x => ((Fin.last a : Fin (a + 1)), x.1))

private lemma mem_newCells {a : ℕ} {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {c : Fin (a + 1) × Fin b} :
    c ∈ newCells a p q hE3 ↔
      ∃ j : Fin b, q j = false ∧ c = ((Fin.last a : Fin (a + 1)), j) := by
  unfold newCells
  rw [List.mem_map]
  constructor
  · rintro ⟨x, -, rfl⟩
    exact ⟨x.1, mem_qfalse.mp x.2, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, mem_qfalse.mpr hj⟩, mem_sortedList p q hE3 _, rfl⟩

private lemma newCells_nodup {a : ℕ} {p q : Fin b → Bool} {hE3 : E3Cond p q} :
    (newCells a p q hE3).Nodup := by
  unfold newCells
  exact (sortedList_nodup p q hE3).map (fun x y h => Subtype.ext (Prod.mk.inj h).2)

private lemma newCells_row {a : ℕ} {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {c : Fin (a + 1) × Fin b} (hc : c ∈ newCells a p q hE3) :
    c.1 = (Fin.last a : Fin (a + 1)) := by
  obtain ⟨j, -, rfl⟩ := mem_newCells.mp hc
  rfl

/-! ## Rank comparisons for neighbouring columns -/

private lemma rank_lt_iff_dist {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j k : Fin b} (hj : q j = false) (hk : q k = false)
    (hadj : Nat.dist (j : ℕ) (k : ℕ) = 1) :
    rank p q hE3 ⟨k, mem_qfalse.mpr hk⟩ < rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ ↔
      Nat.dist (k : ℕ) (rootOf p q hE3 j).val < Nat.dist (j : ℕ) (rootOf p q hE3 j).val :=
  rank_lt_iff_of_adj hj hk (rootOf_eq_root_of_adj hk hj (by unfold Nat.dist at *; omega)) hadj

private lemma rank_lt_iff_dist' {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j k : Fin b} (hj : q j = false) (hk : q k = false)
    (hadj : Nat.dist (j : ℕ) (k : ℕ) = 1) :
    rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ < rank p q hE3 ⟨k, mem_qfalse.mpr hk⟩ ↔
      Nat.dist (j : ℕ) (rootOf p q hE3 j).val < Nat.dist (k : ℕ) (rootOf p q hE3 j).val := by
  have hroot : rootOf p q hE3 j = rootOf p q hE3 k := rootOf_eq_root_of_adj hj hk hadj
  rw [rank_of p q hE3 j hj, rank_of p q hE3 k hk, ← hroot]
  simp only [Prod.Lex.toLex_lt_toLex, lt_self_iff_false, false_or, true_and]
  unfold Nat.dist at hadj ⊢
  split_ifs with h1 h2 <;> omega

private lemma rank_succ_lt_iff {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j j1 : Fin b} (hj : q j = false) (hj1 : q j1 = false)
    (hval : (j1 : ℕ) = (j : ℕ) + 1) :
    rank p q hE3 ⟨j1, mem_qfalse.mpr hj1⟩ < rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ ↔
      (j : ℕ) < (rootOf p q hE3 j).val := by
  rw [rank_lt_iff_dist hj hj1 (by unfold Nat.dist; omega)]
  unfold Nat.dist
  omega

private lemma rank_lt_succ_iff {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j j1 : Fin b} (hj : q j = false) (hj1 : q j1 = false)
    (hval : (j1 : ℕ) = (j : ℕ) + 1) :
    rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ < rank p q hE3 ⟨j1, mem_qfalse.mpr hj1⟩ ↔
      (rootOf p q hE3 j).val ≤ (j : ℕ) := by
  rw [rank_lt_iff_dist' hj hj1 (by unfold Nat.dist; omega)]
  unfold Nat.dist
  omega

private lemma rank_pred_lt_iff {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j0 j : Fin b} (hj0 : q j0 = false) (hj : q j = false)
    (hval : (j : ℕ) = (j0 : ℕ) + 1) :
    rank p q hE3 ⟨j0, mem_qfalse.mpr hj0⟩ < rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ ↔
      (rootOf p q hE3 j).val < (j : ℕ) := by
  rw [rank_lt_iff_dist hj hj0 (by unfold Nat.dist; omega)]
  unfold Nat.dist
  omega

private lemma rank_lt_pred_iff {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j0 j : Fin b} (hj0 : q j0 = false) (hj : q j = false)
    (hval : (j : ℕ) = (j0 : ℕ) + 1) :
    rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ < rank p q hE3 ⟨j0, mem_qfalse.mpr hj0⟩ ↔
      (j : ℕ) ≤ (rootOf p q hE3 j).val := by
  rw [rank_lt_iff_dist' hj hj0 (by unfold Nat.dist; omega)]
  unfold Nat.dist
  omega

/-! ## The unique earlier neighbour of a `q`-`false` column -/

private lemma dist_eq_one_cases {m n : ℕ} (h : Nat.dist m n = 1) :
    m = n + 1 ∨ n = m + 1 := by
  unfold Nat.dist at h
  omega

private lemma no_earlier_adj_of_p_false {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j : Fin b} (hj : q j = false) (hpj : p j = false) :
    ¬ ∃ k : qfalseSub q,
      rank p q hE3 k < rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ ∧
        Nat.dist (k.1 : ℕ) (j : ℕ) = 1 := by
  have hroot : rootOf p q hE3 j = j := by
    rw [rootOf_eq_root j hj]; exact root_eq_self_of_p_false j hj hpj
  intro ⟨k, hrk, hdist⟩
  have hkq : q k.1 = false := mem_qfalse.mp k.2
  have hk_eq : k = ⟨k.1, mem_qfalse.mpr hkq⟩ := Subtype.ext rfl
  rw [hk_eq] at hrk
  have hcases : (k.1 : ℕ) = (j : ℕ) + 1 ∨ (j : ℕ) = (k.1 : ℕ) + 1 := by
    unfold Nat.dist at hdist; omega
  rcases hcases with h | h
  · have h1 := rank_succ_lt_iff (p := p) (q := q) (hE3 := hE3) hj hkq h
    rw [h1, hroot] at hrk
    exact absurd hrk (lt_irrefl _)
  · have h1 := rank_pred_lt_iff (p := p) (q := q) (hE3 := hE3) hkq hj h
    rw [h1, hroot] at hrk
    exact absurd hrk (lt_irrefl _)

private lemma existsUnique_earlier_adj_of_p_true {p q : Fin b → Bool} {hE3 : E3Cond p q}
    {j : Fin b} (hj : q j = false) (hpj : p j = true) :
    ∃! k : qfalseSub q,
      rank p q hE3 k < rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ ∧
        Nat.dist (k.1 : ℕ) (j : ℕ) = 1 := by
  have hroot_ne : rootOf p q hE3 j ≠ j := by
    intro h
    have h' : p j = false := by
      rw [← h, rootOf_eq_root j hj]
      exact root_p_false j hj
    rw [hpj] at h'
    exact Bool.noConfusion h'
  have hroot_val_ne : (rootOf p q hE3 j).val ≠ (j : ℕ) := fun h => hroot_ne (Fin.ext h)
  have hroot_val : (root p q hE3 j hj).val = (rootOf p q hE3 j).val := by
    rw [rootOf_eq_root j hj]
  have hrun : (runStart q j hj).val ≤ (root p q hE3 j hj).val := root_ge j hj
  have hrun_le : (runStart q j hj).val ≤ (j : ℕ) := runStart_le j hj
  rcases lt_or_gt_of_ne hroot_val_ne with hlt | hgt
  · have hlt_root : (root p q hE3 j hj).val < (j : ℕ) := by rw [hroot_val]; exact hlt
    have hj0lt : j.val - 1 < b := by omega
    have hj0q : q ⟨j.val - 1, hj0lt⟩ = false := by
      apply runStart_range j hj
      · show (runStart q j hj).val ≤ (⟨j.val - 1, hj0lt⟩ : Fin b).val
        show (runStart q j hj).val ≤ j.val - 1
        omega
      · show (⟨j.val - 1, hj0lt⟩ : Fin b).val ≤ (j : ℕ)
        show j.val - 1 ≤ (j : ℕ)
        omega
    have hj0rank : rank p q hE3 ⟨⟨j.val - 1, hj0lt⟩, mem_qfalse.mpr hj0q⟩ <
        rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ := by
      have hval : (j : ℕ) = (⟨j.val - 1, hj0lt⟩ : Fin b).val + 1 := by
        show (j : ℕ) = j.val - 1 + 1
        omega
      rw [rank_pred_lt_iff (p := p) (q := q) (hE3 := hE3) hj0q hj hval]
      exact hlt
    have hj0dist : Nat.dist ((⟨j.val - 1, hj0lt⟩ : Fin b) : ℕ) (j : ℕ) = 1 := by
      show Nat.dist (j.val - 1) (j : ℕ) = 1
      rw [Nat.dist_eq_sub_of_le (by omega)]
      omega
    refine ⟨⟨⟨j.val - 1, hj0lt⟩, mem_qfalse.mpr hj0q⟩, ⟨hj0rank, hj0dist⟩, ?_⟩
    rintro ⟨k1, hk1⟩ ⟨hrk, hdist⟩
    have hkq : q k1 = false := mem_qfalse.mp hk1
    have hk_eq : (⟨k1, hk1⟩ : qfalseSub q) = ⟨k1, mem_qfalse.mpr hkq⟩ := Subtype.ext rfl
    rw [hk_eq] at hrk
    have hcases : (k1 : ℕ) = (j : ℕ) + 1 ∨ (j : ℕ) = (k1 : ℕ) + 1 :=
      dist_eq_one_cases hdist
    rcases hcases with h | h
    · have h1 := rank_succ_lt_iff (p := p) (q := q) (hE3 := hE3) hj hkq h
      exact absurd (h1.mp hrk) (not_lt.mpr (le_of_lt hlt))
    · apply Subtype.ext; apply Fin.ext
      show (k1 : ℕ) = j.val - 1
      omega
  · have hgt_root : (j : ℕ) < (root p q hE3 j hj).val := by rw [hroot_val]; exact hgt
    have hj1lt : j.val + 1 < b := by omega
    have hj1q : q ⟨j.val + 1, hj1lt⟩ = false := by
      apply root_q_false_range (hE3 := hE3) j hj
      · show (runStart q j hj).val ≤ j.val + 1
        omega
      · show j.val + 1 ≤ (root p q hE3 j hj).val
        omega
    have hj1rank : rank p q hE3 ⟨⟨j.val + 1, hj1lt⟩, mem_qfalse.mpr hj1q⟩ <
        rank p q hE3 ⟨j, mem_qfalse.mpr hj⟩ := by
      have hval : (⟨j.val + 1, hj1lt⟩ : Fin b).val = (j : ℕ) + 1 := by
        show j.val + 1 = (j : ℕ) + 1
        omega
      rw [rank_succ_lt_iff (p := p) (q := q) (hE3 := hE3) hj hj1q hval]
      exact hgt
    have hj1dist : Nat.dist ((⟨j.val + 1, hj1lt⟩ : Fin b) : ℕ) (j : ℕ) = 1 := by
      show Nat.dist (j.val + 1) (j : ℕ) = 1
      rw [Nat.dist_eq_sub_of_le_right (by omega)]
      omega
    refine ⟨⟨⟨j.val + 1, hj1lt⟩, mem_qfalse.mpr hj1q⟩, ⟨hj1rank, hj1dist⟩, ?_⟩
    rintro ⟨k1, hk1⟩ ⟨hrk, hdist⟩
    have hkq : q k1 = false := mem_qfalse.mp hk1
    have hk_eq : (⟨k1, hk1⟩ : qfalseSub q) = ⟨k1, mem_qfalse.mpr hkq⟩ := Subtype.ext rfl
    rw [hk_eq] at hrk
    have hcases : (k1 : ℕ) = (j : ℕ) + 1 ∨ (j : ℕ) = (k1 : ℕ) + 1 :=
      dist_eq_one_cases hdist
    rcases hcases with h | h
    · apply Subtype.ext; apply Fin.ext
      show (k1 : ℕ) = j.val + 1
      omega
    · have h1 := rank_pred_lt_iff (p := p) (q := q) (hE3 := hE3) hkq hj h
      exact absurd (h1.mp hrk) (not_lt.mpr (le_of_lt hgt))

/-! ## The extension itself -/

/-- The embedding of the old board into the new one. -/
private def embCell {a b : ℕ} (c : Fin a × Fin b) : Fin (a + 1) × Fin b :=
  (Fin.castSucc c.1, c.2)

private lemma embCell_injective {a b : ℕ} : Function.Injective (@embCell a b) := by
  rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
  simp only [embCell, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact Prod.ext (Fin.castSucc_injective a h1) h2

/-- The set of columns where the row word `q` is `true`. -/
private def qtrue (q : Fin b → Bool) : Finset (Fin b) :=
  Finset.univ.filter (fun j => q j = true)

private lemma mem_qtrue {q : Fin b → Bool} {j : Fin b} :
    j ∈ qtrue q ↔ q j = true := by
  simp [qtrue]

/-- The new set `S'`: the old cells, plus the new row at the columns where `q` is true. -/
private def extS {a b : ℕ} (S : Finset (Fin a × Fin b)) (q : Fin b → Bool) :
    Finset (Fin (a + 1) × Fin b) :=
  S.image embCell ∪ (qtrue q).image (fun j => ((Fin.last a : Fin (a + 1)), j))

private lemma mem_extS_old {a b : ℕ} {S : Finset (Fin a × Fin b)} {q : Fin b → Bool}
    (i : Fin a) (j : Fin b) :
    ((Fin.castSucc i, j) ∈ extS S q ↔ (i, j) ∈ S) := by
  constructor
  · intro h
    simp only [extS, Finset.mem_union, Finset.mem_image, embCell, Prod.mk.injEq] at h
    rcases h with ⟨c, hc, h1, h2⟩ | ⟨j', -, h1, -⟩
    · have : c.1 = i := Fin.castSucc_injective a h1
      subst this; subst h2
      exact hc
    · exact absurd h1.symm (Fin.castSucc_ne_last i)
  · intro h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(i, j), h, rfl⟩)

private lemma mem_extS_new {a b : ℕ} {S : Finset (Fin a × Fin b)} {q : Fin b → Bool}
    (j : Fin b) :
    (((Fin.last a : Fin (a + 1)), j) ∈ extS S q ↔ q j = true) := by
  constructor
  · intro h
    simp only [extS, Finset.mem_union, Finset.mem_image, embCell, Prod.mk.injEq] at h
    rcases h with ⟨c, -, h1, -⟩ | ⟨j', hj', -, h2⟩
    · exact absurd h1 (Fin.castSucc_ne_last c.1)
    · subst h2
      exact mem_qtrue.mp hj'
  · intro h
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, mem_qtrue.mpr h, rfl⟩)

private lemma extS_cases {a b : ℕ} {S : Finset (Fin a × Fin b)} {q : Fin b → Bool}
    {c : Fin (a + 1) × Fin b} (hc : c ∈ extS S q) :
    (∃ i j, c = (Fin.castSucc i, j) ∧ (i, j) ∈ S) ∨
      (∃ j, c = ((Fin.last a : Fin (a + 1)), j) ∧ q j = true) := by
  obtain ⟨c1, c2⟩ := c
  rcases Fin.eq_castSucc_or_eq_last c1 with ⟨i, hi⟩ | hl
  · left
    exact ⟨i, c2, by simp [hi], (mem_extS_old i c2).mp (by simpa [hi] using hc)⟩
  · right
    exact ⟨c2, by simp [hl], (mem_extS_new c2).mp (by simpa [hl] using hc)⟩

/-- Transfer of unique-existence along an injective map of lists. -/
private lemma existsUnique_map_rel {α β : Type*} {f : α → β} (hf : Function.Injective f)
    {R : α → α → Prop} {R' : β → β → Prop} (hR : ∀ a b, R' (f a) (f b) ↔ R a b)
    (l : List α) (c : α) :
    (∃! y, y ∈ l.map f ∧ R' (f c) y) ↔ (∃! y, y ∈ l ∧ R c y) := by
  constructor
  · rintro ⟨y, ⟨hmem, hRxy⟩, huniq⟩
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hmem
    refine ⟨x, ⟨hx, (hR c x).mp hRxy⟩, ?_⟩
    intro x' hx'
    have hfx' : f x' ∈ l.map f ∧ R' (f c) (f x') :=
      ⟨List.mem_map.mpr ⟨x', hx'.1, rfl⟩, (hR c x').mpr hx'.2⟩
    exact hf (huniq (f x') hfx')
  · rintro ⟨x, ⟨hx, hRcx⟩, huniq⟩
    refine ⟨f x, ⟨List.mem_map.mpr ⟨x, hx, rfl⟩, (hR c x).mpr hRcx⟩, ?_⟩
    rintro y ⟨hy, hy'⟩
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hy
    have : x' = x := huniq x' ⟨hx', (hR c x').mp hy'⟩
    rw [this]

end Submission.Obl.extend_row

open Submission.Obl.extend_row

theorem Submission.extend_row : ∀ (a b : ℕ) (S : Finset (Fin a × Fin b)) (ord : List (Fin a × Fin b)) (p q : Fin b → Bool) (i0 : Fin a), (∀ i : Fin a, (i : ℕ) ≤ (i0 : ℕ)) → (∀ j : Fin b, ((i0, j) ∈ S ↔ p j = true)) → ((∀ c, c ∈ S → ∀ c', c' ∈ S → ¬ Nat.dist c.1 c'.1 + Nat.dist c.2 c'.2 = 1) ∧ ord.Nodup ∧ (∀ c, c ∈ ord ↔ c ∉ S) ∧ ord ≠ [] ∧ (∀ (pre post : List (Fin (a) × Fin (b))) (c : Fin (a) × Fin (b)), ord = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Nat.dist c.1 p.1 + Nat.dist c.2 p.2 = 1)) → (∀ i j : Fin (b), (i : ℕ) + 1 = (j : ℕ) → ¬ (q i = true ∧ q j = true)) → (∀ i : Fin (b), q i = true → p i = false) → (∀ s : Fin (b), q s = false → ((s : ℕ) = 0 ∨ (∃ s' : Fin (b), (s' : ℕ) + 1 = (s : ℕ) ∧ q s' = true)) → ∃! j : Fin (b), p j = false ∧ (s : ℕ) ≤ (j : ℕ) ∧ ∀ k : Fin (b), (s : ℕ) ≤ (k : ℕ) → (k : ℕ) ≤ (j : ℕ) → q k = false) → ∃ (S' : Finset (Fin (a + 1) × Fin b)) (ord' : List (Fin (a + 1) × Fin b)), ((∀ c, c ∈ S' → ∀ c', c' ∈ S' → ¬ Nat.dist c.1 c'.1 + Nat.dist c.2 c'.2 = 1) ∧ ord'.Nodup ∧ (∀ c, c ∈ ord' ↔ c ∉ S') ∧ ord' ≠ [] ∧ (∀ (pre post : List (Fin (a + 1) × Fin (b))) (c : Fin (a + 1) × Fin (b)), ord' = pre ++ c :: post → pre = [] ∨ ∃! p, p ∈ pre ∧ Nat.dist c.1 p.1 + Nat.dist c.2 p.2 = 1)) ∧ (∀ (i : Fin a) (j : Fin b), ((Fin.castSucc i, j) ∈ S' ↔ (i, j) ∈ S)) ∧ (∀ j : Fin b, ((Fin.last a, j) ∈ S' ↔ q j = true)) := by
  intro a b S ord p q i0 hle hp hcert hE1 hE2 hE3raw
  have hE3 : E3Cond p q := hE3raw
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact Fin.elim0 i0
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · exfalso
    refine hcert.2.2.2.1 ?_
    exact List.eq_nil_iff_forall_not_mem.mpr (fun x _ => Fin.elim0 x.2)
  obtain ⟨hS_ind, hord_nd, hord_mem, hord_ne, hord_c4⟩ := hcert
  have hi0 : (i0 : ℕ) = a - 1 := by
    have h1 : a - 1 ≤ (i0 : ℕ) := hle ⟨a - 1, by omega⟩
    have h2 : (i0 : ℕ) < a := i0.isLt
    omega
  -- adjacency in the old board is preserved
  have adj_old : ∀ (i i' : Fin a) (j j' : Fin b),
      (Nat.dist ((Fin.castSucc i : Fin (a+1)) : ℕ) ((Fin.castSucc i' : Fin (a+1)) : ℕ)
        + Nat.dist (j:ℕ) (j':ℕ) = 1) ↔
      (Nat.dist (i:ℕ) (i':ℕ) + Nat.dist (j:ℕ) (j':ℕ) = 1) := by
    intro i i' j j'
    simp [Fin.val_castSucc]
  have adj_new_old : ∀ (i : Fin a) (j j' : Fin b),
      (Nat.dist ((Fin.last a : Fin (a+1)) : ℕ) ((Fin.castSucc i : Fin (a+1)) : ℕ)
        + Nat.dist (j:ℕ) (j':ℕ) = 1) ↔ (i = i0 ∧ j = j') := by
    intro i j j'
    rw [Fin.val_last, Fin.val_castSucc]
    constructor
    · intro h
      have hdi : Nat.dist a (i:ℕ) = a - i := Nat.dist_eq_sub_of_le_right (le_of_lt i.isLt)
      rw [hdi] at h
      have h2 : Nat.dist (j:ℕ) (j':ℕ) = 0 := by omega
      refine ⟨?_, Fin.ext (Nat.eq_of_dist_eq_zero h2)⟩
      apply Fin.ext; omega
    · rintro ⟨hi, hj⟩
      rw [hi, hj, Nat.dist_self, add_zero, Nat.dist_eq_sub_of_le_right (le_of_lt i0.isLt)]
      omega
  have adj_new_old' : ∀ (i : Fin a) (j j' : Fin b),
      (Nat.dist ((Fin.castSucc i : Fin (a+1)) : ℕ) ((Fin.last a : Fin (a+1)) : ℕ)
        + Nat.dist (j:ℕ) (j':ℕ) = 1) ↔ (i = i0 ∧ j = j') := by
    intro i j j'
    have h := adj_new_old i j j'
    rwa [← Nat.dist_comm ((Fin.castSucc i : Fin (a+1)) : ℕ) ((Fin.last a : Fin (a+1)) : ℕ)] at h
  have adj_new_new : ∀ (j j' : Fin b),
      (Nat.dist ((Fin.last a : Fin (a+1)) : ℕ) ((Fin.last a : Fin (a+1)) : ℕ)
        + Nat.dist (j:ℕ) (j':ℕ) = 1) ↔ (Nat.dist (j:ℕ) (j':ℕ) = 1) := by
    intro j j'; rw [Fin.val_last, Nat.dist_self, zero_add]
  -- membership description of the new set
  have mem_S'_cases : ∀ c : Fin (a+1) × Fin b,
      c ∈ extS S q ↔ (∃ i j, c = (Fin.castSucc i, j) ∧ (i,j) ∈ S) ∨
        (∃ j, c = ((Fin.last a : Fin (a+1)), j) ∧ q j = true) := by
    intro c
    obtain ⟨c1, c2⟩ := c
    constructor
    · intro hc
      rcases Fin.eq_castSucc_or_eq_last c1 with ⟨i, hi⟩ | hl
      · left
        exact ⟨i, c2, by simp [hi], (mem_extS_old i c2).mp (by simpa [hi] using hc)⟩
      · right
        exact ⟨c2, by simp [hl], (mem_extS_new c2).mp (by simpa [hl] using hc)⟩
    · rintro (⟨i, j, he, hij⟩ | ⟨j, he, hq⟩)
      · simp only [Prod.mk.injEq] at he
        obtain ⟨h1, h2⟩ := he
        rw [h1, h2]
        exact (mem_extS_old i j).mpr hij
      · simp only [Prod.mk.injEq] at he
        obtain ⟨h1, h2⟩ := he
        rw [h1, h2]
        exact (mem_extS_new j).mpr hq
  -- membership in the old order, read on the last row
  have mem_ord_last : ∀ j : Fin b, ((i0, j) ∈ ord ↔ p j = false) := by
    intro j
    rw [hord_mem]
    constructor
    · intro h
      cases hpj : p j
      · rfl
      · exact absurd ((hp j).mpr hpj) h
    · intro hpj hS
      have := (hp j).mp hS
      rw [hpj] at this
      exact Bool.noConfusion this
  -- independence of S'
  have bind : ∀ c ∈ extS S q, ∀ c' ∈ extS S q,
      ¬ (Nat.dist c.1 c'.1 + Nat.dist c.2 c'.2 = 1) := by
    intro c hc c' hc' hadj
    rcases (mem_S'_cases _).mp hc with ⟨i, j, rfl, hij⟩ | ⟨j, rfl, hqj⟩
    · rcases (mem_S'_cases _).mp hc' with ⟨i', j', rfl, hi'j'⟩ | ⟨j', rfl, hqj'⟩
      · exact hS_ind (i,j) hij (i',j') hi'j' ((adj_old i i' j j').mp hadj)
      · obtain ⟨hi, hj⟩ := (adj_new_old' i j j').mp hadj
        subst hi; subst hj
        have hpj : p j = true := (hp j).mp hij
        have hpf : p j = false := hE2 j hqj'
        rw [hpj] at hpf
        exact Bool.noConfusion hpf
    · rcases (mem_S'_cases _).mp hc' with ⟨i', j', rfl, hi'j'⟩ | ⟨j', rfl, hqj'⟩
      · obtain ⟨hi, hj⟩ := (adj_new_old i' j j').mp hadj
        have hpj : p j' = true := by
          rw [hi] at hi'j'
          exact (hp j').mp hi'j'
        have hpf : p j' = false := by
          apply hE2 j'
          rwa [hj] at hqj
        rw [hpj] at hpf
        exact Bool.noConfusion hpf
      · have hdj : Nat.dist (j:ℕ) (j':ℕ) = 1 :=
          (adj_new_new j j').mp (by simpa [Nat.dist_comm] using hadj)
        have hcase : (j':ℕ) = (j:ℕ) + 1 ∨ (j:ℕ) = (j':ℕ) + 1 := by
          unfold Nat.dist at hdj; omega
        rcases hcase with h | h
        · exact (hE1 j j' h.symm) ⟨hqj, hqj'⟩
        · exact (hE1 j' j h.symm) ⟨hqj', hqj⟩
  -- nodup of the new order
  have hord'_nd : (ord.map embCell ++ newCells a p q hE3).Nodup := by
    refine List.Nodup.append (hord_nd.map embCell_injective) newCells_nodup ?_
    rw [List.disjoint_left]
    rintro c hc hc'
    obtain ⟨c0, -, rfl⟩ := List.mem_map.mp hc
    have hrow := newCells_row hc'
    have hval : (c0.1 : ℕ) = a := by
      have := congrArg Fin.val hrow
      simpa [embCell, Fin.val_castSucc, Fin.val_last] using this
    have := c0.1.isLt
    omega
  -- membership description of the new order
  have hord'_mem : ∀ c : Fin (a+1) × Fin b,
      c ∈ ord.map embCell ++ newCells a p q hE3 ↔ c ∉ extS S q := by
    intro c
    obtain ⟨c1, c2⟩ := c
    rcases Fin.eq_castSucc_or_eq_last c1 with ⟨i, hi⟩ | hl
    · have hleft : ((Fin.castSucc i, c2) : Fin (a+1) × Fin b) ∈
          ord.map embCell ++ newCells a p q hE3 ↔ (i, c2) ∈ ord := by
        rw [List.mem_append]
        constructor
        · rintro (h | h)
          · obtain ⟨c0, hc0, he⟩ := List.mem_map.mp h
            obtain ⟨c1', c2'⟩ := c0
            simp only [embCell, Prod.mk.injEq] at he
            obtain ⟨h1, h2⟩ := he
            have hci : c1' = i := Fin.castSucc_injective a h1
            subst hci; subst h2; exact hc0
          · obtain ⟨j, hj, he⟩ := mem_newCells.mp h
            simp only [Prod.mk.injEq] at he
            exact absurd he.1 (Fin.castSucc_ne_last i)
        · intro h
          exact Or.inl (List.mem_map.mpr ⟨(i, c2), h, rfl⟩)
      subst hi
      simp only [hleft, hord_mem, mem_extS_old]
    · have hleft : ((Fin.last a, c2) : Fin (a+1) × Fin b) ∈
          ord.map embCell ++ newCells a p q hE3 ↔ q c2 = false := by
        rw [List.mem_append]
        constructor
        · rintro (h | h)
          · obtain ⟨c0, -, he⟩ := List.mem_map.mp h
            obtain ⟨c1', c2'⟩ := c0
            simp only [embCell, Prod.mk.injEq] at he
            exact absurd he.1 (Fin.castSucc_ne_last c1')
          · obtain ⟨j, hj, he⟩ := mem_newCells.mp h
            simp only [Prod.mk.injEq] at he
            obtain ⟨-, h2⟩ := he
            subst h2
            exact hj
        · intro h
          exact Or.inr (mem_newCells.mpr ⟨c2, h, rfl⟩)
      subst hl
      rw [hleft, mem_extS_new]
      exact Bool.eq_false_iff
  -- nonemptiness of the new order
  have hord'_ne : ord.map embCell ++ newCells a p q hE3 ≠ [] := by
    obtain ⟨c0, cs, rfl⟩ := List.exists_cons_of_ne_nil hord_ne
    exact List.append_ne_nil_of_left_ne_nil (by simp) _
  -- the certificate property of the new order
  have hC4 : ∀ (pre post : List (Fin (a+1) × Fin b)) (c : Fin (a+1) × Fin b),
      ord.map embCell ++ newCells a p q hE3 = pre ++ c :: post →
      pre = [] ∨ ∃! y, y ∈ pre ∧ Nat.dist c.1 y.1 + Nat.dist c.2 y.2 = 1 := by
    intro pre post c hdec
    have hpre : pre = (ord.map embCell ++ newCells a p q hE3).take pre.length := by
      rw [hdec]; simp
    have hklt : pre.length < (ord.map embCell ++ newCells a p q hE3).length := by
      rw [hdec]; simp
    have hcget : (ord.map embCell ++ newCells a p q hE3)[pre.length] = c := by
      have h1 : (ord.map embCell ++ newCells a p q hE3)[pre.length]? = some c := by
        rw [hdec]; simp
      rw [List.getElem?_eq_getElem hklt] at h1
      exact Option.some.inj h1
    by_cases hk0 : pre.length = 0
    · left; rw [hpre, hk0]; simp
    right
    by_cases hkold : pre.length < ord.length
    · -- the cell is an old cell
      have hlen : pre.length < (ord.map embCell).length := by simpa using hkold
      have hpre_eq : pre = (ord.take pre.length).map embCell := by
        have h1 : pre = (ord.map embCell ++ newCells a p q hE3).take pre.length := hpre
        have h2 : (ord.map embCell ++ newCells a p q hE3).take pre.length
            = (ord.map embCell).take pre.length := by
          rw [List.take_append_of_le_length (l₁ := ord.map embCell) (i := pre.length)
            (by simpa using le_of_lt hkold)]
        have h3 : (ord.map embCell).take pre.length = (ord.take pre.length).map embCell := by
          rw [← List.map_take]
        exact h1.trans (h2.trans h3)
      have hc_eq : c = embCell (ord[pre.length]) := by
        have h1 : (ord.map embCell ++ newCells a p q hE3)[pre.length] = c := hcget
        rw [List.getElem_append_left (by simpa using hkold), List.getElem_map] at h1
        exact h1.symm
      have hsplit : ord = ord.take pre.length ++ ord[pre.length] :: ord.drop (pre.length + 1) := by
        conv_lhs => rw [← List.take_append_drop pre.length ord]
        rw [List.drop_eq_getElem_cons hkold]
      have hres := hord_c4 (ord.take pre.length) (ord.drop (pre.length + 1)) (ord[pre.length]) hsplit
      rcases hres with hnil | hex
      · exfalso
        apply hk0
        rw [hpre_eq, hnil]
        simp
      · rw [hpre_eq, hc_eq]
        exact (existsUnique_map_rel (R := fun x y : Fin a × Fin b =>
            Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1)
          (R' := fun x y : Fin (a+1) × Fin b => Nat.dist x.1 y.1 + Nat.dist x.2 y.2 = 1)
          embCell_injective (fun x y => adj_old x.1 y.1 x.2 y.2)
          (ord.take pre.length) (ord[pre.length])).mpr hex
    · -- the cell is a new cell
      have hlen_ge : ord.length ≤ pre.length := by omega
      set t : ℕ := pre.length - ord.length with htdef
      have hpre_eq : pre = ord.map embCell ++
          ((sortedList p q hE3).take t).map (fun x : qfalseSub q => ((Fin.last a : Fin (a+1)), x.1)) := by
        have h1 : pre = (ord.map embCell ++ newCells a p q hE3).take pre.length := hpre
        have h2 : (ord.map embCell ++ newCells a p q hE3).take pre.length
            = ord.map embCell ++ (newCells a p q hE3).take
              (pre.length - (ord.map embCell).length) := by
          rw [List.take_append, List.take_of_length_le (by simpa using hlen_ge)]
        have h3 : (newCells a p q hE3).take (pre.length - (ord.map embCell).length)
            = ((sortedList p q hE3).take t).map (fun x : qfalseSub q => ((Fin.last a : Fin (a+1)), x.1)) := by
          have hidx : pre.length - (ord.map embCell).length = t := by
            simp [List.length_map]; omega
          rw [hidx]
          unfold newCells
          rw [← List.map_take]
        exact h1.trans (h2.trans (congrArg (fun z => ord.map embCell ++ z) h3))
      have ht_lt : t < (sortedList p q hE3).length := by
        have h1 : pre.length < (ord.map embCell).length + (newCells a p q hE3).length := by
          simpa [List.length_append] using hklt
        simp [newCells, List.length_map] at h1
        omega
      have hc_eq : c = ((Fin.last a : Fin (a+1)), (sortedList p q hE3)[t].1) := by
        have hidx : pre.length - (ord.map embCell).length = t := by
          simp [List.length_map]; omega
        have h1 : (ord.map embCell ++ newCells a p q hE3)[pre.length]? = some c := by
          rw [hdec]; simp
        rw [List.getElem?_append_right (by simp [List.length_map]; omega)] at h1
        rw [hidx] at h1
        unfold newCells at h1
        rw [List.getElem?_map] at h1
        rw [List.getElem?_eq_getElem ht_lt] at h1
        have h2 : ((Fin.last a : Fin (a+1)), (sortedList p q hE3)[t].1) = c := by
          simpa using h1
        exact h2.symm
      rw [hpre_eq, hc_eq]
      set x : qfalseSub q := (sortedList p q hE3)[t] with hxdef
      have hxq : q x.1 = false := mem_qfalse.mp x.2
      have hxrank : ∀ y : qfalseSub q,
          y ∈ (sortedList p q hE3).take t ↔ rank p q hE3 y < rank p q hE3 x :=
        fun y => sortedList_mem_take_iff p q hE3 ht_lt hxdef.symm y
      by_cases hpx : p x.1 = false
      · have hmemord : (i0, x.1) ∈ ord := (mem_ord_last x.1).mpr hpx
        refine ⟨embCell (i0, x.1), ?_, ?_⟩
        · constructor
          · exact List.mem_append_left _ (List.mem_map.mpr ⟨(i0, x.1), hmemord, rfl⟩)
          · have hadj := (adj_new_old i0 x.1 x.1).mpr ⟨rfl, rfl⟩
            simpa [embCell] using hadj
        · rintro y ⟨hy, hadjy⟩
          rw [List.mem_append] at hy
          rcases hy with hy | hy
          · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
            obtain ⟨hi, hj⟩ := (adj_new_old y0.1 x.1 y0.2).mp (by simpa [embCell] using hadjy)
            have hy0eq : y0 = (i0, x.1) := by
              obtain ⟨y1, y2⟩ := y0
              simp only [Prod.mk.injEq] at hi hj ⊢
              exact ⟨hi, hj.symm⟩
            rw [hy0eq]
          · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
            have hdist : Nat.dist (y0.1 : ℕ) (x.1 : ℕ) = 1 := by
              have h := hadjy
              rw [Nat.dist_self, zero_add] at h
              rw [Nat.dist_comm] at h
              simpa [x] using h
            have hlt : rank p q hE3 y0 < rank p q hE3 x := (hxrank y0).mp hy0
            exact absurd ⟨y0, hlt, hdist⟩ (no_earlier_adj_of_p_false hxq hpx)
      · have hpxtrue : p x.1 = true := by simpa using hpx
        obtain ⟨k0, ⟨hk0rank, hk0dist⟩, hk0uniq⟩ :=
          existsUnique_earlier_adj_of_p_true hxq hpxtrue
        refine ⟨((Fin.last a : Fin (a+1)), k0.1), ?_, ?_⟩
        · constructor
          · exact List.mem_append_right _ (List.mem_map.mpr ⟨k0, (hxrank k0).mpr hk0rank, rfl⟩)
          · have h := hk0dist
            rw [Nat.dist_comm] at h
            simpa [Nat.dist_self] using h
        · rintro y ⟨hy, hadjy⟩
          rw [List.mem_append] at hy
          rcases hy with hy | hy
          · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
            obtain ⟨hi, hj⟩ := (adj_new_old y0.1 x.1 y0.2).mp (by simpa [embCell] using hadjy)
            have hy0eq : y0 = (i0, x.1) := by
              obtain ⟨y1, y2⟩ := y0
              simp only [Prod.mk.injEq] at hi hj ⊢
              exact ⟨hi, hj.symm⟩
            have hmem : (i0, x.1) ∈ ord := by rw [hy0eq] at hy0; exact hy0
            have hpf : p x.1 = false := (mem_ord_last x.1).mp hmem
            rw [hpxtrue] at hpf
            exact Bool.noConfusion hpf
          · obtain ⟨y0, hy0, rfl⟩ := List.mem_map.mp hy
            have hdist : Nat.dist (y0.1 : ℕ) (x.1 : ℕ) = 1 := by
              have h := hadjy
              rw [Nat.dist_self, zero_add] at h
              rw [Nat.dist_comm] at h
              simpa [x] using h
            have hlt : rank p q hE3 y0 < rank p q hE3 x := (hxrank y0).mp hy0
            have hy0eq : y0 = k0 := hk0uniq y0 ⟨hlt, hdist⟩
            rw [hy0eq]
  refine ⟨extS S q, ord.map embCell ++ newCells a p q hE3,
    ⟨⟨bind, hord'_nd, hord'_mem, hord'_ne, hC4⟩, ?_, ?_⟩⟩
  · exact mem_extS_old
  · exact mem_extS_new
