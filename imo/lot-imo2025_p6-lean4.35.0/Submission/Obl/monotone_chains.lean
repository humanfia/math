import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

namespace Submission.Obl.monotone_chains

open Finset
open Classical

variable {n : ℕ}

/-- `C` is an increasing chain: rows increasing implies columns increasing. -/
def IsIncChain (C : Finset (Imo2025P6.Point n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x.1 < y.1 → x.2 < y.2

/-- `C` is a decreasing chain: rows increasing implies columns decreasing. -/
def IsDecChain (C : Finset (Imo2025P6.Point n)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, x.1 < y.1 → y.2 < x.2

variable (S : Finset (Imo2025P6.Point n))

/-- Points of `S` strictly below `p` in both coordinates. -/
def prefInc (p : Imo2025P6.Point n) : Finset (Imo2025P6.Point n) :=
  S.filter (fun x => x.1 < p.1 ∧ x.2 < p.2)

/-- Points of `S` strictly below `p` in row and strictly above `p` in column. -/
def prefDec (p : Imo2025P6.Point n) : Finset (Imo2025P6.Point n) :=
  S.filter (fun x => x.1 < p.1 ∧ p.2 < x.2)

/-- `1 +` the largest size of an increasing chain of `S` lying strictly below `p` in both
coordinates; equivalently the largest size of an increasing chain of `S` ending at `p`. -/
noncomputable def incVal (p : Imo2025P6.Point n) : ℕ :=
  (S.powerset.filter (fun C => IsIncChain C ∧ C ⊆ prefInc S p)).sup (fun C => C.card + 1)

/-- `1 +` the largest size of a decreasing chain of `S` lying below `p` in row and above
`p` in column; equivalently the largest size of a decreasing chain of `S` ending at `p`. -/
noncomputable def decVal (p : Imo2025P6.Point n) : ℕ :=
  (S.powerset.filter (fun C => IsDecChain C ∧ C ⊆ prefDec S p)).sup (fun C => C.card + 1)

/-- The largest size of an increasing chain in `S`. -/
noncomputable def incMax : ℕ :=
  (S.powerset.filter (fun C => IsIncChain C)).sup Finset.card

/-- The largest size of a decreasing chain in `S`. -/
noncomputable def decMax : ℕ :=
  (S.powerset.filter (fun C => IsDecChain C)).sup Finset.card

lemma mem_prefInc {p x : Imo2025P6.Point n} :
    x ∈ prefInc S p ↔ x ∈ S ∧ x.1 < p.1 ∧ x.2 < p.2 := by
  simp [prefInc]

lemma mem_prefDec {p x : Imo2025P6.Point n} :
    x ∈ prefDec S p ↔ x ∈ S ∧ x.1 < p.1 ∧ p.2 < x.2 := by
  simp [prefDec]

lemma empty_mem_incVal (p : Imo2025P6.Point n) :
    (∅ : Finset (Imo2025P6.Point n)) ∈
      S.powerset.filter (fun C => IsIncChain C ∧ C ⊆ prefInc S p) := by
  simp [IsIncChain]

lemma empty_mem_decVal (p : Imo2025P6.Point n) :
    (∅ : Finset (Imo2025P6.Point n)) ∈
      S.powerset.filter (fun C => IsDecChain C ∧ C ⊆ prefDec S p) := by
  simp [IsDecChain]

lemma exists_incVal_eq (p : Imo2025P6.Point n) :
    ∃ C ∈ S.powerset.filter (fun C => IsIncChain C ∧ C ⊆ prefInc S p),
      incVal S p = C.card + 1 := by
  obtain ⟨C, hC, hsup⟩ :=
    Finset.exists_mem_eq_sup _ ⟨∅, empty_mem_incVal S p⟩ (fun C => C.card + 1)
  exact ⟨C, hC, hsup⟩

lemma exists_decVal_eq (p : Imo2025P6.Point n) :
    ∃ C ∈ S.powerset.filter (fun C => IsDecChain C ∧ C ⊆ prefDec S p),
      decVal S p = C.card + 1 := by
  obtain ⟨C, hC, hsup⟩ :=
    Finset.exists_mem_eq_sup _ ⟨∅, empty_mem_decVal S p⟩ (fun C => C.card + 1)
  exact ⟨C, hC, hsup⟩

lemma one_le_incVal (p : Imo2025P6.Point n) : 1 ≤ incVal S p := by
  obtain ⟨C, hC, hval⟩ := exists_incVal_eq S p
  omega

lemma one_le_decVal (p : Imo2025P6.Point n) : 1 ≤ decVal S p := by
  obtain ⟨C, hC, hval⟩ := exists_decVal_eq S p
  omega

lemma incVal_le_incMax {p : Imo2025P6.Point n} (hp : p ∈ S) : incVal S p ≤ incMax S := by
  obtain ⟨C, hC, hval⟩ := exists_incVal_eq S p
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  obtain ⟨hCsub, hchain, hpref⟩ := hC
  have hpC : p ∉ C := by
    intro h
    have := (mem_prefInc S).mp (hpref h)
    exact absurd this.2.1 (lt_irrefl p.1)
  have hins : insert p C ∈ S.powerset.filter (fun C => IsIncChain C) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact hCsub hx
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd hxy (lt_irrefl _)
      · have := (mem_prefInc S).mp (hpref hy)
        exact absurd hxy (not_lt.mpr (le_of_lt this.2.1))
      · exact ((mem_prefInc S).mp (hpref hx)).2.2
      · exact hchain x hx y hy hxy
  calc incVal S p = C.card + 1 := hval
    _ = (insert p C).card := by rw [Finset.card_insert_of_notMem hpC]
    _ ≤ incMax S := Finset.le_sup hins

lemma decVal_le_decMax {p : Imo2025P6.Point n} (hp : p ∈ S) : decVal S p ≤ decMax S := by
  obtain ⟨C, hC, hval⟩ := exists_decVal_eq S p
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  obtain ⟨hCsub, hchain, hpref⟩ := hC
  have hpC : p ∉ C := by
    intro h
    have := (mem_prefDec S).mp (hpref h)
    exact absurd this.2.1 (lt_irrefl p.1)
  have hins : insert p C ∈ S.powerset.filter (fun C => IsDecChain C) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hp
      · exact hCsub hx
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd hxy (lt_irrefl _)
      · have := (mem_prefDec S).mp (hpref hy)
        exact absurd hxy (not_lt.mpr (le_of_lt this.2.1))
      · exact ((mem_prefDec S).mp (hpref hx)).2.2
      · exact hchain x hx y hy hxy
  calc decVal S p = C.card + 1 := hval
    _ = (insert p C).card := by rw [Finset.card_insert_of_notMem hpC]
    _ ≤ decMax S := Finset.le_sup hins

lemma incVal_succ_le {q p : Imo2025P6.Point n} (hq : q ∈ S) (hp : p ∈ S)
    (h1 : q.1 < p.1) (h2 : q.2 < p.2) : incVal S q + 1 ≤ incVal S p := by
  obtain ⟨C, hC, hval⟩ := exists_incVal_eq S q
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  obtain ⟨hCsub, hchain, hpref⟩ := hC
  have hqC : q ∉ C := by
    intro h
    have := (mem_prefInc S).mp (hpref h)
    exact absurd this.2.1 (lt_irrefl q.1)
  have hins : insert q C ∈ S.powerset.filter (fun C => IsIncChain C ∧ C ⊆ prefInc S p) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hq
      · exact hCsub hx
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd hxy (lt_irrefl _)
      · have := (mem_prefInc S).mp (hpref hy)
        exact absurd hxy (not_lt.mpr (le_of_lt this.2.1))
      · exact ((mem_prefInc S).mp (hpref hx)).2.2
      · exact hchain x hx y hy hxy
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact (mem_prefInc S).mpr ⟨hq, h1, h2⟩
      · have hx' := (mem_prefInc S).mp (hpref hx)
        exact (mem_prefInc S).mpr ⟨hCsub hx, lt_trans hx'.2.1 h1, lt_trans hx'.2.2 h2⟩
  have hcard : (insert q C).card = C.card + 1 := Finset.card_insert_of_notMem hqC
  have hle : C.card + 1 + 1 ≤ incVal S p := by
    calc C.card + 1 + 1 = (insert q C).card + 1 := by rw [hcard]
      _ ≤ incVal S p := Finset.le_sup (f := fun C => C.card + 1) hins
  omega

lemma decVal_succ_le {q p : Imo2025P6.Point n} (hq : q ∈ S) (hp : p ∈ S)
    (h1 : q.1 < p.1) (h2 : p.2 < q.2) : decVal S q + 1 ≤ decVal S p := by
  obtain ⟨C, hC, hval⟩ := exists_decVal_eq S q
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  obtain ⟨hCsub, hchain, hpref⟩ := hC
  have hqC : q ∉ C := by
    intro h
    have := (mem_prefDec S).mp (hpref h)
    exact absurd this.2.1 (lt_irrefl q.1)
  have hins : insert q C ∈ S.powerset.filter (fun C => IsDecChain C ∧ C ⊆ prefDec S p) := by
    rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨?_, ?_, ?_⟩
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact hq
      · exact hCsub hx
    · intro x hx y hy hxy
      rw [Finset.mem_insert] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd hxy (lt_irrefl _)
      · have := (mem_prefDec S).mp (hpref hy)
        exact absurd hxy (not_lt.mpr (le_of_lt this.2.1))
      · exact ((mem_prefDec S).mp (hpref hx)).2.2
      · exact hchain x hx y hy hxy
    · intro x hx
      rw [Finset.mem_insert] at hx
      rcases hx with rfl | hx
      · exact (mem_prefDec S).mpr ⟨hq, h1, h2⟩
      · have hx' := (mem_prefDec S).mp (hpref hx)
        exact (mem_prefDec S).mpr ⟨hCsub hx, lt_trans hx'.2.1 h1, lt_trans h2 hx'.2.2⟩
  have hcard : (insert q C).card = C.card + 1 := Finset.card_insert_of_notMem hqC
  have hle : C.card + 1 + 1 ≤ decVal S p := by
    calc C.card + 1 + 1 = (insert q C).card + 1 := by rw [hcard]
      _ ≤ decVal S p := Finset.le_sup (f := fun C => C.card + 1) hins
  omega

lemma pair_injOn (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ S, ∀ q ∈ S, p.2.val = q.2.val → p = q) :
    Set.InjOn (fun p => (incVal S p, decVal S p)) (↑S : Set (Imo2025P6.Point n)) := by
  intro p hp q hq hpq
  by_contra hne
  have hpq1 : incVal S p = incVal S q := congrArg Prod.fst hpq
  have hpq2 : decVal S p = decVal S q := congrArg Prod.snd hpq
  have hrowne : p.1 ≠ q.1 := by
    intro h
    exact hne (hrow p hp q hq (congrArg Fin.val h))
  have hcolne : p.2 ≠ q.2 := by
    intro h
    exact hne (hcol p hp q hq (congrArg Fin.val h))
  rcases lt_or_gt_of_ne hrowne with h12 | h12 <;> rcases lt_or_gt_of_ne hcolne with h34 | h34
  · have := incVal_succ_le S hp hq h12 h34
    omega
  · have := decVal_succ_le S hp hq h12 h34
    omega
  · have := decVal_succ_le S hq hp h12 h34
    omega
  · have := incVal_succ_le S hq hp h12 h34
    omega

lemma card_le_mul (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ S, ∀ q ∈ S, p.2.val = q.2.val → p = q) :
    S.card ≤ incMax S * decMax S := by
  have hinj := pair_injOn S hrow hcol
  have hsub : S.image (fun p => (incVal S p, decVal S p)) ⊆
      (Finset.Icc 1 (incMax S)).product (Finset.Icc 1 (decMax S)) := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    have h1 : (incVal S p, decVal S p) ∈ (Finset.Icc 1 (incMax S)).product (Finset.Icc 1 (decMax S)) ↔
        (incVal S p, decVal S p).1 ∈ Finset.Icc 1 (incMax S) ∧
        (incVal S p, decVal S p).2 ∈ Finset.Icc 1 (decMax S) := Finset.mem_product
    rw [h1, Finset.mem_Icc, Finset.mem_Icc]
    exact ⟨⟨one_le_incVal S p, incVal_le_incMax S hp⟩,
           ⟨one_le_decVal S p, decVal_le_decMax S hp⟩⟩
  calc S.card = (S.image (fun p => (incVal S p, decVal S p))).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc 1 (incMax S)).product (Finset.Icc 1 (decMax S))).card :=
        Finset.card_le_card hsub
    _ = incMax S * decMax S := by
        rw [show ((Finset.Icc 1 (incMax S)).product (Finset.Icc 1 (decMax S))).card =
          (Finset.Icc 1 (incMax S)).card * (Finset.Icc 1 (decMax S)).card from Finset.card_product _ _]
        simp

lemma exists_inc_chain :
    ∃ C : Finset (Imo2025P6.Point n), C ⊆ S ∧ IsIncChain C ∧ C.card = incMax S := by
  have hne : (S.powerset.filter (fun C => IsIncChain C)).Nonempty := by
    refine ⟨∅, ?_⟩
    simp [IsIncChain]
  obtain ⟨C, hC, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  exact ⟨C, hC.1, hC.2, hsup.symm⟩

lemma exists_dec_chain :
    ∃ C : Finset (Imo2025P6.Point n), C ⊆ S ∧ IsDecChain C ∧ C.card = decMax S := by
  have hne : (S.powerset.filter (fun C => IsDecChain C)).Nonempty := by
    refine ⟨∅, ?_⟩
    simp [IsDecChain]
  obtain ⟨C, hC, hsup⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  rw [Finset.mem_filter, Finset.mem_powerset] at hC
  exact ⟨C, hC.1, hC.2, hsup.symm⟩

/-- Enumerate a chain by increasing row: its `i`-th smallest row is `(pt i).1`. -/
lemma chain_enum {C : Finset (Imo2025P6.Point n)} {L : ℕ} (hL : C.card = L)
    (hCsub : C ⊆ S)
    (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1.val = q.1.val → p = q) :
    ∃ pt : Fin L → Imo2025P6.Point n, (∀ i, pt i ∈ C) ∧
      (∀ i j : Fin L, i < j → (pt i).1 < (pt j).1) := by
  let rk : Imo2025P6.Point n → ℕ := fun p => (C.filter (fun q => q.1 < p.1)).card
  have rk_strict : ∀ p ∈ C, ∀ q ∈ C, p.1 < q.1 → rk p < rk q := by
    intro p hp q hq hpq
    have hproper : C.filter (fun x => x.1 < p.1) ⊂ C.filter (fun x => x.1 < q.1) := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨?_, ?_⟩
      · intro x hx
        rw [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, lt_trans hx.2 hpq⟩
      · intro hEq
        have hp' : p ∈ C.filter (fun x => x.1 < q.1) := Finset.mem_filter.mpr ⟨hp, hpq⟩
        rw [← hEq] at hp'
        exact absurd (Finset.mem_filter.mp hp').2 (lt_irrefl p.1)
    exact Finset.card_lt_card hproper
  have rk_lt_card : ∀ p ∈ C, rk p < C.card := by
    intro p hp
    have hproper : C.filter (fun x => x.1 < p.1) ⊂ C := by
      rw [Finset.ssubset_iff_subset_ne]
      refine ⟨Finset.filter_subset _ _, ?_⟩
      intro hEq
      have hp' : p ∈ C.filter (fun x => x.1 < p.1) := by
        rw [hEq]; exact hp
      exact absurd (Finset.mem_filter.mp hp').2 (lt_irrefl p.1)
    exact Finset.card_lt_card hproper
  have hinj : Set.InjOn rk (↑C : Set (Imo2025P6.Point n)) := by
    intro p hp q hq heq
    by_contra hne
    have hrows : p.1 ≠ q.1 := by
      intro h
      exact hne (hrow p (hCsub hp) q (hCsub hq) (by simpa using congrArg Fin.val h))
    rcases lt_or_gt_of_ne hrows with h | h
    · have := rk_strict p hp q hq h; omega
    · have := rk_strict q hq p hp h; omega
  have hcard : (C.image rk).card = C.card := Finset.card_image_of_injOn hinj
  have hsub : C.image rk ⊆ Finset.range C.card := by
    intro x hx
    rw [Finset.mem_image] at hx
    obtain ⟨p, hp, rfl⟩ := hx
    exact Finset.mem_range.mpr (rk_lt_card p hp)
  have heq : C.image rk = Finset.range C.card := by
    apply Finset.eq_of_subset_of_card_le hsub
    rw [hcard, Finset.card_range]
  have hex : ∀ i : Fin L, ∃ p ∈ C, rk p = i.val := by
    intro i
    have hi : i.val ∈ Finset.range C.card := by
      rw [Finset.mem_range]; omega
    rw [← heq] at hi
    exact Finset.mem_image.mp hi
  choose pt hptC hpt using hex
  refine ⟨pt, hptC, ?_⟩
  intro i j hij
  have hne : (pt i).1 ≠ (pt j).1 := by
    intro heqij
    have hpteq : pt i = pt j :=
      hrow (pt i) (hCsub (hptC i)) (pt j) (hCsub (hptC j)) (by simpa using congrArg Fin.val heqij)
    have hval : i.val = j.val := by rw [← hpt i, ← hpt j, hpteq]
    exact absurd (Fin.ext hval) (ne_of_lt hij)
  rcases lt_or_gt_of_ne hne with h | h
  · exact h
  · have := rk_strict (pt j) (hptC j) (pt i) (hptC i) h
    rw [hpt j, hpt i] at this
    omega

lemma chain_to_functions_inc {C : Finset (Imo2025P6.Point n)} {L : ℕ} (hL : C.card = L)
    (hCsub : C ⊆ S) (hchain : IsIncChain C)
    (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1.val = q.1.val → p = q) :
    ∃ row col : Fin L → Fin n, (∀ i, (row i, col i) ∈ S) ∧
      (∀ i j, i < j → row i < row j) ∧ (∀ i j, i < j → col i < col j) := by
  obtain ⟨pt, hptC, hptrow⟩ := chain_enum S hL hCsub hrow
  exact ⟨fun i => (pt i).1, fun i => (pt i).2, fun i => hCsub (hptC i),
    fun i j hij => hptrow i j hij,
    fun i j hij => hchain (pt i) (hptC i) (pt j) (hptC j) (hptrow i j hij)⟩

lemma chain_to_functions_dec {C : Finset (Imo2025P6.Point n)} {L : ℕ} (hL : C.card = L)
    (hCsub : C ⊆ S) (hchain : IsDecChain C)
    (hrow : ∀ p ∈ S, ∀ q ∈ S, p.1.val = q.1.val → p = q) :
    ∃ row col : Fin L → Fin n, (∀ i, (row i, col i) ∈ S) ∧
      (∀ i j, i < j → row i < row j) ∧ (∀ i j, i < j → col j < col i) := by
  obtain ⟨pt, hptC, hptrow⟩ := chain_enum S hL hCsub hrow
  exact ⟨fun i => (pt i).1, fun i => (pt i).2, fun i => hCsub (hptC i),
    fun i j hij => hptrow i j hij,
    fun i j hij => hchain (pt i) (hptC i) (pt j) (hptC j) (hptrow i j hij)⟩


end Submission.Obl.monotone_chains

/-- Monotone-chain lemma (Erdős–Szekeres plus AM-GM): the uncovered cells of a valid
configuration form a permutation matrix, and every permutation of `2025` elements has an
increasing subsequence of length `L` and a decreasing subsequence of length `D` with
`L * D ≥ 2025`, hence `L + D ≥ 90`. -/
theorem Submission.monotone_chains :
    ∀ (all_black : Finset (Imo2025P6.Point 2025)), all_black.card = 2025 →
      (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) →
      (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) →
      ∃ (L D : ℕ) (row col : Fin L → Fin 2025) (row2 col2 : Fin D → Fin 2025),
        (∀ i : Fin L, (row i, col i) ∈ all_black) ∧
        (∀ i j : Fin L, i < j → row i < row j) ∧
        (∀ i j : Fin L, i < j → col i < col j) ∧
        (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) ∧
        (∀ i j : Fin D, i < j → row2 i < row2 j) ∧
        (∀ i j : Fin D, i < j → col2 j < col2 i) ∧
        90 ≤ L + D := by
  intro all_black hcard hrow hcol
  obtain ⟨C, hCsub, hCchain, hCcard⟩ :=
    Submission.Obl.monotone_chains.exists_inc_chain all_black
  obtain ⟨D, hDsub, hDchain, hDcard⟩ :=
    Submission.Obl.monotone_chains.exists_dec_chain all_black
  obtain ⟨row, col, hmem, hrowmono, hcolmono⟩ :=
    Submission.Obl.monotone_chains.chain_to_functions_inc all_black hCcard hCsub hCchain hrow
  obtain ⟨row2, col2, hmem2, hrow2mono, hcol2mono⟩ :=
    Submission.Obl.monotone_chains.chain_to_functions_dec all_black hDcard hDsub hDchain hrow
  refine ⟨Submission.Obl.monotone_chains.incMax all_black,
    Submission.Obl.monotone_chains.decMax all_black, row, col, row2, col2,
    hmem, hrowmono, hcolmono, hmem2, hrow2mono, hcol2mono, ?_⟩
  have hle := Submission.Obl.monotone_chains.card_le_mul all_black hrow hcol
  rw [hcard] at hle
  have ham : 90 ≤ Submission.Obl.monotone_chains.incMax all_black +
      Submission.Obl.monotone_chains.decMax all_black := by
    have h : 2 * 45 ≤ Submission.Obl.monotone_chains.incMax all_black +
        Submission.Obl.monotone_chains.decMax all_black := by
      apply two_mul_le_add_of_sq_le_mul
        (a := Submission.Obl.monotone_chains.incMax all_black)
        (b := Submission.Obl.monotone_chains.decMax all_black) (r := 45)
      · positivity
      · positivity
      · simpa using hle
    omega
  exact ham
