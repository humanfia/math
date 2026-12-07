import Submission.Obl.FreeSlack__slot.Slot

/-!
# `FreeSlack.slot`: counting the slot set

`S = crossFlags ⊔ ownFlags ⊔ rowKCells`.  The cross flags are `n - 1` distinct cells; the
own flags and the two row-`k` cells together are `n - 1` cells because the rows whose own
flag is missing (the black cells of columns `0` and `n - 1`) are exactly the cases in which
one of the two row-`k` cells is missing as well.  Hence `|S| = 2n - 2 - ε`, where `ε` is
the number of rows whose cross flag and own flag coincide.
-/

set_option linter.unusedVariables false

namespace Submission.Obl.FreeSlack__slot

open Imo2025P6
open Submission.Lib.FoolingSlots

attribute [local instance] Classical.propDecidable

variable {n : ℕ} [NeZero n]

section Count

variable {S : Setup n} {k cst : Fin n}

/-- The cross flags are `n - 1` distinct cells. -/
lemma crossSet_card : (crossSet S.sigma k).card = n - 1 :=
  crossFlags_card S.sigma k

/-- The own flags are as many as the rows on which they exist. -/
lemma ownSet_card :
    (ownSet S.sigma k cst).card =
      ((Finset.univ.erase k).filter
        (fun r => (S.sigma r).val ≠ 0 ∧ (S.sigma r).val ≠ n - 1)).card := by
  unfold ownSet
  rw [Finset.card_image_of_injOn]
  intro r _ r' _ h
  exact (Prod.ext_iff.mp h).1

lemma rowKSet_card : (rowKSet k cst).card = (adjCols cst).card := by
  unfold rowKSet
  rw [Finset.card_image_of_injOn]
  intro c _ c' _ h
  exact (Prod.ext_iff.mp h).2

lemma crossSet_fst_ne {z : Point n} (hz : z ∈ crossSet S.sigma k) : z.1 ≠ k := by
  have hz' : z ∈ crossFlags S.sigma k := hz
  obtain ⟨r, hrerase, hrz⟩ := Finset.mem_image.mp hz'
  have hz1 : z.1 = r := (congrArg Prod.fst hrz).symm
  rw [hz1]
  exact (Finset.mem_erase.mp hrerase).1

lemma ownSet_fst_ne {z : Point n} (hz : z ∈ ownSet S.sigma k cst) : z.1 ≠ k := by
  obtain ⟨r, hrf, hrz⟩ := Finset.mem_image.mp hz
  have hz1 : z.1 = r := (congrArg Prod.fst hrz).symm
  rw [hz1]
  exact (Finset.mem_erase.mp (Finset.mem_filter.mp hrf).1).1

lemma rowKSet_fst_eq {z : Point n} (hz : z ∈ rowKSet k cst) : z.1 = k := by
  obtain ⟨c, -, hcz⟩ := Finset.mem_image.mp hz
  rw [← congrArg Prod.fst hcz]

/-- The columns adjacent to `cst`: exactly one when `cst` is an end column. -/
lemma adjCols_card_of_zero (hn : 2 ≤ n) (h : cst.val = 0) : (adjCols cst).card = 1 := by
  have hn1 : 1 < n := by omega
  rw [Finset.card_eq_one]
  refine ⟨⟨1, hn1⟩, ?_⟩
  ext c
  simp only [adjCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (h1 | h1)
    · omega
    · exact Fin.ext (by show c.val = 1; omega)
  · intro hc
    right
    have hv : (⟨1, hn1⟩ : Fin n).val = 1 := rfl
    rw [hc, hv, h]

/-- The columns adjacent to `cst`: exactly one when `cst` is the last column. -/
lemma adjCols_card_of_last (hn : 2 ≤ n) (h : cst.val = n - 1) : (adjCols cst).card = 1 := by
  have hn2 : n - 2 < n := by omega
  rw [Finset.card_eq_one]
  refine ⟨⟨n - 2, hn2⟩, ?_⟩
  ext c
  simp only [adjCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro (h1 | h1)
    · exact Fin.ext (by show c.val = n - 2; omega)
    · omega
  · intro hc
    left
    have hv : (⟨n - 2, hn2⟩ : Fin n).val = n - 2 := rfl
    rw [hc, hv, h]
    omega

/-- The columns adjacent to a middle `cst`: exactly two. -/
lemma adjCols_card_mid (h0 : cst.val ≠ 0) (hl : cst.val ≠ n - 1) : (adjCols cst).card = 2 := by
  have h1 : cst.val - 1 < n := by have := cst.isLt; omega
  have h2 : cst.val + 1 < n := by have := cst.isLt; omega
  have hset : adjCols cst = {⟨cst.val - 1, h1⟩, ⟨cst.val + 1, h2⟩} := by
    ext c
    simp only [adjCols, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left
        have hc : c.val = cst.val - 1 := by have := c.isLt; omega
        exact Fin.ext hc
      · right
        have hc : c.val = cst.val + 1 := by have := c.isLt; omega
        exact Fin.ext hc
    · rintro (h | h)
      · left
        rw [h]
        show cst.val - 1 + 1 = cst.val
        omega
      · right
        rw [h]
  rw [hset, Finset.card_pair]
  intro h
  have hv : (⟨cst.val - 1, h1⟩ : Fin n).val = cst.val - 1 := rfl
  have hv2 : (⟨cst.val + 1, h2⟩ : Fin n).val = cst.val + 1 := rfl
  have hh := congrArg Fin.val h
  rw [hv, hv2] at hh
  omega

/-- The black cells of columns `0` and `n - 1` are exactly two rows. -/
lemma badRows_card (hn : 2 ≤ n) (hk : S.sigma k = cst) :
    (Finset.univ.filter (fun r => (S.sigma r).val = 0 ∨ (S.sigma r).val = n - 1)).card = 2 := by
  have hn1 : 1 ≤ n := by omega
  have hlast : n - 1 < n := by omega
  obtain ⟨z0, hz0⟩ := S.sigma_surjective (0 : Fin n)
  obtain ⟨z1, hz1⟩ := S.sigma_surjective (⟨n - 1, hlast⟩ : Fin n)
  have hz01 : z0 ≠ z1 := by
    intro h
    have h01 : (0 : Fin n) = (⟨n - 1, hlast⟩ : Fin n) := by rw [← hz0, ← hz1, h]
    have h0v : (0 : Fin n).val = 0 := rfl
    have hlv : (⟨n - 1, hlast⟩ : Fin n).val = n - 1 := rfl
    have hv := congrArg Fin.val h01
    omega
  have hset :
      Finset.univ.filter (fun r => (S.sigma r).val = 0 ∨ (S.sigma r).val = n - 1) = {z0, z1} := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro (h | h)
      · left
        apply S.sigma_injective
        have hsr : S.sigma r = (0 : Fin n) := Fin.ext h
        rw [hsr]
        exact hz0.symm
      · right
        apply S.sigma_injective
        have hsr : S.sigma r = (⟨n - 1, hlast⟩ : Fin n) := Fin.ext h
        rw [hsr]
        exact hz1.symm
    · rintro (h | h)
      · left; rw [h]; exact congrArg Fin.val hz0
      · right; rw [h]; exact congrArg Fin.val hz1
  rw [hset, Finset.card_pair hz01]

/-- **The own flags plus the two row-`k` cells are `n - 1` cells.** -/
lemma validDom_add_adjCols (hn : 2 ≤ n) (hk : S.sigma k = cst) :
    ((Finset.univ.erase k).filter
        (fun r => (S.sigma r).val ≠ 0 ∧ (S.sigma r).val ≠ n - 1)).card
      + (adjCols cst).card = n - 1 := by
  have hbad2 :
      (Finset.univ.filter (fun r => (S.sigma r).val = 0 ∨ (S.sigma r).val = n - 1)).card = 2 :=
    badRows_card hn hk
  have hcompl :
      (Finset.univ.erase k).filter
          (fun r => ¬ ((S.sigma r).val ≠ 0 ∧ (S.sigma r).val ≠ n - 1))
        = (Finset.univ.filter
            (fun r => (S.sigma r).val = 0 ∨ (S.sigma r).val = n - 1)).erase k := by
    ext r
    constructor
    · intro hr
      obtain ⟨hrer, hnot⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrk, -⟩ := Finset.mem_erase.mp hrer
      refine Finset.mem_erase.mpr ⟨hrk, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases not_and_or.mp hnot with h | h
      · exact Or.inl (by simpa using h)
      · exact Or.inr (by simpa using h)
    · intro hr
      obtain ⟨hrk, hbad⟩ := Finset.mem_erase.mp hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hrk, Finset.mem_univ _⟩, ?_⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbad
      rcases hbad with h | h
      · intro hc; exact hc.1 h
      · intro hc; exact hc.2 h
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ.erase k))
    (p := fun r => (S.sigma r).val ≠ 0 ∧ (S.sigma r).val ≠ n - 1)
  rw [hcompl] at hsplit
  have herasecard : (Finset.univ.erase k).card = n - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
  rw [herasecard] at hsplit
  rcases eq_or_ne cst.val 0 with h0 | h0
  · have hkb :
        k ∈ Finset.univ.filter (fun r => (S.sigma r).val = 0 ∨ (S.sigma r).val = n - 1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      left; rw [hk]; exact h0
    rw [Finset.card_erase_of_mem hkb, hbad2] at hsplit
    have hadj := adjCols_card_of_zero hn h0
    omega
  · rcases eq_or_ne cst.val (n - 1) with h1 | h1
    · have hkb :
          k ∈ Finset.univ.filter (fun r => (S.sigma r).val = 0 ∨ (S.sigma r).val = n - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        right; rw [hk]; exact h1
      rw [Finset.card_erase_of_mem hkb, hbad2] at hsplit
      have hadj := adjCols_card_of_last hn h1
      omega
    · have hkb :
          k ∉ Finset.univ.filter (fun r => (S.sigma r).val = 0 ∨ (S.sigma r).val = n - 1) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        push_neg
        exact ⟨by rw [hk]; exact h0, by rw [hk]; exact h1⟩
      rw [Finset.erase_eq_of_notMem hkb, hbad2] at hsplit
      have hadj := adjCols_card_mid h0 h1
      omega

/-- **The slot set has `2n - 2 - ε` cells**, where `ε` is the number of cells that are both
a cross flag and an own flag. -/
lemma S_card (hn : 2 ≤ n) (hkI : (k, cst) ∈ S.I) (hkJ : (k, cst) ∈ S.J) :
    (Finset.univ.filter (slotPred S.B k cst)).card
      = 2 * n - 2 - (crossSet S.sigma k ∩ ownSet S.sigma k cst).card := by
  classical
  have hσk : S.sigma k = cst := sigma_k_eq hkI
  have hSeq : Finset.univ.filter (slotPred S.B k cst)
      = crossSet S.sigma k ∪ ownSet S.sigma k cst ∪ rowKSet k cst := by
    ext z
    rw [Finset.mem_filter, slotPred_iff_union hkI z]
    simp only [Finset.mem_univ, true_and, Finset.mem_union]
  rw [hSeq]
  have hABC : Disjoint (crossSet S.sigma k ∪ ownSet S.sigma k cst) (rowKSet k cst) := by
    rw [Finset.disjoint_left]
    intro z hz hzC
    rcases Finset.mem_union.mp hz with h | h
    · exact crossSet_fst_ne h (rowKSet_fst_eq hzC)
    · exact ownSet_fst_ne h (rowKSet_fst_eq hzC)
  have hstep1 : (crossSet S.sigma k ∪ ownSet S.sigma k cst ∪ rowKSet k cst).card
      = (crossSet S.sigma k ∪ ownSet S.sigma k cst).card + (rowKSet k cst).card :=
    Finset.card_union_of_disjoint hABC
  have hstep2 := Finset.card_union_add_card_inter (crossSet S.sigma k)
    (ownSet S.sigma k cst)
  rw [crossSet_card, ownSet_card] at hstep2
  have hsum : ((Finset.univ.erase k).filter
          (fun r => (S.sigma r).val ≠ 0 ∧ (S.sigma r).val ≠ n - 1)).card
        + (adjCols cst).card = n - 1 := validDom_add_adjCols hn hσk
  have hC : (rowKSet k cst).card = (adjCols cst).card := rowKSet_card
  have hn1 : 1 ≤ n := by omega
  have hgoal : (crossSet S.sigma k ∪ ownSet S.sigma k cst ∪ rowKSet k cst).card
      = (n - 1) + (n - 1) - (crossSet S.sigma k ∩ ownSet S.sigma k cst).card := by
    omega
  rw [hgoal]
  have h2 : 2 * n - 2 = (n - 1) + (n - 1) := by omega
  rw [h2]

end Count

end Submission.Obl.FreeSlack__slot
