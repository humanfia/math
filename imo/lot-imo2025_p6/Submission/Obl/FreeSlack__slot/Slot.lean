import Submission.Obl.FreeSlack__slot.Basic

/-!
# `FreeSlack.slot`: the slot set

The slot set of a cross cell `p = (k, cst)` (a cell on both chains) is the union of

* the cross flags `(r, σ (crossRow r))` for `r ≠ k`,
* the own flags `(r, σ r ± 1)` on the side of `σ r` away from `cst` (dropped when the
  neighbour column is off the board),
* the two neighbours `(k, cst ± 1)` of `cst` in row `k`.

This file proves that this union is exactly the finset defined by the membership formula of
the frozen statement, and that all its cells are white.
-/

set_option linter.unusedVariables false

namespace Submission.Obl.FreeSlack__slot

open Imo2025P6
open Submission.Lib.FoolingSlots

variable {n : ℕ} [NeZero n]

/-- The membership formula of the slot set, verbatim from the frozen statement. -/
def slotPred (B : Finset (Point n)) (k cst : Fin n) (z : Point n) : Prop :=
  (z.1 ≠ k ∧ ∃ q : Fin n,
      ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨
        (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) ∨
  (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧
      ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨
        (c.val + 1 = z.2.val ∧ cst.val < c.val))) ∨
  (z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val))

/-- The own-flag column of row `r`: the neighbour of `σ r` on the side away from `cst`.
It is only meaningful when `σ r ≠ 0` and `σ r ≠ n - 1`; on the remaining rows (where the
own flag does not exist) the definition falls back to a junk value. -/
noncomputable def ownCell (σ : Fin n → Fin n) (cst r : Fin n) : Fin n :=
  if h : (σ r).val < cst.val then ⟨(σ r).val - 1, by have := (σ r).isLt; omega⟩
  else if h2 : (σ r).val + 1 < n then ⟨(σ r).val + 1, h2⟩
  else 0

lemma ownCell_val_of_lt {σ : Fin n → Fin n} {cst r : Fin n} (h : (σ r).val < cst.val) :
    (ownCell σ cst r).val = (σ r).val - 1 := by
  unfold ownCell
  rw [dif_pos h]

lemma ownCell_val_of_gt {σ : Fin n → Fin n} {cst r : Fin n}
    (h : cst.val < (σ r).val) (hn : (σ r).val ≠ n - 1) :
    (ownCell σ cst r).val = (σ r).val + 1 := by
  unfold ownCell
  rw [dif_neg (by omega), dif_pos (by omega)]

/-- The cross flags: one in every row except the cross row. -/
def crossSet (σ : Fin n → Fin n) (k : Fin n) : Finset (Point n) :=
  crossFlags σ k

/-- The own flags, over the rows whose own flag exists. -/
noncomputable def ownSet (σ : Fin n → Fin n) (k cst : Fin n) : Finset (Point n) :=
  ((Finset.univ.erase k).filter (fun r => (σ r).val ≠ 0 ∧ (σ r).val ≠ n - 1)).image
    (fun r => (r, ownCell σ cst r))

/-- The columns adjacent to `cst`. -/
def adjCols (cst : Fin n) : Finset (Fin n) :=
  Finset.univ.filter (fun c => c.val + 1 = cst.val ∨ cst.val + 1 = c.val)

/-- The two neighbours of the cross cell in its row. -/
def rowKSet (k cst : Fin n) : Finset (Point n) :=
  (adjCols cst).image (fun c => (k, c))

section Slot

variable {S : Setup n} {k cst : Fin n}

lemma sigma_k_eq (hkI : (k, cst) ∈ S.I) : S.sigma k = cst := by
  have hB : (k, cst) ∈ S.B := S.I_subset hkI
  have h := S.mem_B_iff.mp hB
  simpa using h.symm

/-- The cross part of the slot formula: `z` is the cross flag of its own row. -/
lemma crossPart_iff {B : Finset (Point n)} {σ : Fin n → Fin n}
    (hmem : ∀ r, (r, σ r) ∈ B) (hinj : Function.Injective σ)
    (hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    {z : Point n} (hzk : z.1 ≠ k) :
    (∃ q : Fin n,
        ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨
          (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B)
      ↔ z = crossFlag σ k z.1 := by
  have hiff : ∀ w : Point n, w ∈ B ↔ w.2 = σ w.1 := fun w => by
    constructor
    · intro hw
      have h := hinjrow w hw (w.1, σ w.1) (hmem w.1) rfl
      exact congrArg Prod.snd h
    · intro hw
      have h : w = (w.1, σ w.1) := Prod.ext rfl hw
      rw [h]; exact hmem w.1
  constructor
  · rintro ⟨q, ⟨hlt, hq⟩ | ⟨hgt, hq⟩, hqB⟩
    · have hcr : (crossRow k z.1).val = z.1.val + 1 := crossRow_of_lt hlt
      have hqcr : q = crossRow k z.1 := Fin.ext (by omega)
      have hz2 : z.2 = σ (crossRow k z.1) := by
        rw [← hqcr]
        exact (hiff (q, z.2)).mp hqB
      exact Prod.ext rfl hz2
    · have hcr : (crossRow k z.1).val = z.1.val - 1 := crossRow_of_gt hgt
      have hqcr : q = crossRow k z.1 := Fin.ext (by omega)
      have hz2 : z.2 = σ (crossRow k z.1) := by
        rw [← hqcr]
        exact (hiff (q, z.2)).mp hqB
      exact Prod.ext rfl hz2
  · intro hz
    have hz' : z = (z.1, σ (crossRow k z.1)) := hz
    have hz2 : z.2 = σ (crossRow k z.1) := congrArg Prod.snd hz'
    rcases lt_or_gt_of_ne (show z.1.val ≠ k.val from fun h => hzk (Fin.ext h)) with hlt | hgt
    · refine ⟨crossRow k z.1, Or.inl ⟨hlt, by rw [crossRow_of_lt hlt]⟩, ?_⟩
      rw [hz2]
      exact hmem _
    · refine ⟨crossRow k z.1, Or.inr ⟨hgt, by rw [crossRow_of_gt hgt]; omega⟩, ?_⟩
      rw [hz2]
      exact hmem _

/-- The own part of the slot formula: `z` is the own flag of its own row. -/
lemma ownPart_iff {B : Finset (Point n)} {σ : Fin n → Fin n}
    (hmem : ∀ r, (r, σ r) ∈ B) (hinj : Function.Injective σ)
    (hinjrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    (hσk : σ k = cst) {z : Point n} (hzk : z.1 ≠ k) :
    (∃ c : Fin n, (z.1, c) ∈ B ∧
        ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨
          (c.val + 1 = z.2.val ∧ cst.val < c.val)))
      ↔ z ∈ ownSet σ k cst := by
  have hiff : ∀ w : Point n, w ∈ B ↔ w.2 = σ w.1 := fun w => by
    constructor
    · intro hw
      have h := hinjrow w hw (w.1, σ w.1) (hmem w.1) rfl
      exact congrArg Prod.snd h
    · intro hw
      have h : w = (w.1, σ w.1) := Prod.ext rfl hw
      rw [h]; exact hmem w.1
  have hne : (σ z.1).val ≠ cst.val := by
    intro h
    have h1 : σ z.1 = cst := Fin.ext h
    rw [← hσk] at h1
    exact hzk (hinj h1)
  constructor
  · rintro ⟨c, hcB, hc | hc⟩
    · obtain ⟨hc1, hc2⟩ := hc
      have hc' : c = σ z.1 := (hiff (z.1, c)).mp hcB
      rw [hc'] at hc1 hc2
      have hσn : (σ z.1).val < n := (σ z.1).isLt
      have hcstn : cst.val < n := cst.isLt
      have hvalid : (σ z.1).val ≠ 0 ∧ (σ z.1).val ≠ n - 1 := by
        constructor <;> omega
      refine Finset.mem_image.mpr ⟨z.1, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzk, Finset.mem_univ _⟩, hvalid⟩
      · have hv : (ownCell σ cst z.1).val = (σ z.1).val - 1 := ownCell_val_of_lt hc2
        exact Prod.ext rfl (Fin.ext (by rw [hv]; omega))
    · obtain ⟨hc1, hc2⟩ := hc
      have hc' : c = σ z.1 := (hiff (z.1, c)).mp hcB
      rw [hc'] at hc1 hc2
      have hσn : (σ z.1).val < n := (σ z.1).isLt
      have hcstn : cst.val < n := cst.isLt
      have hvalid : (σ z.1).val ≠ 0 ∧ (σ z.1).val ≠ n - 1 := by
        constructor <;> omega
      refine Finset.mem_image.mpr ⟨z.1, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hzk, Finset.mem_univ _⟩, hvalid⟩
      · have hv : (ownCell σ cst z.1).val = (σ z.1).val + 1 :=
          ownCell_val_of_gt hc2 hvalid.2
        exact Prod.ext rfl (Fin.ext (by rw [hv]; omega))
  · intro hz
    obtain ⟨r, hrf, hrz⟩ := Finset.mem_image.mp hz
    obtain ⟨hrerase, hvalid⟩ := Finset.mem_filter.mp hrf
    obtain ⟨hrk, -⟩ := Finset.mem_erase.mp hrerase
    obtain ⟨hr0, hrn⟩ := hvalid
    have hz1 : z.1 = r := (congrArg Prod.fst hrz).symm
    have hz2 : z.2 = ownCell σ cst r := (congrArg Prod.snd hrz).symm
    have hsne : (σ r).val ≠ cst.val := by
      intro h
      have h1 : σ r = cst := Fin.ext h
      rw [← hσk] at h1
      exact hrk (hinj h1)
    have hσeq : σ z.1 = σ r := by rw [hz1]
    refine ⟨σ z.1, hmem z.1, ?_⟩
    rcases lt_or_gt_of_ne hsne with hlt | hgt
    · left
      have hv : (ownCell σ cst r).val = (σ r).val - 1 := ownCell_val_of_lt hlt
      rw [hz2, hv, hσeq]
      exact ⟨by omega, hlt⟩
    · right
      have hv : (ownCell σ cst r).val = (σ r).val + 1 := ownCell_val_of_gt hgt hrn
      rw [hz2, hv, hσeq]
      exact ⟨by omega, hgt⟩

/-- The two descriptions of the slot set agree. -/
lemma slotPred_iff_union (hkI : (k, cst) ∈ S.I) (z : Point n) :
    z ∈ crossSet S.sigma k ∪ ownSet S.sigma k cst ∪ rowKSet k cst ↔
      slotPred S.B k cst z := by
  have hσk : S.sigma k = cst := sigma_k_eq hkI
  constructor
  · intro hz
    rcases Finset.mem_union.mp hz with hz | hz
    · rcases Finset.mem_union.mp hz with hz | hz
      · -- cross flag
        have hz' : z ∈ crossFlags S.sigma k := hz
        obtain ⟨r, hrerase, hrz⟩ := Finset.mem_image.mp hz'
        obtain ⟨hrk, -⟩ := Finset.mem_erase.mp hrerase
        have hz1 : z.1 = r := (congrArg Prod.fst hrz).symm
        have hz2 : z.2 = S.sigma (crossRow k r) := (congrArg Prod.snd hrz).symm
        have hzk : z.1 ≠ k := by rw [hz1]; exact hrk
        refine Or.inl ⟨hzk, ?_⟩
        rcases lt_or_gt_of_ne (show z.1.val ≠ k.val from fun h => hzk (Fin.ext h)) with hlt | hgt
        · refine ⟨crossRow k z.1, Or.inl ⟨hlt, by rw [crossRow_of_lt hlt]⟩, ?_⟩
          have hcr : crossRow k z.1 = crossRow k r := by rw [hz1]
          rw [hz2, hcr]
          exact S.sigma_mem _
        · refine ⟨crossRow k z.1, Or.inr ⟨hgt, by rw [crossRow_of_gt hgt]; omega⟩, ?_⟩
          have hcr : crossRow k z.1 = crossRow k r := by rw [hz1]
          rw [hz2, hcr]
          exact S.sigma_mem _
      · -- own flag
        obtain ⟨r, hrf, hrz⟩ := Finset.mem_image.mp hz
        obtain ⟨hrerase, -⟩ := Finset.mem_filter.mp hrf
        obtain ⟨hrk, -⟩ := Finset.mem_erase.mp hrerase
        have hzk : z.1 ≠ k := by rw [(congrArg Prod.fst hrz).symm]; exact hrk
        exact Or.inr (Or.inl ⟨hzk,
          (ownPart_iff S.sigma_mem S.sigma_injective S.hinjrow hσk hzk).mpr hz⟩)
    · -- row k cells
      simp only [rowKSet, adjCols, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and] at hz
      obtain ⟨c, hc, hcz⟩ := hz
      have hz1 : z.1 = k := (congrArg Prod.fst hcz).symm
      have hz2 : z.2 = c := (congrArg Prod.snd hcz).symm
      exact Or.inr (Or.inr ⟨hz1, by rw [hz2]; exact hc⟩)
  · intro hz
    rcases hz with ⟨hzk, q, hq, hqB⟩ | ⟨hzk, c, hcB, hc⟩ | ⟨hzk, hc⟩
    · have hz' : z = crossFlag S.sigma k z.1 :=
        (crossPart_iff S.sigma_mem S.sigma_injective S.hinjrow hzk).mp ⟨q, hq, hqB⟩
      have hmem : z ∈ crossSet S.sigma k := by
        show z ∈ crossFlags S.sigma k
        exact Finset.mem_image.mpr
          ⟨z.1, Finset.mem_erase.mpr ⟨hzk, Finset.mem_univ _⟩, hz'.symm⟩
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem)
    · have hmem : z ∈ ownSet S.sigma k cst := by
        rw [← ownPart_iff S.sigma_mem S.sigma_injective S.hinjrow hσk hzk]
        exact ⟨c, hcB, hc⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hmem)
    · have hmem : z ∈ rowKSet k cst := by
        simp only [rowKSet, adjCols, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
          true_and]
        refine ⟨z.2, ?_, ?_⟩
        · exact hc
        · exact Prod.ext hzk.symm rfl
      exact Finset.mem_union_right _ hmem

/-- Every slot cell of the cross cell `(k, cst)` is white. -/
lemma slotPred_not_mem_B (hkB : (k, cst) ∈ S.B) {z : Point n}
    (hz : slotPred S.B k cst z) : z ∉ S.B := by
  intro hzB
  have hz2 : z.2 = S.sigma z.1 := S.mem_B_iff.mp hzB
  rcases hz with ⟨hzk, q, hq, hqB⟩ | ⟨hzk, c, hcB, hc⟩ | ⟨hzk, hc⟩
  · have hq2 : z.2 = S.sigma q := S.mem_B_iff.mp hqB
    have hqeq : q = z.1 := S.sigma_injective (by rw [← hq2, hz2])
    rcases hq with ⟨hlt, hqv⟩ | ⟨hgt, hqv⟩
    · exact absurd hqeq (by intro h; rw [h] at hqv; omega)
    · exact absurd hqeq (by intro h; rw [h] at hqv; omega)
  · have hc2 : c = S.sigma z.1 := S.mem_B_iff.mp hcB
    have hceq : c = z.2 := by rw [hc2, hz2]
    rcases hc with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [hceq] at h1 <;> omega
  · have hzeq : z = (k, cst) := by
      refine S.hinjrow z hzB (k, cst) hkB ?_
      rw [hzk]
    have hcst : z.2 = cst := by rw [hzeq]
    rw [hcst] at hc
    omega

end Slot

end Submission.Obl.FreeSlack__slot
