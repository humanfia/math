import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.chain_compress_cells`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.chain_compress_cells`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/chain_compress_cells/`
belong to this obligation.
-/

namespace Submission.Obl.chain_compress_cells

/-- `delMap r i` is `i` if `i < r` and `i - 1` otherwise: the order-preserving map
`Fin n → Fin (n - 1)` that deletes `r` from the order. It is strictly monotone (hence
injective) on the complement of `r`. -/
def delMap {n : ℕ} (hn : 2 ≤ n) (r : Fin n) (i : Fin n) : Fin (n - 1) :=
  if h : i.val < r.val then ⟨i.val, by omega⟩ else ⟨i.val - 1, by omega⟩

lemma delMap_val_of_lt {n : ℕ} (hn : 2 ≤ n) {r i : Fin n} (h : i.val < r.val) :
    (delMap hn r i).val = i.val := by
  simp [delMap, h]

lemma delMap_val_of_not_lt {n : ℕ} (hn : 2 ≤ n) {r i : Fin n} (h : ¬ i.val < r.val) :
    (delMap hn r i).val = i.val - 1 := by
  simp [delMap, h]

/-- `delMap r` is strictly order-preserving on the complement of `r`. -/
lemma delMap_lt_iff {n : ℕ} (hn : 2 ≤ n) {r i i' : Fin n} (hi : i ≠ r) (hi' : i' ≠ r) :
    delMap hn r i < delMap hn r i' ↔ i < i' := by
  have hri : i.val ≠ r.val := fun h => hi (Fin.ext h)
  have hri' : i'.val ≠ r.val := fun h => hi' (Fin.ext h)
  simp only [Fin.lt_def]
  by_cases h : i.val < r.val
  · rw [delMap_val_of_lt hn h]
    by_cases h' : i'.val < r.val
    · rw [delMap_val_of_lt hn h']
    · rw [delMap_val_of_not_lt hn h']
      omega
  · rw [delMap_val_of_not_lt hn h]
    by_cases h' : i'.val < r.val
    · rw [delMap_val_of_lt hn h']
      omega
    · rw [delMap_val_of_not_lt hn h']
      have hi1 : 1 ≤ i.val := by omega
      have hi'1 : 1 ≤ i'.val := by omega
      constructor
      · intro hlt
        have := Nat.add_lt_add_right hlt 1
        rwa [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hi'1] at this
      · intro hlt
        have h'' : i.val - 1 + 1 < i'.val - 1 + 1 := by
          rw [Nat.sub_add_cancel hi1, Nat.sub_add_cancel hi'1]
          exact hlt
        omega

/-- `delMap r` is injective on the complement of `r`. -/
lemma delMap_injOn {n : ℕ} (hn : 2 ≤ n) {r i i' : Fin n} (hi : i ≠ r) (hi' : i' ≠ r)
    (h : delMap hn r i = delMap hn r i') : i = i' := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := (delMap_lt_iff hn hi hi').mpr hlt
    rw [h] at this
    exact lt_irrefl _ this
  · have := (delMap_lt_iff hn hi' hi).mpr hgt
    rw [h] at this
    exact lt_irrefl _ this

end Submission.Obl.chain_compress_cells

theorem Submission.chain_compress_cells : ∀ (n : ℕ) [NeZero n] [NeZero (n - 1)], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)), B.card = n → (∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B → p.1.val = q.1.val → p = q) → (∀ (p : Imo2025P6.Point n), p ∈ B → ∀ (q : Imo2025P6.Point n), q ∈ B → p.2.val = q.2.val → p = q) → ∀ (r c : Fin n), (r, c) ∈ B → ∃ (B' : Finset (Imo2025P6.Point (n - 1))) (rho : Fin n → Fin (n - 1)) (gam : Fin n → Fin (n - 1)), B'.card = n - 1 ∧ (∀ (p : Imo2025P6.Point (n - 1)), p ∈ B' → ∀ (q : Imo2025P6.Point (n - 1)), q ∈ B' → p.1.val = q.1.val → p = q) ∧ (∀ (p : Imo2025P6.Point (n - 1)), p ∈ B' → ∀ (q : Imo2025P6.Point (n - 1)), q ∈ B' → p.2.val = q.2.val → p = q) ∧ (∀ (i i' : Fin n), i ≠ r → i' ≠ r → (rho i < rho i' ↔ i < i')) ∧ (∀ (j j' : Fin n), j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j')) ∧ (∀ (i j : Fin n), i ≠ r → j ≠ c → ((i, j) ∈ B ↔ (rho i, gam j) ∈ B')) := by
  intro n _ _ hn B hB hrow hcol r c hrc
  -- every other cell of `B` avoids the row `r` and the column `c`
  have hne : ∀ p ∈ B.erase (r, c), p.1 ≠ r ∧ p.2 ≠ c := by
    intro p hp
    obtain ⟨hpne, hpB⟩ := Finset.mem_erase.mp hp
    constructor
    · intro h1
      exact hpne (hrow p hpB (r, c) hrc (by rw [h1]))
    · intro h2
      exact hpne (hcol p hpB (r, c) hrc (by rw [h2]))
  let rho : Fin n → Fin (n - 1) := fun i => Submission.Obl.chain_compress_cells.delMap hn r i
  let gam : Fin n → Fin (n - 1) := fun j => Submission.Obl.chain_compress_cells.delMap hn c j
  let B' : Finset (Imo2025P6.Point (n - 1)) :=
    (B.erase (r, c)).image (fun p => (rho p.1, gam p.2))
  have hinj : Set.InjOn (fun p : Imo2025P6.Point n => (rho p.1, gam p.2))
      ↑(B.erase (r, c)) := by
    intro p hp q hq heq
    simp only [Prod.mk.injEq] at heq
    obtain ⟨h1, h2⟩ := heq
    obtain ⟨hp1, hp2⟩ := hne p hp
    obtain ⟨hq1, hq2⟩ := hne q hq
    exact Prod.ext
      (Submission.Obl.chain_compress_cells.delMap_injOn hn hp1 hq1 h1)
      (Submission.Obl.chain_compress_cells.delMap_injOn hn hp2 hq2 h2)
  have hrho_inj : ∀ i i' : Fin n, i ≠ r → i' ≠ r → rho i = rho i' → i = i' :=
    fun i i' hi hi' h => Submission.Obl.chain_compress_cells.delMap_injOn hn hi hi' h
  have hgam_inj : ∀ j j' : Fin n, j ≠ c → j' ≠ c → gam j = gam j' → j = j' :=
    fun j j' hj hj' h => Submission.Obl.chain_compress_cells.delMap_injOn hn hj hj' h
  refine ⟨B', rho, gam, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc B'.card = ((B.erase (r, c)).image (fun p => (rho p.1, gam p.2))).card := rfl
      _ = (B.erase (r, c)).card := Finset.card_image_of_injOn hinj
      _ = B.card - 1 := Finset.card_erase_of_mem hrc
      _ = n - 1 := by rw [hB]
  · intro p hp q hq heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, hbq⟩ := Finset.mem_image.mp hq
    rw [← hbq] at heq
    have hab : a.1 = b.1 :=
      hrho_inj a.1 b.1 (hne a ha).1 (hne b hb).1 (Fin.ext heq)
    have hab' : a = b := hrow a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 (by rw [hab])
    rw [hab']
    exact hbq
  · intro p hp q hq heq
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨b, hb, hbq⟩ := Finset.mem_image.mp hq
    rw [← hbq] at heq
    have hab : a.2 = b.2 :=
      hgam_inj a.2 b.2 (hne a ha).2 (hne b hb).2 (Fin.ext heq)
    have hab' : a = b := hcol a (Finset.mem_erase.mp ha).2 b (Finset.mem_erase.mp hb).2 (by rw [hab])
    rw [hab']
    exact hbq
  · intro i i' hi hi'
    exact Submission.Obl.chain_compress_cells.delMap_lt_iff hn hi hi'
  · intro j j' hj hj'
    exact Submission.Obl.chain_compress_cells.delMap_lt_iff hn hj hj'
  · intro i j hi hj
    constructor
    · intro hij
      refine Finset.mem_image.mpr ⟨(i, j), Finset.mem_erase.mpr ⟨?_, hij⟩, rfl⟩
      intro hEq
      exact hi (congrArg Prod.fst hEq)
    · intro hij
      obtain ⟨p, hp, hpeq⟩ := Finset.mem_image.mp hij
      obtain ⟨hp1, hp2⟩ := hne p hp
      have hpB : p ∈ B := (Finset.mem_erase.mp hp).2
      have h1 : p.1 = i :=
        Submission.Obl.chain_compress_cells.delMap_injOn hn hp1 hi (congrArg Prod.fst hpeq)
      have h2 : p.2 = j :=
        Submission.Obl.chain_compress_cells.delMap_injOn hn hp2 hj (congrArg Prod.snd hpeq)
      have hpi : p = (i, j) := Prod.ext h1 h2
      rwa [hpi] at hpB
