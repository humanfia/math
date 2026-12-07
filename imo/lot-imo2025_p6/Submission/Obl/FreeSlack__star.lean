import Mathlib
import ChallengeDeps
import Submission.Obl.FreeSlack__classify
import Submission.Obl.FreeSlack__star.Basic
import Submission.Obl.FreeSlack__star.Separations
import Submission.Obl.FreeSlack__star.Exclusion
set_option linter.unusedVariables false

/-!
# `Submission.FreeSlack.star`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FreeSlack__star`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FreeSlack__star/`
belong to this obligation.
-/

open Imo2025P6 Submission.Obl.FreeSlack__star in
theorem Submission.FreeSlack.star : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)), B.card = n → (∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) → (∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ B) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ B) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → ∀ (x : Imo2025P6.Point n), x ∈ B → (∀ i : Fin L, (row i, col i) ≠ x) → (∀ i : Fin D, (row2 i, col2 i) ≠ x) → ∀ (k : Fin n) (cst : Fin n), (k, cst) ∈ B ∧ (k, cst) ∈ (Finset.univ : Finset (Fin L)).image (fun i => (row i, col i)) ∧ (k, cst) ∈ (Finset.univ : Finset (Fin D)).image (fun i => (row2 i, col2 i)) → ∃ w : Imo2025P6.Point n, ∀ z : Imo2025P6.Point n, ∀ z' : Imo2025P6.Point n, ((z.1 ≠ k ∧ ∃ q : Fin n, ((z.1.val < k.val ∧ q.val = z.1.val + 1) ∨ (k.val < z.1.val ∧ q.val + 1 = z.1.val)) ∧ (q, z.2) ∈ B) ∨ (z.1 ≠ k ∧ ∃ c : Fin n, (z.1, c) ∈ B ∧ ((z.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z.2.val ∧ cst.val < c.val))) ∨ (z.1 = k ∧ (z.2.val + 1 = cst.val ∨ cst.val + 1 = z.2.val))) → ((z'.1 ≠ k ∧ ∃ q : Fin n, ((z'.1.val < k.val ∧ q.val = z'.1.val + 1) ∨ (k.val < z'.1.val ∧ q.val + 1 = z'.1.val)) ∧ (q, z'.2) ∈ B) ∨ (z'.1 ≠ k ∧ ∃ c : Fin n, (z'.1, c) ∈ B ∧ ((z'.2.val + 1 = c.val ∧ c.val < cst.val) ∨ (c.val + 1 = z'.2.val ∧ cst.val < c.val))) ∨ (z'.1 = k ∧ (z'.2.val + 1 = cst.val ∨ cst.val + 1 = z'.2.val))) → z ≠ z' → ¬ (∃ b ∈ B, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → (z = w ∨ z' = w) := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmemI hrowI hcolI hmemJ hrowJ hcolJ hLmax hDmax hLD x hxB hxI hxJ k cst hk
  classical
  obtain ⟨hkB, hkI, hkJ⟩ := hk
  -- ## the black-column map and the two special rows
  obtain ⟨σ, hσmem, hσinj⟩ := exists_sigma hcard hrowB hcolB
  have hx_ne_k : x.1 ≠ k := by
    intro h
    have hx_eq : x = (k, cst) := hrowB x hxB (k, cst) hkB (by rw [h])
    obtain ⟨ik, hik⟩ := mem_chainSet.mp hkI
    exact hxI ik (by rw [hik]; exact hx_eq.symm)
  have hx_ne_cst : x.2 ≠ cst := by
    intro h
    have hx_eq : x = (k, cst) := hcolB x hxB (k, cst) hkB (by rw [h])
    obtain ⟨ik, hik⟩ := mem_chainSet.mp hkI
    exact hxI ik (by rw [hik]; exact hx_eq.symm)
  -- ## the classification of conflicts
  have hclass :=
    Submission.FreeSlack.classify n h2 B hcard hrowB hcolB L D row col row2 col2
      hmemI hrowI hcolI hmemJ hrowJ hcolJ hLmax hDmax hLD x hxB hxI hxJ k cst
      ⟨hkB, hkI, hkJ⟩
  -- ## phrase the goal with the slot and separation predicates
  change ∃ w : Point n,
    ∀ z z', Slot B k cst z → Slot B k cst z' → z ≠ z' → ¬ Sep B z z' → (z = w ∨ z' = w)
  -- ## a coincidence kills every conflict
  by_cases hco : ∃ w : Point n, CrossSlot B k w ∧ OwnSlot B k cst w
  · refine ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, ?_⟩
    intro z z' hz hz' hne hns
    exact absurd (hclass.2 hco z z' hz hz' hne) hns
  · -- ## no coincidence
    by_cases hP : ∃ p : Point n, OwnAtX B k cst x p
    · obtain ⟨p0, hp0⟩ := hP
      by_cases hQ : ∃ q : Point n, CrossFromX B k x q
      · -- both exceptional cells exist: all conflicts contain one of them
        obtain ⟨q0, hq0⟩ := hQ
        have key : (∀ z z', Slot B k cst z → Slot B k cst z' → z ≠ z' → ¬ Sep B z z' →
              z = p0 ∨ z' = p0) ∨
            (∀ z z', Slot B k cst z → Slot B k cst z' → z ≠ z' → ¬ Sep B z z' →
              z = q0 ∨ z' = q0) := by
          by_cases hAall : ∀ z z', Slot B k cst z → Slot B k cst z' → z ≠ z' →
              ¬ Sep B z z' → z = p0 ∨ z' = p0
          · exact Or.inl hAall
          · right
            intro z z' hz hz' hne hns
            by_contra hq
            have hzq : z ≠ q0 := fun h => hq (Or.inl h)
            have hz'q : z' ≠ q0 := fun h => hq (Or.inr h)
            -- a conflict not containing `p0`
            have hAex : ∃ a b : Point n, Slot B k cst a ∧ Slot B k cst b ∧ a ≠ b ∧
                ¬ Sep B a b ∧ a ≠ p0 ∧ b ≠ p0 := by
              by_contra hcon
              apply hAall
              intro a b ha hb hab hnsab
              by_contra hcon2
              exact hcon ⟨a, b, ha, hb, hab, hnsab,
                fun h1 => hcon2 (Or.inl h1), fun h1 => hcon2 (Or.inr h1)⟩
            obtain ⟨a, b, ha, hb, hab, hnsab, hap, hbp⟩ := hAex
            -- that conflict contains `q0`
            have hQab : a = q0 ∨ b = q0 := by
              rcases hclass.1 a b ha hb hab with hsep | hexc
              · exact absurd hsep hnsab
              · rcases hexc with (⟨hpa | hqa⟩ | ⟨hpb | hqb⟩)
                · exact absurd (OwnAtX_unique hσmem hrowB hp0 hpa).symm hap
                · exact Or.inl (CrossFromX_unique hσmem hrowB hx_ne_k hqa hq0)
                · exact absurd (OwnAtX_unique hσmem hrowB hp0 hpb).symm hbp
                · exact Or.inr (CrossFromX_unique hσmem hrowB hx_ne_k hqb hq0)
            -- the current conflict contains `p0`
            have hPa : z = p0 ∨ z' = p0 := by
              rcases hclass.1 z z' hz hz' hne with hsep | hexc
              · exact absurd hsep hns
              · rcases hexc with (⟨hp1 | hq1⟩ | ⟨hp2 | hq2⟩)
                · exact Or.inl (OwnAtX_unique hσmem hrowB hp1 hp0)
                · exact absurd (CrossFromX_unique hσmem hrowB hx_ne_k hq1 hq0) hzq
                · exact Or.inr (OwnAtX_unique hσmem hrowB hp2 hp0)
                · exact absurd (CrossFromX_unique hσmem hrowB hx_ne_k hq2 hq0) hz'q
            -- orient the genuine type A conflict
            obtain ⟨u, hu_slot, hnsA, hu_ne_p0, hu_ne_q0⟩ :
                ∃ u : Point n, Slot B k cst u ∧ ¬ Sep B p0 u ∧ u ≠ p0 ∧ u ≠ q0 := by
              rcases hPa with hzp | hz'p
              · exact ⟨z', hz', by simpa [hzp] using hns,
                  fun h => hne (by rw [hzp, h]), hz'q⟩
              · refine ⟨z, hz, ?_, ?_, hzq⟩
                · intro h
                  exact hns (by rw [hz'p]; exact sep_comm h)
                · intro h
                  exact hne (by rw [h, hz'p])
            -- orient the genuine type B conflict
            obtain ⟨v, hv_slot, hnsB, hv_ne_q0, hv_ne_p0⟩ :
                ∃ v : Point n, Slot B k cst v ∧ ¬ Sep B q0 v ∧ v ≠ q0 ∧ v ≠ p0 := by
              rcases hQab with ha | hb
              · refine ⟨b, hb, ?_, ?_, hbp⟩
                · simpa [ha] using hnsab
                · intro h
                  exact hab (by rw [ha, ← h])
              · refine ⟨a, ha, ?_, ?_, hap⟩
                · intro h
                  exact hnsab (by rw [hb]; exact sep_comm h)
                · intro h
                  exact hab (by rw [h, hb])
            exact no_two_types hσmem hσinj hrowB hrowI hcolI hrowJ hcolJ hcard hLD
              hmemI hmemJ hxB hxI hxJ hkB hkI hkJ hx_ne_k hx_ne_cst hp0 hq0 hu_slot hv_slot
              hnsA hu_ne_p0 hu_ne_q0 hnsB hv_ne_q0 hv_ne_p0
        rcases key with hall | hall
        · exact ⟨p0, hall⟩
        · exact ⟨q0, hall⟩
      · -- only the first exceptional cell exists
        refine ⟨p0, ?_⟩
        intro z z' hz hz' hne hns
        rcases hclass.1 z z' hz hz' hne with hsep | hexc
        · exact absurd hsep hns
        · rcases hexc with (⟨hp | hq⟩ | ⟨hp | hq⟩)
          · exact Or.inl (OwnAtX_unique hσmem hrowB hp hp0)
          · exact absurd ⟨z, hq⟩ hQ
          · exact Or.inr (OwnAtX_unique hσmem hrowB hp hp0)
          · exact absurd ⟨z', hq⟩ hQ
    · -- no first exceptional cell
      by_cases hQ : ∃ q : Point n, CrossFromX B k x q
      · obtain ⟨q0, hq0⟩ := hQ
        refine ⟨q0, ?_⟩
        intro z z' hz hz' hne hns
        rcases hclass.1 z z' hz hz' hne with hsep | hexc
        · exact absurd hsep hns
        · rcases hexc with (⟨hp | hq⟩ | ⟨hp | hq⟩)
          · exact absurd ⟨z, hp⟩ hP
          · exact Or.inl (CrossFromX_unique hσmem hrowB hx_ne_k hq hq0)
          · exact absurd ⟨z', hp⟩ hP
          · exact Or.inr (CrossFromX_unique hσmem hrowB hx_ne_k hq hq0)
      · -- no conflict at all
        refine ⟨⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩, ?_⟩
        intro z z' hz hz' hne hns
        rcases hclass.1 z z' hz hz' hne with hsep | hexc
        · exact absurd hsep hns
        · rcases hexc with (⟨hp | hq⟩ | ⟨hp | hq⟩)
          · exact absurd ⟨z, hp⟩ hP
          · exact absurd ⟨z, hq⟩ hQ
          · exact absurd ⟨z', hp⟩ hP
          · exact absurd ⟨z', hq⟩ hQ
