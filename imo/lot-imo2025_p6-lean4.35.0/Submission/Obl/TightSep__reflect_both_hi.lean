import Mathlib
import ChallengeDeps
import Submission.Obl.reflect_config
set_option linter.unusedVariables false

/-!
# `Submission.TightSep.reflect_both_hi`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.TightSep__reflect_both_hi`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/TightSep__reflect_both_hi/`
belong to this obligation.
-/

namespace Submission.Obl.TightSep__reflect_both_hi

open Imo2025P6
open Submission.Obl.reflect_config

variable {n : ℕ} [NeZero n]

/-! ### Transport of unique existence along the reflection -/

/-- The reflection of `Fin n` on columns turns unique existence over `S` into unique
existence over the reflected set `S.image reflectPoint`. -/
theorem existsUnique_image_reflectPoint_iff {S : Finset (Point n)} (Q : Point n → Prop) :
    (∃! w ∈ S.image reflectPoint, Q w) ↔ ∃! z ∈ S, Q (reflectPoint z) := by
  constructor
  · rintro ⟨w, ⟨hwS, hQw⟩, huniq⟩
    obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hwS
    refine ⟨z, ⟨hzS, hQw⟩, ?_⟩
    rintro y ⟨hyS, hQy⟩
    exact reflectPoint_injective
      (huniq (reflectPoint y) ⟨Finset.mem_image.mpr ⟨y, hyS, rfl⟩, hQy⟩)
  · rintro ⟨z, ⟨hzS, hQz⟩, huniq⟩
    exact ⟨reflectPoint z, ⟨Finset.mem_image.mpr ⟨z, hzS, rfl⟩, hQz⟩, by
      rintro w ⟨hwS, hQw⟩
      obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp hwS
      rw [huniq y ⟨hyS, hQw⟩]⟩

/-! ### Transport of the board hypotheses -/

theorem card_image_reflectPoint {B : Finset (Point n)} (h : B.card = n) :
    (B.image reflectPoint).card = n := by
  rw [Finset.card_image_of_injective _ (reflectPoint_injective (n := n))]
  exact h

theorem row_injective_image {B : Finset (Point n)}
    (h : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) :
    ∀ p ∈ B.image reflectPoint, ∀ q ∈ B.image reflectPoint, p.1.val = q.1.val → p = q := by
  intro p hp q hq hpq
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  rw [h p0 hp0 q0 hq0 (by exact hpq)]

theorem col_injective_image {B : Finset (Point n)}
    (h : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) :
    ∀ p ∈ B.image reflectPoint, ∀ q ∈ B.image reflectPoint, p.2.val = q.2.val → p = q := by
  intro p hp q hq hpq
  obtain ⟨p0, hp0, rfl⟩ := Finset.mem_image.mp hp
  obtain ⟨q0, hq0, rfl⟩ := Finset.mem_image.mp hq
  have h2 : p0.2 = q0.2 := Fin.rev_injective (Fin.ext hpq)
  rw [h p0 hp0 q0 hq0 (by rw [h2])]

theorem card_image_reflectPoint_S {S : Finset (Point n)} (h : S.card = 2 * n - 2) :
    (S.image reflectPoint).card = 2 * n - 2 := by
  rw [Finset.card_image_of_injective _ (reflectPoint_injective (n := n))]
  exact h

theorem disjoint_image {B S : Finset (Point n)} (h : ∀ z ∈ S, z ∉ B) :
    ∀ w ∈ S.image reflectPoint, w ∉ B.image reflectPoint := by
  intro w hw hwB
  obtain ⟨z, hzS, rfl⟩ := Finset.mem_image.mp hw
  have hzB : z ∈ B := by
    have h' := (mem_image_reflectPoint (B := B) (p := reflectPoint z)).mp hwB
    rwa [reflectPoint_involutive] at h'
  exact h z hzS hzB

/-! ### Transport of the maximality of the chains -/

/-- An increasing chain of the reflected board reflects to a decreasing chain of the
original board, so the maximal increasing length of the reflected board is at most the
maximal decreasing length `D` of the original one. -/
theorem le_of_incChain_image {B : Finset (Point n)} {D : ℕ}
    (hmaxD : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i, (row' i, col' i) ∈ B) →
      (∀ i j, i < j → row' i < row' j) →
      (∀ i j, i < j → col' j < col' i) → D' ≤ D) :
    ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i, (row' i, col' i) ∈ B.image reflectPoint) →
      (∀ i j, i < j → row' i < row' j) →
      (∀ i j, i < j → col' i < col' j) → L' ≤ D := by
  intro L' row' col' hmem hrow hcol
  exact hmaxD L' row' (fun i => Fin.rev (col' i))
    (fun i => (mem_image_reflectPoint (B := B)).mp (hmem i))
    hrow
    (fun i j hij => Fin.rev_lt_rev.mpr (hcol i j hij))

/-- A decreasing chain of the reflected board reflects to an increasing chain of the
original board, so the maximal decreasing length of the reflected board is at most the
maximal increasing length `L` of the original one. -/
theorem le_of_decChain_image {B : Finset (Point n)} {L : ℕ}
    (hmaxL : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i, (row' i, col' i) ∈ B) →
      (∀ i j, i < j → row' i < row' j) →
      (∀ i j, i < j → col' i < col' j) → L' ≤ L) :
    ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i, (row' i, col' i) ∈ B.image reflectPoint) →
      (∀ i j, i < j → row' i < row' j) →
      (∀ i j, i < j → col' j < col' i) → D' ≤ L := by
  intro D' row' col' hmem hrow hcol
  exact hmaxL D' row' (fun i => Fin.rev (col' i))
    (fun i => (mem_image_reflectPoint (B := B)).mp (hmem i))
    hrow
    (fun i j hij => Fin.rev_lt_rev.mpr (hcol i j hij))

/-! ### Transport of the four slot conditions -/

/-- The left-cell condition on the reflected board, from the right-cell condition on the
original board at the reflected black cell. -/
theorem slot_left_image {B S : Finset (Point n)}
    (h2 : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B → c.val < n - 1 →
      ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) :
    ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B.image reflectPoint → 0 < c.val →
      ∃! w ∈ S.image reflectPoint, w.1 = r ∧ w.2.val < c.val := by
  intro r c hrc hc
  have hrcB : (r, Fin.rev c) ∈ B := by
    have h' := (mem_image_reflectPoint (B := B) (p := (r, c))).mp hrc
    simpa [reflectPoint] using h'
  have hrevc : (Fin.rev c).val < n - 1 := by
    rw [Fin.val_rev]
    have h := c.isLt
    omega
  rw [existsUnique_image_reflectPoint_iff]
  refine (existsUnique_congr ?_).mp (h2 r (Fin.rev c) hrcB hrevc)
  intro z
  constructor
  · rintro ⟨hzS, hz1, hz2⟩
    refine ⟨hzS, ?_, ?_⟩
    · rw [reflectPoint_fst]; exact hz1
    · rw [reflectPoint_snd]
      exact Fin.lt_def.mp (Fin.rev_lt_iff.mp (Fin.lt_def.mpr hz2))
  · rintro ⟨hzS, hz1, hz2⟩
    refine ⟨hzS, ?_, ?_⟩
    · rw [reflectPoint_fst] at hz1; exact hz1
    · exact Fin.lt_def.mp (Fin.rev_lt_iff.mpr (Fin.lt_def.mpr hz2))

/-- The right-cell condition on the reflected board, from the left-cell condition on the
original board at the reflected black cell. -/
theorem slot_right_image {B S : Finset (Point n)}
    (h1 : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B → 0 < c.val →
      ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) :
    ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B.image reflectPoint → c.val < n - 1 →
      ∃! w ∈ S.image reflectPoint, w.1 = r ∧ c.val < w.2.val := by
  intro r c hrc hc
  have hrcB : (r, Fin.rev c) ∈ B := by
    have h' := (mem_image_reflectPoint (B := B) (p := (r, c))).mp hrc
    simpa [reflectPoint] using h'
  have hrevc : 0 < (Fin.rev c).val := by
    rw [Fin.val_rev]
    have h := c.isLt
    omega
  rw [existsUnique_image_reflectPoint_iff]
  refine (existsUnique_congr ?_).mp (h1 r (Fin.rev c) hrcB hrevc)
  intro z
  constructor
  · rintro ⟨hzS, hz1, hz2⟩
    refine ⟨hzS, ?_, ?_⟩
    · rw [reflectPoint_fst]; exact hz1
    · rw [reflectPoint_snd]
      exact Fin.lt_def.mp (Fin.lt_rev_iff.mp (Fin.lt_def.mpr hz2))
  · rintro ⟨hzS, hz1, hz2⟩
    refine ⟨hzS, ?_, ?_⟩
    · rw [reflectPoint_fst] at hz1; exact hz1
    · exact Fin.lt_def.mp (Fin.lt_rev_iff.mpr (Fin.lt_def.mpr hz2))

/-- The above-cell condition on the reflected board, from the above-cell condition on the
original board at the reflected black cell. -/
theorem slot_above_image {B S : Finset (Point n)}
    (h3 : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B → 0 < r.val →
      ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) :
    ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B.image reflectPoint → 0 < r.val →
      ∃! w ∈ S.image reflectPoint, w.2 = c ∧ w.1.val < r.val := by
  intro r c hrc hr
  have hrcB : (r, Fin.rev c) ∈ B := by
    have h' := (mem_image_reflectPoint (B := B) (p := (r, c))).mp hrc
    simpa [reflectPoint] using h'
  rw [existsUnique_image_reflectPoint_iff]
  refine (existsUnique_congr ?_).mp (h3 r (Fin.rev c) hrcB hr)
  intro z
  constructor
  · rintro ⟨hzS, hz2, hz1⟩
    refine ⟨hzS, ?_, ?_⟩
    · rw [reflectPoint_snd, hz2, Fin.rev_involutive]
    · rw [reflectPoint_fst]; exact hz1
  · rintro ⟨hzS, hz2, hz1⟩
    refine ⟨hzS, ?_, ?_⟩
    · rw [reflectPoint_snd] at hz2
      rw [← hz2, Fin.rev_involutive]
    · rw [reflectPoint_fst] at hz1; exact hz1

/-- The below-cell condition on the reflected board, from the below-cell condition on the
original board at the reflected black cell. -/
theorem slot_below_image {B S : Finset (Point n)}
    (h4 : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B → r.val < n - 1 →
      ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) :
    ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B.image reflectPoint → r.val < n - 1 →
      ∃! w ∈ S.image reflectPoint, w.2 = c ∧ r.val < w.1.val := by
  intro r c hrc hr
  have hrcB : (r, Fin.rev c) ∈ B := by
    have h' := (mem_image_reflectPoint (B := B) (p := (r, c))).mp hrc
    simpa [reflectPoint] using h'
  rw [existsUnique_image_reflectPoint_iff]
  refine (existsUnique_congr ?_).mp (h4 r (Fin.rev c) hrcB hr)
  intro z
  constructor
  · rintro ⟨hzS, hz2, hz1⟩
    refine ⟨hzS, ?_, ?_⟩
    · rw [reflectPoint_snd, hz2, Fin.rev_involutive]
    · rw [reflectPoint_fst]; exact hz1
  · rintro ⟨hzS, hz2, hz1⟩
    refine ⟨hzS, ?_, ?_⟩
    · rw [reflectPoint_snd] at hz2
      rw [← hz2, Fin.rev_involutive]
    · rw [reflectPoint_fst] at hz1; exact hz1

end Submission.Obl.TightSep__reflect_both_hi

open Imo2025P6 Submission.Obl.reflect_config
open Submission.Obl.TightSep__reflect_both_hi

theorem Submission.TightSep.reflect_both_hi : ∀ (n : ℕ) [NeZero n], 2 ≤ n → (∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → max z.2.val z'.2.val < brow.2.val → max z.2.val z'.2.val < brow2.2.val → ((∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val) ∨ (∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val))) → (∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → brow.2.val < min z.2.val z'.2.val → brow2.2.val < min z.2.val z'.2.val → ((∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val) ∨ (∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val))) := by
  intro n inst hn H
  intro all_black hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    z hzS z' hz'S hne hlt hcolne brow hbrowM hbrow1 brow2 hbrow2M hbrow21 hs1 hs2
  classical
  -- the reflected board and the reflected set of white cells
  let B' : Finset (Point n) := all_black.image reflectPoint
  let Sr : Finset (Point n) := S.image reflectPoint
  have hcard' : B'.card = n := card_image_reflectPoint hcard
  have hrowB' : ∀ p ∈ B', ∀ q ∈ B', p.1.val = q.1.val → p = q :=
    row_injective_image (B := all_black) hrowB
  have hcolB' : ∀ p ∈ B', ∀ q ∈ B', p.2.val = q.2.val → p = q :=
    col_injective_image (B := all_black) hcolB
  -- the chains, swapped and reflected
  have hmemInc : ∀ i : Fin D, (row2 i, Fin.rev (col2 i)) ∈ B' :=
    fun i => Finset.mem_image.mpr ⟨(row2 i, col2 i), hmem2 i, rfl⟩
  have hrowInc : ∀ i j : Fin D, i < j → row2 i < row2 j := hrow2
  have hcolInc : ∀ i j : Fin D, i < j → Fin.rev (col2 i) < Fin.rev (col2 j) :=
    fun i j hij => Fin.rev_lt_rev.mpr (hcol2 i j hij)
  have hmemDec : ∀ i : Fin L, (row i, Fin.rev (col i)) ∈ B' :=
    fun i => Finset.mem_image.mpr ⟨(row i, col i), hmem i, rfl⟩
  have hrowDec : ∀ i j : Fin L, i < j → row i < row j := hrowI
  have hcolDec : ∀ i j : Fin L, i < j → Fin.rev (col j) < Fin.rev (col i) :=
    fun i j hij => Fin.rev_lt_rev.mpr (hcolI i j hij)
  have hmaxInc : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i, (row' i, col' i) ∈ B') →
      (∀ i j, i < j → row' i < row' j) →
      (∀ i j, i < j → col' i < col' j) → L' ≤ D :=
    le_of_incChain_image (B := all_black) (D := D) hmaxD
  have hmaxDec : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i, (row' i, col' i) ∈ B') →
      (∀ i j, i < j → row' i < row' j) →
      (∀ i j, i < j → col' j < col' i) → D' ≤ L :=
    le_of_decChain_image (B := all_black) (L := L) hmaxL
  have hsum : D + L = n + 1 := by omega
  -- the reflected white set and the four reflected slot conditions
  have hSrCard : Sr.card = 2 * n - 2 := card_image_reflectPoint_S hScard
  have hSrWhite : ∀ w ∈ Sr, w ∉ B' := disjoint_image (B := all_black) (S := S) hSB
  have hslot1' : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B' → 0 < c.val →
      ∃! w ∈ Sr, w.1 = r ∧ w.2.val < c.val :=
    slot_left_image (B := all_black) (S := S) hright
  have hslot2' : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B' → c.val < n - 1 →
      ∃! w ∈ Sr, w.1 = r ∧ c.val < w.2.val :=
    slot_right_image (B := all_black) (S := S) hleft
  have hslot3' : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B' → 0 < r.val →
      ∃! w ∈ Sr, w.2 = c ∧ w.1.val < r.val :=
    slot_above_image (B := all_black) (S := S) habove
  have hslot4' : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B' → r.val < n - 1 →
      ∃! w ∈ Sr, w.2 = c ∧ r.val < w.1.val :=
    slot_below_image (B := all_black) (S := S) hbelow
  -- the reflected cells and the reflected sign hypotheses (max becomes min)
  have hzSr : reflectPoint z ∈ Sr := Finset.mem_image.mpr ⟨z, hzS, rfl⟩
  have hz'Sr : reflectPoint z' ∈ Sr := Finset.mem_image.mpr ⟨z', hz'S, rfl⟩
  have hne' : reflectPoint z ≠ reflectPoint z' :=
    fun h => hne (reflectPoint_injective h)
  have hlt' : (reflectPoint z).1.val < (reflectPoint z').1.val := by
    simpa [reflectPoint_fst] using hlt
  have hcolne' : (reflectPoint z).2.val ≠ (reflectPoint z').2.val := by
    intro h
    exact hcolne (congrArg Fin.val (Fin.rev_injective (Fin.ext h)))
  have hbrowM' : reflectPoint brow ∈ B' := Finset.mem_image.mpr ⟨brow, hbrowM, rfl⟩
  have hbrow1' : (reflectPoint brow).1 = (reflectPoint z).1 := by
    rw [reflectPoint_fst, reflectPoint_fst]; exact hbrow1
  have hbrow2M' : reflectPoint brow2 ∈ B' := Finset.mem_image.mpr ⟨brow2, hbrow2M, rfl⟩
  have hbrow21' : (reflectPoint brow2).1 = (reflectPoint z').1 := by
    rw [reflectPoint_fst, reflectPoint_fst]; exact hbrow21
  have hs1' : max (reflectPoint z).2.val (reflectPoint z').2.val < (reflectPoint brow).2.val := by
    have h1 : brow.2.val < z.2.val := lt_of_lt_of_le hs1 (min_le_left _ _)
    have h2 : brow.2.val < z'.2.val := lt_of_lt_of_le hs1 (min_le_right _ _)
    rw [reflectPoint_snd, reflectPoint_snd, reflectPoint_snd,
      Fin.val_rev, Fin.val_rev, Fin.val_rev]
    omega
  have hs2' : max (reflectPoint z).2.val (reflectPoint z').2.val < (reflectPoint brow2).2.val := by
    have h1 : brow2.2.val < z.2.val := lt_of_lt_of_le hs2 (min_le_left _ _)
    have h2 : brow2.2.val < z'.2.val := lt_of_lt_of_le hs2 (min_le_right _ _)
    rw [reflectPoint_snd, reflectPoint_snd, reflectPoint_snd,
      Fin.val_rev, Fin.val_rev, Fin.val_rev]
    omega
  -- apply the both_hi hypothesis to the reflected board
  have hres := H B' hcard' hrowB' hcolB' D L row2 (fun i => Fin.rev (col2 i))
    row (fun i => Fin.rev (col i))
    hmemInc hrowInc hcolInc hmemDec hrowDec hcolDec hmaxInc hmaxDec hsum
    Sr hSrCard hSrWhite hslot1' hslot2' hslot3' hslot4'
    (reflectPoint z) hzSr (reflectPoint z') hz'Sr hne' hlt' hcolne'
    (reflectPoint brow) hbrowM' hbrow1' (reflectPoint brow2) hbrow2M' hbrow21' hs1' hs2'
  -- transport the witness back
  rcases hres with ⟨b, hbB, hbeq, hble, hble'⟩ | ⟨b, hbB, hbeq, hble, hble'⟩
  · refine Or.inl ⟨reflectPoint b, (mem_image_reflectPoint (B := all_black) (p := b)).mp hbB,
      ?_, ?_, ?_⟩
    · rw [reflectPoint_snd, hbeq, reflectPoint_snd, Fin.rev_involutive]
    · have h := hble
      rw [reflectPoint_fst] at h
      rwa [reflectPoint_fst]
    · have h := hble'
      rw [reflectPoint_fst] at h
      rwa [reflectPoint_fst]
  · refine Or.inr ⟨reflectPoint b, (mem_image_reflectPoint (B := all_black) (p := b)).mp hbB,
      ?_, ?_, ?_⟩
    · rw [reflectPoint_snd, hbeq, reflectPoint_snd, Fin.rev_involutive]
    · have h := hble
      rw [reflectPoint_fst] at h
      rwa [reflectPoint_fst]
    · have h := hble'
      rw [reflectPoint_fst] at h
      rwa [reflectPoint_fst]
