import Mathlib
import ChallengeDeps
import Submission.Obl.ColLt__vert_above
import Submission.Obl.ColLt__vert_below
set_option linter.unusedVariables false

/-!
# `Submission.ColLt.horiz`

The transposed pair of Claims A and B (`Submission.ColLt.vert_above` and
`Submission.ColLt.vert_below`): if `(r*, c*)` is the shared cell of the tight board, then for
every column `t` with `1 ≤ t ≤ c*` the cell directly left of the black cell of column `t`
belongs to `S`, and for every column `t` with `c* ≤ t ≤ n - 2` the cell directly right of it
belongs to `S`.

The proof is the transposition transport. Transposing the board (`(r, c) ↦ (c, r)`) preserves
the frozen hypotheses: the board stays a permutation matrix, the increasing chain `I` stays an
increasing chain, the decreasing chain `J` becomes a decreasing chain after reindexing by
`Fin.rev`, maxima are preserved, and `L + D = n + 1` is unchanged. The degree set `S` becomes
`Sᵀ = transpose(S)`, and transposition swaps the four slot conditions (left ↔ above,
right ↔ below). Applying `vert_above` and `vert_below` to the transposed board gives the two
halves of the claim.
-/

namespace Submission.Obl.ColLt__horiz

open Imo2025P6

variable {n : ℕ}

/-- Swap the two coordinates of a cell (the board transposition). -/
def swapPt (p : Point n) : Point n := (p.2, p.1)

lemma swapPt_swapPt (p : Point n) : swapPt (swapPt p) = p := rfl

lemma swapPt_injective : Function.Injective (@swapPt n) := by
  intro p q h
  have h' := congrArg swapPt h
  rwa [swapPt_swapPt, swapPt_swapPt] at h'

lemma mem_image_swapPt {B : Finset (Point n)} {z : Point n} :
    z ∈ B.image swapPt ↔ swapPt z ∈ B := by
  constructor
  · intro h
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp h
    rwa [swapPt_swapPt]
  · intro hz
    exact Finset.mem_image.mpr ⟨swapPt z, hz, by simp [swapPt]⟩

lemma card_image_swapPt (B : Finset (Point n)) :
    (B.image swapPt).card = B.card :=
  Finset.card_image_of_injective B swapPt_injective

/-- Transport of an `∃!` statement along the board transposition. -/
lemma existsUnique_image_swapPt {S : Finset (Point n)} {P : Point n → Prop}
    (h : ∃! z ∈ S, P z) : ∃! z ∈ S.image swapPt, P (swapPt z) := by
  obtain ⟨w, ⟨hwS, hwP⟩, hwu⟩ := h
  refine ⟨swapPt w, ⟨mem_image_swapPt.mpr (by rwa [swapPt_swapPt]), by rwa [swapPt_swapPt]⟩, ?_⟩
  rintro z ⟨hzS, hzP⟩
  have hzS' : swapPt z ∈ S := mem_image_swapPt.mp hzS
  have h := congrArg swapPt (hwu (swapPt z) ⟨hzS', hzP⟩)
  rwa [swapPt_swapPt] at h

/-- Maximality of increasing chains transports to the transposed board. -/
lemma maxL_image_swapPt {B : Finset (Point n)} {L : ℕ}
    (hmax : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ B) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) :
    ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ B.image swapPt) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L := by
  intro L' row' col' hb hr hc
  exact hmax L' (fun i => col' i) (fun i => row' i)
    (fun i => by simpa [swapPt] using mem_image_swapPt.mp (hb i)) hc hr

/-- Maximality of decreasing chains transports to the transposed board. -/
lemma maxD_image_swapPt {B : Finset (Point n)} {D : ℕ}
    (hmax : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ B) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) :
    ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ B.image swapPt) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D := by
  intro D' row' col' hb hr hc
  refine hmax D' (fun i => col' (Fin.rev i)) (fun i => row' (Fin.rev i))
    (fun i => by simpa [swapPt] using mem_image_swapPt.mp (hb (Fin.rev i))) ?_ ?_
  · intro i j hij
    exact hc (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
  · intro i j hij
    exact hr (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)

end Submission.Obl.ColLt__horiz

open Submission.Obl.ColLt__horiz

theorem Submission.ColLt.horiz : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → ((∀ (t : Fin n), 1 ≤ t.val → t.val ≤ cstar.val → ∀ (r : Fin n), (r, t) ∈ all_black → ∃ (c : Fin n), c.val + 1 = t.val ∧ (r, c) ∈ S) ∧ (∀ (t : Fin n), cstar.val ≤ t.val → t.val ≤ n - 2 → ∀ (r : Fin n), (r, t) ∈ all_black → ∃ (c : Fin n), c.val = t.val + 1 ∧ (r, c) ∈ S))
:= by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    rstar cstar hrcM hiI hjJ
  classical
  -- Transposed board and degree set
  set B' : Finset (Imo2025P6.Point n) := B.image swapPt with hB'def
  set S' : Finset (Imo2025P6.Point n) := S.image swapPt with hS'def
  -- Transposed chains: `Iᵀ = transpose(I)` and `Jᵀ = transpose(J)` reindexed by `Fin.rev`
  set rowI : Fin L → Fin n := fun i => col i with hrowIdef
  set colI : Fin L → Fin n := fun i => row i with hcolIdef
  set rowJ : Fin D → Fin n := fun i => col2 (Fin.rev i) with hrowJdef
  set colJ : Fin D → Fin n := fun i => row2 (Fin.rev i) with hcolJdef
  -- ## The transposed board is again a permutation matrix
  have hB'card : B'.card = n := by
    rw [hB'def, card_image_swapPt, hcard]
  have hB'row : ∀ p ∈ B', ∀ q ∈ B', p.1.val = q.1.val → p = q := by
    intro p hp q hq hp1
    rw [hB'def] at hp hq
    have hpB : swapPt p ∈ B := mem_image_swapPt.mp hp
    have hqB : swapPt q ∈ B := mem_image_swapPt.mp hq
    have h : swapPt p = swapPt q :=
      hcolB (swapPt p) hpB (swapPt q) hqB (by simpa [swapPt] using hp1)
    exact swapPt_injective h
  have hB'col : ∀ p ∈ B', ∀ q ∈ B', p.2.val = q.2.val → p = q := by
    intro p hp q hq hp1
    rw [hB'def] at hp hq
    have hpB : swapPt p ∈ B := mem_image_swapPt.mp hp
    have hqB : swapPt q ∈ B := mem_image_swapPt.mp hq
    have h : swapPt p = swapPt q :=
      hrowB (swapPt p) hpB (swapPt q) hqB (by simpa [swapPt] using hp1)
    exact swapPt_injective h
  -- ## The transposed chains
  have hmemI : ∀ i : Fin L, (rowI i, colI i) ∈ B' := by
    intro i
    rw [hB'def, mem_image_swapPt]
    simpa [hrowIdef, hcolIdef, swapPt] using hmem i
  have hrowI_mon : ∀ i j : Fin L, i < j → rowI i < rowI j := by
    intro i j hij
    simpa [hrowIdef] using hcolI i j hij
  have hcolI_mon : ∀ i j : Fin L, i < j → colI i < colI j := by
    intro i j hij
    simpa [hcolIdef] using hrowI i j hij
  have hmemJ : ∀ i : Fin D, (rowJ i, colJ i) ∈ B' := by
    intro i
    rw [hB'def, mem_image_swapPt]
    simpa [hrowJdef, hcolJdef, swapPt] using hmem2 (Fin.rev i)
  have hrowJ_mon : ∀ i j : Fin D, i < j → rowJ i < rowJ j := by
    intro i j hij
    have h : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    simpa [hrowJdef] using hcol2 (Fin.rev j) (Fin.rev i) h
  have hcolJ_mon : ∀ i j : Fin D, i < j → colJ j < colJ i := by
    intro i j hij
    have h : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    simpa [hcolJdef] using hrow2 (Fin.rev j) (Fin.rev i) h
  -- ## Maximality of the transposed chains
  have hmaxL' : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ B') →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L := by
    intro L' row' col' hb hr hc
    rw [hB'def] at hb
    exact hmaxL L' (fun i => col' i) (fun i => row' i)
      (fun i => by simpa [swapPt] using mem_image_swapPt.mp (hb i)) hc hr
  have hmaxD' : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ B') →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D := by
    intro D' row' col' hb hr hc
    rw [hB'def] at hb
    refine hmaxD D' (fun i => col' (Fin.rev i)) (fun i => row' (Fin.rev i))
      (fun i => by simpa [swapPt] using mem_image_swapPt.mp (hb (Fin.rev i))) ?_ ?_
    · intro i j hij
      exact hc (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
    · intro i j hij
      exact hr (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij)
  -- ## The transposed degree set
  have hS'card : S'.card = 2 * n - 2 := by
    rw [hS'def, card_image_swapPt, hScard]
  have hS'B' : ∀ z ∈ S', z ∉ B' := by
    intro z hzS hzB
    rw [hS'def] at hzS
    rw [hB'def] at hzB
    exact hSB (swapPt z) (mem_image_swapPt.mp hzS) (mem_image_swapPt.mp hzB)
  -- Transposition swaps the slot conditions: left ↔ above, right ↔ below
  have hleft' : ∀ (r c : Fin n), (r, c) ∈ B' → 0 < c.val →
      ∃! z ∈ S', z.1 = r ∧ z.2.val < c.val := by
    intro r c hrc hc
    rw [hB'def] at hrc
    have hrcB : (c, r) ∈ B := by simpa [swapPt] using mem_image_swapPt.mp hrc
    rw [hS'def]
    exact existsUnique_image_swapPt (P := fun z => z.2 = r ∧ z.1.val < c.val)
      (habove c r hrcB hc)
  have hright' : ∀ (r c : Fin n), (r, c) ∈ B' → c.val < n - 1 →
      ∃! z ∈ S', z.1 = r ∧ c.val < z.2.val := by
    intro r c hrc hc
    rw [hB'def] at hrc
    have hrcB : (c, r) ∈ B := by simpa [swapPt] using mem_image_swapPt.mp hrc
    rw [hS'def]
    exact existsUnique_image_swapPt (P := fun z => z.2 = r ∧ c.val < z.1.val)
      (hbelow c r hrcB hc)
  have habove' : ∀ (r c : Fin n), (r, c) ∈ B' → 0 < r.val →
      ∃! z ∈ S', z.2 = c ∧ z.1.val < r.val := by
    intro r c hrc hc
    rw [hB'def] at hrc
    have hrcB : (c, r) ∈ B := by simpa [swapPt] using mem_image_swapPt.mp hrc
    rw [hS'def]
    exact existsUnique_image_swapPt (P := fun z => z.1 = c ∧ z.2.val < r.val)
      (hleft c r hrcB hc)
  have hbelow' : ∀ (r c : Fin n), (r, c) ∈ B' → r.val < n - 1 →
      ∃! z ∈ S', z.2 = c ∧ r.val < z.1.val := by
    intro r c hrc hc
    rw [hB'def] at hrc
    have hrcB : (c, r) ∈ B := by simpa [swapPt] using mem_image_swapPt.mp hrc
    rw [hS'def]
    exact existsUnique_image_swapPt (P := fun z => z.1 = c ∧ r.val < z.2.val)
      (hright c r hrcB hc)
  -- ## The shared cell `(c*, r*)` of the transposed board
  have hrcM' : (cstar, rstar) ∈ B' := by
    rw [hB'def, mem_image_swapPt]
    simpa [swapPt] using hrcM
  have hiI' : ∃ i : Fin L, rowI i = cstar ∧ colI i = rstar := by
    obtain ⟨i, h1, h2⟩ := hiI
    exact ⟨i, by simpa [hrowIdef] using h2, by simpa [hcolIdef] using h1⟩
  have hjJ' : ∃ j : Fin D, rowJ j = cstar ∧ colJ j = rstar := by
    obtain ⟨j, h1, h2⟩ := hjJ
    exact ⟨Fin.rev j, by simpa [hrowJdef] using h2, by simpa [hcolJdef] using h1⟩
  -- ## Claims A and B on the transposed board
  have hclaimA := Submission.ColLt.vert_above n h2 B' hB'card hB'row hB'col
    L D rowI colI rowJ colJ
    hmemI hrowI_mon hcolI_mon hmemJ hrowJ_mon hcolJ_mon
    hmaxL' hmaxD' hLD
    S' hS'card hS'B' hleft' hright' habove' hbelow'
    cstar rstar hrcM' hiI' hjJ'
  have hclaimB := Submission.ColLt.vert_below n h2 B' hB'card hB'row hB'col
    L D rowI colI rowJ colJ
    hmemI hrowI_mon hcolI_mon hmemJ hrowJ_mon hcolJ_mon
    hmaxL' hmaxD' hLD
    S' hS'card hS'B' hleft' hright' habove' hbelow'
    cstar rstar hrcM' hiI' hjJ'
  constructor
  · intro t ht1 htle r hrt
    have hbt : (t, r) ∈ B' := by
      rw [hB'def, mem_image_swapPt]
      simpa [swapPt] using hrt
    obtain ⟨c', hc'v, hc'S'⟩ := hclaimA t ht1 htle r hbt
    rw [hS'def] at hc'S'
    exact ⟨c', hc'v, by simpa [swapPt] using mem_image_swapPt.mp hc'S'⟩
  · intro t ht1 htle r hrt
    have hbt : (t, r) ∈ B' := by
      rw [hB'def, mem_image_swapPt]
      simpa [swapPt] using hrt
    obtain ⟨c', hc'v, hc'S'⟩ := hclaimB t ht1 htle r hbt
    rw [hS'def] at hc'S'
    exact ⟨c', hc'v, by simpa [swapPt] using mem_image_swapPt.mp hc'S'⟩
