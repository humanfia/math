import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# Separated sets of cells (fooling sets) bound the number of tiles

A set `S` of cells of the `n × n` board is *separated* (with respect to the set `B` of black
cells) if every two distinct cells of `S` have a black cell `b ∈ B` in their bounding box
(`BetweenBox`). Then every tile of a valid configuration contains at most one cell of `S`:
a tile is a black-free rectangle, so if it contained two cells of `S` it would contain their
bounding box, hence the black cell between them, contradicting `Matilda.h_disjoint`. Since the
tiles partition the white cells and `S` consists of white cells, `S.card ≤ partition.card`.

Consequently, a separated set of `n - 1 + L + D - 2` white cells proves
`Submission.staircase_chains` (`L + D ≤ q + 2`, `q` = number of tiles with unsupported left
side): the number of tiles with a supported left side is `n - 1` (one per black cell whose
column is not the last one), and `partition.card = n - 1 + q`.

Adapted from: here:o013 (session x0146).
-/

namespace Submission.Lib.Fooling

open Imo2025P6

variable {n : ℕ}

/-- The cell `b` lies in the bounding box of the cells `z` and `z'`. -/
def BetweenBox (z z' b : Imo2025P6.Point n) : Prop :=
  min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧
    min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val

/-- `S` is separated by `B`: every two distinct cells of `S` have a black cell of `B` in
their bounding box. -/
def Separated (B S : Finset (Imo2025P6.Point n)) : Prop :=
  ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ B, BetweenBox z z' b

theorem betweenBox_comm {z z' b : Imo2025P6.Point n} (h : BetweenBox z z' b) :
    BetweenBox z' z b := by
  simp only [BetweenBox] at h ⊢
  exact ⟨by simpa [min_comm] using h.1, by simpa [max_comm] using h.2.1,
    by simpa [min_comm] using h.2.2.1, by simpa [max_comm] using h.2.2.2⟩

/-- A tile containing two cells contains the whole bounding box of the two cells. -/
theorem mem_of_mem_of_betweenBox [NeZero n]
    {B : Finset (Imo2025P6.Point n)}
    {M : Imo2025P6.Matilda n B} {z z' b : Imo2025P6.Point n}
    (hz : M.mem z) (hz' : M.mem z') (hb : BetweenBox z z' b) : M.mem b := by
  simp only [Imo2025P6.Matilda.mem, Imo2025P6.px, Imo2025P6.py] at hz hz' ⊢
  simp only [BetweenBox] at hb
  obtain ⟨h1, h2, h3, h4⟩ := hz
  obtain ⟨h1', h2', h3', h4'⟩ := hz'
  obtain ⟨g1, g2, g3, g4⟩ := hb
  exact ⟨by omega, by omega, by omega, by omega⟩

/-- **Fooling-set bound.** In a valid configuration, every separated set of white cells has
at most as many elements as there are tiles. -/
theorem card_le_of_separated [NeZero n]
    {B : Finset (Imo2025P6.Point n)} {P : Finset (Imo2025P6.Matilda n B)}
    {S : Finset (Imo2025P6.Point n)}
    (hv : Imo2025P6.IsValidConfiguration n B P)
    (hSB : ∀ z ∈ S, z ∉ B)
    (hSep : Separated B S) :
    S.card ≤ P.card := by
  classical
  -- every cell of `S` is covered by a unique tile
  have hex : ∀ z : Imo2025P6.Point n, z ∈ S → ∃ M, M ∈ P ∧ M.mem z := by
    intro z hz
    obtain ⟨M, ⟨hMP, hMem⟩, -⟩ := hv.2.2.2 z (hSB z hz)
    exact ⟨M, hMP, hMem⟩
  -- pick that tile for every cell of `S`
  let g : S → Imo2025P6.Matilda n B := fun z => Classical.choose (hex z.1 z.2)
  have hgP : ∀ z : S, g z ∈ P := fun z =>
    (Classical.choose_spec (hex z.1 z.2)).1
  have hgmem : ∀ z : S, (g z).mem z.1 := fun z =>
    (Classical.choose_spec (hex z.1 z.2)).2
  -- the map is injective on `S`
  have hinj : Function.Injective g := by
    intro z z' hEq
    by_contra hne
    have hne' : z.1 ≠ z'.1 := fun h => hne (Subtype.ext h)
    obtain ⟨b, hbB, hb⟩ := hSep z.1 z.2 z'.1 z'.2 hne'
    have hmemz : (g z).mem z.1 := hgmem z
    have hmemz' : (g z').mem z'.1 := hgmem z'
    rw [hEq] at hmemz
    have hbMem : (g z').mem b := mem_of_mem_of_betweenBox hmemz hmemz' hb
    exact (g z').h_disjoint b hbB hbMem
  -- inject `S` into the tiles
  have hmaps : Set.MapsTo g (S.attach : Set S) (P : Set (Imo2025P6.Matilda n B)) :=
    fun z _ => hgP z
  have hcard := Finset.card_le_card_of_injOn g hmaps (fun z _ z' _ h => hinj h)
  simpa [Finset.card_attach] using hcard

end Submission.Lib.Fooling
