import Mathlib
import ChallengeDeps
import Submission.Obl.chain_compress_cells
import Submission.Lib.Fooling
import Submission.Lib.FoolingStructure
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.FoolingSlackMore.rigid_free_top_s5`

The slack-at-least-5 half of `Submission.FoolingSlackMore.rigid_free_top` (o192), written on
session x0449's desk of o181 (branch `x0449`, commit 52b80cc).

Frozen statement: the frozen o181 statement with `L + D < n - 2` strengthened to
`L + D < n - 3`; the induction hypothesis (the frozen statement of o107 at every smaller size) is
a hypothesis.

Proof: let `x0 = (r0, c0)` be the free top black cell.  The freeness gives a maximum increasing
chain of length `L` and a maximum decreasing chain of length `D` that avoid the row and the column
of `x0`, so they survive the compression `Submission.chain_compress_cells` at `x0`; they descend to
the compressed board of size `n - 1`, whose maxima are still `L` and `D` (chains lift back through
the insertion inverses `ins`), and they are disjoint there because a meeting pair would lift to a
meeting pair of the rigid board.  Since `L + D < n - 3 = (n-1) - 2`, the induction hypothesis at
`n - 1` gives a separated white set of `(n-1) - 1 + L + D - 2` cells, which the unconditional
staircase lift `top_row_staircase_lift` extends by `(0, sigma 1)`.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_free_top_s5


/-!
# `Submission.Obl.FoolingSlackMore__rigid_free_top.StaircaseLift`

The **unconditional top-row staircase lift**, the one extension lemma that does not depend on the
separated set that is being extended.

Let `B` be a permutation board of size `n >= 2` (one black cell in every row and column) whose
top-row black cell is `(0, c)`, and let `B'` be any compression of `B` at `(0, c)`: `B'` is a
board of size `n - 1` and `rho, gam : Fin n → Fin (n-1)` are order maps that are strictly
monotone off the deleted row `0` and column `c`, with `(i,j) ∈ B ↔ (rho i, gam j) ∈ B'` for
`i ≠ 0`, `j ≠ c`.  (Such `B', rho, gam` exist for every permutation board; that is
`Submission.chain_compress_cells`.)

Then, for **every** separated white set `S'` of `B'`, the set

  `lift S' ∪ {(0, sigma 1)}`,

where `lift` is the insertion inverse to `(rho, gam)` and `(1, sigma 1)` is the black cell of row
`1`, is a separated white set of `B` of cardinality `S'.card + 1`.

The witness for the added cell against every lifted cell `z` is the black cell `(1, sigma 1)`
itself: its row is `1`, which lies between `0` and the row of `z` (all lifted cells avoid row `0`,
so their rows are `>= 1`), and its column is the column of the added cell.  This is why a cut of
the top row (or, dually, the bottom row) needs no hypothesis on the returned set, while a cut at
an interior row does.
-/


open Imo2025P6
open Submission.Lib.Fooling (BetweenBox Separated)
open Submission.Lib.FoolingStructure (exists_black_row)

variable {n : ℕ}

/-- Existence of an insertion point: an order map `rho : Fin n → Fin (n-1)` that is strictly
monotone off `x` misses exactly one value, namely the image of `x`, so every `i' : Fin (n-1)` has
a preimage different from `x`. -/
lemma exists_preimage_off {rho : Fin n → Fin (n - 1)} {x : Fin n}
    (hrho : ∀ i i' : Fin n, i ≠ x → i' ≠ x → (rho i < rho i' ↔ i < i'))
    (i' : Fin (n - 1)) : ∃ i : Fin n, i ≠ x ∧ rho i = i' := by
  classical
  -- the part of `rho` off `x` is injective
  have hinj : Function.Injective (fun i : {i : Fin n // i ≠ x} => rho i.1) := by
    intro a b hab
    change rho a.1 = rho b.1 at hab
    apply Subtype.ext
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h := (hrho a.1 b.1 a.2 b.2).2 hlt
      rw [hab] at h
      exact absurd h (lt_irrefl _)
    · have h := (hrho b.1 a.1 b.2 a.2).2 hlt
      rw [hab] at h
      exact absurd h (lt_irrefl _)
  -- domain and codomain both have `n - 1` elements
  have hcard : Fintype.card {i : Fin n // i ≠ x} = Fintype.card (Fin (n - 1)) := by
    have h := Fintype.card_subtype_compl (fun i : Fin n => i = x)
    have h1 : Fintype.card {i : Fin n // i = x} = 1 := by simp
    have h2 : Fintype.card (Fin n) = n := by simp
    rw [h1, h2] at h
    simpa using h
  obtain ⟨a, ha⟩ := (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, hcard⟩ |>.2 i'
  exact ⟨a.1, a.2, ha⟩

/-- The insertion of a row index: the preimage of `i'` under `rho` different from `x`. -/
noncomputable def ins {rho : Fin n → Fin (n - 1)} (x : Fin n)
    (hrho : ∀ i i' : Fin n, i ≠ x → i' ≠ x → (rho i < rho i' ↔ i < i'))
    (i' : Fin (n - 1)) : Fin n :=
  Classical.choose (exists_preimage_off hrho i')

lemma ins_ne {rho : Fin n → Fin (n - 1)} {x : Fin n}
    (hrho : ∀ i i' : Fin n, i ≠ x → i' ≠ x → (rho i < rho i' ↔ i < i'))
    (i' : Fin (n - 1)) : ins x hrho i' ≠ x :=
  (Classical.choose_spec (exists_preimage_off hrho i')).1

lemma rho_ins {rho : Fin n → Fin (n - 1)} {x : Fin n}
    (hrho : ∀ i i' : Fin n, i ≠ x → i' ≠ x → (rho i < rho i' ↔ i < i'))
    (i' : Fin (n - 1)) : rho (ins x hrho i') = i' :=
  (Classical.choose_spec (exists_preimage_off hrho i')).2

lemma ins_strictMono {rho : Fin n → Fin (n - 1)} {x : Fin n}
    (hrho : ∀ i i' : Fin n, i ≠ x → i' ≠ x → (rho i < rho i' ↔ i < i')) :
    StrictMono (ins x hrho) := by
  intro i' j' hij
  have h1 : rho (ins x hrho i') < rho (ins x hrho j') := by
    rw [rho_ins hrho i', rho_ins hrho j']
    exact hij
  exact (hrho _ _ (ins_ne hrho i') (ins_ne hrho j')).1 h1

lemma ins_map_min {rho : Fin n → Fin (n - 1)} {x : Fin n}
    (hrho : ∀ i i' : Fin n, i ≠ x → i' ≠ x → (rho i < rho i' ↔ i < i'))
    (a b : Fin (n - 1)) :
    (ins x hrho (min a b)).val = min (ins x hrho a).val (ins x hrho b).val := by
  have hmono : Monotone (ins x hrho) := (ins_strictMono hrho).monotone
  rw [hmono.map_min]
  rfl

lemma ins_map_max {rho : Fin n → Fin (n - 1)} {x : Fin n}
    (hrho : ∀ i i' : Fin n, i ≠ x → i' ≠ x → (rho i < rho i' ↔ i < i'))
    (a b : Fin (n - 1)) :
    (ins x hrho (max a b)).val = max (ins x hrho a).val (ins x hrho b).val := by
  have hmono : Monotone (ins x hrho) := (ins_strictMono hrho).monotone
  rw [hmono.map_max]
  rfl

/-- **The unconditional top-row staircase lift.**  With the notation of the file header: for any
separated white set `S'` of the compressed board `B'`, the lifted set plus the cell `(0, sigma 1)`
is a separated white set of `B` with one more cell. -/
theorem top_row_staircase_lift (hn : 2 ≤ n)
    {B : Finset (Point n)} {B' : Finset (Point (n - 1))}
    {rho : Fin n → Fin (n - 1)} {gam : Fin n → Fin (n - 1)} {c : Fin n}
    (hBcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q)
    (h0 : ((⟨0, by omega⟩ : Fin n), c) ∈ B)
    (hrho : ∀ i i' : Fin n, i ≠ ⟨0, by omega⟩ → i' ≠ ⟨0, by omega⟩ →
      (rho i < rho i' ↔ i < i'))
    (hgam : ∀ j j' : Fin n, j ≠ c → j' ≠ c → (gam j < gam j' ↔ j < j'))
    (hmem : ∀ (i j : Fin n), i ≠ ⟨0, by omega⟩ → j ≠ c →
      ((i, j) ∈ B ↔ (rho i, gam j) ∈ B'))
    {S' : Finset (Point (n - 1))}
    (hS'sep : Separated B' S')
    (hS'white : ∀ z ∈ S', z ∉ B') :
    ∃ S : Finset (Point n),
      S.card = S'.card + 1 ∧ (∀ z ∈ S, z ∉ B) ∧ Separated B S := by
  classical
  -- the black cell of row `1`
  obtain ⟨c1, h1c1⟩ := exists_black_row hBcard hrow (⟨1, by omega⟩ : Fin n)
  have hc1_ne_c : c1 ≠ c := by
    intro h
    have h0' : ((⟨0, by omega⟩ : Fin n), c1) ∈ B := h.symm ▸ h0
    have heq := hcol ((⟨0, by omega⟩ : Fin n), c1) h0'
      ((⟨1, by omega⟩ : Fin n), c1) h1c1 rfl
    have hv := congrArg (fun p : Point n => p.1.val) heq
    simpa using hv
  -- the two insertions and the lift map on cells
  have hRne : ∀ i' : Fin (n - 1), ins (⟨0, by omega⟩ : Fin n) hrho i' ≠ ⟨0, by omega⟩ :=
    fun i' => ins_ne hrho i'
  have hCne : ∀ j' : Fin (n - 1), ins c hgam j' ≠ c := fun j' => ins_ne hgam j'
  have hRspec : ∀ i' : Fin (n - 1), rho (ins (⟨0, by omega⟩ : Fin n) hrho i') = i' :=
    fun i' => rho_ins hrho i'
  have hCspec : ∀ j' : Fin (n - 1), gam (ins c hgam j') = j' := fun j' => rho_ins hgam j'
  have hRmono : Monotone (ins (⟨0, by omega⟩ : Fin n) hrho) := (ins_strictMono hrho).monotone
  have hCmono : Monotone (ins c hgam) := (ins_strictMono hgam).monotone
  -- membership of a lifted cell
  have hmemL : ∀ z : Point (n - 1),
      (((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n) ∈ B ↔ z ∈ B') := by
    intro z
    rw [hmem _ _ (hRne z.1) (hCne z.2), hRspec, hCspec]
  have hinjL : Function.Injective
      (fun z : Point (n - 1) => ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n)) := by
    intro z z' h
    have h1 : ins (⟨0, by omega⟩ : Fin n) hrho z.1 = ins (⟨0, by omega⟩ : Fin n) hrho z'.1 :=
      congrArg Prod.fst h
    have h2 : ins c hgam z.2 = ins c hgam z'.2 := congrArg Prod.snd h
    have e1 : z.1 = z'.1 := by
      have hh := congrArg rho h1
      rwa [hRspec, hRspec] at hh
    have e2 : z.2 = z'.2 := by
      have hh := congrArg gam h2
      rwa [hCspec, hCspec] at hh
    exact Prod.ext e1 e2
  -- lifted cells are white
  have hL_white : ∀ z ∈ S',
      ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n) ∉ B := by
    intro z hz hmemB
    exact hS'white z hz ((hmemL z).1 hmemB)
  -- lifted cells are separated
  have hL_sep : Separated B (S'.image
      (fun z : Point (n - 1) => ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n))) := by
    intro a ha a' ha' hne
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp ha'
    have hzz' : z ≠ z' := fun h => hne (by rw [h])
    obtain ⟨b, hb', hbox⟩ := hS'sep z hz z' hz' hzz'
    refine ⟨((ins (⟨0, by omega⟩ : Fin n) hrho b.1, ins c hgam b.2) : Point n),
      (hmemL b).2 hb', ?_⟩
    simp only [BetweenBox] at hbox ⊢
    obtain ⟨h1, h2, h3, h4⟩ := hbox
    have s1 : ins (⟨0, by omega⟩ : Fin n) hrho (min z.1 z'.1) ≤
        ins (⟨0, by omega⟩ : Fin n) hrho b.1 :=
      hRmono (by rw [Fin.le_def]; exact h1)
    have s2 : ins (⟨0, by omega⟩ : Fin n) hrho b.1 ≤
        ins (⟨0, by omega⟩ : Fin n) hrho (max z.1 z'.1) :=
      hRmono (by rw [Fin.le_def]; exact h2)
    have s3 : ins c hgam (min z.2 z'.2) ≤ ins c hgam b.2 :=
      hCmono (by rw [Fin.le_def]; exact h3)
    have s4 : ins c hgam b.2 ≤ ins c hgam (max z.2 z'.2) :=
      hCmono (by rw [Fin.le_def]; exact h4)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← ins_map_min hrho z.1 z'.1]
      exact Fin.le_def.mp s1
    · rw [← ins_map_max hrho z.1 z'.1]
      exact Fin.le_def.mp s2
    · rw [← ins_map_min hgam z.2 z'.2]
      exact Fin.le_def.mp s3
    · rw [← ins_map_max hgam z.2 z'.2]
      exact Fin.le_def.mp s4
  -- the added cell is white
  have hZ_white : (((⟨0, by omega⟩ : Fin n)), c1) ∉ B := by
    intro hmemB
    exact hc1_ne_c (congrArg (fun p : Point n => p.2) (hrow _ hmemB _ h0 rfl))
  -- the added cell is separated from every lifted cell, by the black cell of row `1`
  have hZ_sep : ∀ z ∈ S'.image
      (fun z : Point (n - 1) => ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n)),
      ∃ b ∈ B, BetweenBox (((⟨0, by omega⟩ : Fin n)), c1) z b := by
    intro z hz
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
    refine ⟨((⟨1, by omega⟩ : Fin n), c1), h1c1, ?_⟩
    have hrowz : 1 ≤ (ins (⟨0, by omega⟩ : Fin n) hrho z0.1).val := by
      have hne := hRne z0.1
      have hne' : (ins (⟨0, by omega⟩ : Fin n) hrho z0.1).val ≠ 0 := by
        intro h
        exact hne (Fin.ext (by simpa using h))
      have hlt := (ins (⟨0, by omega⟩ : Fin n) hrho z0.1).isLt
      omega
    change min 0 (ins (⟨0, by omega⟩ : Fin n) hrho z0.1).val ≤ 1 ∧
      1 ≤ max 0 (ins (⟨0, by omega⟩ : Fin n) hrho z0.1).val ∧
      min c1.val (ins c hgam z0.2).val ≤ c1.val ∧
      c1.val ≤ max c1.val (ins c hgam z0.2).val
    exact ⟨by omega, by omega, min_le_left _ _, le_max_left _ _⟩
  -- assemble
  set z0 : Point n := ((⟨0, by omega⟩ : Fin n), c1) with hz0
  have hz0_not_image : z0 ∉ S'.image
      (fun z : Point (n - 1) => ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n)) := by
    intro hmem
    obtain ⟨z, hz, hzL⟩ := Finset.mem_image.mp hmem
    have hne := hRne z.1
    have hv := congrArg (fun p : Point n => p.1) hzL
    exact hne hv
  refine ⟨S'.image
      (fun z : Point (n - 1) => ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n))
      ∪ {z0}, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint (Finset.disjoint_singleton_right.mpr hz0_not_image),
      Finset.card_image_of_injective _ hinjL]
    simp
  · intro z hz
    rcases Finset.mem_union.mp hz with hz | hz
    · obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hz
      exact hL_white z' hz'
    · rw [Finset.mem_singleton.mp hz]
      exact hZ_white
  · intro z hz z' hz' hne
    by_cases hzi : z ∈ S'.image
        (fun z : Point (n - 1) => ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n))
    · by_cases hz'i : z' ∈ S'.image
          (fun z : Point (n - 1) => ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n))
      · exact hL_sep z hzi z' hz'i hne
      · have hz'eq : z' = z0 := by
          rcases Finset.mem_union.mp hz' with h | h
          · exact absurd h hz'i
          · exact Finset.mem_singleton.mp h
        subst hz'eq
        obtain ⟨b, hb, hbox⟩ := hZ_sep z hzi
        exact ⟨b, hb, Submission.Lib.Fooling.betweenBox_comm hbox⟩
    · have hzeq : z = z0 := by
        rcases Finset.mem_union.mp hz with h | h
        · exact absurd h hzi
        · exact Finset.mem_singleton.mp h
      subst hzeq
      by_cases hz'i : z' ∈ S'.image
          (fun z : Point (n - 1) => ((ins (⟨0, by omega⟩ : Fin n) hrho z.1, ins c hgam z.2) : Point n))
      · exact hZ_sep z' hz'i
      · have hz'eq : z' = z0 := by
          rcases Finset.mem_union.mp hz' with h | h
          · exact absurd h hz'i
          · exact Finset.mem_singleton.mp h
        subst hz'eq
        exact absurd rfl hne


end Submission.Obl.FoolingSlackMore__rigid_free_top_s5

open Submission.Obl.FoolingSlackMore__rigid_free_top_s5 in
theorem Submission.FoolingSlackMore.rigid_free_top_s5 : ∀ (n : ℕ) [NeZero n], 2 ≤ n → (∀ (m : ℕ), 2 ≤ m → m < n → ∀ (all_black : Finset (Imo2025P6.Point m)), all_black.card = m → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin m) (row2 col2 : Fin D → Fin m), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin m), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin m), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ m - 1 → L + D < m - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∃ S : Finset (Imo2025P6.Point m), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = m - 1 + L + D - 2) → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D ≤ n - 1 → L + D < n - 3 → (∀ (row' : Fin L → Fin n) (col' : Fin L → Fin n) (row2' : Fin D → Fin n) (col2' : Fin D → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → (∀ i : Fin D, (row2' i, col2' i) ∈ all_black) → (∀ i j : Fin D, i < j → row2' i < row2' j) → (∀ i j : Fin D, i < j → col2' j < col2' i) → (∀ (i : Fin L) (j : Fin D), (row' i, col' i) ≠ (row2' j, col2' j))) → (∃ (r0 : Fin n), r0.val = 0 ∧ ∃ (c0 : Fin n), (r0, c0) ∈ all_black ∧ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ (r0, c0))) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ (r0, c0))))) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n _ h2n hIH all_black hcard hrow hcol L D row col row2 col2
    hmemI hrowinc hcolinc hmemJ hrow2inc hcol2dec hmaxL hmaxD hsum hlt hrig hfree
  classical
  -- ## `L` and `D` are positive: a single black cell is a chain of length one
  have hL1 : 1 ≤ L := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
    have h := hmaxL 1 (fun _ => p.1) (fun _ => p.2) (fun _ => hp)
      (fun i j hij => by
        have h1 : i.val < j.val := Fin.lt_def.mp hij
        have hi := i.isLt
        have hj := j.isLt
        omega)
      (fun i j hij => by
        have h1 : i.val < j.val := Fin.lt_def.mp hij
        have hi := i.isLt
        have hj := j.isLt
        omega)
    simpa using h
  have hD1 : 1 ≤ D := by
    obtain ⟨p, hp⟩ := Finset.card_pos.mp (by rw [hcard]; omega)
    have h := hmaxD 1 (fun _ => p.1) (fun _ => p.2) (fun _ => hp)
      (fun i j hij => by
        have h1 : i.val < j.val := Fin.lt_def.mp hij
        have hi := i.isLt
        have hj := j.isLt
        omega)
      (fun i j hij => by
        have h1 : i.val < j.val := Fin.lt_def.mp hij
        have hi := i.isLt
        have hj := j.isLt
        omega)
    simpa using h
  -- ## the top black cell and the uniqueness of black cells in its row / column
  obtain ⟨r0, hr0, c0, hmem0, hIncFree, hDecFree⟩ := hfree
  have hr0' : r0 = (⟨0, by omega⟩ : Fin n) := Fin.ext hr0
  have hrowcell : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val = r0.val →
      (r, c) = (r0, c0) := by
    intro r c hmemB hr
    exact hrow (r, c) hmemB (r0, c0) hmem0 (by rw [hr])
  have hcolcell : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val = c0.val →
      (r, c) = (r0, c0) := by
    intro r c hmemB hc
    exact hcol (r, c) hmemB (r0, c0) hmem0 (by rw [hc])
  obtain ⟨rI, cI, hmemI0, hrowI0, hcolI0, hneI0⟩ := hIncFree
  obtain ⟨rJ, cJ, hmemJ0, hrowJ0, hcolJ0, hneJ0⟩ := hDecFree
  have hrowI_0 : ∀ i : Fin L, rI i ≠ r0 := by
    intro i hi
    refine hneI0 i (hrowcell (rI i) (cI i) (hmemI0 i) ?_)
    rw [hi]
  have hrowJ_0 : ∀ j : Fin D, rJ j ≠ r0 := by
    intro j hj
    refine hneJ0 j (hrowcell (rJ j) (cJ j) (hmemJ0 j) ?_)
    rw [hj]
  have hcolI_0 : ∀ i : Fin L, cI i ≠ c0 := by
    intro i hi
    refine hneI0 i (hcolcell (rI i) (cI i) (hmemI0 i) ?_)
    rw [hi]
  have hcolJ_0 : ∀ j : Fin D, cJ j ≠ c0 := by
    intro j hj
    refine hneJ0 j (hcolcell (rJ j) (cJ j) (hmemJ0 j) ?_)
    rw [hj]
  -- ## the compression at the top black cell
  haveI : NeZero (n - 1) := ⟨by omega⟩
  obtain ⟨B', rho, gam, hB'card, hB'row, hB'col, hrho, hgam, hmem⟩ :=
    Submission.chain_compress_cells (n := n) h2n all_black hcard hrow hcol r0 c0 hmem0
  -- ## the two maximum chains descend to `B'`
  have hmemI' : ∀ i : Fin L, (rho (rI i), gam (cI i)) ∈ B' :=
    fun i => (hmem (rI i) (cI i) (hrowI_0 i) (hcolI_0 i)).1 (hmemI0 i)
  have hrowI' : ∀ i j : Fin L, i < j → rho (rI i) < rho (rI j) :=
    fun i j hij => (hrho (rI i) (rI j) (hrowI_0 i) (hrowI_0 j)).2 (hrowI0 i j hij)
  have hcolI' : ∀ i j : Fin L, i < j → gam (cI i) < gam (cI j) :=
    fun i j hij => (hgam (cI i) (cI j) (hcolI_0 i) (hcolI_0 j)).2 (hcolI0 i j hij)
  have hmemJ' : ∀ j : Fin D, (rho (rJ j), gam (cJ j)) ∈ B' :=
    fun j => (hmem (rJ j) (cJ j) (hrowJ_0 j) (hcolJ_0 j)).1 (hmemJ0 j)
  have hrowJ' : ∀ i j : Fin D, i < j → rho (rJ i) < rho (rJ j) :=
    fun i j hij => (hrho (rJ i) (rJ j) (hrowJ_0 i) (hrowJ_0 j)).2 (hrowJ0 i j hij)
  have hcolJ' : ∀ i j : Fin D, i < j → gam (cJ j) < gam (cJ i) :=
    fun i j hij => (hgam (cJ j) (cJ i) (hcolJ_0 j) (hcolJ_0 i)).2 (hcolJ0 i j hij)
  -- ## injectivity of the two order maps off the deleted row / column
  have hrho_inj : ∀ {a b : Fin n}, a ≠ r0 → b ≠ r0 → rho a = rho b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · have hlt := (hrho a b ha hb).2 h
      rw [hab] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact h
    · have hlt := (hrho b a hb ha).2 h
      rw [hab] at hlt
      exact absurd hlt (lt_irrefl _)
  have hgam_inj : ∀ {a b : Fin n}, a ≠ c0 → b ≠ c0 → gam a = gam b → a = b := by
    intro a b ha hb hab
    rcases lt_trichotomy a b with h | h | h
    · have hlt := (hgam a b ha hb).2 h
      rw [hab] at hlt
      exact absurd hlt (lt_irrefl _)
    · exact h
    · have hlt := (hgam b a hb ha).2 h
      rw [hab] at hlt
      exact absurd hlt (lt_irrefl _)
  -- ## the two compressed chains are disjoint (rigidity of the board)
  have hdisj : ∀ (i : Fin L) (j : Fin D),
      (rho (rI i), gam (cI i)) ≠ (rho (rJ j), gam (cJ j)) := by
    intro i j heq
    have h1 : rI i = rJ j := hrho_inj (hrowI_0 i) (hrowJ_0 j) (congrArg Prod.fst heq)
    have h2 : cI i = cJ j := hgam_inj (hcolI_0 i) (hcolJ_0 j) (congrArg Prod.snd heq)
    exact hrig rI cI rJ cJ hmemI0 hrowI0 hcolI0 hmemJ0 hrowJ0 hcolJ0 i j (by rw [h1, h2])
  -- ## the maxima of `B'` are still `L` and `D`, by lifting chains to the board
  have hmaxL' : ∀ (L' : ℕ) (row' col' : Fin L' → Fin (n - 1)),
      (∀ i : Fin L', (row' i, col' i) ∈ B') →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L := by
    intro L' row' col' hmem' hr' hc'
    refine hmaxL L' (fun i => ins r0 hrho (row' i)) (fun i => ins c0 hgam (col' i)) ?_ ?_ ?_
    · intro i
      have h := hmem (ins r0 hrho (row' i)) (ins c0 hgam (col' i))
        (ins_ne hrho (row' i)) (ins_ne hgam (col' i))
      rw [rho_ins hrho, rho_ins hgam] at h
      exact h.2 (hmem' i)
    · intro i j hij
      exact ins_strictMono hrho (hr' i j hij)
    · intro i j hij
      exact ins_strictMono hgam (hc' i j hij)
  have hmaxD' : ∀ (D' : ℕ) (row' col' : Fin D' → Fin (n - 1)),
      (∀ i : Fin D', (row' i, col' i) ∈ B') →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D := by
    intro D' row' col' hmem' hr' hc'
    refine hmaxD D' (fun i => ins r0 hrho (row' i)) (fun i => ins c0 hgam (col' i)) ?_ ?_ ?_
    · intro i
      have h := hmem (ins r0 hrho (row' i)) (ins c0 hgam (col' i))
        (ins_ne hrho (row' i)) (ins_ne hgam (col' i))
      rw [rho_ins hrho, rho_ins hgam] at h
      exact h.2 (hmem' i)
    · intro i j hij
      exact ins_strictMono hrho (hr' i j hij)
    · intro i j hij
      exact ins_strictMono hgam (hc' i j hij)
  -- ## the induction hypothesis on the compressed board
  obtain ⟨S', hS'white, hS'sep, hS'card⟩ :=
    hIH (n - 1) (by omega) (by omega) B' hB'card hB'row hB'col L D
      (fun i => rho (rI i)) (fun i => gam (cI i))
      (fun j => rho (rJ j)) (fun j => gam (cJ j))
      hmemI' hrowI' hcolI' hmemJ' hrowJ' hcolJ' hmaxL' hmaxD'
      (by omega) (by omega) hdisj
  -- ## lift the set back and add the staircase cell `(0, sigma 1)`
  have hrowF : ∀ p ∈ all_black, ∀ q ∈ all_black, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrow p hp q hq (by rw [h])
  have hcolF : ∀ p ∈ all_black, ∀ q ∈ all_black, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcol p hp q hq (by rw [h])
  have h0' : ((⟨0, by omega⟩ : Fin n), c0) ∈ all_black := by
    rw [← hr0']; exact hmem0
  have hrho0 : ∀ i i' : Fin n, i ≠ (⟨0, by omega⟩ : Fin n) → i' ≠ (⟨0, by omega⟩ : Fin n) →
      (rho i < rho i' ↔ i < i') :=
    fun i i' hi hi' => hrho i i' (fun h => hi (h.trans hr0')) (fun h => hi' (h.trans hr0'))
  have hmem0' : ∀ (i j : Fin n), i ≠ (⟨0, by omega⟩ : Fin n) → j ≠ c0 →
      ((i, j) ∈ all_black ↔ (rho i, gam j) ∈ B') :=
    fun i j hi hj => hmem i j (fun h => hi (h.trans hr0')) hj
  obtain ⟨S, hScard, hSwhite, hSsep⟩ :=
    top_row_staircase_lift (n := n) h2n hcard hrowF hcolF h0' hrho0 hgam hmem0' hS'sep hS'white
  exact ⟨S, hSwhite, hSsep, by omega⟩


