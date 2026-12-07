import Mathlib
import ChallengeDeps
import Submission.Obl.ColLt__vert_below

set_option linter.unusedVariables false

/-!
# `Submission.ColLt.vert_above_I`

Claim A of the V-set identification, restricted to rows of the increasing chain `I`: for
`1 ≤ s ≤ r*` with `s` a row of `I`, the cell directly above the black cell of row `s` lies in
the degree set `S`.

The proof is by vertical reflection from the accepted `Submission.ColLt.vert_below`
(Claim B, o098): reflecting the board in the horizontal axis, `(r, c) ↦ (n - 1 - r, c)`,
exchanges "above" with "below" and exchanges increasing and decreasing chains (up to
reversing their order), while the four side conditions on `S` are exchanged in pairs
(left/right stay left/right, above/below are swapped).  Claim B for the reflected board,
read at the row `n - 1 - s`, is exactly the claim: the cell below the reflected black cell
of row `n - 1 - s` is the reflection of the cell above the black cell of row `s`.

Helper declarations live in `namespace Submission.Obl.ColLt__vert_above_I`.
-/

namespace Submission.Obl.ColLt__vert_above_I

open Imo2025P6

variable {n : ℕ}

/-- Vertical reflection of a board point: `(r, c) ↦ (rev r, c)`. -/
def vrevPoint (p : Point n) : Point n := (Fin.rev p.1, p.2)

@[simp] theorem vrevPoint_fst (p : Point n) : (vrevPoint p).1 = Fin.rev p.1 := rfl
@[simp] theorem vrevPoint_snd (p : Point n) : (vrevPoint p).2 = p.2 := rfl

theorem vrevPoint_involutive : Function.Involutive (vrevPoint (n := n)) := by
  intro p
  obtain ⟨r, c⟩ := p
  simp [vrevPoint]

theorem vrevPoint_injective : Function.Injective (vrevPoint (n := n)) :=
  vrevPoint_involutive.injective

theorem vrevPoint_eq_iff {p q : Point n} : vrevPoint p = q ↔ p = vrevPoint q := by
  constructor
  · intro h; rw [← h, vrevPoint_involutive]
  · intro h; rw [h, vrevPoint_involutive]

theorem mem_image_vrevPoint {B : Finset (Point n)} {p : Point n} :
    p ∈ B.image vrevPoint ↔ vrevPoint p ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hqp⟩
    rwa [← hqp, vrevPoint_involutive]
  · intro h
    exact ⟨vrevPoint p, h, vrevPoint_involutive p⟩

theorem preimage_mem {B : Finset (Point n)} {p : Point n}
    (hp : p ∈ B.image vrevPoint) : vrevPoint p ∈ B :=
  mem_image_vrevPoint.mp hp

theorem mem_image_of_mem {B : Finset (Point n)} {p : Point n} (hp : p ∈ B) :
    vrevPoint p ∈ B.image vrevPoint :=
  Finset.mem_image.mpr ⟨p, hp, rfl⟩

theorem vrevPoint_fst_val (p : Point n) : (vrevPoint p).1.val = n - (p.1.val + 1) := by
  simp [vrevPoint, Fin.val_rev]

end Submission.Obl.ColLt__vert_above_I

open Imo2025P6 Submission.Obl.ColLt__vert_above_I

theorem Submission.ColLt.vert_above_I : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → ∀ (s : Fin n), 1 ≤ s.val → s.val ≤ rstar.val → (∃ i : Fin L, row i = s) → ∀ (c : Fin n), (s, c) ∈ all_black → ∃ (r : Fin n), r.val + 1 = s.val ∧ (r, c) ∈ S := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxI hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    rstar cstar hrcM hiI hjJ s hs1 hsle hiIs c hsc
  classical
  -- ## The reflected board
  set B' : Finset (Point n) := B.image vrevPoint with hB'
  set S' : Finset (Point n) := S.image vrevPoint with hS'
  have hB'card : B'.card = n := by
    rw [hB', Finset.card_image_of_injective _ vrevPoint_injective, hcard]
  have hS'card : S'.card = 2 * n - 2 := by
    rw [hS', Finset.card_image_of_injective _ vrevPoint_injective, hScard]
  have hrowB' : ∀ p ∈ B', ∀ q ∈ B', p.1.val = q.1.val → p = q := by
    intro p hp q hq hpq
    rw [hB'] at hp hq
    obtain ⟨p0, hp0, hpv⟩ := Finset.mem_image.mp hp
    obtain ⟨q0, hq0, hqv⟩ := Finset.mem_image.mp hq
    rw [← hpv, ← hqv] at hpq ⊢
    simp only [vrevPoint_fst] at hpq
    have h1 : p0.1.val = q0.1.val := by
      rw [Fin.val_rev, Fin.val_rev] at hpq
      omega
    have h2 : p0 = q0 := hrowB p0 hp0 q0 hq0 h1
    rw [h2]
  have hcolB' : ∀ p ∈ B', ∀ q ∈ B', p.2.val = q.2.val → p = q := by
    intro p hp q hq hpq
    rw [hB'] at hp hq
    obtain ⟨p0, hp0, hpv⟩ := Finset.mem_image.mp hp
    obtain ⟨q0, hq0, hqv⟩ := Finset.mem_image.mp hq
    rw [← hpv, ← hqv] at hpq ⊢
    simp only [vrevPoint_snd] at hpq
    have h2 : p0 = q0 := hcolB p0 hp0 q0 hq0 hpq
    rw [h2]
  -- ## The reflected chains: the original decreasing chain read backwards is increasing,
  -- the original increasing chain read backwards is decreasing
  set rowI' : Fin D → Fin n := fun i => Fin.rev (row2 (Fin.rev i)) with hrowI'def
  set colI' : Fin D → Fin n := fun i => col2 (Fin.rev i) with hcolI'def
  set rowJ' : Fin L → Fin n := fun i => Fin.rev (row (Fin.rev i)) with hrowJ'def
  set colJ' : Fin L → Fin n := fun i => col (Fin.rev i) with hcolJ'def
  have hmemI' : ∀ i : Fin D, (rowI' i, colI' i) ∈ B' := by
    intro i
    rw [hB']
    refine Finset.mem_image.mpr ⟨(row2 (Fin.rev i), col2 (Fin.rev i)), hmem2 _, ?_⟩
    simp [vrevPoint, hrowI'def, hcolI'def]
  have hrowI' : ∀ i j : Fin D, i < j → rowI' i < rowI' j := by
    intro i j hij
    have hji : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    exact Fin.rev_lt_rev.mpr (hrow2 _ _ hji)
  have hcolI' : ∀ i j : Fin D, i < j → colI' i < colI' j := by
    intro i j hij
    exact hcol2 _ _ (Fin.rev_lt_rev.mpr hij)
  have hmemJ' : ∀ i : Fin L, (rowJ' i, colJ' i) ∈ B' := by
    intro i
    rw [hB']
    refine Finset.mem_image.mpr ⟨(row (Fin.rev i), col (Fin.rev i)), hmem _, ?_⟩
    simp [vrevPoint, hrowJ'def, hcolJ'def]
  have hrowJ' : ∀ i j : Fin L, i < j → rowJ' i < rowJ' j := by
    intro i j hij
    have hji : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
    exact Fin.rev_lt_rev.mpr (hrowI _ _ hji)
  have hcolJ' : ∀ i j : Fin L, i < j → colJ' j < colJ' i := by
    intro i j hij
    exact hcolI _ _ (Fin.rev_lt_rev.mpr hij)
  -- ## Maximality transfers
  have hmaxI' : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i : Fin L', (row' i, col' i) ∈ B') →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ D := by
    intro L' row' col' hmem' hrow' hcol'
    set row3 : Fin L' → Fin n := fun i => Fin.rev (row' (Fin.rev i)) with hrow3def
    set col3 : Fin L' → Fin n := fun i => col' (Fin.rev i) with hcol3def
    have hmem3 : ∀ i : Fin L', (row3 i, col3 i) ∈ B := by
      intro i
      have h := hmem' (Fin.rev i)
      rw [hB'] at h
      simpa [vrevPoint, hrow3def, hcol3def] using (mem_image_vrevPoint.mp h)
    have hrow3 : ∀ i j : Fin L', i < j → row3 i < row3 j := by
      intro i j hij
      have hji : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
      exact Fin.rev_lt_rev.mpr (hrow' _ _ hji)
    have hcol3 : ∀ i j : Fin L', i < j → col3 j < col3 i := by
      intro i j hij
      exact hcol' _ _ (Fin.rev_lt_rev.mpr hij)
    exact hmaxD L' row3 col3 hmem3 hrow3 hcol3
  have hmaxD' : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i : Fin D', (row' i, col' i) ∈ B') →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ L := by
    intro D' row' col' hmem' hrow' hcol'
    set row3 : Fin D' → Fin n := fun i => Fin.rev (row' (Fin.rev i)) with hrow3def
    set col3 : Fin D' → Fin n := fun i => col' (Fin.rev i) with hcol3def
    have hmem3 : ∀ i : Fin D', (row3 i, col3 i) ∈ B := by
      intro i
      have h := hmem' (Fin.rev i)
      rw [hB'] at h
      simpa [vrevPoint, hrow3def, hcol3def] using (mem_image_vrevPoint.mp h)
    have hrow3 : ∀ i j : Fin D', i < j → row3 i < row3 j := by
      intro i j hij
      have hji : Fin.rev j < Fin.rev i := Fin.rev_lt_rev.mpr hij
      exact Fin.rev_lt_rev.mpr (hrow' _ _ hji)
    have hcol3 : ∀ i j : Fin D', i < j → col3 i < col3 j := by
      intro i j hij
      exact hcol' _ _ (Fin.rev_lt_rev.mpr hij)
    exact hmaxI D' row3 col3 hmem3 hrow3 hcol3
  have hLD' : D + L = n + 1 := by omega
  -- ## The reflected degree set
  have hSB' : ∀ z ∈ S', z ∉ B' := by
    intro z hz hzB
    rw [hS'] at hz
    rw [hB'] at hzB
    obtain ⟨w, hwS, rfl⟩ := Finset.mem_image.mp hz
    have hwB : w ∈ B := by
      obtain ⟨q, hqB, hqw⟩ := Finset.mem_image.mp hzB
      have : q = w := vrevPoint_injective hqw
      rwa [this] at hqB
    exact hSB w hwS hwB
  have hleft' : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B' → 0 < c.val →
      ∃! z ∈ S', z.1 = r ∧ z.2.val < c.val := by
    intro r c hrc hc
    rw [hB'] at hrc
    obtain ⟨p, hpB, hpv⟩ := Finset.mem_image.mp hrc
    have hp : p = vrevPoint (r, c) := vrevPoint_eq_iff.mp hpv
    have hbc : vrevPoint (r, c) ∈ B := by rwa [← hp]
    obtain ⟨z, ⟨hzS, hz1, hz2⟩, huniq⟩ := hleft (Fin.rev r) c hbc hc
    refine ⟨vrevPoint z, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hS']; exact mem_image_of_mem hzS
    · simp [vrevPoint, hz1]
    · simpa [vrevPoint] using hz2
    · intro y hy
      obtain ⟨hyS', hy1, hy2⟩ := hy
      rw [hS'] at hyS'
      obtain ⟨w, hwS, hwy⟩ := Finset.mem_image.mp hyS'
      have hw : w = vrevPoint y := vrevPoint_eq_iff.mp hwy
      have hw1 : w.1 = Fin.rev r := by rw [hw]; simp [vrevPoint, hy1]
      have hw2 : w.2.val < c.val := by rw [hw]; simpa [vrevPoint] using hy2
      have hwz : w = z := huniq w ⟨hwS, hw1, hw2⟩
      rw [← hwy, hwz]
  have hright' : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B' → c.val < n - 1 →
      ∃! z ∈ S', z.1 = r ∧ c.val < z.2.val := by
    intro r c hrc hc
    rw [hB'] at hrc
    obtain ⟨p, hpB, hpv⟩ := Finset.mem_image.mp hrc
    have hp : p = vrevPoint (r, c) := vrevPoint_eq_iff.mp hpv
    have hbc : vrevPoint (r, c) ∈ B := by rwa [← hp]
    obtain ⟨z, ⟨hzS, hz1, hz2⟩, huniq⟩ := hright (Fin.rev r) c hbc hc
    refine ⟨vrevPoint z, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hS']; exact mem_image_of_mem hzS
    · simp [vrevPoint, hz1]
    · simpa [vrevPoint] using hz2
    · intro y hy
      obtain ⟨hyS', hy1, hy2⟩ := hy
      rw [hS'] at hyS'
      obtain ⟨w, hwS, hwy⟩ := Finset.mem_image.mp hyS'
      have hw : w = vrevPoint y := vrevPoint_eq_iff.mp hwy
      have hw1 : w.1 = Fin.rev r := by rw [hw]; simp [vrevPoint, hy1]
      have hw2 : c.val < w.2.val := by rw [hw]; simpa [vrevPoint] using hy2
      have hwz : w = z := huniq w ⟨hwS, hw1, hw2⟩
      rw [← hwy, hwz]
  have habove' : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B' → 0 < r.val →
      ∃! z ∈ S', z.2 = c ∧ z.1.val < r.val := by
    intro r c hrc hr
    rw [hB'] at hrc
    obtain ⟨p, hpB, hpv⟩ := Finset.mem_image.mp hrc
    have hp : p = vrevPoint (r, c) := vrevPoint_eq_iff.mp hpv
    have hbc : vrevPoint (r, c) ∈ B := by rwa [← hp]
    have hrn : (Fin.rev r).val < n - 1 := by
      rw [Fin.val_rev]; omega
    obtain ⟨z, ⟨hzS, hz2, hz1⟩, huniq⟩ := hbelow (Fin.rev r) c hbc hrn
    refine ⟨vrevPoint z, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hS']; exact mem_image_of_mem hzS
    · simpa [vrevPoint] using hz2
    · rw [vrevPoint_fst_val]
      rw [Fin.val_rev] at hz1
      omega
    · intro y hy
      obtain ⟨hyS', hy2, hy1⟩ := hy
      rw [hS'] at hyS'
      obtain ⟨w, hwS, hwy⟩ := Finset.mem_image.mp hyS'
      have hw : w = vrevPoint y := vrevPoint_eq_iff.mp hwy
      have hw2 : w.2 = c := by rw [hw]; simpa [vrevPoint] using hy2
      have hw1 : (Fin.rev r).val < w.1.val := by
        have hyw : y = vrevPoint w := by rw [hw]; exact (vrevPoint_involutive y).symm
        rw [hyw] at hy1
        simp only [vrevPoint_fst, Fin.val_rev] at hy1
        rw [Fin.val_rev]
        omega
      have hwz : w = z := huniq w ⟨hwS, hw2, hw1⟩
      rw [← hwy, hwz]
  have hbelow' : ∀ (r : Fin n) (c : Fin n), (r, c) ∈ B' → r.val < n - 1 →
      ∃! z ∈ S', z.2 = c ∧ r.val < z.1.val := by
    intro r c hrc hr
    rw [hB'] at hrc
    obtain ⟨p, hpB, hpv⟩ := Finset.mem_image.mp hrc
    have hp : p = vrevPoint (r, c) := vrevPoint_eq_iff.mp hpv
    have hbc : vrevPoint (r, c) ∈ B := by rwa [← hp]
    have hrn : 0 < (Fin.rev r).val := by
      rw [Fin.val_rev]; omega
    obtain ⟨z, ⟨hzS, hz2, hz1⟩, huniq⟩ := habove (Fin.rev r) c hbc hrn
    refine ⟨vrevPoint z, ⟨?_, ?_, ?_⟩, ?_⟩
    · rw [hS']; exact mem_image_of_mem hzS
    · simpa [vrevPoint] using hz2
    · rw [vrevPoint_fst_val]
      rw [Fin.val_rev] at hz1
      omega
    · intro y hy
      obtain ⟨hyS', hy2, hy1⟩ := hy
      rw [hS'] at hyS'
      obtain ⟨w, hwS, hwy⟩ := Finset.mem_image.mp hyS'
      have hw : w = vrevPoint y := vrevPoint_eq_iff.mp hwy
      have hw2 : w.2 = c := by rw [hw]; simpa [vrevPoint] using hy2
      have hw1 : w.1.val < (Fin.rev r).val := by
        have hyw : y = vrevPoint w := by rw [hw]; exact (vrevPoint_involutive y).symm
        rw [hyw] at hy1
        simp only [vrevPoint_fst, Fin.val_rev] at hy1
        rw [Fin.val_rev]
        omega
      have hwz : w = z := huniq w ⟨hwS, hw2, hw1⟩
      rw [← hwy, hwz]
  -- ## The pivot on both reflected chains
  have hrcM' : (Fin.rev rstar, cstar) ∈ B' := by
    rw [hB']
    exact mem_image_of_mem hrcM
  have hiI' : ∃ i : Fin D, rowI' i = Fin.rev rstar ∧ colI' i = cstar := by
    obtain ⟨j, hj1, hj2⟩ := hjJ
    refine ⟨Fin.rev j, ?_, ?_⟩
    · simp [rowI', hj1]
    · simp [colI', hj2]
  have hjJ' : ∃ j : Fin L, rowJ' j = Fin.rev rstar ∧ colJ' j = cstar := by
    obtain ⟨i, hi1, hi2⟩ := hiI
    refine ⟨Fin.rev i, ?_, ?_⟩
    · simp [rowJ', hi1]
    · simp [colJ', hi2]
  -- ## Apply Claim B to the reflected board at row `rev s`
  have hs'1 : (Fin.rev rstar).val ≤ (Fin.rev s).val := by
    rw [Fin.val_rev, Fin.val_rev]
    omega
  have hs'2 : (Fin.rev s).val ≤ n - 2 := by
    rw [Fin.val_rev]
    omega
  have hsc' : (Fin.rev s, c) ∈ B' := by
    rw [hB']
    exact mem_image_of_mem hsc
  have key := @Submission.ColLt.vert_below n inst h2 B' hB'card hrowB' hcolB'
    D L rowI' colI' rowJ' colJ'
    hmemI' hrowI' hcolI' hmemJ' hrowJ' hcolJ'
    hmaxI' hmaxD' hLD' S' hS'card hSB'
    hleft' hright' habove' hbelow'
    (Fin.rev rstar) cstar hrcM' hiI' hjJ' (Fin.rev s) hs'1 hs'2 c hsc'
  obtain ⟨r', hr'val, hr'S'⟩ := key
  refine ⟨Fin.rev r', ?_, ?_⟩
  · rw [Fin.val_rev, hr'val, Fin.val_rev]
    omega
  · rw [hS'] at hr'S'
    obtain ⟨w, hwS, hwy⟩ := Finset.mem_image.mp hr'S'
    have hw : w = vrevPoint (r', c) := vrevPoint_eq_iff.mp hwy
    rw [hw] at hwS
    simpa [vrevPoint] using hwS
