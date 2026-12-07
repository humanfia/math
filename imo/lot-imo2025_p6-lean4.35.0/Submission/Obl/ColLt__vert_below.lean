import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
import Submission.Lib.TightStructure
set_option linter.unusedVariables false

/-!
# `Submission.ColLt.vert_below`

Claim B of the V-set identification (mirror of Claim A): if `(r*, c*)` is the shared cell of
the tight board, then for every row `s` with `r* ≤ s ≤ n-2` the cell directly below the black
cell of row `s` belongs to `S`.

The proof is the row identification of the degree set below the cut: for a row `k > r*` the
cell `(k, σ (k-1))` lies in `S`, where `σ r` is the black column of row `r`.  This is the
`keyB` induction of the accepted `Submission.TightSep.cross_hi_lo` (o067): the unique `S`-cell
below the black cell of column `σ ⟨k-1⟩` is in row `k`, since any lower row would give, with
the induction hypothesis, two distinct `S`-cells of one row on the same side of that row's
black cell.

Only this file and `Submission/Obl/ColLt__vert_below/` belong to this obligation.
-/

namespace Submission.Obl.ColLt__vert_below

open Imo2025P6

end Submission.Obl.ColLt__vert_below

theorem Submission.ColLt.vert_below : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → ∀ (s : Fin n), rstar.val ≤ s.val → s.val ≤ n - 2 → ∀ (c : Fin n), (s, c) ∈ all_black → ∃ (r : Fin n), r.val = s.val + 1 ∧ (r, c) ∈ S := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    rstar cstar hrcM hiI hjJ s hsr hsle c hsc
  classical
  -- the frozen hypotheses are in `.val` form; the library wants `Fin` equality
  have hrowB' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowB p hp q hq (by rw [h])
  have hcolB' : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcolB p hp q hq (by rw [h])
  -- ## The black cells of the rows: a function `σ` with graph `B`
  have hrow_ex : ∀ r : Fin n, ∃ c : Fin n, (r, c) ∈ B :=
    fun r => Submission.Lib.FoolingStructure.exists_black_row hcard hrowB' r
  choose σ hσ using hrow_ex
  have hσgraph : ∀ r c, (r, c) ∈ B → c = σ r := by
    intro r c hrc
    exact congrArg Prod.snd (hrowB' (r, c) hrc (r, σ r) (hσ r) rfl)
  have hσinj : Function.Injective σ := by
    intro r r' h
    have he : (r, σ r) = (r', σ r') :=
      hcolB' (r, σ r) (hσ r) (r', σ r') (hσ r') (by rw [h])
    exact congrArg Prod.fst he
  -- ## Two distinct `S`-cells of one row lie on opposite sides of the row black
  have sides_row : ∀ (r : Fin n) (u v : Imo2025P6.Point n), u ∈ S → v ∈ S →
      u.1 = r → v.1 = r → u ≠ v →
      (u.2.val < (σ r).val ∧ (σ r).val < v.2.val) ∨
      (v.2.val < (σ r).val ∧ (σ r).val < u.2.val) := by
    intro r u v hu hv hu1 hv1 huv
    have hune : u.2 ≠ σ r := by
      intro h
      have hub : u ∈ B := by
        have : u = (r, σ r) := Prod.ext hu1 h
        rw [this]; exact hσ r
      exact hSB u hu hub
    have hvne : v.2 ≠ σ r := by
      intro h
      have hvb : v ∈ B := by
        have : v = (r, σ r) := Prod.ext hv1 h
        rw [this]; exact hσ r
      exact hSB v hv hvb
    have hu_side : u.2.val < (σ r).val ∨ (σ r).val < u.2.val := by
      rcases lt_trichotomy u.2.val (σ r).val with h | h | h
      · exact Or.inl h
      · exact absurd (Fin.ext h) hune
      · exact Or.inr h
    have hv_side : v.2.val < (σ r).val ∨ (σ r).val < v.2.val := by
      rcases lt_trichotomy v.2.val (σ r).val with h | h | h
      · exact Or.inl h
      · exact absurd (Fin.ext h) hvne
      · exact Or.inr h
    have huniqL : ∀ p q : Imo2025P6.Point n, p ∈ S → q ∈ S → p.1 = r → q.1 = r →
        p.2.val < (σ r).val → q.2.val < (σ r).val → p = q := by
      intro p q hp hq hp1 hq1 hp2 hq2
      obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hleft r (σ r) (hσ r) (by omega)
      rw [hwu p ⟨hp, hp1, hp2⟩, hwu q ⟨hq, hq1, hq2⟩]
    have huniqR : ∀ p q : Imo2025P6.Point n, p ∈ S → q ∈ S → p.1 = r → q.1 = r →
        (σ r).val < p.2.val → (σ r).val < q.2.val → p = q := by
      intro p q hp hq hp1 hq1 hp2 hq2
      obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hright r (σ r) (hσ r) (by omega)
      rw [hwu p ⟨hp, hp1, hp2⟩, hwu q ⟨hq, hq1, hq2⟩]
    rcases hu_side with hu' | hu' <;> rcases hv_side with hv' | hv'
    · exact absurd (huniqL u v hu hv hu1 hv1 hu' hv') huv
    · exact Or.inl ⟨hu', hv'⟩
    · exact Or.inr ⟨hv', hu'⟩
    · exact absurd (huniqR u v hu hv hu1 hv1 hu' hv') huv
  -- ## The pivot `(r*, c*)`: by hypothesis on both chains
  obtain ⟨i₀, hi₁, hi₂⟩ := hiI
  obtain ⟨j₀, hj₁, hj₂⟩ := hjJ
  have hIA : rstar ∈ Submission.Lib.TightStructure.chainRows row :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i₀, hi₁⟩
  have hJB : rstar ∈ Submission.Lib.TightStructure.chainRows row2 :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j₀, hj₁⟩
  have hσrstar : σ rstar = cstar := (hσgraph rstar cstar hrcM).symm
  have hcover : ∀ r : Fin n,
      r ∈ Submission.Lib.TightStructure.chainRows row ∨
        r ∈ Submission.Lib.TightStructure.chainRows row2 :=
    fun r => Submission.Lib.TightStructure.tight_row_cover (B := B) hcard hrowB hrowI hcolI
      hmem hrow2 hcol2 hmem2 hLD r
  obtain ⟨hside1, hside2, hside3, hside4⟩ :=
    Submission.Lib.TightStructure.sigma_side (B := B) (σ := σ) hσgraph hmem hrowI hcolI
      hmem2 hrow2 hcol2 hIA hJB hσrstar
  -- ## `σ` monotonicity below the pivot (strict forms)
  have below_side : ∀ (s r : Fin n), rstar ≤ s → s < r →
      (r ∈ Submission.Lib.TightStructure.chainRows row → σ s < σ r) ∧
      (r ∈ Submission.Lib.TightStructure.chainRows row2 → σ r < σ s) := by
    intro s r hsr' hsr2
    refine ⟨?_, ?_⟩
    · intro hrI
      rcases lt_or_eq_of_le hsr' with hs | hs
      · rcases hcover s with hsI | hsJ
        · exact Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrowI hcolI
            hsI hrI hsr2
        · have h1 := hside4 s hsJ hs
          have h2 := hside3 r hrI (lt_of_le_of_lt hsr' hsr2)
          omega
      · subst hs
        rw [hσrstar]
        exact hside3 r hrI hsr2
    · intro hrJ
      rcases lt_or_eq_of_le hsr' with hs | hs
      · rcases hcover s with hsI | hsJ
        · have h1 := hside3 s hsI hs
          have h2 := hside4 r hrJ (lt_of_le_of_lt hsr' hsr2)
          omega
        · exact Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2
            hsJ hrJ hsr2
      · subst hs
        rw [hσrstar]
        exact hside4 r hrJ hsr2
  -- ## Row identification of the degree set, below the pivot:
  --     for `rstar < k < n` the cell `(k, σ (k-1))` is in `S`.
  have keyB : ∀ (k : ℕ) (hk : rstar.val < k) (hkn : k < n),
      ((⟨k, hkn⟩ : Fin n), σ ⟨k - 1, by omega⟩) ∈ S := by
    have aux : ∀ (d : ℕ) (k : ℕ) (hd : n - k ≤ d) (hk : rstar.val < k) (hkn : k < n),
        ((⟨k, hkn⟩ : Fin n), σ ⟨k - 1, Nat.lt_of_le_of_lt (Nat.sub_le k 1) hkn⟩) ∈ S := by
      intro d
      induction d using Nat.strong_induction_on with
      | _ d ih =>
        intro k hd hk hkn
        set m : Fin n := ⟨k - 1, by omega⟩ with hm
        -- the unique `S`-cell below the black cell of column `σ m`
        obtain ⟨w, ⟨hwS, hwc, hwgt⟩, hwu⟩ :=
          hbelow m (σ m) (hσ m) (by rw [hm]; show k - 1 < n - 1; omega)
        have hwgt' : k - 1 < w.1.val := hwgt
        have hgoal : w.1.val = k := by
          by_contra hne
          have hwge : k + 1 ≤ w.1.val := by omega
          -- the induction hypothesis puts `(w.1, σ (w.1-1))` in `S`
          have hIH : ((⟨w.1.val, w.1.isLt⟩ : Fin n), σ ⟨w.1.val - 1, by omega⟩) ∈ S :=
            ih (n - w.1.val) (by omega) w.1.val le_rfl (by omega) w.1.isLt
          have hvS : ((⟨w.1.val, w.1.isLt⟩ : Fin n), σ ⟨w.1.val - 1, by omega⟩) ∈ S := hIH
          have hne' : w ≠ ((⟨w.1.val, w.1.isLt⟩ : Fin n), σ ⟨w.1.val - 1, by omega⟩) := by
            intro h
            have h2 : σ m = σ (⟨w.1.val - 1, by omega⟩ : Fin n) := by
              rw [← hwc, congrArg Prod.snd h]
            have hval := congrArg Fin.val (hσinj h2)
            rw [hm] at hval
            simp only at hval
            omega
          have hsides := sides_row w.1 w
            ((⟨w.1.val, w.1.isLt⟩ : Fin n), σ ⟨w.1.val - 1, by omega⟩)
            hwS hvS rfl (Fin.ext rfl) hne'
          have h1 := below_side m w.1 (by rw [hm]; show rstar.val ≤ k - 1; omega)
            (by rw [hm]; show k - 1 < w.1.val; omega)
          have h2 := below_side (⟨w.1.val - 1, by omega⟩ : Fin n) w.1
            (by show rstar.val ≤ w.1.val - 1; omega)
            (by show w.1.val - 1 < w.1.val; omega)
          rcases hcover w.1 with hI | hJ
          · have hA := h1.1 hI
            have hB := h2.1 hI
            rw [hwc] at hsides
            have hA' : (σ m).val < (σ w.1).val := hA
            have hB' : (σ ⟨w.1.val - 1, by omega⟩).val < (σ w.1).val := hB
            rcases hsides with ⟨-, h2'⟩ | ⟨-, h2'⟩
            · exact absurd hB' (not_lt.mpr h2'.le)
            · exact absurd hA' (not_lt.mpr h2'.le)
          · have hA := h1.2 hJ
            have hB := h2.2 hJ
            rw [hwc] at hsides
            have hA' : (σ w.1).val < (σ m).val := hA
            have hB' : (σ w.1).val < (σ ⟨w.1.val - 1, by omega⟩).val := hB
            rcases hsides with ⟨h1', -⟩ | ⟨h1', -⟩
            · exact absurd hA' (not_lt.mpr h1'.le)
            · exact absurd hB' (not_lt.mpr h1'.le)
        have hw_eq : w = ((⟨k, hkn⟩ : Fin n), σ ⟨k - 1, by omega⟩) := by
          refine Prod.ext (Fin.ext hgoal) ?_
          rw [hwc, hm]
        rw [← hw_eq]
        exact hwS
    intro k hk hkn
    exact aux (n - k) k le_rfl hk hkn
  -- ## Conclusion: the black cell of row `s` has its below neighbour in `S`
  have hkval : rstar.val < s.val + 1 := by omega
  have hkn : s.val + 1 < n := by omega
  have hcellS : ((⟨s.val + 1, hkn⟩ : Fin n), σ s) ∈ S := by
    have h := keyB (s.val + 1) hkval hkn
    have hsub : (⟨s.val + 1 - 1, by omega⟩ : Fin n) = s := by
      apply Fin.ext
      simp
    rwa [hsub] at h
  refine ⟨⟨s.val + 1, hkn⟩, rfl, ?_⟩
  simpa [(hσgraph s c hsc)] using hcellS
