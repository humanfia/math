import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
import Submission.Lib.TightStructure
set_option linter.unusedVariables false

/-!
# `Submission.TightSep.cross_hi_lo`

Crossing lemma, crossed case, in a *tight* board (`L + D = n + 1`).

Write `σ r` for the black column of row `r` (every row has exactly one black cell).  The
hypothesis says that the black cell of row `z.1` is strictly right of both columns `z.2`,
`z'.2` and that the black cell of row `z'.1` is strictly left of both.  Then some black cell
of column `z.2` or `z'.2` has its row between `z.1` and `z'.1`.

The proof uses the sharp form of the tight structure: in a tight board the two maximum chains
(`I` increasing, `J` decreasing) cover all rows and meet in one cell `(r*, c*)`
(`TightStructure.tight_row_cover`, `exists_shared_cell`), `σ` is increasing along `I` and
decreasing along `J` (`sigma_lt_of_I_rows`, `sigma_lt_of_J_rows`) and the quadrant facts
`sigma_side` hold.  The one genuinely new ingredient is the *row identification* of the
degree set: for a row `r < r*` the cell `(r, σ (r+1))` lies in `S`, and for `r > r*` the cell
`(r, σ (r-1))` lies in `S`.  It is proved here by the two induction arguments `keyA` / `keyB`
(the "S-cell of a row sits either next to the row black or in the black column of a
neighbouring row" argument): the unique `S`-cell above the black cell of column `σ s` must be
in the row just above `s`, because otherwise it and the induction hypothesis would give two
`S`-cells of one row on the same side of that row's black cell.
-/

namespace Submission.Obl.TightSep__cross_hi_lo

open Imo2025P6

end Submission.Obl.TightSep__cross_hi_lo

theorem Submission.TightSep.cross_hi_lo : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → max z.2.val z'.2.val < brow.2.val → brow2.2.val < min z.2.val z'.2.val → ((∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val) ∨ (∃ b : Imo2025P6.Point n, b ∈ all_black ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val ∧ b.1.val ≤ z'.1.val)) := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    z hzS z' hz'S hne hrowlt hcolne brow hbrowM hbrowr brow2 hbrow2M hbrow2r hmaxb hminb2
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
  -- `brow` and `brow2` are the row blacks of `z.1` and `z'.1`
  have hbrow_eq : brow = (z.1, σ z.1) :=
    Submission.Lib.FoolingStructure.eq_of_mem_row (hσ z.1) hrowB' hbrowM hbrowr
  have hbrow2_eq : brow2 = (z'.1, σ z'.1) :=
    Submission.Lib.FoolingStructure.eq_of_mem_row (hσ z'.1) hrowB' hbrow2M hbrow2r
  have hmaxb' : max z.2.val z'.2.val < (σ z.1).val := by
    rw [hbrow_eq] at hmaxb; exact hmaxb
  have hminb2' : (σ z'.1).val < min z.2.val z'.2.val := by
    rw [hbrow2_eq] at hminb2; exact hminb2
  have hminmax : min z.2.val z'.2.val ≤ max z.2.val z'.2.val :=
    le_trans (min_le_left _ _) (le_max_left _ _)
  have hσlt : (σ z'.1).val < (σ z.1).val :=
    lt_of_lt_of_le hminb2' (le_trans hminmax hmaxb'.le)
  have hzcol_lt : z.2.val < (σ z.1).val := lt_of_le_of_lt (le_max_left _ _) hmaxb'
  have hz'col_gt : (σ z'.1).val < z'.2.val := lt_of_lt_of_le hminb2' (min_le_right _ _)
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
  -- ## The pivot `(r*, c*)`: the shared cell of the two chains
  obtain ⟨x, hxmem, hxuniq⟩ := Submission.Lib.TightStructure.exists_shared_cell
    (B := B) hcard hrowI hcolI hmem hrow2 hcol2 hmem2 hLD
  obtain ⟨hx1, hx2⟩ := Finset.mem_inter.mp hxmem
  obtain ⟨i₀, -, hi₀⟩ := Finset.mem_image.mp hx1
  obtain ⟨j₀, -, hj₀⟩ := Finset.mem_image.mp hx2
  set rstar : Fin n := x.1 with hrstar
  set cstar : Fin n := x.2 with hcstar
  have hrow_i : row i₀ = rstar := by rw [hrstar]; exact congrArg Prod.fst hi₀.symm ▸ rfl
  have hcol_i : col i₀ = cstar := by rw [hcstar]; exact congrArg Prod.snd hi₀.symm ▸ rfl
  have hrow_j : row2 j₀ = rstar := by rw [hrstar]; exact congrArg Prod.fst hj₀.symm ▸ rfl
  have hrstar_I : rstar ∈ Submission.Lib.TightStructure.chainRows row :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i₀, hrow_i⟩
  have hrstar_J : rstar ∈ Submission.Lib.TightStructure.chainRows row2 :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j₀, hrow_j⟩
  have hσrstar : σ rstar = cstar := by
    have h := Submission.Lib.TightStructure.col_eq_sigma (B := B) hσgraph hmem i₀
    rw [hcol_i, hrow_i] at h
    exact h.symm
  have hcover : ∀ r : Fin n,
      r ∈ Submission.Lib.TightStructure.chainRows row ∨
        r ∈ Submission.Lib.TightStructure.chainRows row2 :=
    fun r => Submission.Lib.TightStructure.tight_row_cover (B := B) hcard hrowB hrowI hcolI
      hmem hrow2 hcol2 hmem2 hLD r
  obtain ⟨hside1, hside2, hside3, hside4⟩ :=
    Submission.Lib.TightStructure.sigma_side (B := B) (σ := σ) hσgraph hmem hrowI hcolI
      hmem2 hrow2 hcol2 hrstar_I hrstar_J hσrstar
  -- ## `σ` monotonicity relative to the pivot (strict forms)
  have above_side : ∀ (r s : Fin n), r < s → s ≤ rstar →
      (r ∈ Submission.Lib.TightStructure.chainRows row → σ r < σ s) ∧
      (r ∈ Submission.Lib.TightStructure.chainRows row2 → σ s < σ r) := by
    intro r s hrs hsr
    refine ⟨?_, ?_⟩
    · intro hrI
      rcases lt_or_eq_of_le hsr with hs | hs
      · rcases hcover s with hsI | hsJ
        · exact Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrowI hcolI
            hrI hsI hrs
        · have h1 := hside1 r hrI (lt_trans hrs hs)
          have h2 := hside2 s hsJ hs
          omega
      · subst hs
        rw [hσrstar]
        exact hside1 r hrI hrs
    · intro hrJ
      rcases lt_or_eq_of_le hsr with hs | hs
      · rcases hcover s with hsI | hsJ
        · have h1 := hside2 r hrJ (lt_trans hrs hs)
          have h2 := hside1 s hsI hs
          omega
        · exact Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2
            hrJ hsJ hrs
      · subst hs
        rw [hσrstar]
        exact hside2 r hrJ hrs
  have below_side : ∀ (s r : Fin n), rstar ≤ s → s < r →
      (r ∈ Submission.Lib.TightStructure.chainRows row → σ s < σ r) ∧
      (r ∈ Submission.Lib.TightStructure.chainRows row2 → σ r < σ s) := by
    intro s r hsr hsr2
    refine ⟨?_, ?_⟩
    · intro hrI
      rcases lt_or_eq_of_le hsr with hs | hs
      · rcases hcover s with hsI | hsJ
        · exact Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrowI hcolI
            hsI hrI hsr2
        · have h1 := hside4 s hsJ hs
          have h2 := hside3 r hrI (lt_of_le_of_lt hsr hsr2)
          omega
      · subst hs
        rw [hσrstar]
        exact hside3 r hrI hsr2
    · intro hrJ
      rcases lt_or_eq_of_le hsr with hs | hs
      · rcases hcover s with hsI | hsJ
        · have h1 := hside3 s hsI hs
          have h2 := hside4 r hrJ (lt_of_le_of_lt hsr hsr2)
          omega
        · exact Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2
            hsJ hrJ hsr2
      · subst hs
        rw [hσrstar]
        exact hside4 r hrJ hsr2
  -- ## Row identification of the degree set, above the pivot:
  --     for `k < rstar` the cell `(k, σ (k+1))` is in `S`.
  have keyA : ∀ (k : ℕ) (hkn : k < n) (hk : k < rstar.val),
      ((⟨k, hkn⟩ : Fin n), σ ⟨k + 1, by omega⟩) ∈ S := by
    intro k hkn hk
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      have hk1n : k + 1 < n := by omega
      set sF : Fin n := ⟨k + 1, hk1n⟩ with hsF
      -- the unique `S`-cell above the black cell of column `σ sF`
      obtain ⟨w, ⟨hwS, hwc, hwlt⟩, hwu⟩ := habove sF (σ sF) (hσ sF) (by rw [hsF]; show 0 < k + 1; omega)
      have hwlt' : w.1.val < k + 1 := hwlt
      have hgoal : w.1.val = k := by
        by_contra hne
        -- the induction hypothesis puts `(w.1, σ (w.1+1))` in `S`
        have hwltk : w.1.val < k := by omega
        have hIH : ((⟨w.1.val, w.1.isLt⟩ : Fin n), σ ⟨w.1.val + 1, by omega⟩) ∈ S :=
          ih w.1.val hwltk (by omega) (by omega)
        have hvS : ((⟨w.1.val, w.1.isLt⟩ : Fin n), σ ⟨w.1.val + 1, by omega⟩) ∈ S := hIH
        have hne' : w ≠ ((⟨w.1.val, w.1.isLt⟩ : Fin n), σ ⟨w.1.val + 1, by omega⟩) := by
          intro h
          have h2 : σ sF = σ (⟨w.1.val + 1, by omega⟩ : Fin n) := by
            rw [← hwc, congrArg Prod.snd h]
          have hval := congrArg Fin.val (hσinj h2)
          rw [hsF] at hval
          simp only at hval
          omega
        have hsides := sides_row w.1 w
          ((⟨w.1.val, w.1.isLt⟩ : Fin n), σ ⟨w.1.val + 1, by omega⟩)
          hwS hvS rfl (Fin.ext rfl) hne'
        -- both cells are on the same side of `σ w.1`
        have h1 := above_side w.1 sF (by rw [hsF]; show w.1.val < k + 1; omega)
          (by rw [hsF]; show k + 1 ≤ rstar.val; omega)
        have h2 := above_side w.1 (⟨w.1.val + 1, by omega⟩ : Fin n)
          (by show w.1.val < w.1.val + 1; omega) (by show w.1.val + 1 ≤ rstar.val; omega)
        rcases hcover w.1 with hI | hJ
        · have hA := h1.1 hI
          have hB := h2.1 hI
          rw [hwc] at hsides
          have hA' : (σ w.1).val < (σ sF).val := hA
          have hB' : (σ w.1).val < (σ ⟨w.1.val + 1, by omega⟩).val := hB
          rcases hsides with ⟨h1', -⟩ | ⟨h1', -⟩
          · exact absurd hA' (not_lt.mpr h1'.le)
          · exact absurd hB' (not_lt.mpr h1'.le)
        · have hA := h1.2 hJ
          have hB := h2.2 hJ
          rw [hwc] at hsides
          have hA' : (σ sF).val < (σ w.1).val := hA
          have hB' : (σ ⟨w.1.val + 1, by omega⟩).val < (σ w.1).val := hB
          rcases hsides with ⟨-, h2'⟩ | ⟨-, h2'⟩
          · exact absurd hB' (not_lt.mpr h2'.le)
          · exact absurd hA' (not_lt.mpr h2'.le)
      -- conclude
      have hw_eq : w = ((⟨k, hkn⟩ : Fin n), σ ⟨k + 1, by omega⟩) := by
        refine Prod.ext (Fin.ext hgoal) ?_
        rw [hwc, hsF]
      rw [← hw_eq]
      exact hwS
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
  -- ## The witness through the black cell of `z'.1`'s column
  have wit_b : z'.1 ∈ Submission.Lib.TightStructure.chainRows row2 → rstar < z'.1 →
      ∃ b : Imo2025P6.Point n, b ∈ B ∧ b.2 = z'.2 ∧ z.1.val ≤ b.1.val ∧
        b.1.val ≤ z'.1.val := by
    intro hbJ hbgt
    have hsb : (σ z'.1).val < cstar.val := hside4 z'.1 hbJ hbgt
    set m : Fin n := ⟨z'.1.val - 1, by omega⟩ with hm
    have hprev : (σ z'.1).val < (σ m).val := by
      have hmge : rstar.val ≤ m.val := by rw [hm]; simp; omega
      rcases lt_or_eq_of_le hmge with h | h
      · rcases hcover m with hmI | hmJ
        · have h1 := hside3 m hmI h
          omega
        · have h1 := Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2
            hcol2 hmJ hbJ (by rw [hm]; show z'.1.val - 1 < z'.1.val; omega)
          omega
      · have hmeq : m = rstar := Fin.ext h.symm
        rw [hmeq, hσrstar]
        exact hsb
    -- the cell `(z'.1, σ m)` is the unique right cell of row `z'.1`
    have hcellS : ((⟨z'.1.val, z'.1.isLt⟩ : Fin n), σ m) ∈ S :=
      keyB z'.1.val hbgt z'.1.isLt
    have hz'P : z' ∈ S ∧ z'.1 = (⟨z'.1.val, z'.1.isLt⟩ : Fin n) ∧ (σ z'.1).val < z'.2.val :=
      ⟨hz'S, Fin.ext rfl, hz'col_gt⟩
    obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hright z'.1 (σ z'.1) (hσ z'.1) (by omega)
    have hzeq : z' = w := hwu z' hz'P
    have hcelleq : ((⟨z'.1.val, z'.1.isLt⟩ : Fin n), σ m) = w :=
      hwu _ ⟨hcellS, Fin.ext rfl, hprev⟩
    have hcol : (σ m) = z'.2 := (congrArg Prod.snd (hzeq.trans hcelleq.symm)).symm
    exact ⟨(m, σ m), hσ m, hcol, by rw [hm]; show z.1.val ≤ z'.1.val - 1; omega,
      by rw [hm]; show z'.1.val - 1 ≤ z'.1.val; omega⟩
  -- ## Case analysis
  by_cases haI : z.1 ∈ Submission.Lib.TightStructure.chainRows row
  · -- ### `z.1` on the increasing chain
    have hb_notI : z'.1 ∉ Submission.Lib.TightStructure.chainRows row := by
      intro hbI
      have h1 := Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrowI hcolI
        haI hbI hrowlt
      omega
    have hbJ : z'.1 ∈ Submission.Lib.TightStructure.chainRows row2 :=
      (hcover z'.1).resolve_left hb_notI
    have hb_ne : z'.1 ≠ rstar := by
      intro h
      apply hb_notI
      rw [h]
      exact hrstar_I
    have hbgt : rstar < z'.1 := by
      rcases lt_or_gt_of_ne hb_ne with h | h
      · -- `z'.1 < rstar` is impossible, since `σ z.1 ≤ c* < σ z'.1`
        have h1 := hside2 z'.1 hbJ h
        have h2 : (σ z.1).val ≤ cstar.val := by
          rcases lt_trichotomy z.1 rstar with h' | h' | h'
          · have := hside1 z.1 haI h'; omega
          · rw [h', hσrstar]
          · omega
        omega
      · exact h
    exact Or.inr (wit_b hbJ hbgt)
  · -- ### `z.1` on the decreasing chain, below the pivot, or above it
    have haJ : z.1 ∈ Submission.Lib.TightStructure.chainRows row2 :=
      (hcover z.1).resolve_left haI
    have ha_ne : z.1 ≠ rstar := by
      intro h
      apply haI
      rw [h]
      exact hrstar_I
    rcases lt_or_gt_of_ne ha_ne with ha_lt | ha_gt
    · -- #### `z.1 < rstar`: the cell `(z.1, σ (z.1+1))` is `z`
      have hsa : cstar.val < (σ z.1).val := hside2 z.1 haJ ha_lt
      have hcellS : ((⟨z.1.val, z.1.isLt⟩ : Fin n), σ ⟨z.1.val + 1, by omega⟩) ∈ S :=
        keyA z.1.val z.1.isLt ha_lt
      have hsucc_lt : (σ ⟨z.1.val + 1, by omega⟩).val < (σ z.1).val := by
        set m : Fin n := ⟨z.1.val + 1, by omega⟩ with hm
        have hmle : m.val ≤ rstar.val := by rw [hm]; simp; omega
        rcases lt_or_eq_of_le hmle with h | h
        · rcases hcover m with hmI | hmJ
          · have h1 := hside1 m hmI h
            omega
          · have h1 := Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2
              hcol2 haJ hmJ (by rw [hm]; show z.1.val < z.1.val + 1; omega)
            omega
        · have hmeq : m = rstar := Fin.ext h
          rw [hmeq, hσrstar]
          omega
      -- `z` is the unique left cell of row `z.1`, and so is that cell
      have hzP : z ∈ S ∧ z.1 = (⟨z.1.val, z.1.isLt⟩ : Fin n) ∧ z.2.val < (σ z.1).val :=
        ⟨hzS, Fin.ext rfl, hzcol_lt⟩
      obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hleft z.1 (σ z.1) (hσ z.1) (by omega)
      have hzeq : z = w := hwu z hzP
      have hcelleq : ((⟨z.1.val, z.1.isLt⟩ : Fin n), σ ⟨z.1.val + 1, by omega⟩) = w :=
        hwu _ ⟨hcellS, Fin.ext rfl, hsucc_lt⟩
      have hcol : z.2 = σ ⟨z.1.val + 1, by omega⟩ :=
        congrArg Prod.snd (hzeq.trans hcelleq.symm)
      refine Or.inl ⟨(⟨z.1.val + 1, by omega⟩, σ ⟨z.1.val + 1, by omega⟩), hσ _, ?_, ?_, ?_⟩
      · exact hcol.symm
      · show z.1.val ≤ z.1.val + 1
        omega
      · show z.1.val + 1 ≤ z'.1.val
        omega
    · -- #### `rstar < z.1`: the black of row `z'.1` already forces `z'.1` on the decreasing chain
      have hb_notI : z'.1 ∉ Submission.Lib.TightStructure.chainRows row := by
        intro hbI
        have h1 := hside3 z'.1 hbI (by omega)
        have h2 := hside4 z.1 haJ ha_gt
        omega
      have hbJ : z'.1 ∈ Submission.Lib.TightStructure.chainRows row2 :=
        (hcover z'.1).resolve_left hb_notI
      exact Or.inr (wit_b hbJ (by omega))
