import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingStructure
import Submission.Lib.TightStructure
set_option linter.unusedVariables false

/-!
# `Submission.ColGt.large_col_low_I`

Claim E of the split of `BothHi.col_gt` (the large-column branch of the crossing lemma).

The board `B = all_black` is a permutation matrix covered by an increasing chain `I` and a
decreasing chain `J` with `L + D = n + 1`; `(r*, c*)` is the shared cell of the two chains and
`σ r` is the black column of row `r`.  `S` is the degree set (`2n - 2` white cells, one slot
on each side of every black cell).  Claim A (the cell above the black of a row at or above
`r*`) and Claims C / D (the cells left / right of a black column at or below / above `c*`)
are taken as hypotheses.

Under the hypotheses of the target, with `z = (a, c)` and `z' = (b, c')` two `S`-cells in rows
`a < b`, both strictly left of the black columns of their rows, and `c' < c`, the statement
says that `b` lies strictly below `r*` and is a row of the increasing chain.

Proof: `z'` is the left cell of row `b`.  If `b = r*` then Claim C makes `c' = c* - 1`, and
`c' < c < σ b = c*` has no integer solution; if `σ b < c*` then Claim C makes `c' = σ b - 1`
and again `c' < c < σ b` has none.  So `σ b > c*`; if `b < r*` then `b` is a `J`-row, Claim A
gives `c' = σ (b+1)`, and every `S`-cell of the row `a < b` has a column outside the open
interval `(σ (b+1), σ b)` (left cell `σ a - 1` or `σ (a+1)`, right cell `σ (a+1)` or `> σ a`,
and `σ a < σ (b+1)`, `σ (a+1) < σ (b+1)` resp. `> σ b`), which contradicts `z = (a, c)`.
Hence `b > r*`, and a `J`-row below `r*` has `σ < c*`, so `b` is an `I`-row.

Only this file and `Submission/Obl/ColGt__large_col_low_I/` belong to this obligation.
-/

theorem Submission.ColGt.large_col_low_I : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → (∀ (s : Fin n), 1 ≤ s.val → s.val ≤ rstar.val → ∀ (c : Fin n), (s, c) ∈ all_black → ∃ (r : Fin n), r.val + 1 = s.val ∧ (r, c) ∈ S) → ((∀ (t : Fin n), 1 ≤ t.val → t.val ≤ cstar.val → ∀ (r : Fin n), (r, t) ∈ all_black → ∃ (c : Fin n), c.val + 1 = t.val ∧ (r, c) ∈ S) ∧ (∀ (t : Fin n), cstar.val ≤ t.val → t.val ≤ n - 2 → ∀ (r : Fin n), (r, t) ∈ all_black → ∃ (c : Fin n), c.val = t.val + 1 ∧ (r, c) ∈ S)) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → max z.2.val z'.2.val < brow.2.val → max z.2.val z'.2.val < brow2.2.val → z'.2.val < z.2.val → rstar < z'.1 ∧ (∃ i : Fin L, row i = z'.1) := by
  intro n inst h2 B hcard hrowB hcolB L D row col row2 col2
    hmem hrowI hcolI hmem2 hrow2 hcol2 hmaxL hmaxD hLD
    S hScard hSB hleft hright habove hbelow
    rstar cstar hrcM hiI hjJ hClaimA hClaimCD
    z hzS z' hz'S hzz' hz1lt hz2ne brow hbrowB hbrow1 brow2 hbrow2B hbrow21 hmax1 hmax2 hc'lt
  classical
  -- ## The black-column map `σ`, with graph `B`
  have hrowB' : ∀ p ∈ B, ∀ q ∈ B, p.1 = q.1 → p = q :=
    fun p hp q hq h => hrowB p hp q hq (by rw [h])
  have hcolB' : ∀ p ∈ B, ∀ q ∈ B, p.2 = q.2 → p = q :=
    fun p hp q hq h => hcolB p hp q hq (by rw [h])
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
  -- ## The pivot `(r*, c*)` is the shared cell of the two chains
  obtain ⟨i₀, hi₁, hi₂⟩ := hiI
  obtain ⟨j₀, hj₁, hj₂⟩ := hjJ
  have hIA : rstar ∈ Submission.Lib.TightStructure.chainRows row :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i₀, hi₁⟩
  have hJB : rstar ∈ Submission.Lib.TightStructure.chainRows row2 :=
    Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j₀, hj₁⟩
  have hσrstar : σ rstar = cstar := (hσgraph rstar cstar hrcM).symm
  have hcover : ∀ r : Fin n, r ∈ Submission.Lib.TightStructure.chainRows row ∨
      r ∈ Submission.Lib.TightStructure.chainRows row2 :=
    fun r => Submission.Lib.TightStructure.tight_row_cover (B := B) hcard hrowB hrowI hcolI
      hmem hrow2 hcol2 hmem2 hLD r
  obtain ⟨hside1, hside2, hside3, hside4⟩ :=
    Submission.Lib.TightStructure.sigma_side (B := B) (σ := σ) hσgraph hmem hrowI hcolI
      hmem2 hrow2 hcol2 hIA hJB hσrstar
  -- ## The black cells of the rows of `z` and `z'`
  have hbrowB' : (z.1, brow.2) ∈ B := by rw [← hbrow1]; exact hbrowB
  have hbrow2B' : (z'.1, brow2.2) ∈ B := by rw [← hbrow21]; exact hbrow2B
  have hσz : σ z.1 = brow.2 := (hσgraph z.1 brow.2 hbrowB').symm
  have hσz' : σ z'.1 = brow2.2 := (hσgraph z'.1 brow2.2 hbrow2B').symm
  have hz_σz : z.2.val < (σ z.1).val := by
    rw [hσz]; exact lt_of_le_of_lt (le_max_left _ _) hmax1
  have hz'_σz : z'.2.val < (σ z.1).val := by
    rw [hσz]; exact lt_of_le_of_lt (le_max_right _ _) hmax1
  have hz_σz' : z.2.val < (σ z'.1).val := by
    rw [hσz']; exact lt_of_le_of_lt (le_max_left _ _) hmax2
  have hz'_σz' : z'.2.val < (σ z'.1).val := by
    rw [hσz']; exact lt_of_le_of_lt (le_max_right _ _) hmax2
  -- ## No `S`-cell is black
  have hz_notB : z ∉ B := hSB z hzS
  have hz'_notB : z' ∉ B := hSB z' hz'S
  have hz2_ne : z.2 ≠ σ z.1 := by
    intro h
    have hzeq : z = (z.1, σ z.1) := Prod.ext rfl h
    rw [hzeq] at hz_notB
    exact hz_notB (hσ z.1)
  have hz'2_ne : z'.2 ≠ σ z'.1 := by
    intro h
    have hzeq : z' = (z'.1, σ z'.1) := Prod.ext rfl h
    rw [hzeq] at hz'_notB
    exact hz'_notB (hσ z'.1)
  -- ## `σ` is strictly increasing across the cut from an `I`-row
  have above_lt : ∀ (x y : Fin n), x ∈ Submission.Lib.TightStructure.chainRows row →
      x < rstar → x < y → y ≤ rstar → σ x < σ y := by
    intro x y hxI hxr hxy hyr
    have hx_cstar : σ x < cstar := hside1 x hxI hxr
    rcases hcover y with hyI | hyJ
    · exact Submission.Lib.TightStructure.sigma_lt_of_I_rows hσgraph hmem hrowI hcolI hxI hyI hxy
    · rcases eq_or_lt_of_le hyr with hye | hylt
      · rw [hye, hσrstar]; exact hx_cstar
      · exact lt_trans hx_cstar (hside2 y hyJ hylt)
  -- ## A `J`-row above the cut has its successor's black column strictly to the left
  have J_succ_lt : ∀ (r s : Fin n), s.val = r.val + 1 →
      r ∈ Submission.Lib.TightStructure.chainRows row2 → r < rstar → σ s < σ r := by
    intro r s hsv hrJ hrr
    have hsr : s.val ≤ rstar.val := by
      have := hrr; have := rstar.isLt; omega
    have hr_cstar : cstar < σ r := hside2 r hrJ hrr
    rcases hcover s with hsI | hsJ
    · rcases eq_or_lt_of_le (show s ≤ rstar from hsr) with hse | hslt
      · rw [hse, hσrstar]; exact hr_cstar
      · exact lt_trans (hside1 s hsI hslt) hr_cstar
    · have hrs : r < s := by
        show r.val < s.val; omega
      exact Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2 hrJ hsJ hrs
  -- ## Uniqueness of the `S`-cell of a row on one side of its black cell
  have left_unique : ∀ (r : Fin n) (u v : Imo2025P6.Point n), u ∈ S → v ∈ S → u.1 = r →
      v.1 = r → u.2.val < (σ r).val → v.2.val < (σ r).val → u = v := by
    intro r u v hu hv hu1 hv1 hu2 hv2
    have hpos : 0 < (σ r).val := by omega
    obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hleft r (σ r) (hσ r) hpos
    rw [hwu u ⟨hu, hu1, hu2⟩, hwu v ⟨hv, hv1, hv2⟩]
  have right_unique : ∀ (r : Fin n) (u v : Imo2025P6.Point n), u ∈ S → v ∈ S → u.1 = r →
      v.1 = r → (σ r).val < u.2.val → (σ r).val < v.2.val → u = v := by
    intro r u v hu hv hu1 hv1 hu2 hv2
    have hlt : (σ r).val < n - 1 := by have := u.2.isLt; omega
    obtain ⟨w, ⟨-, hw1, hw2⟩, hwu⟩ := hright r (σ r) (hσ r) hlt
    rw [hwu u ⟨hu, hu1, hu2⟩, hwu v ⟨hv, hv1, hv2⟩]
  -- ## The two `S`-cells of a row above the cut, identified
  have I_left : ∀ (r : Fin n) (u : Imo2025P6.Point n),
      r ∈ Submission.Lib.TightStructure.chainRows row → r < rstar →
      u ∈ S → u.1 = r → u.2.val < (σ r).val → u.2.val + 1 = (σ r).val := by
    intro r u hrI hrlt hu hu1 hu2
    have hpos : 1 ≤ (σ r).val := by omega
    have hle : (σ r).val ≤ cstar.val := by
      have h := hside1 r hrI hrlt
      have h' : (σ r).val < cstar.val := h
      omega
    obtain ⟨c₀, hc₀val, hc₀S⟩ := hClaimCD.1 (σ r) hpos hle r (hσ r)
    have hc₀lt : c₀.val < (σ r).val := by omega
    have heq : u = (r, c₀) := left_unique r u (r, c₀) hu hc₀S hu1 rfl hu2 hc₀lt
    have h2 : u.2 = c₀ := congrArg Prod.snd heq
    rw [h2]
    exact hc₀val
  have I_right : ∀ (r s : Fin n) (u : Imo2025P6.Point n), s.val = r.val + 1 →
      r ∈ Submission.Lib.TightStructure.chainRows row → r < rstar →
      u ∈ S → u.1 = r → (σ r).val < u.2.val → u.2.val = (σ s).val := by
    intro r s u hsv hrI hrlt hu hu1 hu2
    have hs1 : 1 ≤ s.val := by omega
    have hs2 : s.val ≤ rstar.val := by have := hrlt; have := rstar.isLt; omega
    obtain ⟨r', hr'val, hr'S⟩ := hClaimA s hs1 hs2 (σ s) (hσ s)
    have hr'eq : r' = r := by
      apply Fin.ext
      show r'.val = r.val
      omega
    rw [hr'eq] at hr'S
    have hrs : r < s := by show r.val < s.val; omega
    have hsle : s ≤ rstar := by show s.val ≤ rstar.val; omega
    have hgt : (σ r).val < (σ s).val := above_lt r s hrI hrlt hrs hsle
    have heq : u = (r, σ s) := right_unique r u (r, σ s) hu hr'S hu1 rfl hu2 hgt
    have h2 : u.2 = σ s := congrArg Prod.snd heq
    rw [h2]
  have J_left : ∀ (r s : Fin n) (u : Imo2025P6.Point n), s.val = r.val + 1 →
      r ∈ Submission.Lib.TightStructure.chainRows row2 → r < rstar →
      u ∈ S → u.1 = r → u.2.val < (σ r).val → u.2.val = (σ s).val := by
    intro r s u hsv hrJ hrlt hu hu1 hu2
    have hs1 : 1 ≤ s.val := by omega
    have hs2 : s.val ≤ rstar.val := by have := hrlt; have := rstar.isLt; omega
    obtain ⟨r', hr'val, hr'S⟩ := hClaimA s hs1 hs2 (σ s) (hσ s)
    have hr'eq : r' = r := by
      apply Fin.ext
      show r'.val = r.val
      omega
    rw [hr'eq] at hr'S
    have hlt : (σ s).val < (σ r).val := J_succ_lt r s hsv hrJ hrlt
    have heq : u = (r, σ s) := left_unique r u (r, σ s) hu hr'S hu1 rfl hu2 hlt
    have h2 : u.2 = σ s := congrArg Prod.snd heq
    rw [h2]
  -- ## Case analysis on the position of `b = z'.1`
  by_cases hb_eq : z'.1 = rstar
  · -- `b = r*`: Claim C puts `z'` at `c* - 1`, and `c' < c < c*` is impossible
    exfalso
    have hσb : σ z'.1 = cstar := by rw [hb_eq, hσrstar]
    have hpos : 1 ≤ cstar.val := by
      have h := hz'_σz'
      rw [hσb] at h
      omega
    obtain ⟨c₀, hc₀val, hc₀S⟩ := hClaimCD.1 cstar hpos le_rfl rstar hrcM
    have hc₀S' : (z'.1, c₀) ∈ S := by rw [hb_eq]; exact hc₀S
    have hc₀lt : c₀.val < (σ z'.1).val := by rw [hσb]; omega
    have heq : z' = (z'.1, c₀) := left_unique z'.1 z' (z'.1, c₀) hz'S hc₀S' rfl rfl hz'_σz' hc₀lt
    have hz'2 : z'.2.val = c₀.val := congrArg (fun p => p.2.val) heq
    have hσb' : (σ z'.1).val = cstar.val := by rw [hσb]
    omega
  · have hσ_ne : (σ z'.1).val ≠ cstar.val := by
      intro h
      apply hb_eq
      have h1 : σ z'.1 = σ rstar := by rw [Fin.ext h, hσrstar]
      exact hσinj h1
    rcases lt_or_gt_of_ne hσ_ne with hσlt | hσgt
    · -- `σ b < c*`: Claim C puts `z'` at `σ b - 1`, and `c' < c < σ b` is impossible
      exfalso
      have hpos : 1 ≤ (σ z'.1).val := by have := hz'_σz'; omega
      have hle : (σ z'.1).val ≤ cstar.val := by omega
      obtain ⟨c₀, hc₀val, hc₀S⟩ := hClaimCD.1 (σ z'.1) hpos hle z'.1 (hσ z'.1)
      have hc₀lt : c₀.val < (σ z'.1).val := by omega
      have heq : z' = (z'.1, c₀) :=
        left_unique z'.1 z' (z'.1, c₀) hz'S hc₀S rfl rfl hz'_σz' hc₀lt
      have hz'2 : z'.2.val = c₀.val := congrArg (fun p => p.2.val) heq
      omega
    · -- `σ b > c*`: `b` is above the cut (Claim C would again forbid it) or below it
      rcases lt_or_gt_of_ne hb_eq with hblt | hbgt
      · -- `b < r*`: `b` is a `J`-row and `z'.2 = σ (b+1)`; the row of `z` has no cell there
        exfalso
        have hbJ : z'.1 ∈ Submission.Lib.TightStructure.chainRows row2 := by
          rcases hcover z'.1 with hI | hJ
          · have h := hside1 z'.1 hI hblt
            have h' : (σ z'.1).val < cstar.val := h
            omega
          · exact hJ
        have hb1n : z'.1.val + 1 < n := by have := hblt; have := rstar.isLt; omega
        have hs1 : 1 ≤ (⟨z'.1.val + 1, hb1n⟩ : Fin n).val := by
          show 1 ≤ z'.1.val + 1; omega
        have hs2 : (⟨z'.1.val + 1, hb1n⟩ : Fin n).val ≤ rstar.val := by
          show z'.1.val + 1 ≤ rstar.val; have := hblt; omega
        obtain ⟨r', hr'val, hr'S⟩ :=
          hClaimA ⟨z'.1.val + 1, hb1n⟩ hs1 hs2 (σ ⟨z'.1.val + 1, hb1n⟩)
            (hσ ⟨z'.1.val + 1, hb1n⟩)
        have hr'eq : r' = z'.1 := by
          apply Fin.ext
          show r'.val = z'.1.val
          have h1 : (⟨z'.1.val + 1, hb1n⟩ : Fin n).val = z'.1.val + 1 := rfl
          omega
        rw [hr'eq] at hr'S
        have hJsucc : (σ ⟨z'.1.val + 1, hb1n⟩).val < (σ z'.1).val :=
          J_succ_lt z'.1 ⟨z'.1.val + 1, hb1n⟩ rfl hbJ hblt
        have heq' : z' = (z'.1, σ ⟨z'.1.val + 1, hb1n⟩) :=
          left_unique z'.1 z' (z'.1, σ ⟨z'.1.val + 1, hb1n⟩) hz'S hr'S rfl rfl hz'_σz' hJsucc
        have hz'2 : z'.2.val = (σ ⟨z'.1.val + 1, hb1n⟩).val :=
          congrArg (fun p => p.2.val) heq'
        have hc_lo : (σ ⟨z'.1.val + 1, hb1n⟩).val < z.2.val := by rw [← hz'2]; exact hc'lt
        have ha_lt_rstar : z.1 < rstar := lt_trans hz1lt hblt
        have ha1n : z.1.val + 1 < n := by
          have := ha_lt_rstar; have := rstar.isLt; omega
        -- the successor of `a` skips the open interval `(σ (b+1), σ b)`
        have succ_split : ∀ (s : Fin n), s.val = z.1.val + 1 → s < rstar →
            (σ s).val < (σ ⟨z'.1.val + 1, hb1n⟩).val ∨ (σ z'.1).val ≤ (σ s).val := by
          intro s hsv hsl
          rcases hcover s with hsI | hsJ
          · left
            exact above_lt s ⟨z'.1.val + 1, hb1n⟩ hsI hsl
              (by show s.val < z'.1.val + 1; omega)
              (by show (⟨z'.1.val + 1, hb1n⟩ : Fin n).val ≤ rstar.val
                  show z'.1.val + 1 ≤ rstar.val; have := hblt; omega)
          · right
            rcases lt_or_eq_of_le (show s.val ≤ z'.1.val by omega) with hlt3 | heq3
            · have h1 : s < z'.1 := by show s.val < z'.1.val; exact hlt3
              exact le_of_lt
                (Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2
                  hsJ hbJ h1)
            · have h1 : s = z'.1 := Fin.ext heq3
              rw [h1]
        have avoid : ∀ (s : Fin n), s.val = z.1.val + 1 → s < rstar →
            z.2.val = (σ s).val → False := by
          intro s hsv hsl hz2
          rcases succ_split s hsv hsl with h1 | h1
          · omega
          · omega
        rcases hcover z.1 with haI | haJ
        · -- the row `a = z.1` is an `I`-row: its two `S`-cells avoid `(σ (b+1), σ b)`
          rcases lt_trichotomy z.2.val (σ z.1).val with hlt2 | heq2 | hgt2
          · have h := I_left z.1 z haI ha_lt_rstar hzS rfl hlt2
            have hlt' : (σ z.1).val < (σ ⟨z'.1.val + 1, hb1n⟩).val :=
              above_lt z.1 ⟨z'.1.val + 1, hb1n⟩ haI ha_lt_rstar
                (by show z.1.val < z'.1.val + 1; omega)
                (by show (⟨z'.1.val + 1, hb1n⟩ : Fin n).val ≤ rstar.val
                    show z'.1.val + 1 ≤ rstar.val; have := hblt; omega)
            omega
          · exact absurd (Fin.ext heq2) hz2_ne
          · have h := I_right z.1 ⟨z.1.val + 1, ha1n⟩ z rfl haI ha_lt_rstar hzS rfl hgt2
            exact avoid ⟨z.1.val + 1, ha1n⟩ rfl
              (by show (⟨z.1.val + 1, ha1n⟩ : Fin n).val < rstar.val
                  show z.1.val + 1 < rstar.val; have := hblt; omega) h
        · -- the row `a = z.1` is a `J`-row
          rcases lt_trichotomy z.2.val (σ z.1).val with hlt2 | heq2 | hgt2
          · have h := J_left z.1 ⟨z.1.val + 1, ha1n⟩ z rfl haJ ha_lt_rstar hzS rfl hlt2
            exact avoid ⟨z.1.val + 1, ha1n⟩ rfl
              (by show (⟨z.1.val + 1, ha1n⟩ : Fin n).val < rstar.val
                  show z.1.val + 1 < rstar.val; have := hblt; omega) h
          · exact absurd (Fin.ext heq2) hz2_ne
          · have hlt' : (σ z'.1).val < (σ z.1).val :=
              Submission.Lib.TightStructure.sigma_lt_of_J_rows hσgraph hmem2 hrow2 hcol2
                haJ hbJ hz1lt
            omega
      · -- `b > r*`: `b` is not a `J`-row (those have `σ < c*`), so it is an `I`-row
        have hbI : z'.1 ∈ Submission.Lib.TightStructure.chainRows row := by
          rcases hcover z'.1 with hI | hJ
          · exact hI
          · have h := hside4 z'.1 hJ hbgt
            have h' : (σ z'.1).val < cstar.val := h
            omega
        exact ⟨hbgt, Submission.Lib.TightStructure.mem_chainRows.mp hbI⟩
