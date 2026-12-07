import Mathlib
import ChallengeDeps
import Submission.Lib.TightStructure
import Submission.Lib.FoolingStructure

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# Assembly for `Submission.ColLt.assemble`

Let `all_black` be a permutation matrix of order `n`, `I` a maximum increasing chain and
`J` a maximum decreasing chain of black cells with `L + D = n + 1` (the tight case).  The two
chains meet in a unique cell `x* = (r*, c*)`.  Writing `σ r` for the black column of row `r`,
every row is a row of `I` or of `J`, and `σ` is monotone along `I` and antitone along `J`,
which tells the side of `c*` on which `σ r` lies above and below the cut row `r*`.

The four identification claims (the hypotheses `hcA`, `hcB`, `hcC`) identify the `S`-cell in
each row slot.  From them we prove the classification: the (unique) `S`-cell `w` of a row `a`
that lies to the left of the row black is

* `(a, σ a - 1)` if `a < r*` is an `I`-row, or `a = r*`, or `a > r*` is a `J`-row;
* the cell above a black cell (i.e. `w = (a, σ (a+1))`) if `a < r*` is a `J`-row;
* the cell below a black cell (i.e. `w = (a, σ (a-1))`) if `a > r*` is an `I`-row.

Applying this to `z` and `z'` and comparing the two cells rules out all cases but the one
in which the black cell of column `z.2` is in row `z.1 + 1`.
-/

namespace Submission.Obl.ColLt__assemble

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-- `r - 1` as an element of `Fin n`, for `0 < r.val`. -/
def predFin (r : Fin n) (h : 0 < r.val) : Fin n := ⟨r.val - 1, by omega⟩

/-- `r + 1` as an element of `Fin n`, for `r.val + 1 < n`. -/
def succFin (r : Fin n) (h : r.val + 1 < n) : Fin n := ⟨r.val + 1, h⟩

theorem predFin_val (r : Fin n) (h : 0 < r.val) : (predFin r h).val = r.val - 1 := rfl

theorem succFin_val (r : Fin n) (h : r.val + 1 < n) :
    (succFin r h).val = r.val + 1 := rfl

theorem predFin_lt (r : Fin n) (h : 0 < r.val) : predFin r h < r := by
  rw [Fin.lt_def]; simp only [predFin]; omega

theorem lt_succFin (r : Fin n) (h : r.val + 1 < n) : r < succFin r h := by
  rw [Fin.lt_def]
  exact Nat.lt_succ_self r.val

theorem predFin_le_of_le {r s : Fin n} (h : r ≤ s) (hr : 0 < r.val) (hs : 0 < s.val) :
    predFin r hr ≤ predFin s hs := by
  rw [Fin.le_def] at h ⊢
  simp only [predFin_val]
  omega

theorem lt_predFin_of_lt {r s : Fin n} (h : r < s) (hr : 0 < r.val) (hs : 0 < s.val) :
    predFin r hr < predFin s hs := by
  rw [Fin.lt_def] at h ⊢
  simp only [predFin_val]
  omega

/-- The column of the (unique) black cell of a row. -/
noncomputable def sigmaOf {B : Finset (Point n)} (hcard : B.card = n)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) (r : Fin n) : Fin n :=
  Classical.choose
    (Submission.Lib.FoolingStructure.exists_black_row hcard
      (fun p hp q hq h => hrowB p hp q hq (by rw [h])) r)

theorem sigmaOf_mem {B : Finset (Point n)} (hcard : B.card = n)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) (r : Fin n) :
    (r, sigmaOf hcard hrowB r) ∈ B :=
  Classical.choose_spec
    (Submission.Lib.FoolingStructure.exists_black_row hcard
      (fun p hp q hq h => hrowB p hp q hq (by rw [h])) r)

theorem eq_sigmaOf {B : Finset (Point n)} (hcard : B.card = n)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    {r c : Fin n} (h : (r, c) ∈ B) : c = sigmaOf hcard hrowB r := by
  have hmem := sigmaOf_mem hcard hrowB r
  have heq : (r, c) = (r, sigmaOf hcard hrowB r) :=
    hrowB (r, c) h (r, sigmaOf hcard hrowB r) hmem rfl
  exact congrArg Prod.snd heq

/-- **The four-case classification of the left `S`-cell of a row.**  If `w ∈ S` sits in row
`a`, strictly to the left of the black cell of that row, then one of five explicit situations
holds (the fifth is the shared row, where the first form also holds). -/
theorem left_cell_form
    {B : Finset (Point n)} {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hcard : B.card = n)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hImono : ∀ i j : Fin L, i < j → row i < row j)
    (hIcol : ∀ i j : Fin L, i < j → col i < col j)
    (hJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hJmono : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hLD : L + D = n + 1)
    {S : Finset (Point n)}
    (hleft : ∀ (r c : Fin n), (r, c) ∈ B → 0 < c.val →
      ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val)
    {rst cst : Fin n} (hxmemB : (rst, cst) ∈ B)
    (hxI : ∃ i : Fin L, row i = rst ∧ col i = cst)
    (hxJ : ∃ j : Fin D, row2 j = rst ∧ col2 j = cst)
    (hcA : ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ B →
      (∃ i : Fin L, row i = rstar ∧ col i = cstar) →
      (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) →
      ∀ (s : Fin n), 1 ≤ s.val → s.val ≤ rstar.val → ∀ (c : Fin n), (s, c) ∈ B →
        ∃ (r : Fin n), r.val + 1 = s.val ∧ (r, c) ∈ S)
    (hcB : ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ B →
      (∃ i : Fin L, row i = rstar ∧ col i = cstar) →
      (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) →
      ∀ (s : Fin n), rstar.val ≤ s.val → s.val ≤ n - 2 → ∀ (c : Fin n), (s, c) ∈ B →
        ∃ (r : Fin n), r.val = s.val + 1 ∧ (r, c) ∈ S)
    (hcC : ∀ (rstar cstar : Fin n), (rstar, cstar) ∈ B →
      (∃ i : Fin L, row i = rstar ∧ col i = cstar) →
      (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) →
      ((∀ (t : Fin n), 1 ≤ t.val → t.val ≤ cstar.val → ∀ (r : Fin n), (r, t) ∈ B →
          ∃ (c : Fin n), c.val + 1 = t.val ∧ (r, c) ∈ S) ∧
        (∀ (t : Fin n), cstar.val ≤ t.val → t.val ≤ n - 2 → ∀ (r : Fin n), (r, t) ∈ B →
          ∃ (c : Fin n), c.val = t.val + 1 ∧ (r, c) ∈ S)))
    {a : Fin n} {w : Point n} (hwS : w ∈ S) (hwa : w.1 = a)
    (hwlt : w.2.val < (sigmaOf hcard hrowB a).val) :
    (a < rst ∧ a ∈ Submission.Lib.TightStructure.chainRows row ∧
        w.2.val + 1 = (sigmaOf hcard hrowB a).val) ∨
      (a < rst ∧ a ∈ Submission.Lib.TightStructure.chainRows row2 ∧
        ∃ r1 : Fin n, r1.val = a.val + 1 ∧ (r1, w.2) ∈ B) ∨
      (a = rst ∧ w.2.val + 1 = (sigmaOf hcard hrowB a).val) ∨
      (rst < a ∧ a ∈ Submission.Lib.TightStructure.chainRows row ∧
        ∃ r0 : Fin n, r0.val + 1 = a.val ∧ (r0, w.2) ∈ B) ∨
      (rst < a ∧ a ∈ Submission.Lib.TightStructure.chainRows row2 ∧
        w.2.val + 1 = (sigmaOf hcard hrowB a).val) := by
  have hσgraph : ∀ r c, (r, c) ∈ B → c = sigmaOf hcard hrowB r :=
    fun r c h => eq_sigmaOf hcard hrowB h
  have hmemσ : ∀ r : Fin n, (r, sigmaOf hcard hrowB r) ∈ B :=
    fun r => sigmaOf_mem hcard hrowB r
  have hIA : rst ∈ Submission.Lib.TightStructure.chainRows row := by
    obtain ⟨i, hi, -⟩ := hxI
    exact Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i, hi⟩
  have hJB : rst ∈ Submission.Lib.TightStructure.chainRows row2 := by
    obtain ⟨j, hj, -⟩ := hxJ
    exact Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j, hj⟩
  have hσrst : sigmaOf hcard hrowB rst = cst := (eq_sigmaOf hcard hrowB hxmemB).symm
  have hσa_mem : (a, sigmaOf hcard hrowB a) ∈ B := hmemσ a
  have hσa_pos : 0 < (sigmaOf hcard hrowB a).val := by omega
  -- uniqueness of the left cell of row `a`
  obtain ⟨z0, hz0, hz0uniq⟩ := hleft a (sigmaOf hcard hrowB a) hσa_mem hσa_pos
  have hwz0 : w = z0 := hz0uniq w ⟨hwS, hwa, hwlt⟩
  have key : ∀ {y : Point n}, y ∈ S → y.1 = a →
      y.2.val < (sigmaOf hcard hrowB a).val → y = w := by
    intro y hyS hya hylt
    have hy : y = z0 := hz0uniq y ⟨hyS, hya, hylt⟩
    rw [hy, hwz0]
  -- the two horizontal/vertical identification claims at the shared cell
  have hCl := (hcC rst cst hxmemB hxI hxJ).1
  have hcover := Submission.Lib.TightStructure.tight_row_cover hcard hrowB hImono hIcol hI
    hJmono hJcol hJ hLD a
  rcases lt_trichotomy a rst with hlt | heq | hgt
  · -- `a < rst`
    rcases hcover with hIa | hJa
    · -- `a` is an `I`-row: the horizontal claim at `t = σ a`
      have hside : (sigmaOf hcard hrowB a).val < cst.val :=
        (Submission.Lib.TightStructure.sigma_side hσgraph hI hImono hIcol hJ hJmono hJcol
          hIA hJB hσrst).1 a hIa hlt
      have h1 : 1 ≤ (sigmaOf hcard hrowB a).val := by omega
      have h2 : (sigmaOf hcard hrowB a).val ≤ cst.val := le_of_lt hside
      obtain ⟨c0, hc0, hc0S⟩ := hCl (sigmaOf hcard hrowB a) h1 h2 a hσa_mem
      have hc0lt : c0.val < (sigmaOf hcard hrowB a).val := by omega
      have hcw : c0 = w.2 := congrArg Prod.snd (key hc0S rfl hc0lt)
      refine Or.inl ⟨hlt, hIa, ?_⟩
      rw [← hcw]
      exact hc0
    · -- `a` is a `J`-row: claim A at `s = a + 1`
      have han : a.val + 1 < n := by
        rw [Fin.lt_def] at hlt; have := a.isLt; omega
      have hle : (succFin a han).val ≤ rst.val := by
        rw [Fin.lt_def] at hlt; simp [succFin]; omega
      have h1 : 1 ≤ (succFin a han).val := by simp [succFin]
      obtain ⟨r1, hr1, hr1S⟩ := hcA rst cst hxmemB hxI hxJ (succFin a han) h1 hle
        (sigmaOf hcard hrowB (succFin a han)) (hmemσ _)
      have hr1a : r1 = a := by
        apply Fin.ext
        simp [succFin] at hr1
        omega
      have hσs_lt : (sigmaOf hcard hrowB (succFin a han)).val <
          (sigmaOf hcard hrowB a).val :=
        (Submission.Lib.TightStructure.sigma_succ_side hcard hrowB hσgraph hI hImono hIcol
          hJ hJmono hJcol hLD hIA hJB hσrst han hlt).2 hJa
      have hmemS : (a, sigmaOf hcard hrowB (succFin a han)) ∈ S := hr1a ▸ hr1S
      have hcol : w.2 = sigmaOf hcard hrowB (succFin a han) :=
        (congrArg Prod.snd (key hmemS rfl hσs_lt)).symm
      refine Or.inr (Or.inl ⟨hlt, hJa, ?_⟩)
      refine ⟨succFin a han, ?_, ?_⟩
      · simp [succFin]
      · have hb := hmemσ (succFin a han)
        simpa [hcol] using hb
  · -- `a = rst`: the horizontal claim at `t = c*`
    have hσa_eq : sigmaOf hcard hrowB a = cst := by rw [heq, hσrst]
    have h1 : 1 ≤ cst.val := by rw [← hσa_eq]; omega
    have hmemB : (a, cst) ∈ B := by rw [← hσa_eq]; exact hσa_mem
    obtain ⟨c0, hc0, hc0S⟩ := hCl cst h1 le_rfl a hmemB
    have hc0lt : c0.val < (sigmaOf hcard hrowB a).val := by rw [hσa_eq]; omega
    have hcw : c0 = w.2 := congrArg Prod.snd (key hc0S rfl hc0lt)
    refine Or.inr (Or.inr (Or.inl ⟨heq, ?_⟩))
    rw [← hcw, hσa_eq]
    exact hc0
  · -- `rst < a`
    rcases hcover with hIa | hJa
    · -- `a` is an `I`-row: claim B at `s = a - 1`
      have hapos : 0 < a.val := by
        rw [Fin.lt_def] at hgt; omega
      have han : (predFin a hapos).val < n := (predFin a hapos).isLt
      have hle : rst.val ≤ (predFin a hapos).val := by
        rw [Fin.lt_def] at hgt; simp [predFin]; omega
      have hle2 : (predFin a hapos).val ≤ n - 2 := by
        have := a.isLt; simp [predFin]; omega
      obtain ⟨r0, hr0, hr0S⟩ := hcB rst cst hxmemB hxI hxJ (predFin a hapos) hle hle2
        (sigmaOf hcard hrowB (predFin a hapos)) (hmemσ _)
      have hr0a : r0 = a := by
        apply Fin.ext
        simp [predFin] at hr0
        omega
      have hσs_lt : (sigmaOf hcard hrowB (predFin a hapos)).val <
          (sigmaOf hcard hrowB a).val :=
        (Submission.Lib.TightStructure.sigma_pred_side hcard hrowB hσgraph hI hImono hIcol
          hJ hJmono hJcol hLD hIA hJB hσrst hapos hgt).1 hIa
      have hmemS : (a, sigmaOf hcard hrowB (predFin a hapos)) ∈ S := hr0a ▸ hr0S
      have hcol : w.2 = sigmaOf hcard hrowB (predFin a hapos) :=
        (congrArg Prod.snd (key hmemS rfl hσs_lt)).symm
      refine Or.inr (Or.inr (Or.inr (Or.inl ⟨hgt, hIa, ?_⟩)))
      refine ⟨predFin a hapos, ?_, ?_⟩
      · simp [predFin]; omega
      · have hb := hmemσ (predFin a hapos)
        simpa [hcol] using hb
    · -- `a` is a `J`-row: the horizontal claim at `t = σ a`
      have hside : (sigmaOf hcard hrowB a).val < cst.val :=
        (Submission.Lib.TightStructure.sigma_side hσgraph hI hImono hIcol hJ hJmono hJcol
          hIA hJB hσrst).2.2.2 a hJa hgt
      have h1 : 1 ≤ (sigmaOf hcard hrowB a).val := by omega
      have h2 : (sigmaOf hcard hrowB a).val ≤ cst.val := le_of_lt hside
      obtain ⟨c0, hc0, hc0S⟩ := hCl (sigmaOf hcard hrowB a) h1 h2 a hσa_mem
      have hc0lt : c0.val < (sigmaOf hcard hrowB a).val := by omega
      have hcw : c0 = w.2 := congrArg Prod.snd (key hc0S rfl hc0lt)
      refine Or.inr (Or.inr (Or.inr (Or.inr ⟨hgt, hJa, ?_⟩)))
      rw [← hcw]
      exact hc0

end Submission.Obl.ColLt__assemble

open Imo2025P6
open Submission.Obl.ColLt__assemble

theorem Submission.ColLt.assemble : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n + 1 → ∀ S : Finset (Imo2025P6.Point n), S.card = 2 * n - 2 → (∀ z ∈ S, z ∉ all_black) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < c.val → ∃! z ∈ S, z.1 = r ∧ z.2.val < c.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → c.val < n - 1 → ∃! z ∈ S, z.1 = r ∧ c.val < z.2.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → 0 < r.val → ∃! z ∈ S, z.2 = c ∧ z.1.val < r.val) → (∀ (r : Fin n) (c : Fin n), (r, c) ∈ all_black → r.val < n - 1 → ∃! z ∈ S, z.2 = c ∧ r.val < z.1.val) → (∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → ∀ (s : Fin n), 1 ≤ s.val → s.val ≤ rstar.val → ∀ (c : Fin n), (s, c) ∈ all_black → ∃ (r : Fin n), r.val + 1 = s.val ∧ (r, c) ∈ S) → (∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → ∀ (s : Fin n), rstar.val ≤ s.val → s.val ≤ n - 2 → ∀ (c : Fin n), (s, c) ∈ all_black → ∃ (r : Fin n), r.val = s.val + 1 ∧ (r, c) ∈ S) → (∀ (rstar cstar : Fin n), (rstar, cstar) ∈ all_black → (∃ i : Fin L, row i = rstar ∧ col i = cstar) → (∃ j : Fin D, row2 j = rstar ∧ col2 j = cstar) → ((∀ (t : Fin n), 1 ≤ t.val → t.val ≤ cstar.val → ∀ (r : Fin n), (r, t) ∈ all_black → ∃ (c : Fin n), c.val + 1 = t.val ∧ (r, c) ∈ S) ∧ (∀ (t : Fin n), cstar.val ≤ t.val → t.val ≤ n - 2 → ∀ (r : Fin n), (r, t) ∈ all_black → ∃ (c : Fin n), c.val = t.val + 1 ∧ (r, c) ∈ S))) → ∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → z.1.val < z'.1.val → z.2.val ≠ z'.2.val → ∀ brow : Imo2025P6.Point n, brow ∈ all_black → brow.1 = z.1 → ∀ brow2 : Imo2025P6.Point n, brow2 ∈ all_black → brow2.1 = z'.1 → max z.2.val z'.2.val < brow.2.val → max z.2.val z'.2.val < brow2.2.val → z.2.val < z'.2.val → (∃ r1 : Fin n, (r1, z.2) ∈ all_black ∧ r1.val = z.1.val + 1) := by
  intro n hn_ne hn2 all_black hcard hrowB hcolB L D row col row2 col2
    hI hImono hIcol hJ hJmono hJcol hLmax hDmax hLD S hScard hSdisj
    hleft hright habove hbelow hcA hcB hcC
  -- the shared cell of the two chains
  obtain ⟨x, hxint, -⟩ :=
    Submission.Lib.TightStructure.exists_shared_cell (B := all_black) hcard hImono hIcol hI
      hJmono hJcol hJ hLD
  have hxIim : x ∈ Finset.univ.image (fun i : Fin L => (row i, col i)) :=
    (Finset.mem_inter.mp hxint).1
  have hxJim : x ∈ Finset.univ.image (fun i : Fin D => (row2 i, col2 i)) :=
    (Finset.mem_inter.mp hxint).2
  obtain ⟨i0, -, hi0⟩ := Finset.mem_image.mp hxIim
  obtain ⟨j0, -, hj0⟩ := Finset.mem_image.mp hxJim
  have hxmemB : (x.1, x.2) ∈ all_black := by
    have h : (row i0, col i0) ∈ all_black := hI i0
    simpa [hi0] using h
  have hxI : ∃ i : Fin L, row i = x.1 ∧ col i = x.2 :=
    ⟨i0, congrArg Prod.fst hi0, congrArg Prod.snd hi0⟩
  have hxJ : ∃ j : Fin D, row2 j = x.1 ∧ col2 j = x.2 :=
    ⟨j0, congrArg Prod.fst hj0, congrArg Prod.snd hj0⟩
  have hIA : x.1 ∈ Submission.Lib.TightStructure.chainRows row := by
    obtain ⟨i, hi, -⟩ := hxI
    exact Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i, hi⟩
  have hJB : x.1 ∈ Submission.Lib.TightStructure.chainRows row2 := by
    obtain ⟨j, hj, -⟩ := hxJ
    exact Submission.Lib.TightStructure.mem_chainRows.mpr ⟨j, hj⟩
  have hσgraph : ∀ r c, (r, c) ∈ all_black → c = sigmaOf hcard hrowB r :=
    fun r c h => eq_sigmaOf hcard hrowB h
  have hσrst : sigmaOf hcard hrowB x.1 = x.2 := (eq_sigmaOf hcard hrowB hxmemB).symm
  -- the target data
  intro z hzS z' hz'S hzz' hrr' hcc' brow hbrow hbrow1 brow2 hbrow2 hbrow2_1 hmax1 hmax2 hclt
  have hσr : brow.2 = sigmaOf hcard hrowB z.1 := by
    have h := eq_sigmaOf hcard hrowB hbrow
    rwa [hbrow1] at h
  have hσr' : brow2.2 = sigmaOf hcard hrowB z'.1 := by
    have h := eq_sigmaOf hcard hrowB hbrow2
    rwa [hbrow2_1] at h
  have hzlt : z.2.val < (sigmaOf hcard hrowB z.1).val := by
    rw [← hσr]
    exact lt_of_le_of_lt (le_max_left _ _) hmax1
  have hz'lt : z'.2.val < (sigmaOf hcard hrowB z'.1).val := by
    rw [← hσr']
    exact lt_of_le_of_lt (le_max_right _ _) hmax2
  have hzform := left_cell_form hcard hrowB hI hImono hIcol hJ hJmono hJcol hLD hleft
    hxmemB hxI hxJ hcA hcB hcC hzS rfl hzlt
  have hz'form := left_cell_form hcard hrowB hI hImono hIcol hJ hJmono hJcol hLD hleft
    hxmemB hxI hxJ hcA hcB hcC hz'S rfl hz'lt
  -- `z'` is strictly below and strictly right of `z`, and both are left of the black cell of row `z`
  have hz'lt_brow : z'.2.val < brow.2.val := by
    have hmax : max z.2.val z'.2.val = z'.2.val := max_eq_right (le_of_lt hclt)
    rwa [hmax] at hmax1
  rcases hzform with ⟨h1, h2, h3⟩ | ⟨h1, h2, r1, hr1v, hr1m⟩ | ⟨h1, h3⟩ |
    ⟨h1, h2, r0, hr0v, hr0m⟩ | ⟨h1, h2, h3⟩
  · -- `z` is the left flag of its own row: `z.2 + 1 = σ z.1`, impossible since `z.2 < z'.2 < σ z.1`
    exfalso
    have h3' : z.2.val + 1 = brow.2.val := by rwa [← hσr] at h3
    omega
  · -- the black cell below `z` is the black cell of column `z.2`
    exact ⟨r1, hr1m, hr1v⟩
  · -- `z.1` is the shared row and `z.2 + 1 = σ z.1`: same contradiction
    exfalso
    have h3' : z.2.val + 1 = brow.2.val := by rwa [← hσr] at h3
    omega
  · -- the black cell of column `z.2` is above `z` (row `z.1 - 1`): excluded by `z'`
    have hzpos : 0 < z.1.val := by
      rw [Fin.lt_def] at h1; omega
    have hr0eq : r0 = predFin z.1 hzpos := by
      apply Fin.ext
      simp only [predFin]
      omega
    have hcz : z.2 = sigmaOf hcard hrowB (predFin z.1 hzpos) := by
      have h := eq_sigmaOf hcard hrowB hr0m
      rwa [hr0eq] at h
    have hle_r : x.1 ≤ predFin z.1 hzpos := by
      rw [Fin.le_def]; simp only [predFin]; rw [Fin.lt_def] at h1; omega
    have hside := Submission.Lib.TightStructure.sigma_side_le
      (σ := sigmaOf hcard hrowB) hσgraph hI hImono hIcol hJ hJmono hJcol hIA hJB hσrst
    rcases hz'form with ⟨h1', h2', h3'⟩ | ⟨h1', h2', r1', hr1'v, hr1'm⟩ | ⟨h1', h3'⟩ |
      ⟨h1', h2', r0', hr0'v, hr0'm⟩ | ⟨h1', h2', h3'⟩
    · -- `z'` would be above the shared row
      exfalso
      rw [Fin.lt_def] at h1 h1'
      omega
    · exfalso
      rw [Fin.lt_def] at h1 h1'
      omega
    · exfalso
      rw [Fin.lt_def] at h1
      omega
    · -- `z'` is an `I`-row below the shared row: its black cell is also above
      have hz'pos : 0 < z'.1.val := by rw [Fin.lt_def] at h1'; omega
      have hr0'eq : r0' = predFin z'.1 hz'pos := by
        apply Fin.ext
        simp only [predFin]
        omega
      have hcz' : z'.2 = sigmaOf hcard hrowB (predFin z'.1 hz'pos) := by
        have h := eq_sigmaOf hcard hrowB hr0'm
        rwa [hr0'eq] at h
      have hle_r' : x.1 ≤ predFin z'.1 hz'pos := by
        rw [Fin.le_def]; simp only [predFin]; rw [Fin.lt_def] at h1'; omega
      have hzr'_lt : z'.2.val < (sigmaOf hcard hrowB z.1).val := by
        rw [← hσr]; exact hz'lt_brow
      rcases Submission.Lib.TightStructure.tight_row_cover hcard hrowB hImono hIcol hI
        hJmono hJcol hJ hLD (predFin z'.1 hz'pos) with hIm | hJm
      · -- `z'.1 - 1` is an `I`-row
        rcases lt_or_eq_of_le (show z.1 ≤ predFin z'.1 hz'pos by
          rw [Fin.le_def]; simp only [predFin]; omega) with hlt' | heq'
        · exfalso
          have hs := Submission.Lib.TightStructure.sigma_lt_of_I_rows
            (σ := sigmaOf hcard hrowB) hσgraph hI hImono hIcol h2 hIm hlt'
          rw [Fin.lt_def] at hs
          rw [← hcz'] at hs
          omega
        · exfalso
          have hzz : z'.2 = sigmaOf hcard hrowB z.1 := by rw [← heq'] at hcz'; exact hcz'
          rw [hzz] at hzr'_lt
          exact lt_irrefl _ hzr'_lt
      · -- `z'.1 - 1` is a `J`-row
        have hsideJ : (sigmaOf hcard hrowB (predFin z'.1 hz'pos)).val ≤ x.2.val :=
          hside.2.2.2 (predFin z'.1 hz'pos) hJm hle_r'
        have hc'le : z'.2.val ≤ x.2.val := by rw [hcz']; exact hsideJ
        have hcm : (sigmaOf hcard hrowB (predFin z.1 hzpos)).val < x.2.val := by
          rw [← hcz]; omega
        have hJm1 : predFin z.1 hzpos ∈ Submission.Lib.TightStructure.chainRows row2 := by
          rcases Submission.Lib.TightStructure.tight_row_cover hcard hrowB hImono hIcol hI
            hJmono hJcol hJ hLD (predFin z.1 hzpos) with hI1 | hJ1
          · exfalso
            have hcst := hside.2.2.1 (predFin z.1 hzpos) hI1 hle_r
            rw [Fin.le_def] at hcst
            omega
          · exact hJ1
        exact absurd (Submission.Lib.TightStructure.sigma_lt_of_J_rows
          (σ := sigmaOf hcard hrowB) hσgraph hJ hJmono hJcol hJm1 hJm
          (lt_predFin_of_lt hrr' hzpos hz'pos)) (by
          rw [Fin.lt_def]; rw [← hcz', ← hcz]; omega)
    · -- `z'` is a `J`-row below the shared row: `z'.2 + 1 = σ z'.1`
      have hσz'_lt : (sigmaOf hcard hrowB z'.1).val < x.2.val :=
        (Submission.Lib.TightStructure.sigma_side (σ := sigmaOf hcard hrowB) hσgraph hI
          hImono hIcol hJ hJmono hJcol hIA hJB hσrst).2.2.2 z'.1 h2' h1'
      have hcm : (sigmaOf hcard hrowB (predFin z.1 hzpos)).val < x.2.val := by
        rw [← hcz]; omega
      have hJm1 : predFin z.1 hzpos ∈ Submission.Lib.TightStructure.chainRows row2 := by
        rcases Submission.Lib.TightStructure.tight_row_cover hcard hrowB hImono hIcol hI
          hJmono hJcol hJ hLD (predFin z.1 hzpos) with hI1 | hJ1
        · exfalso
          have hcst := hside.2.2.1 (predFin z.1 hzpos) hI1 hle_r
          rw [Fin.le_def] at hcst
          omega
        · exact hJ1
      have hltpred : predFin z.1 hzpos < z'.1 := by
        rw [Fin.lt_def]; simp only [predFin]; omega
      exact absurd (Submission.Lib.TightStructure.sigma_lt_of_J_rows
        (σ := sigmaOf hcard hrowB) hσgraph hJ hJmono hJcol hJm1 h2' hltpred) (by
        rw [Fin.lt_def]; rw [← hcz]; omega)
  · -- `z` is the left flag of its own row (J-row below the cut): same contradiction as the first
    exfalso
    have h3' : z.2.val + 1 = brow.2.val := by rwa [← hσr] at h3
    omega
