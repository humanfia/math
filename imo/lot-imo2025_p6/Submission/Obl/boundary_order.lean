import Mathlib
import ChallengeDeps
import Submission.Obl.boundary_not_both
import Submission.Obl.monotone_chains
set_option linter.unusedVariables false

/-!
# `Submission.boundary_order`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.boundary_order`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/boundary_order/`
belong to this obligation.
-/

namespace Submission.Obl.boundary_order

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-- In a strictly increasing chain, an index whose value is `n - 1` is the last index. -/
lemma idx_val_last_of_val_last {k : ℕ} {f : Fin k → Fin n}
    (hf : ∀ i j : Fin k, i < j → f i < f j) {i : Fin k} (h : (f i).val = n - 1) :
    i.val = k - 1 := by
  by_contra hne
  have hik := i.isLt
  have hlt : i.val + 1 < k := by omega
  let j : Fin k := ⟨i.val + 1, hlt⟩
  have hij : i < j := by
    rw [Fin.lt_def]
    show i.val < i.val + 1
    omega
  have hlt2 := hf i j hij
  rw [Fin.lt_def, h] at hlt2
  have := j.isLt
  omega

/-- In a strictly increasing chain, an index whose value is `0` is the first index. -/
lemma idx_val_zero_of_val_zero {k : ℕ} {f : Fin k → Fin n}
    (hf : ∀ i j : Fin k, i < j → f i < f j) {i : Fin k} (h : (f i).val = 0) :
    i.val = 0 :=
  Submission.Obl.boundary_not_both.idx_val_zero hf h

/-- In a strictly decreasing chain, an index whose value is `0` is the last index. -/
lemma dec_idx_val_last_of_val_zero {k : ℕ} {g : Fin k → Fin n}
    (hg : ∀ i j : Fin k, i < j → g j < g i) {i : Fin k} (h : (g i).val = 0) :
    i.val = k - 1 := by
  by_contra hne
  have hik := i.isLt
  have hlt : i.val + 1 < k := by omega
  let j : Fin k := ⟨i.val + 1, hlt⟩
  have hij : i < j := by
    rw [Fin.lt_def]
    show i.val < i.val + 1
    omega
  have hlt2 := hg i j hij
  rw [Fin.lt_def, h] at hlt2
  have := j.isLt
  omega

/-- In a strictly decreasing chain, an index whose value is `n - 1` is the first index. -/
lemma dec_idx_val_zero_of_val_last {k : ℕ} {g : Fin k → Fin n}
    (hg : ∀ i j : Fin k, i < j → g j < g i) {i : Fin k} (h : (g i).val = n - 1) :
    i.val = 0 := by
  by_contra hne
  have hpos : 0 < i.val := Nat.pos_of_ne_zero hne
  have hk : 0 < k := by have := i.isLt; omega
  let j : Fin k := ⟨0, hk⟩
  have hji : j < i := by
    rw [Fin.lt_def]
    show (0:ℕ) < i.val
    omega
  have hlt2 := hg j i hji
  rw [Fin.lt_def, h] at hlt2
  have := (g j).isLt
  omega

end Submission.Obl.boundary_order

open Submission.Obl.boundary_order in
theorem Submission.boundary_order : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (P : Finset (Imo2025P6.Matilda n B)), Imo2025P6.IsValidConfiguration n B P → ∀ (L : ℕ) (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → ∀ (D : ℕ) (row2 col2 : Fin D → Fin n), (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → ∀ (r1 r2 r3 r4 c1 c2 c3 c4 : Fin n), r1.val = 0 → r2.val = n - 1 → c3.val = 0 → c4.val = n - 1 → (r1, c1) ∈ B → (r2, c2) ∈ B → (r3, c3) ∈ B → (r4, c4) ∈ B → (∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r1 ∧ col' i = c1) → (∀ (row' col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ B) → (∀ i j : Fin L, i < j → row' i < row' j) → (∀ i j : Fin L, i < j → col' i < col' j) → ∃ i : Fin L, row' i = r2 ∧ col' i = c2) → (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r3 ∧ col' i = c3) → (∀ (row' col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ B) → (∀ i j : Fin D, i < j → row' i < row' j) → (∀ i j : Fin D, i < j → col' j < col' i) → ∃ i : Fin D, row' i = r4 ∧ col' i = c4) → 2 ≤ L ∧ 2 ≤ D ∧ c1.val < c2.val ∧ r4.val < r3.val ∧ c1.val ≠ 0 ∧ c1.val ≠ n - 1 ∧ c2.val ≠ 0 ∧ c2.val ≠ n - 1 ∧ r3.val ≠ 0 ∧ r3.val ≠ n - 1 ∧ r4.val ≠ 0 ∧ r4.val ≠ n - 1 ∧ (∀ (r c : Fin n), (r, c) ∈ B → r.val = 1 → c1.val < c.val) ∧ (∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 2 → c.val < c2.val) ∧ (∀ (r c : Fin n), (r, c) ∈ B → c.val = 1 → r.val < r3.val) ∧ (∀ (r c : Fin n), (r, c) ∈ B → c.val = n - 2 → r4.val < r.val) := by
  intro n _ hn B P hvalid L row col hmem hrowmono hcolmono D row2 col2 hmem2 hrowmono2 hcolmono2
    r1 r2 r3 r4 c1 c2 c3 c4 hr1 hr2 hc3 hc4 hx1 hx2 hx3 hx4 hi1 hi2 hd3 hd4
  obtain ⟨hcard, hrowinj, hcolinj, _⟩ := hvalid
  have hrowinj' : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q :=
    fun p hp q hq h => hrowinj p hp q hq h
  have hcolinj' : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q :=
    fun p hp q hq h => hcolinj p hp q hq h
  -- ============================================================
  -- 1. Both witness chains have length at least two
  -- ============================================================
  have hL0 : L ≠ 0 := by
    intro h
    subst L
    obtain ⟨i, h1, h2⟩ := hi1 row col hmem hrowmono hcolmono
    exact absurd i.isLt (by omega)
  have hL1 : L ≠ 1 := by
    intro h
    subst L
    have hsub : B ⊆ {(r1, c1)} := by
      intro q hq
      obtain ⟨i, hir, hic⟩ := hi1 (fun _ : Fin 1 => q.1) (fun _ : Fin 1 => q.2)
        (fun _ => hq)
        (fun a b hab => by
          rw [Fin.lt_def] at hab
          have h1 := a.isLt
          have h2 := b.isLt
          omega)
        (fun a b hab => by
          rw [Fin.lt_def] at hab
          have h1 := a.isLt
          have h2 := b.isLt
          omega)
      exact Finset.mem_singleton.mpr (Prod.ext hir hic)
    have hle : B.card ≤ 1 := by
      calc B.card ≤ ({(r1, c1)} : Finset (Imo2025P6.Point n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    rw [hcard] at hle
    omega
  have hL2 : 2 ≤ L := by
    rcases Nat.lt_or_ge L 2 with h | h
    · have h01 : L = 0 ∨ L = 1 := by omega
      rcases h01 with h0 | h1
      · exact absurd h0 hL0
      · exact absurd h1 hL1
    · exact h
  have hD0 : D ≠ 0 := by
    intro h
    subst D
    obtain ⟨i, h1, h2⟩ := hd3 row2 col2 hmem2 hrowmono2 hcolmono2
    exact absurd i.isLt (by omega)
  have hD1 : D ≠ 1 := by
    intro h
    subst D
    have hsub : B ⊆ {(r3, c3)} := by
      intro q hq
      obtain ⟨i, hir, hic⟩ := hd3 (fun _ : Fin 1 => q.1) (fun _ : Fin 1 => q.2)
        (fun _ => hq)
        (fun a b hab => by
          rw [Fin.lt_def] at hab
          have h1 := a.isLt
          have h2 := b.isLt
          omega)
        (fun a b hab => by
          rw [Fin.lt_def] at hab
          have h1 := a.isLt
          have h2 := b.isLt
          omega)
      exact Finset.mem_singleton.mpr (Prod.ext hir hic)
    have hle : B.card ≤ 1 := by
      calc B.card ≤ ({(r3, c3)} : Finset (Imo2025P6.Point n)).card := Finset.card_le_card hsub
        _ = 1 := Finset.card_singleton _
    rw [hcard] at hle
    omega
  have hD2 : 2 ≤ D := by
    rcases Nat.lt_or_ge D 2 with h | h
    · have h01 : D = 0 ∨ D = 1 := by omega
      rcases h01 with h0 | h1
      · exact absurd h0 hD0
      · exact absurd h1 hD1
    · exact h
  -- ============================================================
  -- 2. Where the four essential cells sit in the witness chains
  -- ============================================================
  obtain ⟨i1, hi1r, hi1c⟩ := hi1 row col hmem hrowmono hcolmono
  obtain ⟨i2, hi2r, hi2c⟩ := hi2 row col hmem hrowmono hcolmono
  obtain ⟨j3, hj3r, hj3c⟩ := hd3 row2 col2 hmem2 hrowmono2 hcolmono2
  obtain ⟨j4, hj4r, hj4c⟩ := hd4 row2 col2 hmem2 hrowmono2 hcolmono2
  have hi1v : i1.val = 0 := idx_val_zero_of_val_zero hrowmono (by rw [hi1r]; exact hr1)
  have hi2v : i2.val = L - 1 := idx_val_last_of_val_last hrowmono (by rw [hi2r]; exact hr2)
  have hj3v : j3.val = D - 1 := dec_idx_val_last_of_val_zero hcolmono2 (by rw [hj3c]; exact hc3)
  have hj4v : j4.val = 0 := dec_idx_val_zero_of_val_last hcolmono2 (by rw [hj4c]; exact hc4)
  let i0 : Fin L := ⟨0, by omega⟩
  let iL : Fin L := ⟨L - 1, by omega⟩
  let j0 : Fin D := ⟨0, by omega⟩
  let jD : Fin D := ⟨D - 1, by omega⟩
  have hi0row : row i0 = r1 := by
    have h := hi1r
    rw [show i1 = i0 from Fin.ext (by simp [i0, hi1v])] at h
    exact h
  have hi0col : col i0 = c1 := by
    have h := hi1c
    rw [show i1 = i0 from Fin.ext (by simp [i0, hi1v])] at h
    exact h
  have hiLrow : row iL = r2 := by
    have h := hi2r
    rw [show i2 = iL from Fin.ext (by simp [iL, hi2v])] at h
    exact h
  have hiLcol : col iL = c2 := by
    have h := hi2c
    rw [show i2 = iL from Fin.ext (by simp [iL, hi2v])] at h
    exact h
  have hj0row : row2 j0 = r4 := by
    have h := hj4r
    rw [show j4 = j0 from Fin.ext (by simp [j0, hj4v])] at h
    exact h
  have hj0col : col2 j0 = c4 := by
    have h := hj4c
    rw [show j4 = j0 from Fin.ext (by simp [j0, hj4v])] at h
    exact h
  have hjDrow : row2 jD = r3 := by
    have h := hj3r
    rw [show j3 = jD from Fin.ext (by simp [jD, hj3v])] at h
    exact h
  have hjDcol : col2 jD = c3 := by
    have h := hj3c
    rw [show j3 = jD from Fin.ext (by simp [jD, hj3v])] at h
    exact h
  have hi0L : i0 < iL := by
    rw [Fin.lt_def]
    show (0:ℕ) < L - 1
    omega
  have hj0D : j0 < jD := by
    rw [Fin.lt_def]
    show (0:ℕ) < D - 1
    omega
  -- ============================================================
  -- 3. The order facts and the corner exclusions
  -- ============================================================
  have hc12 : c1.val < c2.val := by
    have h := hcolmono i0 iL hi0L
    rw [hi0col, hiLcol] at h
    exact h
  have hr43 : r4.val < r3.val := by
    have h := hrowmono2 j0 jD hj0D
    rw [hj0row, hjDrow] at h
    exact h
  have hc1ne0 : c1.val ≠ 0 := by
    intro hc10
    have hpt : (r3, c3) = (r1, c1) := by
      apply hcolinj
      · exact hx3
      · exact hx1
      · show c3.val = c1.val
        omega
    have hr3r1 : r3 = r1 := congrArg Prod.fst hpt
    have hj3first : j3.val = 0 :=
      idx_val_zero_of_val_zero hrowmono2 (by rw [hj3r, hr3r1]; exact hr1)
    have hj3last : j3.val = D - 1 :=
      dec_idx_val_last_of_val_zero hcolmono2 (by rw [hj3c]; exact hc3)
    omega
  have hc1ne_last : c1.val ≠ n - 1 := by
    intro hc1last
    let i1' : Fin L := ⟨1, by omega⟩
    have hi0i1 : i0 < i1' := by
      rw [Fin.lt_def]
      show (0:ℕ) < 1
      omega
    have h := hcolmono i0 i1' hi0i1
    rw [hi0col] at h
    rw [Fin.lt_def] at h
    rw [hc1last] at h
    have := (col i1').isLt
    omega
  have hc2ne0 : c2.val ≠ 0 := by
    intro hc20
    let iLm : Fin L := ⟨L - 2, by omega⟩
    have hiLm : iLm < iL := by
      rw [Fin.lt_def]
      show L - 2 < L - 1
      omega
    have h := hcolmono iLm iL hiLm
    rw [hiLcol] at h
    rw [Fin.lt_def] at h
    rw [hc20] at h
    omega
  have hc2ne_last : c2.val ≠ n - 1 := by
    intro hc2last
    have hpt : (r4, c4) = (r2, c2) := by
      apply hcolinj
      · exact hx4
      · exact hx2
      · show c4.val = c2.val
        omega
    have hr4r2 : r4 = r2 := congrArg Prod.fst hpt
    have hj4first : j4.val = 0 :=
      dec_idx_val_zero_of_val_last hcolmono2 (by rw [hj4c]; exact hc4)
    have hj4last : j4.val = D - 1 :=
      idx_val_last_of_val_last hrowmono2 (by rw [hj4r, hr4r2]; exact hr2)
    omega
  have hr3ne0 : r3.val ≠ 0 := by
    intro hr30
    have hj3first : j3.val = 0 :=
      idx_val_zero_of_val_zero hrowmono2 (by rw [hj3r]; exact hr30)
    have hj3last : j3.val = D - 1 :=
      dec_idx_val_last_of_val_zero hcolmono2 (by rw [hj3c]; exact hc3)
    omega
  have hr3ne_last : r3.val ≠ n - 1 := by
    intro hr3last
    have hpt : (r3, c3) = (r2, c2) := by
      apply hrowinj
      · exact hx3
      · exact hx2
      · show r3.val = r2.val
        omega
    have hc2c3 : c2 = c3 := (congrArg Prod.snd hpt).symm
    have hi2first : i2.val = 0 :=
      idx_val_zero_of_val_zero hcolmono (by rw [hi2c, hc2c3]; exact hc3)
    have hi2last : i2.val = L - 1 :=
      idx_val_last_of_val_last hrowmono (by rw [hi2r]; exact hr2)
    omega
  have hr4ne0 : r4.val ≠ 0 := by
    intro hr40
    have hpt : (r4, c4) = (r1, c1) := by
      apply hrowinj
      · exact hx4
      · exact hx1
      · show r4.val = r1.val
        omega
    have hc1c4 : c1 = c4 := (congrArg Prod.snd hpt).symm
    have hi1first : i1.val = 0 :=
      idx_val_zero_of_val_zero hrowmono (by rw [hi1r]; exact hr1)
    have hi1last : i1.val = L - 1 :=
      idx_val_last_of_val_last hcolmono (by rw [hi1c, hc1c4]; exact hc4)
    omega
  have hr4ne_last : r4.val ≠ n - 1 := by
    intro hr4last
    have hj4first : j4.val = 0 :=
      dec_idx_val_zero_of_val_last hcolmono2 (by rw [hj4c]; exact hc4)
    have hj4last : j4.val = D - 1 :=
      idx_val_last_of_val_last hrowmono2 (by rw [hj4r]; exact hr4last)
    omega
  -- ============================================================
  -- 4. A chain of length L (D) missing an essential cell is impossible
  -- ============================================================
  have contra_inc : ∀ (x : Imo2025P6.Point n) (C : Finset (Imo2025P6.Point n)),
      C.card = L → C ⊆ B → Submission.Obl.boundary_not_both.IsIncC C → x ∉ C →
      (∀ (row' col' : Fin L → Fin n), (∀ i, (row' i, col' i) ∈ B) →
        (∀ i j : Fin L, i < j → row' i < row' j) →
        (∀ i j : Fin L, i < j → col' i < col' j) →
        ∃ i : Fin L, row' i = x.1 ∧ col' i = x.2) → False := by
    intro x C hCc hCsub hCinc hCnot hess
    obtain ⟨pt, hptC, hptrow⟩ :=
      Submission.Obl.monotone_chains.chain_enum (S := B) hCc hCsub hrowinj'
    have hres := hess (fun i => (pt i).1) (fun i => (pt i).2)
      (fun i => hCsub (hptC i))
      (fun i j hij => hptrow i j hij)
      (fun i j hij => hCinc (pt i) (hptC i) (pt j) (hptC j) (hptrow i j hij))
    obtain ⟨i, h1, h2⟩ := hres
    have hptx : pt i = x := Prod.ext h1 h2
    exact hCnot (hptx ▸ hptC i)
  have contra_dec : ∀ (x : Imo2025P6.Point n) (C : Finset (Imo2025P6.Point n)),
      C.card = D → C ⊆ B → Submission.Obl.boundary_not_both.IsDecC C → x ∉ C →
      (∀ (row' col' : Fin D → Fin n), (∀ i, (row' i, col' i) ∈ B) →
        (∀ i j : Fin D, i < j → row' i < row' j) →
        (∀ i j : Fin D, i < j → col' j < col' i) →
        ∃ i : Fin D, row' i = x.1 ∧ col' i = x.2) → False := by
    intro x C hCc hCsub hCdec hCnot hdss
    obtain ⟨pt, hptC, hptrow⟩ :=
      Submission.Obl.monotone_chains.chain_enum (S := B) hCc hCsub hrowinj'
    have hres := hdss (fun i => (pt i).1) (fun i => (pt i).2)
      (fun i => hCsub (hptC i))
      (fun i j hij => hptrow i j hij)
      (fun i j hij => hCdec (pt i) (hptC i) (pt j) (hptC j) (hptrow i j hij))
    obtain ⟨i, h1, h2⟩ := hres
    have hptx : pt i = x := Prod.ext h1 h2
    exact hCnot (hptx ▸ hptC i)
  -- ============================================================
  -- 5. The four blocking facts
  -- ============================================================
  have hblock1 : ∀ (r c : Fin n), (r, c) ∈ B → r.val = 1 → c1.val < c.val := by
    intro r c hrc hrv
    rcases lt_or_ge c.val c1.val with hlt | hge
    · -- c < c1: splice (r, c) at the front of the increasing chain
      let i1' : Fin L := ⟨1, by omega⟩
      have hi0i1 : i0 < i1' := by
        rw [Fin.lt_def]
        show (0:ℕ) < 1
        omega
      have hrow1gt0 : 0 < (row i1').val := by
        have h := hrowmono i0 i1' hi0i1
        rw [Fin.lt_def, hi0row, hr1] at h
        exact h
      have hrow1ne1 : (row i1').val ≠ 1 := by
        intro hr11
        have hpt : (row i1', col i1') = (r, c) := by
          apply hrowinj
          · exact hmem i1'
          · exact hrc
          · show (row i1').val = r.val
            omega
        have hcol1 : col i1' = c := congrArg Prod.snd hpt
        have hcol01 : col i0 < col i1' := hcolmono i0 i1' hi0i1
        rw [hi0col, hcol1] at hcol01
        exact absurd hcol01 (not_lt.mpr (le_of_lt hlt))
      have hrow1ge : 2 ≤ (row i1').val := by omega
      have hzrow : ∀ i : Fin L, i ≠ i0 → r < row i := by
        intro i hi
        have hiv : i.val ≠ 0 := by
          intro hv
          exact hi (Fin.ext (by simp [i0, hv]))
        have hlei : i1' ≤ i := by
          rw [Fin.le_def]
          show 1 ≤ i.val
          omega
        have hle : row i1' ≤ row i :=
          Submission.Obl.boundary_not_both.mono_of_lt hrowmono i1' i hlei
        have hle' : (row i1').val ≤ (row i).val := Fin.le_def.mp hle
        rw [Fin.lt_def]
        omega
      have hzcol : ∀ i : Fin L, i ≠ i0 → c < col i := by
        intro i hi
        have hi0le : i0 ≤ i := by
          rw [Fin.le_def]
          show 0 ≤ i.val
          omega
        have hle : col i0 ≤ col i :=
          Submission.Obl.boundary_not_both.mono_of_lt hcolmono i0 i hi0le
        have hle' : (col i0).val ≤ (col i).val := Fin.le_def.mp hle
        rw [hi0col] at hle'
        rw [Fin.lt_def]
        omega
      have hzne : (r, c) ≠ (row i0, col i0) := by
        intro heq
        have h2 : c = col i0 := congrArg Prod.snd heq
        rw [hi0col] at h2
        have : c.val = c1.val := by rw [h2]
        omega
      obtain ⟨C, hCcard, hCsub, hCinc, hCmiss⟩ :=
        Submission.Obl.boundary_not_both.inc_insert_prepend (S := B) (row := row) (col := col)
          hmem hrowmono hcolmono i0 (z := (r, c)) hrc hzrow hzcol hzne
      exfalso
      refine contra_inc (r1, c1) C hCcard hCsub hCinc ?_ hi1
      rwa [show (row i0, col i0) = (r1, c1) from Prod.ext hi0row hi0col] at hCmiss
    · rcases eq_or_lt_of_le hge with heq | hgt
      · -- c = c1: same column as (r1, c1)
        have hpt : (r, c) = (r1, c1) := by
          apply hcolinj
          · exact hrc
          · exact hx1
          · show c.val = c1.val
            omega
        have h1 : r.val = r1.val := congrArg (fun p => p.1.val) hpt
        omega
      · exact hgt
  have hblock2 : ∀ (r c : Fin n), (r, c) ∈ B → r.val = n - 2 → c.val < c2.val := by
    intro r c hrc hrv
    rcases lt_or_ge c.val c2.val with hlt | hge
    · exact hlt
    · have hcne : c.val ≠ c2.val := by
        intro heq
        have hpt : (r, c) = (r2, c2) := by
          apply hcolinj
          · exact hrc
          · exact hx2
          · show c.val = c2.val
            exact heq
        have h1 : r.val = r2.val := congrArg (fun p => p.1.val) hpt
        omega
      have hcgt : c2.val < c.val := by omega
      let iLm : Fin L := ⟨L - 2, by omega⟩
      have hiLmL : iLm < iL := by
        rw [Fin.lt_def]
        show L - 2 < L - 1
        omega
      have hrowLm_lt : (row iLm).val < n - 2 := by
        have hltLm : (row iLm).val < n - 1 := by
          have h := hrowmono iLm iL hiLmL
          rw [Fin.lt_def, hiLrow, hr2] at h
          exact h
        by_contra hcon
        have heqrow : (row iLm).val = n - 2 := by omega
        have hpt : (row iLm, col iLm) = (r, c) := by
          apply hrowinj
          · exact hmem iLm
          · exact hrc
          · show (row iLm).val = r.val
            omega
        have hcol : col iLm = c := congrArg Prod.snd hpt
        have hcolLm : col iLm < col iL := hcolmono iLm iL hiLmL
        rw [hiLcol, hcol] at hcolLm
        omega
      have hzrow : ∀ i : Fin L, i ≠ iL → row i < r := by
        intro i hi
        have hne' : i.val ≠ L - 1 := by
          intro hv
          exact hi (Fin.ext (by simp [iL, hv]))
        have hlei : i ≤ iLm := by
          rw [Fin.le_def]
          show i.val ≤ L - 2
          have := i.isLt
          omega
        have hle : row i ≤ row iLm :=
          Submission.Obl.boundary_not_both.mono_of_lt hrowmono i iLm hlei
        have hle' : (row i).val ≤ (row iLm).val := Fin.le_def.mp hle
        rw [Fin.lt_def]
        omega
      have hzcol : ∀ i : Fin L, i ≠ iL → col i < c := by
        intro i hi
        have hne' : i.val ≠ L - 1 := by
          intro hv
          exact hi (Fin.ext (by simp [iL, hv]))
        have hlei : i ≤ iLm := by
          rw [Fin.le_def]
          show i.val ≤ L - 2
          have := i.isLt
          omega
        have hle : col i ≤ col iLm :=
          Submission.Obl.boundary_not_both.mono_of_lt hcolmono i iLm hlei
        have hle' : (col i).val ≤ (col iLm).val := Fin.le_def.mp hle
        have hcolLm_lt : (col iLm).val < c2.val := by
          have h := hcolmono iLm iL hiLmL
          rw [Fin.lt_def, hiLcol] at h
          exact h
        rw [Fin.lt_def]
        omega
      have hzne : (r, c) ≠ (row iL, col iL) := by
        intro heq
        have h2 : c = col iL := congrArg Prod.snd heq
        rw [hiLcol] at h2
        have : c.val = c2.val := by rw [h2]
        omega
      obtain ⟨C, hCcard, hCsub, hCinc, hCmiss⟩ :=
        Submission.Obl.boundary_not_both.inc_insert_append (S := B) (row := row) (col := col)
          hmem hrowmono hcolmono iL (z := (r, c)) hrc hzrow hzcol hzne
      exfalso
      refine contra_inc (r2, c2) C hCcard hCsub hCinc ?_ hi2
      rwa [show (row iL, col iL) = (r2, c2) from Prod.ext hiLrow hiLcol] at hCmiss
  have hblock3 : ∀ (r c : Fin n), (r, c) ∈ B → c.val = 1 → r.val < r3.val := by
    intro r c hrc hcv
    rcases lt_or_ge r.val r3.val with hlt | hge
    · exact hlt
    · have hrne : r.val ≠ r3.val := by
        intro heq
        have hpt : (r, c) = (r3, c3) := by
          apply hrowinj
          · exact hrc
          · exact hx3
          · show r.val = r3.val
            exact heq
        have h1 : c.val = c3.val := congrArg (fun p => p.2.val) hpt
        omega
      have hrgt : r3.val < r.val := by omega
      let jDm : Fin D := ⟨D - 2, by omega⟩
      have hjDmD : jDm < jD := by
        rw [Fin.lt_def]
        show D - 2 < D - 1
        omega
      have hrowDm_lt : (row2 jDm).val < r3.val := by
        have h := hrowmono2 jDm jD hjDmD
        rw [Fin.lt_def, hjDrow] at h
        exact h
      have hcolDm_gt1 : 1 < (col2 jDm).val := by
        have hgt : 0 < (col2 jDm).val := by
          have h := hcolmono2 jDm jD hjDmD
          rw [Fin.lt_def, hjDcol, hc3] at h
          exact h
        by_contra hcon
        have heqcol : (col2 jDm).val = 1 := by omega
        have hpt : (row2 jDm, col2 jDm) = (r, c) := by
          apply hcolinj
          · exact hmem2 jDm
          · exact hrc
          · show (col2 jDm).val = c.val
            omega
        have hrow : row2 jDm = r := congrArg Prod.fst hpt
        have h1 : (row2 jDm).val = r.val := congrArg Fin.val hrow
        omega
      have hzrow : ∀ i : Fin D, i ≠ jD → row2 i < r := by
        intro i hi
        have hne' : i.val ≠ D - 1 := by
          intro hv
          exact hi (Fin.ext (by simp [jD, hv]))
        have hlei : i ≤ jDm := by
          rw [Fin.le_def]
          show i.val ≤ D - 2
          have := i.isLt
          omega
        have hle : row2 i ≤ row2 jDm :=
          Submission.Obl.boundary_not_both.mono_of_lt hrowmono2 i jDm hlei
        have hle' : (row2 i).val ≤ (row2 jDm).val := Fin.le_def.mp hle
        rw [Fin.lt_def]
        omega
      have hzcol : ∀ i : Fin D, i ≠ jD → c < col2 i := by
        intro i hi
        have hne' : i.val ≠ D - 1 := by
          intro hv
          exact hi (Fin.ext (by simp [jD, hv]))
        have hlei : i ≤ jDm := by
          rw [Fin.le_def]
          show i.val ≤ D - 2
          have := i.isLt
          omega
        have hle : col2 jDm ≤ col2 i :=
          Submission.Obl.boundary_not_both.mono_of_lt_dec hcolmono2 i jDm hlei
        have hle' : (col2 jDm).val ≤ (col2 i).val := Fin.le_def.mp hle
        rw [Fin.lt_def]
        omega
      have hzne : (r, c) ≠ (row2 jD, col2 jD) := by
        intro heq
        have h2 : r = row2 jD := congrArg Prod.fst heq
        rw [hjDrow] at h2
        have : r.val = r3.val := by rw [h2]
        omega
      obtain ⟨C, hCcard, hCsub, hCdec, hCmiss⟩ :=
        Submission.Obl.boundary_not_both.dec_insert_append (S := B) (row := row2) (col := col2)
          hmem2 hrowmono2 hcolmono2 jD (z := (r, c)) hrc hzrow hzcol hzne
      exfalso
      refine contra_dec (r3, c3) C hCcard hCsub hCdec ?_ hd3
      rwa [show (row2 jD, col2 jD) = (r3, c3) from Prod.ext hjDrow hjDcol] at hCmiss
  have hblock4 : ∀ (r c : Fin n), (r, c) ∈ B → c.val = n - 2 → r4.val < r.val := by
    intro r c hrc hcv
    rcases lt_or_ge r.val r4.val with hlt | hge
    · -- r < r4: splice (r, c) at the front of the decreasing chain
      let j1' : Fin D := ⟨1, by omega⟩
      have hj0j1 : j0 < j1' := by
        rw [Fin.lt_def]
        show (0:ℕ) < 1
        omega
      have hrow1gt : r4.val < (row2 j1').val := by
        have h := hrowmono2 j0 j1' hj0j1
        rw [Fin.lt_def, hj0row] at h
        exact h
      have hcol1lt : (col2 j1').val < n - 1 := by
        have h := hcolmono2 j0 j1' hj0j1
        rw [Fin.lt_def, hj0col, hc4] at h
        exact h
      have hj1colne : (col2 j1').val ≠ n - 2 := by
        intro heq
        have hpt : (row2 j1', col2 j1') = (r, c) := by
          apply hcolinj
          · exact hmem2 j1'
          · exact hrc
          · show (col2 j1').val = c.val
            omega
        have hrow : row2 j1' = r := congrArg Prod.fst hpt
        have h1 : (row2 j1').val = r.val := congrArg Fin.val hrow
        omega
      have hzrow : ∀ i : Fin D, i ≠ j0 → r < row2 i := by
        intro i hi
        have hne' : i.val ≠ 0 := by
          intro hv
          exact hi (Fin.ext (by simp [j0, hv]))
        have hgei : j1' ≤ i := by
          rw [Fin.le_def]
          show 1 ≤ i.val
          omega
        have hle : row2 j1' ≤ row2 i :=
          Submission.Obl.boundary_not_both.mono_of_lt hrowmono2 j1' i hgei
        have hle' : (row2 j1').val ≤ (row2 i).val := Fin.le_def.mp hle
        rw [Fin.lt_def]
        omega
      have hzcol : ∀ i : Fin D, i ≠ j0 → col2 i < c := by
        intro i hi
        have hne' : i.val ≠ 0 := by
          intro hv
          exact hi (Fin.ext (by simp [j0, hv]))
        have hgei : j1' ≤ i := by
          rw [Fin.le_def]
          show 1 ≤ i.val
          omega
        have hle : col2 i ≤ col2 j1' :=
          Submission.Obl.boundary_not_both.mono_of_lt_dec hcolmono2 j1' i hgei
        have hle' : (col2 i).val ≤ (col2 j1').val := Fin.le_def.mp hle
        rw [Fin.lt_def]
        omega
      have hzne : (r, c) ≠ (row2 j0, col2 j0) := by
        intro heq
        have h2 : c = col2 j0 := congrArg Prod.snd heq
        rw [hj0col] at h2
        have : c.val = n - 1 := by rw [h2]; exact hc4
        omega
      obtain ⟨C, hCcard, hCsub, hCdec, hCmiss⟩ :=
        Submission.Obl.boundary_not_both.dec_insert_prepend (S := B) (row := row2) (col := col2)
          hmem2 hrowmono2 hcolmono2 j0 (z := (r, c)) hrc hzrow hzcol hzne
      exfalso
      refine contra_dec (r4, c4) C hCcard hCsub hCdec ?_ hd4
      rwa [show (row2 j0, col2 j0) = (r4, c4) from Prod.ext hj0row hj0col] at hCmiss
    · rcases eq_or_lt_of_le hge with heq | hgt
      · -- r = r4: same row as (r4, c4)
        have hpt : (r, c) = (r4, c4) := by
          apply hrowinj
          · exact hrc
          · exact hx4
          · show r.val = r4.val
            omega
        have h1 : c.val = c4.val := congrArg (fun p => p.2.val) hpt
        omega
      · exact hgt
  exact ⟨hL2, hD2, hc12, hr43, hc1ne0, hc1ne_last, hc2ne0, hc2ne_last,
    hr3ne0, hr3ne_last, hr4ne0, hr4ne_last, hblock1, hblock2, hblock3, hblock4⟩
