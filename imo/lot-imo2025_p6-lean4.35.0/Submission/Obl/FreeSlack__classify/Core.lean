import Submission.Obl.FreeSlack__classify.Setup
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# The pair classification of the slot set

Every two distinct slot cells are separated, except possibly an own flag of the row of `x`
paired with a cross flag whose source row is the row of `x`.

The hypotheses are bundled in the structure `Ctx` so that the many lemmas below stay
readable.
-/

namespace Submission.Obl.FreeSlack__classify

open Imo2025P6

open Submission.Lib.Fooling (BetweenBox)
open Submission.Lib.FoolingSlots (crossRow crossFlag crossFlags)
open Submission.Lib.TightStructure (chainRows)

variable {n : ℕ} [NeZero n]
variable {B : Finset (Point n)} {σ : Fin n → Fin n}
variable {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
variable {x : Point n} {k cst : Fin n}

/-- The hypotheses of the classification, bundled. -/
structure Ctx (B : Finset (Point n)) (σ : Fin n → Fin n)
    (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n)
    (x : Point n) (k cst : Fin n) : Type where
  hcard : B.card = n
  hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q
  hcolB : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q
  hmemSig : ∀ r : Fin n, (r, σ r) ∈ B
  hgraph : ∀ r c : Fin n, (r, c) ∈ B → c = σ r
  hrow : ∀ i j : Fin L, i < j → row i < row j
  hcol : ∀ i j : Fin L, i < j → col i < col j
  hmem : ∀ i : Fin L, (row i, col i) ∈ B
  hrow2 : ∀ i j : Fin D, i < j → row2 i < row2 j
  hcol2 : ∀ i j : Fin D, i < j → col2 j < col2 i
  hmem2 : ∀ i : Fin D, (row2 i, col2 i) ∈ B
  hLD : L + D = n
  hxB : x ∈ B
  hxI : ∀ i : Fin L, (row i, col i) ≠ x
  hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x
  hkB : (k, cst) ∈ B
  hkI : (k, cst) ∈ Submission.Lib.FoolingStructure.chainSet row col
  hkj : (k, cst) ∈ Submission.Lib.FoolingStructure.chainSet row2 col2

namespace Ctx

/-- The hypotheses, as a parameter of every lemma below. -/
abbrev C (C : Ctx B σ L D row col row2 col2 x k cst) : Ctx B σ L D row col row2 col2 x k cst := C

/-! ### Basic consequences -/

theorem sigma_k (C : Ctx B σ L D row col row2 col2 x k cst) : σ k = cst :=
  (C.hgraph k cst C.hkB).symm

theorem sigma_injS (C : Ctx B σ L D row col row2 col2 x k cst) : Function.Injective σ :=
  Submission.Obl.FreeSlack__classify.sigma_inj C.hmemSig C.hcolB

/-- The only row whose black column is the cross column is the cross row. -/
theorem eq_k_of_sigma (C : Ctx B σ L D row col row2 col2 x k cst) {q : Fin n}
    (h : σ q = cst) : q = k :=
  C.sigma_injS (by rw [h, C.sigma_k])

theorem k_row_I (C : Ctx B σ L D row col row2 col2 x k cst) : k ∈ chainRows row := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp C.hkI
  exact Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i, congrArg Prod.fst hi⟩

theorem k_row_J (C : Ctx B σ L D row col row2 col2 x k cst) : k ∈ chainRows row2 := by
  obtain ⟨i, -, hi⟩ := Finset.mem_image.mp C.hkj
  exact Submission.Lib.TightStructure.mem_chainRows.mpr ⟨i, congrArg Prod.fst hi⟩

theorem free_row_ne_k (C : Ctx B σ L D row col row2 col2 x k cst) : x.1 ≠ k :=
  Submission.Obl.FreeSlack__classify.x_row_ne_k (B := B) C.hrowB C.hxB C.hxI C.hkB C.hkI

/-- The four side facts around the shared cell. -/
theorem sides (C : Ctx B σ L D row col row2 col2 x k cst) :
    (∀ r, r ∈ chainRows row → r < k → σ r < cst) ∧
    (∀ r, r ∈ chainRows row2 → r < k → cst < σ r) ∧
    (∀ r, r ∈ chainRows row → k < r → cst < σ r) ∧
    (∀ r, r ∈ chainRows row2 → k < r → σ r < cst) :=
  Submission.Obl.FreeSlack__classify.side_facts C.hgraph C.hmem C.hrow C.hcol
    C.hmem2 C.hrow2 C.hcol2 C.k_row_I C.k_row_J C.sigma_k

/-- Side fact: an `I`-row above the cross row has its black column below the cross column. -/
theorem side_I_lt (C : Ctx B σ L D row col row2 col2 x k cst) {r : Fin n}
    (hr : r ∈ chainRows row) (h : r < k) : σ r < cst := (C.sides).1 r hr h

/-- Side fact: a `J`-row above the cross row has its black column above the cross column. -/
theorem side_J_lt (C : Ctx B σ L D row col row2 col2 x k cst) {r : Fin n}
    (hr : r ∈ chainRows row2) (h : r < k) : cst < σ r := (C.sides).2.1 r hr h

/-- Side fact: an `I`-row below the cross row has its black column above the cross column. -/
theorem side_I_gt (C : Ctx B σ L D row col row2 col2 x k cst) {r : Fin n}
    (hr : r ∈ chainRows row) (h : k < r) : cst < σ r := (C.sides).2.2.1 r hr h

/-- Side fact: a `J`-row below the cross row has its black column below the cross column. -/
theorem side_J_gt (C : Ctx B σ L D row col row2 col2 x k cst) {r : Fin n}
    (hr : r ∈ chainRows row2) (h : k < r) : σ r < cst := (C.sides).2.2.2 r hr h

/-- The non-strict side facts, valid also at the shared row. -/
theorem sides_le (C : Ctx B σ L D row col row2 col2 x k cst) :
    (∀ r, r ∈ chainRows row → r ≤ k → σ r ≤ cst) ∧
    (∀ r, r ∈ chainRows row2 → r ≤ k → cst ≤ σ r) ∧
    (∀ r, r ∈ chainRows row → k ≤ r → cst ≤ σ r) ∧
    (∀ r, r ∈ chainRows row2 → k ≤ r → σ r ≤ cst) :=
  Submission.Obl.FreeSlack__classify.side_facts_le C.hgraph C.hmem C.hrow C.hcol
    C.hmem2 C.hrow2 C.hcol2 C.k_row_I C.k_row_J C.sigma_k

theorem mono_I (C : Ctx B σ L D row col row2 col2 x k cst) {r r' : Fin n}
    (hr : r ∈ chainRows row) (hr' : r' ∈ chainRows row) (h : r < r') : σ r < σ r' :=
  Submission.Obl.FreeSlack__classify.sigma_lt_I C.hgraph C.hmem C.hrow C.hcol hr hr' h

theorem mono_J (C : Ctx B σ L D row col row2 col2 x k cst) {r r' : Fin n}
    (hr : r ∈ chainRows row2) (hr' : r' ∈ chainRows row2) (h : r < r') : σ r' < σ r :=
  Submission.Obl.FreeSlack__classify.sigma_lt_J C.hgraph C.hmem2 C.hrow2 C.hcol2 hr hr' h

/-- Every row but the row of `x` is a row of one of the two chains. -/
theorem row_cover (C : Ctx B σ L D row col row2 col2 x k cst) (r : Fin n) (hrx : r ≠ x.1) :
    r ∈ chainRows row ∨ r ∈ chainRows row2 :=
  Submission.Obl.FreeSlack__classify.edge_row_cover C.hcard C.hrow C.hcol C.hmem C.hrow2 C.hcol2
    C.hmem2 C.hLD C.hxB C.hxI C.hxJ C.hmemSig r hrx

/-- The cross flag of row `z.1` is `z` itself. -/
theorem crossFlag_eq_of (C : Ctx B σ L D row col row2 col2 x k cst) {z : Point n} {q : Fin n}
    (hq : (z.1.val < k.val ∧ q.val = z.1.val + 1) ∨
      (k.val < z.1.val ∧ q.val + 1 = z.1.val))
    (hqB : (q, z.2) ∈ B) : crossFlag σ k z.1 = z := by
  have hcr : crossRow k z.1 = q := by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Fin.ext (by
        rw [Submission.Lib.FoolingSlots.crossRow_of_lt h1]; omega)
    · exact Fin.ext (by
        rw [Submission.Lib.FoolingSlots.crossRow_of_gt h1]; omega)
  have hσq : σ q = z.2 := (C.hgraph q z.2 hqB).symm
  have h2 : crossFlag σ k z.1 = (z.1, σ q) := by
    simp only [crossFlag, hcr]
  rw [h2, hσq]

/-- The own column of a row is determined by the row's black column. -/
theorem own_col_unique (C : Ctx B σ L D row col row2 col2 x k cst) {r : Fin n} {w w' : Fin n}
    (h1 : (w.val + 1 = (σ r).val ∧ (σ r).val < cst.val) ∨
      ((σ r).val + 1 = w.val ∧ cst.val < (σ r).val))
    (h2 : (w'.val + 1 = (σ r).val ∧ (σ r).val < cst.val) ∨
      ((σ r).val + 1 = w'.val ∧ cst.val < (σ r).val)) :
    w = w' := by
  have key : ∀ (u : Fin n),
      ((u.val + 1 = (σ r).val ∧ (σ r).val < cst.val) ∨
        ((σ r).val + 1 = u.val ∧ cst.val < (σ r).val)) →
      (u.val = (σ r).val - 1 ∧ (σ r).val < cst.val) ∨
        (u.val = (σ r).val + 1 ∧ cst.val < (σ r).val) := by
    intro u hu
    rcases hu with ⟨a, b⟩ | ⟨a, b⟩
    · exact Or.inl ⟨by omega, b⟩
    · exact Or.inr ⟨by omega, b⟩
  have hval : w.val = w'.val := by
    obtain ⟨a, b⟩ | ⟨a, b⟩ := key w h1 <;> obtain ⟨a', b'⟩ | ⟨a', b'⟩ := key w' h2 <;> omega
  exact Fin.ext hval

/-! ### Separations of the non-exceptional pairs -/

/-- Two cross flags are separated. -/
theorem sep_cross_cross (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hz : CrossFlagF k B z) (hz' : CrossFlagF k B z') (hne : z ≠ z') :
    ∃ b ∈ B, BetweenBox z z' b := by
  obtain ⟨hzk, q, hq, hqB⟩ := hz
  obtain ⟨hz'k, q', hq', hq'B⟩ := hz'
  have hcf : crossFlag σ k z.1 = z := C.crossFlag_eq_of hq hqB
  have hcf' : crossFlag σ k z'.1 = z' := C.crossFlag_eq_of hq' hq'B
  have hmz : z ∈ crossFlags σ k := by
    refine Finset.mem_image.mpr ⟨z.1, ?_, hcf⟩
    simp [hzk]
  have hmz' : z' ∈ crossFlags σ k := by
    refine Finset.mem_image.mpr ⟨z'.1, ?_, hcf'⟩
    simp [hz'k]
  exact Submission.Lib.FoolingSlots.crossFlags_separated C.hmemSig k z hmz z' hmz' hne

/-- Two own flags are separated. -/
theorem sep_own_ownS (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hz : OwnFlagF k cst B z) (hz' : OwnFlagF k cst B z') (hne : z ≠ z') :
    ∃ b ∈ B, BetweenBox z z' b := by
  obtain ⟨hzk, c, hcB, hcs⟩ := hz
  obtain ⟨hz'k, c', hc'B, hc's⟩ := hz'
  have hcz : c = σ z.1 := C.hgraph z.1 c hcB
  have hcz' : c' = σ z'.1 := C.hgraph z'.1 c' hc'B
  have hrr : z.1 ≠ z'.1 := by
    intro h
    apply hne
    have hcc : c = c' := by rw [hcz, hcz', h]
    have h2 : z.2.val = z'.2.val := by
      rw [hcc] at hcs
      rcases hcs with ⟨a1, a2⟩ | ⟨a1, a2⟩
      · rcases hc's with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · omega
        · omega
      · rcases hc's with ⟨b1, b2⟩ | ⟨b1, b2⟩
        · omega
        · omega
    exact Prod.ext h (Fin.ext h2)
  have hc'' : (z.2.val + 1 = (σ z.1).val ∧ (σ z.1).val < cst.val) ∨
      ((σ z.1).val + 1 = z.2.val ∧ cst.val < (σ z.1).val) := by
    rw [← hcz]; exact hcs
  have hc''' : (z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < cst.val) ∨
      ((σ z'.1).val + 1 = z'.2.val ∧ cst.val < (σ z'.1).val) := by
    rw [← hcz']; exact hc's
  exact Submission.Lib.FoolingSlots.sep_own_own C.hmemSig C.sigma_injS hrr hc'' hc'''

/-- Two cells of the cross row next to the cross column are separated. -/
theorem sep_rowk_rowk (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hz : RowKF k cst z) (hz' : RowKF k cst z') (hne : z ≠ z') :
    ∃ b ∈ B, BetweenBox z z' b := by
  obtain ⟨hz1, hzc⟩ := hz
  obtain ⟨hz'1, hzc'⟩ := hz'
  rcases hzc with h1 | h1 <;> rcases hzc' with h2 | h2
  · exfalso; exact hne (Prod.ext (by rw [hz1, hz'1]) (Fin.ext (by omega)))
  · have hh := Submission.Lib.FoolingSlots.sep_same_row (B := B) (r := k) (c₀ := cst) C.hkB
      (by omega : z.2.val < cst.val) (by omega : cst.val < z'.2.val)
    obtain ⟨bb, hb, hbox⟩ := hh
    exact ⟨bb, hb, by
      rw [show z = (k, z.2) from Prod.ext hz1 rfl, show z' = (k, z'.2) from Prod.ext hz'1 rfl]
      exact hbox⟩
  · have hh := Submission.Lib.FoolingSlots.sep_same_row (B := B) (r := k) (c₀ := cst) C.hkB
      (by omega : z'.2.val < cst.val) (by omega : cst.val < z.2.val)
    obtain ⟨bb, hb, hbox⟩ := hh
    exact ⟨bb, hb, by
      rw [show z = (k, z.2) from Prod.ext hz1 rfl, show z' = (k, z'.2) from Prod.ext hz'1 rfl]
      exact Submission.Lib.Fooling.betweenBox_comm hbox⟩
  · exfalso; exact hne (Prod.ext (by rw [hz1, hz'1]) (Fin.ext (by omega)))

/-- A cell of the cross row next to the cross column is separated from every own flag. -/
theorem sep_rowk_own (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hz : RowKF k cst z) (hz' : OwnFlagF k cst B z') (hne : z ≠ z') :
    ∃ b ∈ B, BetweenBox z z' b := by
  obtain ⟨hz1, hzc⟩ := hz
  obtain ⟨hz'k, c, hcB, hcs⟩ := hz'
  have hc : (z.2.val + 1 = (σ k).val ∨ (σ k).val + 1 = z.2.val) := by
    rw [C.sigma_k]; exact hzc
  have hc' : (z'.2.val + 1 = (σ z'.1).val ∧ (σ z'.1).val < (σ k).val) ∨
      ((σ z'.1).val + 1 = z'.2.val ∧ (σ k).val < (σ z'.1).val) := by
    have hcz : c = σ z'.1 := C.hgraph z'.1 c hcB
    rw [← hcz, C.sigma_k]; exact hcs
  have hh := Submission.Lib.FoolingSlots.sep_crossRow_cell (B := B) C.hmemSig C.sigma_injS
    (rstar := k) (c := z.2) hc hz'k (c' := z'.2) hc'
  obtain ⟨bb, hb, hbox⟩ := hh
  exact ⟨bb, hb, by
    rw [show z = (k, z.2) from Prod.ext hz1 rfl]
    exact hbox⟩

/-- A cell of the cross row next to the cross column is separated from every cross flag. -/
theorem sep_rowk_cross (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    (hz : RowKF k cst z) (hz' : CrossFlagF k B z') (hne : z ≠ z') :
    ∃ b ∈ B, BetweenBox z z' b := by
  obtain ⟨hz1, hzc⟩ := hz
  obtain ⟨hz'k, q, hq, hqB⟩ := hz'
  have hcf : crossFlag σ k z'.1 = z' := C.crossFlag_eq_of hq hqB
  have hfar : (z'.1.val < k.val ∧ z'.1.val + 1 ≤ k.val) ∨
      (k.val < z'.1.val ∧ k.val + 1 ≤ z'.1.val) := by
    rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, by omega⟩
    · exact Or.inr ⟨h1, by omega⟩
  have hh := Submission.Lib.FoolingSlots.sep_crossFlag_of_far (B := B) (σ := σ) C.hmemSig
    (rstar := k) (r := k) (r' := z'.1) z hz1 hfar
  rwa [hcf] at hh

/-! ### The far-side sign lemmas -/

/-- Far side, `b < k`: if `a` is an `I`-row with `σ a < cst` then `σ a < σ q`. -/
theorem far_above_lo (C : Ctx B σ L D row col row2 col2 x k cst) {a b q : Fin n}
    (hab : a.val ≤ b.val) (hbk : b.val < k.val) (hq : q.val = b.val + 1)
    (haI : a ∈ chainRows row) (hqx : q ≠ x.1) (hsa : (σ a).val < cst.val) :
    (σ a).val < (σ q).val := by
  have hq_le : q.val ≤ k.val := by omega
  by_cases hqk : q = k
  · rw [show σ q = cst by rw [hqk]; exact C.sigma_k]; omega
  · have hq_lt : q.val < k.val := by
      rcases lt_trichotomy q.val k.val with h | h | h
      · exact h
      · exact absurd (Fin.ext h) hqk
      · omega
    by_cases hqs : (σ q).val < cst.val
    · have hqI : q ∈ chainRows row := by
        rcases C.row_cover q hqx with h | h
        · exact h
        · have := C.side_J_lt h (by omega); omega
      exact C.mono_I haI hqI (by omega)
    · have hgt : cst.val < (σ q).val := by
        rcases lt_trichotomy (σ q).val cst.val with h | h | h
        · exact absurd h hqs
        · exact absurd (C.eq_k_of_sigma (Fin.ext h)) hqk
        · exact h
      omega

/-- Far side, `b < k`: if `a` is a `J`-row with `cst < σ a` then `σ q < σ a`. -/
theorem far_above_hi (C : Ctx B σ L D row col row2 col2 x k cst) {a b q : Fin n}
    (hab : a.val ≤ b.val) (hbk : b.val < k.val) (hq : q.val = b.val + 1)
    (haJ : a ∈ chainRows row2) (hqx : q ≠ x.1) (hsa : cst.val < (σ a).val) :
    (σ q).val < (σ a).val := by
  have hq_le : q.val ≤ k.val := by omega
  by_cases hqk : q = k
  · rw [show σ q = cst by rw [hqk]; exact C.sigma_k]; omega
  · have hq_lt : q.val < k.val := by
      rcases lt_trichotomy q.val k.val with h | h | h
      · exact h
      · exact absurd (Fin.ext h) hqk
      · omega
    by_cases hqs : cst.val < (σ q).val
    · have hqJ : q ∈ chainRows row2 := by
        rcases C.row_cover q hqx with h | h
        · have := C.side_I_lt h (by omega); omega
        · exact h
      exact C.mono_J haJ hqJ (by omega)
    · have hlt : (σ q).val < cst.val := by
        rcases lt_trichotomy (σ q).val cst.val with h | h | h
        · exact h
        · exact absurd (C.eq_k_of_sigma (Fin.ext h)) hqk
        · exact absurd h hqs
      omega

/-- Far side, `k < b`: if `a` is a `J`-row with `σ a < cst` then `σ a < σ q`. -/
theorem far_below_lo (C : Ctx B σ L D row col row2 col2 x k cst) {a b q : Fin n}
    (hba : b.val ≤ a.val) (hkb : k.val < b.val) (hq : q.val + 1 = b.val)
    (haJ : a ∈ chainRows row2) (hqx : q ≠ x.1) (hsa : (σ a).val < cst.val) :
    (σ a).val < (σ q).val := by
  have hk_le : k.val ≤ q.val := by omega
  by_cases hqk : q = k
  · rw [show σ q = cst by rw [hqk]; exact C.sigma_k]; omega
  · have hq_gt : k.val < q.val := by
      rcases lt_trichotomy q.val k.val with h | h | h
      · omega
      · exact absurd (Fin.ext h) hqk
      · exact h
    by_cases hqs : cst.val < (σ q).val
    · omega
    · have hqJ : q ∈ chainRows row2 := by
        rcases C.row_cover q hqx with h | h
        · have := C.side_I_gt h (by omega); omega
        · exact h
      have hlt : (σ q).val < cst.val := by
        rcases lt_trichotomy (σ q).val cst.val with h | h | h
        · exact h
        · exact absurd (C.eq_k_of_sigma (Fin.ext h)) hqk
        · exact absurd h hqs
      exact C.mono_J hqJ haJ (by omega)

/-- Far side, `k < b`: if `a` is an `I`-row with `cst < σ a` then `σ q < σ a`. -/
theorem far_below_hi (C : Ctx B σ L D row col row2 col2 x k cst) {a b q : Fin n}
    (hba : b.val ≤ a.val) (hkb : k.val < b.val) (hq : q.val + 1 = b.val)
    (haI : a ∈ chainRows row) (hqx : q ≠ x.1) (hsa : cst.val < (σ a).val) :
    (σ q).val < (σ a).val := by
  have hk_le : k.val ≤ q.val := by omega
  by_cases hqk : q = k
  · rw [show σ q = cst by rw [hqk]; exact C.sigma_k]; omega
  · have hq_gt : k.val < q.val := by
      rcases lt_trichotomy q.val k.val with h | h | h
      · omega
      · exact absurd (Fin.ext h) hqk
      · exact h
    by_cases hqs : (σ q).val < cst.val
    · omega
    · have hqI : q ∈ chainRows row := by
        rcases C.row_cover q hqx with h | h
        · exact h
        · have := C.side_J_gt h (by omega); omega
      have hgt : cst.val < (σ q).val := by
        rcases lt_trichotomy (σ q).val cst.val with h | h | h
        · exact absurd h hqs
        · exact absurd (C.eq_k_of_sigma (Fin.ext h)) hqk
        · exact h
      exact C.mono_I hqI haI (by omega)

/-! ### The own/cross pair, generic argument -/

/-- **The generic own/cross separation.** For an own flag of row `a` and a cross flag of row
`b` whose source row is `q`, the pair is separated unless `a` is the row of `x` or `q` is the
row of `x`. -/
theorem own_cross_core (C : Ctx B σ L D row col row2 col2 x k cst) {z z' : Point n}
    {a ca b q : Fin n}
    (hz1 : z.1 = a) (haB : (a, ca) ∈ B) (hak : a ≠ k)
    (hown : (z.2.val + 1 = ca.val ∧ ca.val < cst.val) ∨
      (ca.val + 1 = z.2.val ∧ cst.val < ca.val))
    (hz'1 : z'.1 = b) (hbk : b ≠ k)
    (hq : (b.val < k.val ∧ q.val = b.val + 1) ∨ (k.val < b.val ∧ q.val + 1 = b.val))
    (hqB : (q, z'.2) ∈ B) (hne : z ≠ z') :
    (∃ bb ∈ B, BetweenBox z z' bb) ∨ a = x.1 ∨ q = x.1 := by
  have hca : ca = σ a := C.hgraph a ca haB
  have hqz : z'.2 = σ q := C.hgraph q z'.2 hqB
  by_cases hax : a = x.1
  · exact Or.inr (Or.inl hax)
  by_cases hqx : q = x.1
  · exact Or.inr (Or.inr hqx)
  refine Or.inl ?_
  have haIJ : a ∈ chainRows row ∨ a ∈ chainRows row2 := C.row_cover a hax
  rcases lt_or_gt_of_ne hbk with hbk' | hkb'
  · -- `b < k`
    have hqval : q.val = b.val + 1 := by
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · omega
    by_cases hnear : b.val + 1 ≤ a.val
    · have hcf : crossFlag σ k z'.1 = z' :=
        C.crossFlag_eq_of (by rw [hz'1]; exact hq) hqB
      have hfar : (z'.1.val < k.val ∧ z'.1.val + 1 ≤ a.val) ∨
          (k.val < z'.1.val ∧ a.val + 1 ≤ z'.1.val) := by
        rw [hz'1]; exact Or.inl ⟨hbk', hnear⟩
      have hh := Submission.Lib.FoolingSlots.sep_crossFlag_of_far (B := B) (σ := σ) C.hmemSig
        (rstar := k) (r := a) (r' := z'.1) z hz1 hfar
      rwa [hcf] at hh
    · have hab : a.val ≤ b.val := by omega
      have hak_lt : a.val < k.val := by omega
      rcases hown with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsa : (σ a).val < cst.val := by rw [← hca]; exact h2
        have haI : a ∈ chainRows row := by
          rcases haIJ with h | h
          · exact h
          · have := C.side_J_lt h hak_lt; omega
        have hlt := C.far_above_lo hab hbk' hqval haI hqx hsa
        have h1' : z.2.val ≤ ca.val := by omega
        have h2' : ca.val ≤ z'.2.val := by rw [hqz]; omega
        exact Submission.Lib.FoolingSlots.sep_of_row_between (B := B) (b := (a, ca))
          (z := z) (z' := z') haB hz1.symm (Or.inl ⟨h1', h2'⟩)
      · have hsa : cst.val < (σ a).val := by rw [← hca]; exact h2
        have haJ : a ∈ chainRows row2 := by
          rcases haIJ with h | h
          · have := C.side_I_lt h hak_lt; omega
          · exact h
        have hlt := C.far_above_hi hab hbk' hqval haJ hqx hsa
        have h1' : z'.2.val ≤ ca.val := by rw [hqz]; omega
        have h2' : ca.val ≤ z.2.val := by omega
        exact Submission.Lib.FoolingSlots.sep_of_row_between (B := B) (b := (a, ca))
          (z := z) (z' := z') haB hz1.symm (Or.inr ⟨h1', h2'⟩)
  · -- `k < b`
    have hqval : q.val + 1 = b.val := by
      rcases hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact h2
    by_cases hnear : a.val + 1 ≤ b.val
    · have hcf : crossFlag σ k z'.1 = z' :=
        C.crossFlag_eq_of (by rw [hz'1]; exact hq) hqB
      have hfar : (z'.1.val < k.val ∧ z'.1.val + 1 ≤ a.val) ∨
          (k.val < z'.1.val ∧ a.val + 1 ≤ z'.1.val) := by
        rw [hz'1]; exact Or.inr ⟨hkb', hnear⟩
      have hh := Submission.Lib.FoolingSlots.sep_crossFlag_of_far (B := B) (σ := σ) C.hmemSig
        (rstar := k) (r := a) (r' := z'.1) z hz1 hfar
      rwa [hcf] at hh
    · have hba : b.val ≤ a.val := by omega
      have hak_gt : k.val < a.val := by omega
      rcases hown with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hsa : (σ a).val < cst.val := by rw [← hca]; exact h2
        have haJ : a ∈ chainRows row2 := by
          rcases haIJ with h | h
          · have := C.side_I_gt h hak_gt; omega
          · exact h
        have hlt := C.far_below_lo hba hkb' hqval haJ hqx hsa
        have h1' : z.2.val ≤ ca.val := by omega
        have h2' : ca.val ≤ z'.2.val := by rw [hqz]; omega
        exact Submission.Lib.FoolingSlots.sep_of_row_between (B := B) (b := (a, ca))
          (z := z) (z' := z') haB hz1.symm (Or.inl ⟨h1', h2'⟩)
      · have hsa : cst.val < (σ a).val := by rw [← hca]; exact h2
        have haI : a ∈ chainRows row := by
          rcases haIJ with h | h
          · exact h
          · have := C.side_J_gt h hak_gt; omega
        have hlt := C.far_below_hi hba hkb' hqval haI hqx hsa
        have h1' : z'.2.val ≤ ca.val := by rw [hqz]; omega
        have h2' : ca.val ≤ z.2.val := by omega
        exact Submission.Lib.FoolingSlots.sep_of_row_between (B := B) (b := (a, ca))
          (z := z) (z' := z') haB hz1.symm (Or.inr ⟨h1', h2'⟩)

end Ctx

end Submission.Obl.FreeSlack__classify
