import Mathlib
import ChallengeDeps
import Submission.Lib.FoolingSlots
import Submission.Lib.FoolingStructure
import Submission.Obl.FreeSlack__star.Basic
import Submission.Obl.FreeSlack__star.Separations
set_option linter.unusedVariables false

/-!
# The two exceptional conflict types exclude each other (o119, PROOF.md §4)

A **genuine type A conflict** is a non-separated pair `{W(r_x), X(b)}` whose cross flag is not
`X0` (source row different from `r_x`); a **genuine type B conflict** is a non-separated pair
`{X0, W(a)}` whose own flag is not `W(r_x)`.  This file proves that they cannot both exist.

The type A conflict forces the column of `X(b)` to be strictly between `c_x` and `cst`; the
type B conflict forces the same for the own column of `W(a)`, on the other side of `c_x`.
The near-side estimate puts `b` on the `k`-side of `r_x` with `r_x ≤ b` (or, below the cross
row, `b ≤ r_x`), and similarly `a` between `b0` and `r_x`; all rows involved then lie strictly
on one side of the cross row and on the chain selected by the sign of the column, and the
monotonicity of `σ` along that chain contradicts the two sign conditions.
-/

namespace Submission.Obl.FreeSlack__star

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-- **The exclusion lemma.**  A genuine type A conflict and a genuine type B conflict cannot
both exist. -/
lemma no_two_types {B : Finset (Point n)} {σ : Fin n → Fin n} {x p0 q0 u v : Point n}
    {k cst : Fin n} {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
    (hσmem : ∀ r : Fin n, (r, σ r) ∈ B) (hσinj : Function.Injective σ)
    (hrowB : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hrowI : ∀ i j : Fin L, i < j → row i < row j)
    (hcolI : ∀ i j : Fin L, i < j → col i < col j)
    (hrowJ : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcolJ : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hcard : B.card = n) (hLD : L + D = n)
    (hmemI : ∀ i : Fin L, (row i, col i) ∈ B)
    (hmemJ : ∀ i : Fin D, (row2 i, col2 i) ∈ B)
    (hxB : x ∈ B) (hxI : ∀ i : Fin L, (row i, col i) ≠ x)
    (hxJ : ∀ i : Fin D, (row2 i, col2 i) ≠ x)
    (hkB : (k, cst) ∈ B)
    (hkI : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row col)
    (hkJ : (k, cst) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2)
    (hxk : x.1 ≠ k) (hxcst : x.2 ≠ cst)
    (hp0 : OwnAtX B k cst x p0) (hq0 : CrossFromX B k x q0)
    (hu : Slot B k cst u) (hv : Slot B k cst v)
    (hnsA : ¬ Sep B p0 u) (hu_ne_p0 : u ≠ p0) (hu_ne_q0 : u ≠ q0)
    (hnsB : ¬ Sep B q0 v) (hv_ne_q0 : v ≠ q0) (hv_ne_p0 : v ≠ p0) :
    False := by
  classical
  have hσx : σ x.1 = x.2 := (sigma_eq_of_mem hσmem hrowB hxB).symm
  have hσk : σ k = cst := (sigma_eq_of_mem hσmem hrowB hkB).symm
  obtain ⟨hp0row, hp0arith⟩ := ownAtX_data hσmem hrowB hp0
  obtain ⟨-, b0, hq0row, hq0rel, hq0colσ⟩ := crossFromX_data hσmem hrowB hq0
  have hq0col : q0.2 = x.2 := by rw [hq0colσ, hσx]
  -- ## the partner of the type A conflict is a cross flag
  have hu_cross : CrossSlot B k u := by
    rcases hu with hc | ho | hr
    · exact hc
    · -- an own flag: either it is `p0` or it is separated from `p0`
      obtain ⟨huk, huown⟩ := ownSlot_data hσmem hrowB ho
      by_cases hux : u.1 = x.1
      · exfalso
        exact hu_ne_p0 (OwnAtX_unique hσmem hrowB hp0 (ownAtX_of_ownSlot ho hux)).symm
      · exfalso
        have hrr : x.1 ≠ u.1 := fun h => hux h.symm
        obtain ⟨bb, hbb, hbox⟩ :=
          Submission.Lib.FoolingSlots.sep_own_own hσmem hσinj (cstar := cst)
            (r := x.1) (r' := u.1) (c := p0.2) (c' := u.2) hrr hp0arith huown
        have hbox' : Submission.Lib.Fooling.BetweenBox p0 u bb := by
          simpa [Submission.Lib.Fooling.BetweenBox, hp0row] using hbox
        exact hnsA (sep_of_betweenBox hbb hbox')
    · -- a cross-row cell: separated by the library lemma
      exfalso
      obtain ⟨huk, hu2⟩ := hr
      have hc : u.2.val + 1 = (σ k).val ∨ (σ k).val + 1 = u.2.val := by
        rw [hσk]; exact hu2
      obtain ⟨bb, hbb, hbox⟩ :=
        Submission.Lib.FoolingSlots.sep_crossRow_cell hσmem hσinj (rstar := k) (c := u.2)
          hc (r := x.1) hxk (c' := p0.2) (by simpa [hσx, hσk] using hp0arith)
      have hbox' : Submission.Lib.Fooling.BetweenBox u p0 bb := by
        simpa [Submission.Lib.Fooling.BetweenBox, huk, hp0row] using hbox
      exact hnsA (sep_comm (sep_of_betweenBox hbb hbox'))
  -- ## the partner of the type B conflict is an own flag
  have hv_own : OwnSlot B k cst v := by
    rcases hv with hc | ho | hr
    · -- a cross flag: either it is `q0` or it is separated from it
      obtain ⟨hvk, q', hrel', hv2'⟩ := crossSlot_data hσmem hrowB hc
      by_cases hqx : q' = x.1
      · exfalso
        have hQ : CrossFromX B k x v :=
          crossFromX_of_crossSlot hc hrel' (by simpa [← hv2'] using hσmem q') hqx
        exact hv_ne_q0 (CrossFromX_unique hσmem hrowB hxk hq0 hQ).symm
      · exfalso
        have hflag : Submission.Lib.FoolingSlots.crossFlag σ k v.1 = v := by
          show (v.1, σ (Submission.Lib.FoolingSlots.crossRow k v.1)) = v
          have hcr : Submission.Lib.FoolingSlots.crossRow k v.1 = q' := crossRow_eq_of_rel hrel'
          exact Prod.ext rfl (by rw [hcr, ← hv2'])
        have hv_mem : v ∈ Submission.Lib.FoolingSlots.crossFlags σ k := by
          rw [Submission.Lib.FoolingSlots.crossFlags]
          exact Finset.mem_image.mpr ⟨v.1, Finset.mem_erase.mpr ⟨hvk, Finset.mem_univ _⟩, hflag⟩
        have hb0k : b0 ≠ k := by
          rintro rfl
          rcases hq0rel with ⟨h, -⟩ | ⟨h, -⟩ <;> omega
        have hq0k : q0.1 ≠ k := by
          rw [hq0row]; exact hb0k
        have hflag0 : Submission.Lib.FoolingSlots.crossFlag σ k q0.1 = q0 := by
          show (q0.1, σ (Submission.Lib.FoolingSlots.crossRow k q0.1)) = q0
          have hcr : Submission.Lib.FoolingSlots.crossRow k q0.1 = x.1 := by
            rw [hq0row]
            exact crossRow_eq_of_rel hq0rel
          exact Prod.ext rfl (by rw [hcr, hσx, hq0col])
        have hq0_mem : q0 ∈ Submission.Lib.FoolingSlots.crossFlags σ k := by
          rw [Submission.Lib.FoolingSlots.crossFlags]
          exact Finset.mem_image.mpr ⟨q0.1, Finset.mem_erase.mpr ⟨hq0k, Finset.mem_univ _⟩, hflag0⟩
        obtain ⟨bb, hbb, hbox⟩ :=
          Submission.Lib.FoolingSlots.crossFlags_separated hσmem k v hv_mem q0 hq0_mem hv_ne_q0
        exact hnsB (sep_comm (sep_of_betweenBox hbb hbox))
    · exact ho
    · -- a cross-row cell: separated by the free cell
      exfalso
      exact hnsB (sep_comm (sep_q0_rowk hxB hq0row hq0col hq0rel hr))
  -- ## data of the two genuine conflicts
  obtain ⟨-, q, hrel, hu2⟩ := crossSlot_data hσmem hrowB hu_cross
  have hq_ne_x : q ≠ x.1 := by
    intro hqx
    have hQ : CrossFromX B k x u :=
      crossFromX_of_crossSlot hu_cross hrel (by simpa [← hu2] using hσmem q) hqx
    exact hu_ne_q0 (CrossFromX_unique hσmem hrowB hxk hq0 hQ).symm
  obtain ⟨-, hvarith⟩ := ownSlot_data hσmem hrowB hv_own
  have ha_ne_x : v.1 ≠ x.1 := by
    intro hax
    have hP : OwnAtX B k cst x v := ownAtX_of_ownSlot hv_own hax
    exact hv_ne_p0 (OwnAtX_unique hσmem hrowB hp0 hP).symm
  -- ## the two sign conditions
  have hAcond := typeA_sign hxB hp0row (by simpa [hσx] using hp0arith) hu2 hnsA
  have hBcond := typeB_sign hσmem hq0col hvarith hnsB
  -- ## the case split
  have hxc : x.2.val ≠ cst.val := fun h => hxcst (Fin.ext h)
  rcases lt_or_gt_of_ne hxk with hxkl | hxkl
  · -- ## case `x.1 < k`
    have hb0lt : b0.val < k.val := by
      rcases hq0rel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h1
      · omega
    have hb0eq : x.1.val = b0.val + 1 := by
      rcases hq0rel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact h2
      · omega
    -- the type A cross flag is above the cross row, with `x.1 ≤ b`
    have hb_lt_k : u.1.val < k.val := by
      by_contra hcon
      have huk : u.1 ≠ k := by
        rintro h
        rw [h] at hrel
        omega
      have hukv : u.1.val ≠ k.val := fun h => huk (Fin.ext h)
      have hkb : k.val < u.1.val := by omega
      have hq1 : q.val + 1 = u.1.val := by
        rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · exact h2
      exact hnsA (sep_near_gt (b := u.1) hp0row rfl hu2 (hσmem q) hq1 (by omega))
    have hb_ge_x : x.1.val ≤ u.1.val := by
      by_contra hcon
      have hbu : u.1.val < x.1.val := by omega
      have hq1 : q.val = u.1.val + 1 := by
        rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · omega
      exact hnsA (sep_near_lt (b := u.1) hp0row rfl hu2 (hσmem q) hq1 hbu)
    -- the type B own flag is at or above `b0`
    have hale : v.1.val ≤ b0.val := by
      by_contra hcon
      have hba : b0.val < v.1.val := by omega
      exact hnsB (sep_near_B_lt hxB hq0row hq0col hb0eq hba)
    rcases hAcond with ⟨hcxlt, hsqlt⟩ | ⟨hcxgt, hsqgt⟩
    · -- `c_x < cst`: the increasing chain
      rcases hBcond with ⟨hsalt, hsagt⟩ | ⟨hsagt', hsalt'⟩
      · have hqk : q.val < k.val := by
          have hle : q.val ≤ k.val := by omega
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso
            have hqk' : q = k := Fin.ext h
            rw [hqk', hσk] at hsqlt
            omega
        have hqI : (q, σ q) ∈ Submission.Lib.FoolingSlots.chainSet row col :=
          mem_I_of_lt_of_col_lt hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ
            hkI hkJ hσmem hq_ne_x hqk (by omega)
        have hak : v.1.val < k.val := by omega
        have haI : (v.1, σ v.1) ∈ Submission.Lib.FoolingSlots.chainSet row col :=
          mem_I_of_lt_of_col_lt hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ
            hkI hkJ hσmem ha_ne_x hak (by omega)
        have haq : v.1.val < q.val := by omega
        have := sigma_lt_of_I hrowI hcolI haI hqI haq
        omega
      · omega
    · -- `cst < c_x`: the decreasing chain
      rcases hBcond with ⟨hsalt, hsagt⟩ | ⟨hsagt', hsalt'⟩
      · omega
      · have hqk : q.val < k.val := by
          have hle : q.val ≤ k.val := by omega
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso
            have hqk' : q = k := Fin.ext h
            rw [hqk', hσk] at hsqgt
            omega
        have hqJ : (q, σ q) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2 :=
          mem_J_of_lt_of_col_gt hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ
            hkI hkJ hσmem hq_ne_x hqk (by omega)
        have hak : v.1.val < k.val := by omega
        have haJ : (v.1, σ v.1) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2 :=
          mem_J_of_lt_of_col_gt hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ
            hkI hkJ hσmem ha_ne_x hak (by omega)
        have haq : v.1.val < q.val := by omega
        have := sigma_gt_of_J hrowJ hcolJ haJ hqJ haq
        omega
  · -- ## case `k < x.1`
    have hb0gt : k.val < b0.val := by
      rcases hq0rel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact h1
    have hb0eq : x.1.val + 1 = b0.val := by
      rcases hq0rel with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · omega
      · exact h2
    -- the type A cross flag is below the cross row, with `b ≤ x.1`
    have hb_gt_k : k.val < u.1.val := by
      by_contra hcon
      have huk : u.1 ≠ k := by
        rintro h
        rw [h] at hrel
        omega
      have hukv : u.1.val ≠ k.val := fun h => huk (Fin.ext h)
      have hkb : u.1.val < k.val := by omega
      have hq1 : q.val = u.1.val + 1 := by
        rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h2
        · omega
      exact hnsA (sep_near_lt (b := u.1) hp0row rfl hu2 (hσmem q) hq1 (by omega))
    have hb_le_x : u.1.val ≤ x.1.val := by
      by_contra hcon
      have hxb : x.1.val < u.1.val := by omega
      have hq1 : q.val + 1 = u.1.val := by
        rcases hrel with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · omega
        · exact h2
      exact hnsA (sep_near_gt (b := u.1) hp0row rfl hu2 (hσmem q) hq1 hxb)
    -- the type B own flag is at or below `b0`
    have hage : b0.val ≤ v.1.val := by
      by_contra hcon
      have hab : v.1.val < b0.val := by omega
      exact hnsB (sep_near_B_gt hxB hq0row hq0col hb0eq hab)
    rcases hAcond with ⟨hcxlt, hsqlt⟩ | ⟨hcxgt, hsqgt⟩
    · -- `c_x < cst`: the decreasing chain
      rcases hBcond with ⟨hsalt, hsagt⟩ | ⟨hsagt', hsalt'⟩
      · have hqk : k.val < q.val := by
          have hle : k.val ≤ q.val := by omega
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso
            have hqk' : q = k := (Fin.ext h).symm
            rw [hqk', hσk] at hsqlt
            omega
        have hqJ : (q, σ q) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2 :=
          mem_J_of_gt_of_col_lt hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ
            hkI hkJ hσmem hq_ne_x hqk (by omega)
        have hak : k.val < v.1.val := by omega
        have haJ : (v.1, σ v.1) ∈ Submission.Lib.FoolingSlots.chainSet row2 col2 :=
          mem_J_of_gt_of_col_lt hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ
            hkI hkJ hσmem ha_ne_x hak (by omega)
        have haq : q.val < v.1.val := by omega
        have := sigma_gt_of_J hrowJ hcolJ hqJ haJ haq
        omega
      · omega
    · -- `cst < c_x`: the increasing chain
      rcases hBcond with ⟨hsalt, hsagt⟩ | ⟨hsagt', hsalt'⟩
      · omega
      · have hqk : k.val < q.val := by
          have hle : k.val ≤ q.val := by omega
          rcases lt_or_eq_of_le hle with h | h
          · exact h
          · exfalso
            have hqk' : q = k := (Fin.ext h).symm
            rw [hqk', hσk] at hsqgt
            omega
        have hqI : (q, σ q) ∈ Submission.Lib.FoolingSlots.chainSet row col :=
          mem_I_of_gt_of_col_gt hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ
            hkI hkJ hσmem hq_ne_x hqk (by omega)
        have hak : k.val < v.1.val := by omega
        have haI : (v.1, σ v.1) ∈ Submission.Lib.FoolingSlots.chainSet row col :=
          mem_I_of_gt_of_col_gt hrowI hcolI hrowJ hcolJ hcard hLD hmemI hmemJ hxB hxI hxJ
            hkI hkJ hσmem ha_ne_x hak (by omega)
        have haq : q.val < v.1.val := by omega
        have := sigma_lt_of_I hrowI hcolI hqI haI haq
        omega

end Submission.Obl.FreeSlack__star
