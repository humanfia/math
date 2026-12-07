import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMore__rigid_top_dec_cover.Basic
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-!
# `Submission.Obl.FoolingSlackMore__rigid_top_dec_cover.Cover`

The four quadrant covering lemmas: for a pair of black cells `x, y` in one of the four frozen
positional relations, either the pair is diagonal-adjacent, or the box between the two flags
contains a black cell, or the vertical flag of `x` or the horizontal flag of `y` lies in the
candidate cover `WSet`.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_cover

open Imo2025P6

variable {n : ℕ} {L D : ℕ} {row col : Fin L → Fin n} {row2 col2 : Fin D → Fin n}
variable {B : Finset (Point n)} {u v : ℕ}

lemma mem_OffChain_iff {z : Point n} :
    z ∈ OffChain row col row2 col2 B ↔ z ∈ B ∧ ¬ OnChain row col row2 col2 z := by
  simp only [OffChain, Finset.mem_filter]

lemma mem_CSet_iff {w : Point n} :
    w ∈ CSet u v row col row2 col2 B ↔
      ∃ z ∈ OffChain row col row2 col2 B,
        (Forced u v row col row2 col2 B z ∧ IsVFlag u w z) ∨
        (¬ Forced u v row col row2 col2 B z ∧ IsHFlag v w z) := by
  simp only [CSet, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_CoinSet_iff {w : Point n} :
    w ∈ CoinSet B u v ↔ IsCoin B u v w := by
  simp only [CoinSet, Finset.mem_filter, Finset.mem_univ, true_and]

lemma mem_WSet_iff {w : Point n} :
    w ∈ WSet u v row col row2 col2 B ↔
      w ∈ CSet u v row col row2 col2 B ∧ ¬ IsCoin B u v w := by
  simp only [WSet, Finset.mem_sdiff, mem_CoinSet_iff]

/-- **North-west quadrant.** For black cells `y` north-west of `x` with `x` above the cut and `y`
left of the cut, one of the four covering alternatives of the frozen statement holds. -/
lemma cover_NW
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hIr : ∀ i j : Fin L, i < j → row i < row j)
    (hIc : ∀ i j : Fin L, i < j → col i < col j)
    (hJr : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJc : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {x y : Point n} (hxB : x ∈ B) (hyB : y ∈ B)
    (hyx : y.1.val < x.1.val) (hxy : x.2.val < y.2.val)
    (hxu : x.1.val < u) (hyv : y.2.val < v) :
    (x.1.val = y.1.val + 1 ∧ y.2.val = x.2.val + 1) ∨
    (∃ b ∈ B, y.1.val ≤ b.1.val ∧ b.1.val ≤ x.1.val - 1 ∧
        x.2.val ≤ b.2.val ∧ b.2.val ≤ y.2.val - 1) ∨
    (∀ z : Point n, z.1.val + 1 = x.1.val ∧ z.2.val = x.2.val →
        z ∈ WSet u v row col row2 col2 B) ∨
    (∀ z : Point n, z.1.val = y.1.val ∧ z.2.val + 1 = y.2.val →
        z ∈ WSet u v row col row2 col2 B) := by
  classical
  by_cases hbox : ∃ b ∈ B, y.1.val ≤ b.1.val ∧ b.1.val ≤ x.1.val - 1 ∧
      x.2.val ≤ b.2.val ∧ b.2.val ≤ y.2.val - 1
  · exact Or.inr (Or.inl hbox)
  have hbox' : ∀ b ∈ B, ¬ (y.1.val ≤ b.1.val ∧ b.1.val ≤ x.1.val - 1 ∧
      x.2.val ≤ b.2.val ∧ b.2.val ≤ y.2.val - 1) := by
    intro b hb hc
    exact hbox ⟨b, hb, hc⟩
  by_cases hd1 : x.1.val = y.1.val + 1 ∧ y.2.val = x.2.val + 1
  · exact Or.inl hd1
  have hrel : Rel u v x y :=
    Or.inl ⟨⟨hxu, by omega⟩, ⟨by omega, hyv⟩, hyx, hxy⟩
  -- a coin cannot have its `V`-flag above `x`
  have hVcoin : ∀ z : Point n, IsAbove u z x → IsCoin B u v z → False := by
    intro z hz hcoin
    obtain ⟨-, y', hy'B, hy'H⟩ := hcoin
    obtain ⟨hx2, -, hz1⟩ := hz
    rw [isHFlag_iff] at hy'H
    rcases hy'H with ⟨hy'1, hy'2v, hy'2⟩ | ⟨hy'1, hy'2v, hy'2⟩
    · -- `y'` is the left flag of `y'`, hence the north-west diagonal neighbour of `x`
      have hz2v : z.2.val = x.2.val := by rw [hx2]
      have hy'1v : y'.1.val = z.1.val := by rw [hy'1]
      have hy'2v' : y'.2.val = z.2.val + 1 := by omega
      by_cases hEq : y' = y
      · subst hEq
        exact hd1 ⟨by omega, by omega⟩
      · have h1 : y.1.val ≤ y'.1.val := by omega
        have h2 : y'.1.val ≤ x.1.val - 1 := by omega
        have h3 : x.2.val ≤ y'.2.val := by omega
        have h4 : y'.2.val ≤ y.2.val - 1 := by
          rcases Nat.lt_or_ge y'.2.val y.2.val with hlt | hge
          · omega
          · exact absurd (hcol y' hy'B y hyB (by omega)) hEq
        exact hbox' y' hy'B ⟨h1, h2, h3, h4⟩
    · -- `y'` is the right flag of `y'`, which needs `v ≤ y'.2` but `x.2 < v`
      have hz2v : z.2.val = x.2.val := by rw [hx2]
      omega
  -- a coin cannot have its `H`-flag left of `y`
  have hHcoin : ∀ z : Point n, IsLeftF v z y → IsCoin B u v z → False := by
    intro z hz hcoin
    obtain ⟨x', hx'B, hx'V⟩ := hcoin.1
    obtain ⟨hy1, hy2v, hy2⟩ := hz
    rw [isVFlag_iff] at hx'V
    rcases hx'V with ⟨hx'2, hx'1u, hx'1⟩ | ⟨hx'2, hx'1u, hx'1⟩
    · -- `x'` is above `x` (or `x` itself): the north-west diagonal neighbour of `y`
      have hy1v : y.1.val = z.1.val := by rw [hy1]
      have hy2v' : y.2.val = z.2.val + 1 := by omega
      by_cases hEq : x' = x
      · subst hEq
        exact hd1 ⟨by omega, by omega⟩
      · have h1 : y.1.val ≤ x'.1.val := by omega
        have h2 : x'.1.val ≤ x.1.val - 1 := by
          rcases Nat.lt_or_ge x'.1.val x.1.val with hlt | hge
          · omega
          · exact absurd (hrow x' hx'B x hxB (by omega)) hEq
        have h3 : x.2.val ≤ x'.2.val := by omega
        have h4 : x'.2.val ≤ y.2.val - 1 := by omega
        exact hbox' x' hx'B ⟨h1, h2, h3, h4⟩
    · -- `x'` is below `x`, which needs `u ≤ x'.1` but `y.1 < x.1 < u`
      omega
  by_cases hxc : OnChain row col row2 col2 x
  · by_cases hyc : OnChain row col row2 col2 y
    · exfalso; exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc hrel hxc hyc
    · -- the horizontal flag of `y` is in the cover
      have hnfy : ¬ Forced u v row col row2 col2 B y := by
        rintro ⟨c, hcB, hcc, hrel'⟩
        exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc (Rel.trans hrel hrel') hxc hcc
      refine Or.inr (Or.inr (Or.inr ?_))
      rintro z ⟨hz1, hz2⟩
      have hzL : IsLeftF v z y := ⟨Fin.ext hz1.symm, hyv, hz2⟩
      have hzC : z ∈ CSet u v row col row2 col2 B := by
        rw [mem_CSet_iff]
        exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩,
          Or.inr ⟨hnfy, (isHFlag_iff).2 (Or.inl hzL)⟩⟩
      rw [mem_WSet_iff]
      exact ⟨hzC, fun hc => hHcoin z hzL hc⟩
  · by_cases hyc : OnChain row col row2 col2 y
    · -- `x` is forced by `y`
      have hfx : Forced u v row col row2 col2 B x := ⟨y, hyB, hyc, hrel⟩
      refine Or.inr (Or.inr (Or.inl ?_))
      rintro z ⟨hz1, hz2⟩
      have hzA : IsAbove u z x := ⟨Fin.ext hz2.symm, hxu, hz1⟩
      have hzC : z ∈ CSet u v row col row2 col2 B := by
        rw [mem_CSet_iff]
        exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩,
          Or.inl ⟨hfx, (isVFlag_iff).2 (Or.inl hzA)⟩⟩
      rw [mem_WSet_iff]
      exact ⟨hzC, fun hc => hVcoin z hzA hc⟩
    · by_cases hfx : Forced u v row col row2 col2 B x
      · refine Or.inr (Or.inr (Or.inl ?_))
        rintro z ⟨hz1, hz2⟩
        have hzA : IsAbove u z x := ⟨Fin.ext hz2.symm, hxu, hz1⟩
        have hzC : z ∈ CSet u v row col row2 col2 B := by
          rw [mem_CSet_iff]
          exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩,
            Or.inl ⟨hfx, (isVFlag_iff).2 (Or.inl hzA)⟩⟩
        rw [mem_WSet_iff]
        exact ⟨hzC, fun hc => hVcoin z hzA hc⟩
      · have hnfy : ¬ Forced u v row col row2 col2 B y := by
          rintro ⟨c, hcB, hcc, hrel'⟩
          exact hfx ⟨c, hcB, hcc, Rel.trans hrel hrel'⟩
        refine Or.inr (Or.inr (Or.inr ?_))
        rintro z ⟨hz1, hz2⟩
        have hzL : IsLeftF v z y := ⟨Fin.ext hz1.symm, hyv, hz2⟩
        have hzC : z ∈ CSet u v row col row2 col2 B := by
          rw [mem_CSet_iff]
          exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩,
            Or.inr ⟨hnfy, (isHFlag_iff).2 (Or.inl hzL)⟩⟩
        rw [mem_WSet_iff]
        exact ⟨hzC, fun hc => hHcoin z hzL hc⟩

/-- **North-east quadrant.** For black cells `y` north-west of `x` in rows and south-west in
columns, with `x` above the cut and `y` right of the cut, one of the four covering alternatives of
the frozen statement holds. -/
lemma cover_NE
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hIr : ∀ i j : Fin L, i < j → row i < row j)
    (hIc : ∀ i j : Fin L, i < j → col i < col j)
    (hJr : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJc : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {x y : Point n} (hxB : x ∈ B) (hyB : y ∈ B)
    (hyx : y.1.val < x.1.val) (hxy : y.2.val < x.2.val)
    (hxu : x.1.val < u) (hyv : v ≤ y.2.val) :
    (x.1.val = y.1.val + 1 ∧ x.2.val = y.2.val + 1) ∨
    (∃ b ∈ B, y.1.val ≤ b.1.val ∧ b.1.val ≤ x.1.val - 1 ∧
        y.2.val + 1 ≤ b.2.val ∧ b.2.val ≤ x.2.val) ∨
    (∀ z : Point n, z.1.val + 1 = x.1.val ∧ z.2.val = x.2.val →
        z ∈ WSet u v row col row2 col2 B) ∨
    (∀ z : Point n, z.1.val = y.1.val ∧ y.2.val + 1 = z.2.val →
        z ∈ WSet u v row col row2 col2 B) := by
  classical
  by_cases hbox : ∃ b ∈ B, y.1.val ≤ b.1.val ∧ b.1.val ≤ x.1.val - 1 ∧
      y.2.val + 1 ≤ b.2.val ∧ b.2.val ≤ x.2.val
  · exact Or.inr (Or.inl hbox)
  have hbox' : ∀ b ∈ B, ¬ (y.1.val ≤ b.1.val ∧ b.1.val ≤ x.1.val - 1 ∧
      y.2.val + 1 ≤ b.2.val ∧ b.2.val ≤ x.2.val) := by
    intro b hb hc
    exact hbox ⟨b, hb, hc⟩
  by_cases hd1 : x.1.val = y.1.val + 1 ∧ x.2.val = y.2.val + 1
  · exact Or.inl hd1
  have hrel : Rel u v x y :=
    Or.inr (Or.inl ⟨⟨hxu, by omega⟩, ⟨by omega, hyv⟩, hyx, hxy⟩)
  have hVcoin : ∀ z : Point n, IsAbove u z x → IsCoin B u v z → False := by
    intro z hz hcoin
    obtain ⟨-, y', hy'B, hy'H⟩ := hcoin
    obtain ⟨hx2, -, hz1⟩ := hz
    rw [isHFlag_iff] at hy'H
    rcases hy'H with ⟨hy'1, hy'2v, hy'2⟩ | ⟨hy'1, hy'2v, hy'2⟩
    · -- the left flag of `y'` has column `x.2 + 1 > v`
      have hz2v : z.2.val = x.2.val := by rw [hx2]
      omega
    · -- the right flag of `y'` is the north-east diagonal neighbour of `x`
      have hz2v : z.2.val = x.2.val := by rw [hx2]
      have hy'1v : y'.1.val = z.1.val := by rw [hy'1]
      by_cases hEq : y' = y
      · subst hEq
        exact hd1 ⟨by omega, by omega⟩
      · have h1 : y.1.val ≤ y'.1.val := by omega
        have h2 : y'.1.val ≤ x.1.val - 1 := by omega
        have h3 : y.2.val + 1 ≤ y'.2.val := by
          have hle : y.2.val ≤ y'.2.val := by omega
          have hne : y.2.val ≠ y'.2.val := fun hv => hEq (hcol y' hy'B y hyB hv.symm)
          omega
        have h4 : y'.2.val ≤ x.2.val := by omega
        exact hbox' y' hy'B ⟨h1, h2, h3, h4⟩
  have hHcoin : ∀ z : Point n, IsRightF v z y → IsCoin B u v z → False := by
    intro z hz hcoin
    obtain ⟨x', hx'B, hx'V⟩ := hcoin.1
    obtain ⟨hy1, hy2v, hy2⟩ := hz
    rw [isVFlag_iff] at hx'V
    rcases hx'V with ⟨hx'2, hx'1u, hx'1⟩ | ⟨hx'2, hx'1u, hx'1⟩
    · -- `x'` is above `x` (or `x` itself): the north-east diagonal neighbour of `y`
      have hz2v : z.2.val = y.2.val + 1 := by omega
      have hy1v : y.1.val = z.1.val := by rw [hy1]
      by_cases hEq : x' = x
      · subst hEq
        exact hd1 ⟨by omega, by omega⟩
      · have h1 : y.1.val ≤ x'.1.val := by omega
        have h2 : x'.1.val ≤ x.1.val - 1 := by
          rcases Nat.lt_or_ge x'.1.val x.1.val with hlt | hge
          · omega
          · exact absurd (hrow x' hx'B x hxB (by omega)) hEq
        have h3 : y.2.val + 1 ≤ x'.2.val := by omega
        have h4 : x'.2.val ≤ x.2.val := by
          rcases Nat.lt_or_ge x'.2.val x.2.val with hlt | hge
          · omega
          · exact absurd (hcol x' hx'B x hxB (by omega)) hEq
        exact hbox' x' hx'B ⟨h1, h2, h3, h4⟩
    · -- `x'` is below `x`, which needs `u ≤ x'.1` but `x'.1 < y.1 < x.1 < u`
      omega
  by_cases hxc : OnChain row col row2 col2 x
  · by_cases hyc : OnChain row col row2 col2 y
    · exfalso; exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc hrel hxc hyc
    · have hnfy : ¬ Forced u v row col row2 col2 B y := by
        rintro ⟨c, hcB, hcc, hrel'⟩
        exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc (Rel.trans hrel hrel') hxc hcc
      refine Or.inr (Or.inr (Or.inr ?_))
      rintro z ⟨hz1, hz2⟩
      have hzR : IsRightF v z y := ⟨Fin.ext hz1.symm, hyv, hz2⟩
      have hzC : z ∈ CSet u v row col row2 col2 B := by
        rw [mem_CSet_iff]
        exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩,
          Or.inr ⟨hnfy, (isHFlag_iff).2 (Or.inr hzR)⟩⟩
      rw [mem_WSet_iff]
      exact ⟨hzC, fun hc => hHcoin z hzR hc⟩
  · by_cases hyc : OnChain row col row2 col2 y
    · have hfx : Forced u v row col row2 col2 B x := ⟨y, hyB, hyc, hrel⟩
      refine Or.inr (Or.inr (Or.inl ?_))
      rintro z ⟨hz1, hz2⟩
      have hzA : IsAbove u z x := ⟨Fin.ext hz2.symm, hxu, hz1⟩
      have hzC : z ∈ CSet u v row col row2 col2 B := by
        rw [mem_CSet_iff]
        exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩,
          Or.inl ⟨hfx, (isVFlag_iff).2 (Or.inl hzA)⟩⟩
      rw [mem_WSet_iff]
      exact ⟨hzC, fun hc => hVcoin z hzA hc⟩
    · by_cases hfx : Forced u v row col row2 col2 B x
      · refine Or.inr (Or.inr (Or.inl ?_))
        rintro z ⟨hz1, hz2⟩
        have hzA : IsAbove u z x := ⟨Fin.ext hz2.symm, hxu, hz1⟩
        have hzC : z ∈ CSet u v row col row2 col2 B := by
          rw [mem_CSet_iff]
          exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩,
            Or.inl ⟨hfx, (isVFlag_iff).2 (Or.inl hzA)⟩⟩
        rw [mem_WSet_iff]
        exact ⟨hzC, fun hc => hVcoin z hzA hc⟩
      · have hnfy : ¬ Forced u v row col row2 col2 B y := by
          rintro ⟨c, hcB, hcc, hrel'⟩
          exact hfx ⟨c, hcB, hcc, Rel.trans hrel hrel'⟩
        refine Or.inr (Or.inr (Or.inr ?_))
        rintro z ⟨hz1, hz2⟩
        have hzR : IsRightF v z y := ⟨Fin.ext hz1.symm, hyv, hz2⟩
        have hzC : z ∈ CSet u v row col row2 col2 B := by
          rw [mem_CSet_iff]
          exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩,
            Or.inr ⟨hnfy, (isHFlag_iff).2 (Or.inr hzR)⟩⟩
        rw [mem_WSet_iff]
        exact ⟨hzC, fun hc => hHcoin z hzR hc⟩

/-- **South-west quadrant.** For black cells `x` north-west of `y`, with `x` below the cut and `y`
left of the cut, one of the four covering alternatives of the frozen statement holds. -/
lemma cover_SW
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hIr : ∀ i j : Fin L, i < j → row i < row j)
    (hIc : ∀ i j : Fin L, i < j → col i < col j)
    (hJr : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJc : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {x y : Point n} (hxB : x ∈ B) (hyB : y ∈ B)
    (hxy1 : x.1.val < y.1.val) (hxy2 : x.2.val < y.2.val)
    (hxu : u ≤ x.1.val) (hyv : y.2.val < v) :
    (x.1.val + 1 = y.1.val ∧ x.2.val + 1 = y.2.val) ∨
    (∃ b ∈ B, x.1.val + 1 ≤ b.1.val ∧ b.1.val ≤ y.1.val ∧
        x.2.val ≤ b.2.val ∧ b.2.val ≤ y.2.val - 1) ∨
    (∀ z : Point n, x.1.val + 1 = z.1.val ∧ z.2.val = x.2.val →
        z ∈ WSet u v row col row2 col2 B) ∨
    (∀ z : Point n, z.1.val = y.1.val ∧ z.2.val + 1 = y.2.val →
        z ∈ WSet u v row col row2 col2 B) := by
  classical
  by_cases hbox : ∃ b ∈ B, x.1.val + 1 ≤ b.1.val ∧ b.1.val ≤ y.1.val ∧
      x.2.val ≤ b.2.val ∧ b.2.val ≤ y.2.val - 1
  · exact Or.inr (Or.inl hbox)
  have hbox' : ∀ b ∈ B, ¬ (x.1.val + 1 ≤ b.1.val ∧ b.1.val ≤ y.1.val ∧
      x.2.val ≤ b.2.val ∧ b.2.val ≤ y.2.val - 1) := by
    intro b hb hc
    exact hbox ⟨b, hb, hc⟩
  by_cases hd1 : x.1.val + 1 = y.1.val ∧ x.2.val + 1 = y.2.val
  · exact Or.inl hd1
  have hrel : Rel u v x y :=
    Or.inr (Or.inr (Or.inl ⟨⟨hxu, by omega⟩, ⟨by omega, hyv⟩, hxy1, hxy2⟩))
  have hVcoin : ∀ z : Point n, IsBelow u z x → IsCoin B u v z → False := by
    intro z hz hcoin
    obtain ⟨-, y', hy'B, hy'H⟩ := hcoin
    obtain ⟨hx2, -, hz1⟩ := hz
    rw [isHFlag_iff] at hy'H
    rcases hy'H with ⟨hy'1, hy'2v, hy'2⟩ | ⟨hy'1, hy'2v, hy'2⟩
    · -- the left flag of `y'` is the south-west diagonal neighbour of `x`
      have hz2v : z.2.val = x.2.val := by rw [hx2]
      have hy'1v : y'.1.val = z.1.val := by rw [hy'1]
      by_cases hEq : y' = y
      · subst hEq
        exact hd1 ⟨by omega, by omega⟩
      · have h1 : x.1.val + 1 ≤ y'.1.val := by omega
        have h2 : y'.1.val ≤ y.1.val := by omega
        have h3 : x.2.val ≤ y'.2.val := by omega
        have h4 : y'.2.val ≤ y.2.val - 1 := by
          rcases Nat.lt_or_ge y'.2.val y.2.val with hlt | hge
          · omega
          · exact absurd (hcol y' hy'B y hyB (by omega)) hEq
        exact hbox' y' hy'B ⟨h1, h2, h3, h4⟩
    · -- the right flag of `y'` has column `x.2 - 1 < v`, but `v ≤ y'.2`
      have hz2v : z.2.val = x.2.val := by rw [hx2]
      omega
  have hHcoin : ∀ z : Point n, IsLeftF v z y → IsCoin B u v z → False := by
    intro z hz hcoin
    obtain ⟨x', hx'B, hx'V⟩ := hcoin.1
    obtain ⟨hy1, hy2v, hy2⟩ := hz
    rw [isVFlag_iff] at hx'V
    rcases hx'V with ⟨hx'2, hx'1u, hx'1⟩ | ⟨hx'2, hx'1u, hx'1⟩
    · -- `x'` is above `x`, which needs `x'.1 < u` but `x'.1 > x.1 ≥ u`
      omega
    · -- `x'` is below `x` (or `x` itself): the south-west diagonal neighbour of `y`
      have hz2v : z.2.val = y.2.val - 1 := by omega
      have hy1v : y.1.val = z.1.val := by rw [hy1]
      by_cases hEq : x' = x
      · subst hEq
        exact hd1 ⟨by omega, by omega⟩
      · have h1 : x.1.val + 1 ≤ x'.1.val := by
          by_contra hcon
          have hlt : x'.1.val < x.1.val + 1 := by omega
          have hge : x.1.val ≤ x'.1.val := by omega
          exact hEq (hrow x' hx'B x hxB (by omega))
        have h2 : x'.1.val ≤ y.1.val := by omega
        have h3 : x.2.val ≤ x'.2.val := by omega
        have h4 : x'.2.val ≤ y.2.val - 1 := by omega
        exact hbox' x' hx'B ⟨h1, h2, h3, h4⟩
  by_cases hxc : OnChain row col row2 col2 x
  · by_cases hyc : OnChain row col row2 col2 y
    · exfalso; exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc hrel hxc hyc
    · have hnfy : ¬ Forced u v row col row2 col2 B y := by
        rintro ⟨c, hcB, hcc, hrel'⟩
        exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc (Rel.trans hrel hrel') hxc hcc
      refine Or.inr (Or.inr (Or.inr ?_))
      rintro z ⟨hz1, hz2⟩
      have hzL : IsLeftF v z y := ⟨Fin.ext hz1.symm, hyv, hz2⟩
      have hzC : z ∈ CSet u v row col row2 col2 B := by
        rw [mem_CSet_iff]
        exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩,
          Or.inr ⟨hnfy, (isHFlag_iff).2 (Or.inl hzL)⟩⟩
      rw [mem_WSet_iff]
      exact ⟨hzC, fun hc => hHcoin z hzL hc⟩
  · by_cases hyc : OnChain row col row2 col2 y
    · have hfx : Forced u v row col row2 col2 B x := ⟨y, hyB, hyc, hrel⟩
      refine Or.inr (Or.inr (Or.inl ?_))
      rintro z ⟨hz1, hz2⟩
      have hzB : IsBelow u z x := ⟨Fin.ext hz2.symm, hxu, hz1⟩
      have hzC : z ∈ CSet u v row col row2 col2 B := by
        rw [mem_CSet_iff]
        exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩,
          Or.inl ⟨hfx, (isVFlag_iff).2 (Or.inr hzB)⟩⟩
      rw [mem_WSet_iff]
      exact ⟨hzC, fun hc => hVcoin z hzB hc⟩
    · by_cases hfx : Forced u v row col row2 col2 B x
      · refine Or.inr (Or.inr (Or.inl ?_))
        rintro z ⟨hz1, hz2⟩
        have hzB : IsBelow u z x := ⟨Fin.ext hz2.symm, hxu, hz1⟩
        have hzC : z ∈ CSet u v row col row2 col2 B := by
          rw [mem_CSet_iff]
          exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩,
            Or.inl ⟨hfx, (isVFlag_iff).2 (Or.inr hzB)⟩⟩
        rw [mem_WSet_iff]
        exact ⟨hzC, fun hc => hVcoin z hzB hc⟩
      · have hnfy : ¬ Forced u v row col row2 col2 B y := by
          rintro ⟨c, hcB, hcc, hrel'⟩
          exact hfx ⟨c, hcB, hcc, Rel.trans hrel hrel'⟩
        refine Or.inr (Or.inr (Or.inr ?_))
        rintro z ⟨hz1, hz2⟩
        have hzL : IsLeftF v z y := ⟨Fin.ext hz1.symm, hyv, hz2⟩
        have hzC : z ∈ CSet u v row col row2 col2 B := by
          rw [mem_CSet_iff]
          exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩,
            Or.inr ⟨hnfy, (isHFlag_iff).2 (Or.inl hzL)⟩⟩
        rw [mem_WSet_iff]
        exact ⟨hzC, fun hc => hHcoin z hzL hc⟩

/-- **South-east quadrant.** For black cells `x` north-west of `y` in rows and north-east in
columns, with `x` below the cut and `y` right of the cut, one of the four covering alternatives of
the frozen statement holds. -/
lemma cover_SE
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hcutI : ∀ i : Fin L, (row i).val < u ↔ (col i).val < v)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hIr : ∀ i j : Fin L, i < j → row i < row j)
    (hIc : ∀ i j : Fin L, i < j → col i < col j)
    (hJr : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJc : ∀ i j : Fin D, i < j → col2 j < col2 i)
    {x y : Point n} (hxB : x ∈ B) (hyB : y ∈ B)
    (hxy1 : x.1.val < y.1.val) (hxy2 : y.2.val < x.2.val)
    (hxu : u ≤ x.1.val) (hyv : v ≤ y.2.val) :
    (x.1.val + 1 = y.1.val ∧ y.2.val + 1 = x.2.val) ∨
    (∃ b ∈ B, x.1.val + 1 ≤ b.1.val ∧ b.1.val ≤ y.1.val ∧
        y.2.val + 1 ≤ b.2.val ∧ b.2.val ≤ x.2.val) ∨
    (∀ z : Point n, x.1.val + 1 = z.1.val ∧ z.2.val = x.2.val →
        z ∈ WSet u v row col row2 col2 B) ∨
    (∀ z : Point n, z.1.val = y.1.val ∧ y.2.val + 1 = z.2.val →
        z ∈ WSet u v row col row2 col2 B) := by
  classical
  by_cases hbox : ∃ b ∈ B, x.1.val + 1 ≤ b.1.val ∧ b.1.val ≤ y.1.val ∧
      y.2.val + 1 ≤ b.2.val ∧ b.2.val ≤ x.2.val
  · exact Or.inr (Or.inl hbox)
  have hbox' : ∀ b ∈ B, ¬ (x.1.val + 1 ≤ b.1.val ∧ b.1.val ≤ y.1.val ∧
      y.2.val + 1 ≤ b.2.val ∧ b.2.val ≤ x.2.val) := by
    intro b hb hc
    exact hbox ⟨b, hb, hc⟩
  by_cases hd1 : x.1.val + 1 = y.1.val ∧ y.2.val + 1 = x.2.val
  · exact Or.inl hd1
  have hrel : Rel u v x y :=
    Or.inr (Or.inr (Or.inr ⟨⟨hxu, by omega⟩, ⟨by omega, hyv⟩, hxy1, hxy2⟩))
  have hVcoin : ∀ z : Point n, IsBelow u z x → IsCoin B u v z → False := by
    intro z hz hcoin
    obtain ⟨-, y', hy'B, hy'H⟩ := hcoin
    obtain ⟨hx2, -, hz1⟩ := hz
    rw [isHFlag_iff] at hy'H
    rcases hy'H with ⟨hy'1, hy'2v, hy'2⟩ | ⟨hy'1, hy'2v, hy'2⟩
    · -- the left flag of `y'` has column `x.2 + 1 > v`
      have hz2v : z.2.val = x.2.val := by rw [hx2]
      omega
    · -- the right flag of `y'` is the south-east diagonal neighbour of `x`
      have hz2v : z.2.val = x.2.val := by rw [hx2]
      have hy'1v : y'.1.val = z.1.val := by rw [hy'1]
      by_cases hEq : y' = y
      · subst hEq
        exact hd1 ⟨by omega, by omega⟩
      · have h1 : x.1.val + 1 ≤ y'.1.val := by omega
        have h2 : y'.1.val ≤ y.1.val := by omega
        have h3 : y.2.val + 1 ≤ y'.2.val := by
          have hle : y.2.val ≤ y'.2.val := by omega
          have hne : y.2.val ≠ y'.2.val := fun hv => hEq (hcol y' hy'B y hyB hv.symm)
          omega
        have h4 : y'.2.val ≤ x.2.val := by omega
        exact hbox' y' hy'B ⟨h1, h2, h3, h4⟩
  have hHcoin : ∀ z : Point n, IsRightF v z y → IsCoin B u v z → False := by
    intro z hz hcoin
    obtain ⟨x', hx'B, hx'V⟩ := hcoin.1
    obtain ⟨hy1, hy2v, hy2⟩ := hz
    rw [isVFlag_iff] at hx'V
    rcases hx'V with ⟨hx'2, hx'1u, hx'1⟩ | ⟨hx'2, hx'1u, hx'1⟩
    · -- `x'` is above `x`, which needs `x'.1 < u` but `x'.1 > x.1 ≥ u`
      omega
    · -- `x'` is below `x` (or `x` itself): the south-east diagonal neighbour of `y`
      have hz2v : z.2.val = y.2.val + 1 := by omega
      have hy1v : y.1.val = z.1.val := by rw [hy1]
      by_cases hEq : x' = x
      · subst hEq
        exact hd1 ⟨by omega, by omega⟩
      · have h1 : x.1.val + 1 ≤ x'.1.val := by
          by_contra hcon
          have hlt : x'.1.val < x.1.val + 1 := by omega
          have hge : x.1.val ≤ x'.1.val := by omega
          exact hEq (hrow x' hx'B x hxB (by omega))
        have h2 : x'.1.val ≤ y.1.val := by omega
        have h3 : y.2.val + 1 ≤ x'.2.val := by omega
        have h4 : x'.2.val ≤ x.2.val := by
          rcases Nat.lt_or_ge x'.2.val x.2.val with hlt | hge
          · omega
          · exact absurd (hcol x' hx'B x hxB (by omega)) hEq
        exact hbox' x' hx'B ⟨h1, h2, h3, h4⟩
  by_cases hxc : OnChain row col row2 col2 x
  · by_cases hyc : OnChain row col row2 col2 y
    · exfalso; exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc hrel hxc hyc
    · have hnfy : ¬ Forced u v row col row2 col2 B y := by
        rintro ⟨c, hcB, hcc, hrel'⟩
        exact Rel.antichain hcutI hcutJ hIr hIc hJr hJc (Rel.trans hrel hrel') hxc hcc
      refine Or.inr (Or.inr (Or.inr ?_))
      rintro z ⟨hz1, hz2⟩
      have hzR : IsRightF v z y := ⟨Fin.ext hz1.symm, hyv, hz2⟩
      have hzC : z ∈ CSet u v row col row2 col2 B := by
        rw [mem_CSet_iff]
        exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩,
          Or.inr ⟨hnfy, (isHFlag_iff).2 (Or.inr hzR)⟩⟩
      rw [mem_WSet_iff]
      exact ⟨hzC, fun hc => hHcoin z hzR hc⟩
  · by_cases hyc : OnChain row col row2 col2 y
    · have hfx : Forced u v row col row2 col2 B x := ⟨y, hyB, hyc, hrel⟩
      refine Or.inr (Or.inr (Or.inl ?_))
      rintro z ⟨hz1, hz2⟩
      have hzB : IsBelow u z x := ⟨Fin.ext hz2.symm, hxu, hz1⟩
      have hzC : z ∈ CSet u v row col row2 col2 B := by
        rw [mem_CSet_iff]
        exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩,
          Or.inl ⟨hfx, (isVFlag_iff).2 (Or.inr hzB)⟩⟩
      rw [mem_WSet_iff]
      exact ⟨hzC, fun hc => hVcoin z hzB hc⟩
    · by_cases hfx : Forced u v row col row2 col2 B x
      · refine Or.inr (Or.inr (Or.inl ?_))
        rintro z ⟨hz1, hz2⟩
        have hzB : IsBelow u z x := ⟨Fin.ext hz2.symm, hxu, hz1⟩
        have hzC : z ∈ CSet u v row col row2 col2 B := by
          rw [mem_CSet_iff]
          exact ⟨x, (mem_OffChain_iff).2 ⟨hxB, hxc⟩,
            Or.inl ⟨hfx, (isVFlag_iff).2 (Or.inr hzB)⟩⟩
        rw [mem_WSet_iff]
        exact ⟨hzC, fun hc => hVcoin z hzB hc⟩
      · have hnfy : ¬ Forced u v row col row2 col2 B y := by
          rintro ⟨c, hcB, hcc, hrel'⟩
          exact hfx ⟨c, hcB, hcc, Rel.trans hrel hrel'⟩
        refine Or.inr (Or.inr (Or.inr ?_))
        rintro z ⟨hz1, hz2⟩
        have hzR : IsRightF v z y := ⟨Fin.ext hz1.symm, hyv, hz2⟩
        have hzC : z ∈ CSet u v row col row2 col2 B := by
          rw [mem_CSet_iff]
          exact ⟨y, (mem_OffChain_iff).2 ⟨hyB, hyc⟩,
            Or.inr ⟨hnfy, (isHFlag_iff).2 (Or.inr hzR)⟩⟩
        rw [mem_WSet_iff]
        exact ⟨hzC, fun hc => hHcoin z hzR hc⟩

end Submission.Obl.FoolingSlackMore__rigid_top_dec_cover
