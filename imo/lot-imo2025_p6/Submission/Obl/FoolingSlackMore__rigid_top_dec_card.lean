import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_counts_dec
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.rigid_top_dec_card`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_card`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackMore__rigid_top_dec_card/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_card

open Finset

variable {n : ℕ}

/-- `z` is a vertical flag of a black cell of `B` at the cut `u`: the cell of the same column,
one row away from the black cell, on the side away from row `u`. -/
abbrev VRel (B : Finset (Imo2025P6.Point n)) (u : ℕ) (z : Imo2025P6.Point n) : Prop :=
  ∃ x ∈ B, x.2 = z.2 ∧
    ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨
      (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))

/-- `z` is a horizontal flag of a black cell of `B` at the cut `v`: the cell of the same row,
one column away from the black cell, on the side away from column `v`. -/
abbrev HRel (B : Finset (Imo2025P6.Point n)) (v : ℕ) (z : Imo2025P6.Point n) : Prop :=
  ∃ x ∈ B, x.1 = z.1 ∧
    ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨
      (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))

/-- The vertical flag of a black cell in a non-boundary row. -/
def vflagOf (u : ℕ) (x : Imo2025P6.Point n) : Imo2025P6.Point n :=
  if _h : 1 ≤ x.1.val ∧ x.1.val ≤ n - 2 then
    if hlt : x.1.val < u then ((⟨x.1.val - 1, by omega⟩ : Fin n), x.2)
    else ((⟨x.1.val + 1, by omega⟩ : Fin n), x.2)
  else x

/-- The horizontal flag of a black cell in a non-boundary column. -/
def hflagOf (v : ℕ) (x : Imo2025P6.Point n) : Imo2025P6.Point n :=
  if _h : 1 ≤ x.2.val ∧ x.2.val ≤ n - 2 then
    if hlt : x.2.val < v then (x.1, (⟨x.2.val - 1, by omega⟩ : Fin n))
    else (x.1, (⟨x.2.val + 1, by omega⟩ : Fin n))
  else x

lemma vflagOf_snd (u : ℕ) (x : Imo2025P6.Point n)
    (h1 : 1 ≤ x.1.val) (h2 : x.1.val ≤ n - 2) :
    (vflagOf u x).2 = x.2 := by
  simp only [vflagOf]
  rw [dif_pos (show 1 ≤ x.1.val ∧ x.1.val ≤ n - 2 from ⟨h1, h2⟩)]
  split_ifs <;> rfl

lemma vflagOf_val_lt (u : ℕ) (x : Imo2025P6.Point n)
    (h1 : 1 ≤ x.1.val) (h2 : x.1.val ≤ n - 2) (hlt : x.1.val < u) :
    (vflagOf u x).1.val + 1 = x.1.val := by
  simp only [vflagOf]
  rw [dif_pos (show 1 ≤ x.1.val ∧ x.1.val ≤ n - 2 from ⟨h1, h2⟩), dif_pos hlt]
  simp
  omega

lemma vflagOf_val_ge (u : ℕ) (x : Imo2025P6.Point n)
    (h1 : 1 ≤ x.1.val) (h2 : x.1.val ≤ n - 2) (hlt : ¬ x.1.val < u) :
    x.1.val + 1 = (vflagOf u x).1.val := by
  simp only [vflagOf]
  rw [dif_pos (show 1 ≤ x.1.val ∧ x.1.val ≤ n - 2 from ⟨h1, h2⟩), dif_neg hlt]

lemma hflagOf_fst (v : ℕ) (x : Imo2025P6.Point n)
    (h1 : 1 ≤ x.2.val) (h2 : x.2.val ≤ n - 2) :
    (hflagOf v x).1 = x.1 := by
  simp only [hflagOf]
  rw [dif_pos (show 1 ≤ x.2.val ∧ x.2.val ≤ n - 2 from ⟨h1, h2⟩)]
  split_ifs <;> rfl

lemma hflagOf_val_lt (v : ℕ) (x : Imo2025P6.Point n)
    (h1 : 1 ≤ x.2.val) (h2 : x.2.val ≤ n - 2) (hlt : x.2.val < v) :
    (hflagOf v x).2.val + 1 = x.2.val := by
  simp only [hflagOf]
  rw [dif_pos (show 1 ≤ x.2.val ∧ x.2.val ≤ n - 2 from ⟨h1, h2⟩), dif_pos hlt]
  simp
  omega

lemma hflagOf_val_ge (v : ℕ) (x : Imo2025P6.Point n)
    (h1 : 1 ≤ x.2.val) (h2 : x.2.val ≤ n - 2) (hlt : ¬ x.2.val < v) :
    x.2.val + 1 = (hflagOf v x).2.val := by
  simp only [hflagOf]
  rw [dif_pos (show 1 ≤ x.2.val ∧ x.2.val ≤ n - 2 from ⟨h1, h2⟩), dif_neg hlt]

/-- For a strictly increasing sequence of natural numbers on `Fin D`, the entries below a
threshold are exactly an initial segment of the index set. -/
lemma filter_lt_index {D : ℕ} (f : Fin D → ℕ)
    (hmono : ∀ i j : Fin D, i < j → f i < f j) (t : ℕ) :
    ∀ i : Fin D, f i < t ↔ i.val < (Finset.univ.filter (fun j : Fin D => f j < t)).card := by
  classical
  let I : Finset (Fin D) := Finset.univ.filter (fun j : Fin D => f j < t)
  have hImem : ∀ j : Fin D, j ∈ I ↔ f j < t := by intro j; simp [I]
  have hdown : ∀ {i j : Fin D}, j ∈ I → i ≤ j → i ∈ I := by
    intro i j hj hij
    rw [hImem] at hj ⊢
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact hj
    · exact lt_trans (hmono i j hlt) hj
  intro i
  constructor
  · intro hi
    have hsub : Finset.Iic i ⊆ I := by
      intro j hj
      exact hdown ((hImem i).mpr hi) (Finset.mem_Iic.mp hj)
    have h1 : (Finset.Iic i).card ≤ I.card := Finset.card_le_card hsub
    have h2 : (Finset.Iic i).card = i.val + 1 := by simp
    have h3 : I.card = (Finset.univ.filter (fun j : Fin D => f j < t)).card := rfl
    omega
  · intro hi
    by_contra hnot
    have hsub : I ⊆ Finset.Iio i := by
      intro j hj
      rw [hImem] at hj
      rw [Finset.mem_Iio]
      by_contra hji
      have hij : i ≤ j := le_of_not_gt hji
      have hle : t ≤ f j := by
        rcases eq_or_lt_of_le hij with rfl | hlt
        · omega
        · exact le_trans (by omega) (le_of_lt (hmono i j hlt))
      omega
    have h1 : I.card ≤ (Finset.Iio i).card := Finset.card_le_card hsub
    have h2 : (Finset.Iio i).card = i.val := by simp
    have h3 : I.card ≤ i.val := h2 ▸ h1
    have h4 : I.card = (Finset.univ.filter (fun j : Fin D => f j < t)).card := rfl
    have h5 : i.val < I.card := h4 ▸ hi
    omega

/-- The rows strictly inside the board are `n - 2` in number. -/
lemma card_inner_rows {n : ℕ} (hn : 2 ≤ n) :
    (Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2)).card = n - 2 := by
  have heq : (Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2))
      = Finset.Icc (⟨1, by omega⟩ : Fin n) (⟨n - 2, by omega⟩ : Fin n) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc, Fin.le_def]
  rw [heq]
  simp

/-- A permutation board has exactly `n - 2` black cells in non-boundary rows. -/
lemma card_filter_inner {n : ℕ} (B : Finset (Imo2025P6.Point n)) (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) (hn : 2 ≤ n) :
    (B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)).card = n - 2 := by
  classical
  have hrows := card_inner_rows hn
  have hle : (B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)).card ≤ n - 2 := by
    have himgcard : ((B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)).image
        (fun x : Imo2025P6.Point n => x.1)).card
        = (B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_coe] at hx hy
      exact hrow x hx.1 y hy.1 (congrArg Fin.val hxy)
    have hsub : ((B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)).image
        (fun x : Imo2025P6.Point n => x.1)) ⊆
        Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2) := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    calc (B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)).card
        = ((B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)).image
            (fun x : Imo2025P6.Point n => x.1)).card := himgcard.symm
      _ ≤ (Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2)).card :=
          Finset.card_le_card hsub
      _ = n - 2 := hrows
  have hcomp : (B.filter (fun x : Imo2025P6.Point n => ¬ (1 ≤ x.1.val ∧ x.1.val ≤ n - 2))).card ≤ 2 := by
    have h0 : (B.filter (fun x : Imo2025P6.Point n => x.1.val = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact hrow a ha.1 b hb.1 (by rw [ha.2, hb.2])
    have hl : (B.filter (fun x : Imo2025P6.Point n => x.1.val = n - 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact hrow a ha.1 b hb.1 (by rw [ha.2, hb.2])
    have hsub : B.filter (fun x : Imo2025P6.Point n => ¬ (1 ≤ x.1.val ∧ x.1.val ≤ n - 2)) ⊆
        (B.filter (fun x : Imo2025P6.Point n => x.1.val = 0)) ∪
          (B.filter (fun x : Imo2025P6.Point n => x.1.val = n - 1)) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hlt : x.1.val < n := x.1.isLt
      have hcases : x.1.val = 0 ∨ x.1.val = n - 1 := by omega
      rcases hcases with h | h
      · rw [Finset.mem_union]
        left
        simp only [Finset.mem_filter]
        exact ⟨hx.1, h⟩
      · rw [Finset.mem_union]
        right
        simp only [Finset.mem_filter]
        exact ⟨hx.1, h⟩
    have hunion : ((B.filter (fun x : Imo2025P6.Point n => x.1.val = 0)) ∪
        (B.filter (fun x : Imo2025P6.Point n => x.1.val = n - 1))).card ≤ 1 + 1 := by
      calc ((B.filter (fun x : Imo2025P6.Point n => x.1.val = 0)) ∪
            (B.filter (fun x : Imo2025P6.Point n => x.1.val = n - 1))).card
          ≤ (B.filter (fun x : Imo2025P6.Point n => x.1.val = 0)).card +
            (B.filter (fun x : Imo2025P6.Point n => x.1.val = n - 1)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := by gcongr
    calc (B.filter (fun x : Imo2025P6.Point n => ¬ (1 ≤ x.1.val ∧ x.1.val ≤ n - 2))).card
        ≤ ((B.filter (fun x : Imo2025P6.Point n => x.1.val = 0)) ∪
            (B.filter (fun x : Imo2025P6.Point n => x.1.val = n - 1))).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + 1 := hunion
      _ = 2 := by norm_num
  have hsplit := Finset.card_filter_add_card_filter_not (s := B)
    (p := fun x : Imo2025P6.Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)
  omega




/-- A permutation board has exactly `n - 2` black cells in non-boundary columns. -/
lemma card_filter_inner_col {n : ℕ} (B : Finset (Imo2025P6.Point n)) (hcard : B.card = n)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) (hn : 2 ≤ n) :
    (B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)).card = n - 2 := by
  classical
  have hrows := card_inner_rows hn
  have hle : (B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)).card ≤ n - 2 := by
    have himgcard : ((B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)).image
        (fun x : Imo2025P6.Point n => x.2)).card
        = (B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)).card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      simp only [Finset.mem_filter, Finset.mem_coe] at hx hy
      exact hcol x hx.1 y hy.1 (congrArg Fin.val hxy)
    have hsub : ((B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)).image
        (fun x : Imo2025P6.Point n => x.2)) ⊆
        Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2) := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      exact hx.2
    calc (B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)).card
        = ((B.filter (fun x : Imo2025P6.Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)).image
            (fun x : Imo2025P6.Point n => x.2)).card := himgcard.symm
      _ ≤ (Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2)).card :=
          Finset.card_le_card hsub
      _ = n - 2 := hrows
  have hcomp : (B.filter (fun x : Imo2025P6.Point n => ¬ (1 ≤ x.2.val ∧ x.2.val ≤ n - 2))).card ≤ 2 := by
    have h0 : (B.filter (fun x : Imo2025P6.Point n => x.2.val = 0)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact hcol a ha.1 b hb.1 (by rw [ha.2, hb.2])
    have hl : (B.filter (fun x : Imo2025P6.Point n => x.2.val = n - 1)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [Finset.mem_filter] at ha hb
      exact hcol a ha.1 b hb.1 (by rw [ha.2, hb.2])
    have hsub : B.filter (fun x : Imo2025P6.Point n => ¬ (1 ≤ x.2.val ∧ x.2.val ≤ n - 2)) ⊆
        (B.filter (fun x : Imo2025P6.Point n => x.2.val = 0)) ∪
          (B.filter (fun x : Imo2025P6.Point n => x.2.val = n - 1)) := by
      intro x hx
      simp only [Finset.mem_filter] at hx
      have hlt : x.2.val < n := x.2.isLt
      have hcases : x.2.val = 0 ∨ x.2.val = n - 1 := by omega
      rcases hcases with h | h
      · rw [Finset.mem_union]
        left
        simp only [Finset.mem_filter]
        exact ⟨hx.1, h⟩
      · rw [Finset.mem_union]
        right
        simp only [Finset.mem_filter]
        exact ⟨hx.1, h⟩
    have hunion : ((B.filter (fun x : Imo2025P6.Point n => x.2.val = 0)) ∪
        (B.filter (fun x : Imo2025P6.Point n => x.2.val = n - 1))).card ≤ 1 + 1 := by
      calc ((B.filter (fun x : Imo2025P6.Point n => x.2.val = 0)) ∪
            (B.filter (fun x : Imo2025P6.Point n => x.2.val = n - 1))).card
          ≤ (B.filter (fun x : Imo2025P6.Point n => x.2.val = 0)).card +
            (B.filter (fun x : Imo2025P6.Point n => x.2.val = n - 1)).card :=
            Finset.card_union_le _ _
        _ ≤ 1 + 1 := by gcongr
    calc (B.filter (fun x : Imo2025P6.Point n => ¬ (1 ≤ x.2.val ∧ x.2.val ≤ n - 2))).card
        ≤ ((B.filter (fun x : Imo2025P6.Point n => x.2.val = 0)) ∪
            (B.filter (fun x : Imo2025P6.Point n => x.2.val = n - 1))).card :=
          Finset.card_le_card hsub
      _ ≤ 1 + 1 := hunion
      _ = 2 := by norm_num
  have hsplit := Finset.card_filter_add_card_filter_not (s := B)
    (p := fun x : Imo2025P6.Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)
  omega

/-- The number of vertical flags of a permutation board at a cut `u` is `n - 2`. -/
lemma card_vflags {n : ℕ} (B : Finset (Imo2025P6.Point n)) (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (u : ℕ) (hu1 : 1 ≤ u) (hu2 : u ≤ n - 1) :
    (Finset.univ.filter (fun z : Imo2025P6.Point n => VRel B u z)).card = n - 2 := by
  classical
  have hn : 2 ≤ n := by omega
  let BV : Finset (Imo2025P6.Point n) := B.filter (fun x => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)
  have hBVmem : ∀ x : Imo2025P6.Point n, x ∈ BV ↔ x ∈ B ∧ 1 ≤ x.1.val ∧ x.1.val ≤ n - 2 := by
    intro x; simp [BV]
  have hVSeq : (Finset.univ.filter (fun z : Imo2025P6.Point n => VRel B u z))
      = BV.image (vflagOf u) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨x, hxB, hxcol, hbr⟩ := hz
      have hx1 : 1 ≤ x.1.val := by
        rcases hbr with ⟨hxu, hzx⟩ | ⟨hxu, hzx⟩ <;> omega
      have hx2 : x.1.val ≤ n - 2 := by
        rcases hbr with ⟨hxu, hzx⟩ | ⟨hxu, hzx⟩
        · omega
        · have hzlt : z.1.val < n := z.1.isLt
          omega
      refine ⟨x, (hBVmem x).mpr ⟨hxB, hx1, hx2⟩, ?_⟩
      have hz1 : z.1 = (vflagOf u x).1 := by
        apply Fin.ext
        rcases hbr with ⟨hxu, hzx⟩ | ⟨hxu, hzx⟩
        · have h := vflagOf_val_lt u x hx1 hx2 hxu
          omega
        · have h := vflagOf_val_ge u x hx1 hx2 (by omega)
          omega
      have hz2 : z.2 = (vflagOf u x).2 := by
        rw [vflagOf_snd u x hx1 hx2]
        exact hxcol.symm
      exact (Prod.ext hz1 hz2).symm
    · rintro ⟨x, hxBV, rfl⟩
      obtain ⟨hxB, hx1, hx2⟩ := (hBVmem x).mp hxBV
      refine ⟨x, hxB, (vflagOf_snd u x hx1 hx2).symm, ?_⟩
      by_cases hlt : x.1.val < u
      · left
        exact ⟨hlt, vflagOf_val_lt u x hx1 hx2 hlt⟩
      · right
        exact ⟨le_of_not_gt hlt, vflagOf_val_ge u x hx1 hx2 hlt⟩
  have hinj : ∀ x ∈ BV, ∀ y ∈ BV, vflagOf u x = vflagOf u y → x = y := by
    intro x hx y hy heq
    have hx' := (hBVmem x).mp hx
    have hy' := (hBVmem y).mp hy
    apply hcol x hx'.1 y hy'.1
    have h1 : (vflagOf u x).2 = (vflagOf u y).2 := congrArg Prod.snd heq
    rw [vflagOf_snd u x hx'.2.1 hx'.2.2, vflagOf_snd u y hy'.2.1 hy'.2.2] at h1
    exact congrArg Fin.val h1
  have hcardVS : (Finset.univ.filter (fun z : Imo2025P6.Point n => VRel B u z)).card
      = BV.card := by
    rw [hVSeq]
    exact Finset.card_image_of_injOn hinj
  have hcardBV : BV.card = n - 2 := by simpa [BV] using card_filter_inner B hcard hrow hn
  omega

/-- The number of horizontal flags of a permutation board at a cut `v` is `n - 2`. -/
lemma card_hflags {n : ℕ} (B : Finset (Imo2025P6.Point n)) (hcard : B.card = n)
    (hrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (v : ℕ) (hv1 : 1 ≤ v) (hv2 : v ≤ n - 1) :
    (Finset.univ.filter (fun z : Imo2025P6.Point n => HRel B v z)).card = n - 2 := by
  classical
  have hn : 2 ≤ n := by omega
  let BH : Finset (Imo2025P6.Point n) := B.filter (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)
  have hBHmem : ∀ x : Imo2025P6.Point n, x ∈ BH ↔ x ∈ B ∧ 1 ≤ x.2.val ∧ x.2.val ≤ n - 2 := by
    intro x; simp [BH]
  have hHSeq : (Finset.univ.filter (fun z : Imo2025P6.Point n => HRel B v z))
      = BH.image (hflagOf v) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨x, hxB, hxrow, hbr⟩ := hz
      have hx1 : 1 ≤ x.2.val := by
        rcases hbr with ⟨hxv, hzx⟩ | ⟨hxv, hzx⟩ <;> omega
      have hx2 : x.2.val ≤ n - 2 := by
        rcases hbr with ⟨hxv, hzx⟩ | ⟨hxv, hzx⟩
        · omega
        · have hzlt : z.2.val < n := z.2.isLt
          omega
      refine ⟨x, (hBHmem x).mpr ⟨hxB, hx1, hx2⟩, ?_⟩
      have hz1 : z.2 = (hflagOf v x).2 := by
        apply Fin.ext
        rcases hbr with ⟨hxv, hzx⟩ | ⟨hxv, hzx⟩
        · have h := hflagOf_val_lt v x hx1 hx2 hxv
          omega
        · have h := hflagOf_val_ge v x hx1 hx2 (by omega)
          omega
      have hz2 : z.1 = (hflagOf v x).1 := by
        rw [hflagOf_fst v x hx1 hx2]
        exact hxrow.symm
      exact (Prod.ext hz2 hz1).symm
    · rintro ⟨x, hxBH, rfl⟩
      obtain ⟨hxB, hx1, hx2⟩ := (hBHmem x).mp hxBH
      refine ⟨x, hxB, (hflagOf_fst v x hx1 hx2).symm, ?_⟩
      by_cases hlt : x.2.val < v
      · left
        exact ⟨hlt, hflagOf_val_lt v x hx1 hx2 hlt⟩
      · right
        exact ⟨le_of_not_gt hlt, hflagOf_val_ge v x hx1 hx2 hlt⟩
  have hinj : ∀ x ∈ BH, ∀ y ∈ BH, hflagOf v x = hflagOf v y → x = y := by
    intro x hx y hy heq
    have hx' := (hBHmem x).mp hx
    have hy' := (hBHmem y).mp hy
    apply hrow x hx'.1 y hy'.1
    have h1 : (hflagOf v x).1 = (hflagOf v y).1 := congrArg Prod.fst heq
    rw [hflagOf_fst v x hx'.2.1 hx'.2.2, hflagOf_fst v y hy'.2.1 hy'.2.2] at h1
    exact congrArg Fin.val h1
  have hcardHS : (Finset.univ.filter (fun z : Imo2025P6.Point n => HRel B v z)).card
      = BH.card := by
    rw [hHSeq]
    exact Finset.card_image_of_injOn hinj
  have hcardBH : BH.card = n - 2 := by simpa [BH] using card_filter_inner_col B hcard hcol hn
  omega

end Submission.Obl.FoolingSlackMore__rigid_top_dec_card
namespace Submission.Obl.FoolingSlackMore__rigid_top_dec_card

open Finset

/-- The centre cell `(u-1, v-1) = (r, c)` of an admissible cut is white: if it were black it could
be inserted into the decreasing chain, which would then be one cell longer. -/
lemma centre_white {n : ℕ} [NeZero n] {B : Finset (Imo2025P6.Point n)}
    {D : ℕ} {row2 col2 : Fin D → Fin n} {u v : ℕ} {r c : Fin n}
    (hBrow : ∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q)
    (hBcol : ∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q)
    (hJ : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hJrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hJcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hJmax : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ B) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D)
    (hcutJ : ∀ j : Fin D, (row2 j).val < u ↔ v ≤ (col2 j).val)
    (hu1 : 1 ≤ u) (hv1 : 1 ≤ v)
    (hr : r.val = u - 1) (hc : c.val = v - 1)
    (hrcB : (r, c) ∈ B) : False := by
  classical
  have hnotJ : ∀ j : Fin D, (row2 j, col2 j) ≠ (r, c) := by
    intro j heq
    have h1 : (row2 j).val = u - 1 := by
      have := congrArg (fun p : Imo2025P6.Point n => p.1.val) heq
      simpa [hr] using this
    have h2 : v ≤ (col2 j).val := (hcutJ j).mp (by omega)
    have h3 : (col2 j).val = v - 1 := by
      have := congrArg (fun p : Imo2025P6.Point n => p.2.val) heq
      simpa [hc] using this
    omega
  have hrowfree : ∀ j : Fin D, row2 j ≠ r := by
    intro j heq
    have hmem : (row2 j, col2 j) = (r, c) := by
      apply hBrow (row2 j, col2 j) (hJ j) (r, c) hrcB
      exact congrArg Fin.val heq
    exact hnotJ j hmem
  have hcolfree : ∀ j : Fin D, col2 j ≠ c := by
    intro j heq
    have hmem : (row2 j, col2 j) = (r, c) := by
      apply hBcol (row2 j, col2 j) (hJ j) (r, c) hrcB
      exact congrArg Fin.val heq
    exact hnotJ j hmem
  set a : ℕ := (Finset.univ.filter (fun j : Fin D => (row2 j).val < u - 1)).card with ha
  have hseg : ∀ i : Fin D, (row2 i).val < u - 1 ↔ i.val < a := by
    intro i
    exact filter_lt_index (fun j : Fin D => (row2 j).val)
      (fun i j hij => hJrow i j hij) (u - 1) i
  have hsegcol : ∀ i : Fin D, v - 1 < (col2 i).val ↔ i.val < a := by
    intro i
    have hne1 : (row2 i).val ≠ u - 1 := by
      intro h
      exact hrowfree i (Fin.ext (h.trans hr.symm))
    have hne2 : (col2 i).val ≠ v - 1 := by
      intro h
      exact hcolfree i (Fin.ext (h.trans hc.symm))
    constructor
    · intro h
      have hv : v ≤ (col2 i).val := by omega
      have hu : (row2 i).val < u := (hcutJ i).mpr hv
      exact (hseg i).mp (by omega)
    · intro h
      have hu : (row2 i).val < u - 1 := (hseg i).mpr h
      have hu' : (row2 i).val < u := by omega
      have hv : v ≤ (col2 i).val := (hcutJ i).mp hu'
      omega
  have haD : a ≤ D := by
    have h := Finset.card_filter_le (s := (Finset.univ : Finset (Fin D)))
      (p := fun j : Fin D => (row2 j).val < u - 1)
    simpa [ha] using h
  let k : Fin (D + 1) := ⟨a, by omega⟩
  have hk : k.val = a := rfl
  have key := Submission.Obl.FoolingSlackOne__rigid_counts_dec.dec_chain_insertNth
    (n := n) (D := D) (row := row2) (col := col2) hJrow hJcol (k := k) (ry := r) (cy := c)
    (by
      intro i hi
      have hi' : i.val < a := by simpa [hk] using hi
      show (row2 i).val < r.val
      rw [hr]
      exact (hseg i).mpr hi')
    (by
      intro i hi
      have hi' : a ≤ i.val := by simpa [hk] using hi
      have hnot : ¬ (row2 i).val < u - 1 := by
        intro h
        exact absurd ((hseg i).mp h) (by omega)
      have hne : (row2 i).val ≠ u - 1 := by
        intro h
        exact hrowfree i (Fin.ext (h.trans hr.symm))
      show r.val < (row2 i).val
      rw [hr]
      omega)
    (by
      intro i hi
      have hi' : i.val < a := by simpa [hk] using hi
      show c.val < (col2 i).val
      rw [hc]
      exact (hsegcol i).mpr hi')
    (by
      intro i hi
      have hi' : a ≤ i.val := by simpa [hk] using hi
      have hnot : ¬ v - 1 < (col2 i).val := by
        intro h
        exact absurd ((hsegcol i).mp h) (by omega)
      have hne : (col2 i).val ≠ v - 1 := by
        intro h
        exact hcolfree i (Fin.ext (h.trans hc.symm))
      show (col2 i).val < c.val
      rw [hc]
      omega)
  obtain ⟨hrowins, hcolins⟩ := key
  let R : Fin (D + 1) → Fin n := Fin.insertNth k r row2
  let C : Fin (D + 1) → Fin n := Fin.insertNth k c col2
  have hblack : ∀ i : Fin (D + 1), (R i, C i) ∈ B := by
    intro i
    rcases Fin.eq_self_or_eq_succAbove k i with hi | ⟨j, hi⟩
    · rw [hi]
      have hRk : R k = r := by simp [R]
      have hCk : C k = c := by simp [C]
      rw [hRk, hCk]
      exact hrcB
    · rw [hi]
      have hRj : R (k.succAbove j) = row2 j := by simp [R]
      have hCj : C (k.succAbove j) = col2 j := by simp [C]
      rw [hRj, hCj]
      exact hJ j
  have hbound := hJmax (D + 1) R C hblack hrowins hcolins
  omega

end Submission.Obl.FoolingSlackMore__rigid_top_dec_card

open Imo2025P6
open Submission.Obl.FoolingSlackMore__rigid_top_dec_card

theorem Submission.FoolingSlackMore.rigid_top_dec_card : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D < n - 2 → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j)) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → ∀ (S0 : Finset (Imo2025P6.Point n)), (∀ z : Imo2025P6.Point n, z ∈ S0 ↔ ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))) → (∀ z ∈ S0, z ∉ all_black) ∧ S0.card + (Finset.univ.filter (fun z : Imo2025P6.Point n => (∃ x ∈ all_black, x.2 = z.2 ∧ ((x.1.val < u ∧ z.1.val + 1 = x.1.val) ∨ (u ≤ x.1.val ∧ x.1.val + 1 = z.1.val))) ∧ (∃ x ∈ all_black, x.1 = z.1 ∧ ((x.2.val < v ∧ z.2.val + 1 = x.2.val) ∨ (v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))).card = 2 * n - 3 := by
  classical
  intro n _ hn all_black hcard hrow hcol L D row col row2 col2
    hI hIrow hIcol hJ hJrow hJcol hImax hJmax hLD hdisj
    u v hu1 hu2 hv1 hv2 hcutI hcutJ S0 hS0
  have hu0 : u - 1 < n := by omega
  have hv0 : v - 1 < n := by omega
  let cc : Imo2025P6.Point n := ((⟨u - 1, hu0⟩ : Fin n), (⟨v - 1, hv0⟩ : Fin n))
  have hcc1 : cc.1.val = u - 1 := rfl
  have hcc2 : cc.2.val = v - 1 := rfl
  have hcentre_iff : ∀ z : Imo2025P6.Point n,
      ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ↔ z = cc) := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      have h1' : z.1.val = u - 1 := by omega
      have h2' : z.2.val = v - 1 := by omega
      exact Prod.ext (Fin.ext h1') (Fin.ext h2')
    · rintro rfl
      constructor <;> simp [cc] <;> omega
  have hcB : cc ∉ all_black := fun hmem =>
    centre_white (B := all_black) (row2 := row2) (col2 := col2) (u := u) (v := v)
      (r := cc.1) (c := cc.2) hrow hcol hJ hJrow hJcol hJmax hcutJ hu1 hv1 hcc1 hcc2 hmem
  have hwhite : ∀ z ∈ S0, z ∉ all_black := by
    intro z hzS hzB
    rcases (hS0 z).mp hzS with hcent | hV | hH
    · have hzc : z = cc := (hcentre_iff z).mp hcent
      exact hcB (hzc ▸ hzB)
    · obtain ⟨x, hxB, hxcol, hbr⟩ := hV
      have hzx : z = x := hcol z hzB x hxB (by rw [hxcol])
      rw [hzx] at hbr
      rcases hbr with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    · obtain ⟨x, hxB, hxrow, hbr⟩ := hH
      have hzx : z = x := hrow z hzB x hxB (by rw [hxrow])
      rw [hzx] at hbr
      rcases hbr with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  let Vset : Finset (Imo2025P6.Point n) := Finset.univ.filter (fun z => VRel all_black u z)
  let Hset : Finset (Imo2025P6.Point n) := Finset.univ.filter (fun z => HRel all_black v z)
  let Cset : Finset (Imo2025P6.Point n) :=
    Finset.univ.filter (fun z => VRel all_black u z ∧ HRel all_black v z)
  have hcV : cc ∉ Vset := by
    intro hmem
    have hmem' : VRel all_black u cc := by simpa [Vset] using hmem
    obtain ⟨x, -, -, hbr⟩ := hmem'
    rcases hbr with ⟨hxu, hzx⟩ | ⟨hxu, hzx⟩ <;> omega
  have hcH : cc ∉ Hset := by
    intro hmem
    have hmem' : HRel all_black v cc := by simpa [Hset] using hmem
    obtain ⟨x, -, -, hbr⟩ := hmem'
    rcases hbr with ⟨hxv, hzx⟩ | ⟨hxv, hzx⟩ <;> omega
  have hS0eq : S0 = insert cc (Vset ∪ Hset) := by
    ext z
    rw [hS0 z, hcentre_iff z]
    simp only [Vset, Hset, VRel, HRel, Finset.mem_insert, Finset.mem_union,
      Finset.mem_filter, Finset.mem_univ, true_and]
  have hS0card : S0.card = 1 + (Vset ∪ Hset).card := by
    have hnot : cc ∉ Vset ∪ Hset := by simp [hcV, hcH]
    rw [hS0eq, Finset.card_insert_of_notMem hnot]
    omega
  have hcardV : Vset.card = n - 2 := by
    simpa [Vset] using card_vflags all_black hcard hrow hcol u hu1 hu2
  have hcardH : Hset.card = n - 2 := by
    simpa [Hset] using card_hflags all_black hcard hrow hcol v hv1 hv2
  have hCeq : Cset = Vset ∩ Hset := by
    ext z
    simp only [Cset, Vset, Hset, VRel, HRel, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_inter]
  have hgoal : S0.card + Cset.card = 2 * n - 3 := by
    have hunion := Finset.card_union_add_card_inter Vset Hset
    rw [hCeq]
    omega
  exact ⟨hwhite, by simpa [Cset, VRel, HRel] using hgoal⟩
