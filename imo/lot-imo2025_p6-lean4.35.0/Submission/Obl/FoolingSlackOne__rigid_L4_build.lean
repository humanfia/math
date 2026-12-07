import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackOne.rigid_L4_build`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackOne__rigid_L4_build`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackOne__rigid_L4_build/`
belong to this obligation.
-/


namespace Submission.Obl.FoolingSlackOne__rigid_L4_build

open Imo2025P6

/-- `z` is the centre cell `(u - 1, v - 1)`. -/
abbrev isCentre {n : ℕ} (u v : ℕ) (z : Point n) : Prop :=
  z.1.val + 1 = u ∧ z.2.val + 1 = v

/-- `z` is the vertical flag of a black cell, pointing away from the cut at `u`. -/
abbrev isVFlag {n : ℕ} (B : Finset (Point n)) (u : ℕ) (z : Point n) : Prop :=
  ∃ x ∈ B, x.2 = z.2 ∧
    (x.1.val < u ∧ z.1.val + 1 = x.1.val ∨ u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)

/-- `z` is the horizontal flag of a black cell, pointing away from the cut at `v`. -/
abbrev isHFlag {n : ℕ} (B : Finset (Point n)) (v : ℕ) (z : Point n) : Prop :=
  ∃ x ∈ B, x.1 = z.1 ∧
    (x.2.val < v ∧ z.2.val + 1 = x.2.val ∨ v ≤ x.2.val ∧ x.2.val + 1 = z.2.val)

/-- Membership in a chain of black cells. -/
def InChain {n L : ℕ} (row col : Fin L → Fin n) (x : Point n) : Prop :=
  ∃ i : Fin L, (row i, col i) = x

/-- The vertical flag of a black cell in a non-boundary row. -/
private def vflagOf {n : ℕ} (u : ℕ) (x : Point n) (h1 : 1 ≤ x.1.val) (h2 : x.1.val ≤ n - 2) : Point n :=
  if h : x.1.val < u then ((⟨x.1.val - 1, by omega⟩ : Fin n), x.2)
  else ((⟨x.1.val + 1, by omega⟩ : Fin n), x.2)

/-- The horizontal flag of a black cell in a non-boundary column. -/
private def hflagOf {n : ℕ} (v : ℕ) (x : Point n) (h1 : 1 ≤ x.2.val) (h2 : x.2.val ≤ n - 2) : Point n :=
  if h : x.2.val < v then (x.1, (⟨x.2.val - 1, by omega⟩ : Fin n))
  else (x.1, (⟨x.2.val + 1, by omega⟩ : Fin n))

private lemma vflagOf_snd {n : ℕ} (u : ℕ) (x : Point n)
    (h1 : 1 ≤ x.1.val) (h2 : x.1.val ≤ n - 2) :
    (vflagOf u x h1 h2).2 = x.2 := by
  simp only [vflagOf]
  split_ifs <;> rfl

private lemma vflagOf_lt_val {n : ℕ} (u : ℕ) (x : Point n)
    (h1 : 1 ≤ x.1.val) (h2 : x.1.val ≤ n - 2) (h : x.1.val < u) :
    (vflagOf u x h1 h2).1.val + 1 = x.1.val := by
  simp only [vflagOf]
  rw [dite_eq_left h]
  simp
  omega

private lemma vflagOf_ge_val {n : ℕ} (u : ℕ) (x : Point n)
    (h1 : 1 ≤ x.1.val) (h2 : x.1.val ≤ n - 2) (h : ¬ x.1.val < u) :
    x.1.val + 1 = (vflagOf u x h1 h2).1.val := by
  simp only [vflagOf]
  rw [dite_eq_right h]

private lemma hflagOf_fst {n : ℕ} (v : ℕ) (x : Point n)
    (h1 : 1 ≤ x.2.val) (h2 : x.2.val ≤ n - 2) :
    (hflagOf v x h1 h2).1 = x.1 := by
  simp only [hflagOf]
  split_ifs <;> rfl

private lemma hflagOf_lt_val {n : ℕ} (v : ℕ) (x : Point n)
    (h1 : 1 ≤ x.2.val) (h2 : x.2.val ≤ n - 2) (h : x.2.val < v) :
    (hflagOf v x h1 h2).2.val + 1 = x.2.val := by
  simp only [hflagOf]
  rw [dite_eq_left h]
  simp
  omega

private lemma hflagOf_ge_val {n : ℕ} (v : ℕ) (x : Point n)
    (h1 : 1 ≤ x.2.val) (h2 : x.2.val ≤ n - 2) (h : ¬ x.2.val < v) :
    x.2.val + 1 = (hflagOf v x h1 h2).2.val := by
  simp only [hflagOf]
  rw [dite_eq_right h]

end Submission.Obl.FoolingSlackOne__rigid_L4_build

open Imo2025P6
open Submission.Obl.FoolingSlackOne__rigid_L4_build

theorem Submission.FoolingSlackOne.rigid_L4_build : ∀ (n : ℕ), 9 ≤ n → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → (L = 4) → ∀ (u v : ℕ), 1 ≤ u → u ≤ n - 1 → 1 ≤ v → v ≤ n - 1 → (∀ i : Fin L, ((row i).val < u ↔ (col i).val < v)) → (∀ j : Fin D, ((row2 j).val < u ↔ v ≤ (col2 j).val)) → (∀ r c : Fin n, r.val + 1 = u → c.val + 1 = v → (r, c) ∉ all_black) → (Finset.univ.filter (fun z : Imo2025P6.Point n => ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ (x.1.val < u ∧ z.1.val + 1 = x.1.val ∨ u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ (x.2.val < v ∧ z.2.val + 1 = x.2.val ∨ v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))))).card = n - 1 + L + D - 2 ∧ (∀ z : Imo2025P6.Point n, ((z.1.val + 1 = u ∧ z.2.val + 1 = v) ∨ (∃ x ∈ all_black, x.2 = z.2 ∧ (x.1.val < u ∧ z.1.val + 1 = x.1.val ∨ u ≤ x.1.val ∧ x.1.val + 1 = z.1.val)) ∨ (∃ x ∈ all_black, x.1 = z.1 ∧ (x.2.val < v ∧ z.2.val + 1 = x.2.val ∨ v ≤ x.2.val ∧ x.2.val + 1 = z.2.val))) → z ∉ all_black) := by
  classical
  intro n hn all_black hcard hinj hinj2 L D row col row2 col2
    hmem hrow hcol hmem2 hrow2 hcol2 hmaxL hmaxD hLD hcover hess hL u v hu1 hu2 hv1 hv2 hclI hclJ hcentre
  change (Finset.univ.filter (fun z : Point n => isCentre u v z ∨ isVFlag all_black u z ∨ isHFlag all_black v z)).card
      = n - 1 + L + D - 2 ∧
    (∀ z : Point n, (isCentre u v z ∨ isVFlag all_black u z ∨ isHFlag all_black v z) → z ∉ all_black)
  -- the centre cell
  have hu0 : u - 1 < n := by omega
  have hv0 : v - 1 < n := by omega
  let c : Point n := ((⟨u - 1, hu0⟩ : Fin n), (⟨v - 1, hv0⟩ : Fin n))
  have hc1 : c.1.val = u - 1 := rfl
  have hc2 : c.2.val = v - 1 := rfl
  have hcentre_iff : ∀ z : Point n, isCentre u v z ↔ z = c := by
    intro z
    constructor
    · rintro ⟨h1, h2⟩
      have e1 : z.1 = c.1 := by
        apply Fin.ext
        rw [hc1]
        omega
      have e2 : z.2 = c.2 := by
        apply Fin.ext
        rw [hc2]
        omega
      exact Prod.ext e1 e2
    · rintro rfl
      exact ⟨by rw [hc1]; omega, by rw [hc2]; omega⟩
  -- the chain quadrant facts
  have hIq : ∀ x : Point n, InChain row col x → (x.1.val < u ↔ x.2.val < v) := by
    rintro x ⟨i, rfl⟩
    exact hclI i
  have hJq : ∀ x : Point n, InChain row2 col2 x → (x.1.val < u ↔ v ≤ x.2.val) := by
    rintro x ⟨i, rfl⟩
    exact hclJ i
  have hI_NW : ∀ x : Point n, InChain row col x → x.1.val < u → x.2.val < v :=
    fun x hx h => (hIq x hx).mp h
  have hI_SE : ∀ x : Point n, InChain row col x → u ≤ x.1.val → v ≤ x.2.val := by
    intro x hx h
    have h' : ¬ (x.2.val < v) := (hIq x hx).not.mp (by omega)
    omega
  have hJ_NE : ∀ x : Point n, InChain row2 col2 x → x.1.val < u → v ≤ x.2.val :=
    fun x hx h => (hJq x hx).mp h
  have hJ_SW : ∀ x : Point n, InChain row2 col2 x → u ≤ x.1.val → x.2.val < v := by
    intro x hx h
    have h' : ¬ (v ≤ x.2.val) := (hJq x hx).not.mp (by omega)
    omega
  -- chain monotonicity on black cells
  have hI_inc : ∀ x y : Point n, InChain row col x → InChain row col y →
      x.1.val < y.1.val → x.2.val < y.2.val := by
    rintro x y ⟨i, rfl⟩ ⟨j, rfl⟩ h
    have hij : i < j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact hlt
      · subst heq; exact absurd h (lt_irrefl _)
      · exact absurd (hrow j i hgt) (not_lt.mpr (le_of_lt h))
    exact hcol i j hij
  have hJ_dec : ∀ x y : Point n, InChain row2 col2 x → InChain row2 col2 y →
      x.1.val < y.1.val → y.2.val < x.2.val := by
    rintro x y ⟨i, rfl⟩ ⟨j, rfl⟩ h
    have hij : i < j := by
      rcases lt_trichotomy i j with hlt | heq | hgt
      · exact hlt
      · subst heq; exact absurd h (lt_irrefl _)
      · exact absurd (hrow2 j i hgt) (not_lt.mpr (le_of_lt h))
    exact hcol2 i j hij
  -- a vertical flag and a horizontal flag never coincide
  have hVH : ∀ z : Point n, isVFlag all_black u z → isHFlag all_black v z → False := by
    rintro z ⟨x, hxB, hxcol, hxV⟩ ⟨y, hyB, hyrow, hyH⟩
    rw [← hyrow] at hxV
    rw [← hxcol] at hyH
    rcases hcover x hxB with hxI | hxJ
    · rcases hcover y hyB with hyI | hyJ
      · rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩ <;> rcases hyH with ⟨hyv, hxy2⟩ | ⟨hyv, hxy2⟩
        · have h1 : y.1.val < x.1.val := by omega
          have h2 : y.2.val < x.2.val := hI_inc y x hyI hxI h1
          omega
        · have h1 : y.1.val < x.1.val := by omega
          have h2 : y.2.val < x.2.val := hI_inc y x hyI hxI h1
          have h3 : x.2.val < v := hI_NW x hxI hxu
          omega
        · have h1 : x.1.val < y.1.val := by omega
          have h2 : x.2.val < y.2.val := hI_inc x y hxI hyI h1
          have h3 : v ≤ x.2.val := hI_SE x hxI hxu
          omega
        · have h1 : x.1.val < y.1.val := by omega
          have h2 : x.2.val < y.2.val := hI_inc x y hxI hyI h1
          omega
      · rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩ <;> rcases hyH with ⟨hyv, hxy2⟩ | ⟨hyv, hxy2⟩
        · have h1 : y.1.val < u := by omega
          have h2 : v ≤ y.2.val := hJ_NE y hyJ h1
          omega
        · have h1 : y.1.val < u := by omega
          have h2 : v ≤ y.2.val := hJ_NE y hyJ h1
          have h3 : x.2.val < v := hI_NW x hxI hxu
          omega
        · have h3 : v ≤ x.2.val := hI_SE x hxI hxu
          omega
        · have h1 : ¬ (y.1.val < u) := by omega
          have h2 : ¬ (v ≤ y.2.val) := (hJq y hyJ).not.mp h1
          omega
    · rcases hcover y hyB with hyI | hyJ
      · rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩ <;> rcases hyH with ⟨hyv, hxy2⟩ | ⟨hyv, hxy2⟩
        · have h1 : y.1.val < u := by omega
          have h2 : y.2.val < v := hI_NW y hyI h1
          have h3 : v ≤ x.2.val := hJ_NE x hxJ hxu
          omega
        · have h1 : y.1.val < u := by omega
          have h2 : y.2.val < v := (hIq y hyI).mp h1
          omega
        · have h1 : y.1.val < u := (hIq y hyI).mpr hyv
          have h2 : u ≤ y.1.val := by omega
          omega
        · have h1 : x.2.val < v := hJ_SW x hxJ hxu
          omega
      · rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩ <;> rcases hyH with ⟨hyv, hxy2⟩ | ⟨hyv, hxy2⟩
        · have h1 : y.1.val < x.1.val := by omega
          have h2 : x.2.val < y.2.val := hJ_dec y x hyJ hxJ h1
          have h3 : v ≤ x.2.val := hJ_NE x hxJ hxu
          omega
        · have h1 : y.1.val < x.1.val := by omega
          have h2 : x.2.val < y.2.val := hJ_dec y x hyJ hxJ h1
          omega
        · have h1 : x.1.val < y.1.val := by omega
          have h2 : y.2.val < x.2.val := hJ_dec x y hxJ hyJ h1
          omega
        · have h1 : x.1.val < y.1.val := by omega
          have h2 : y.2.val < x.2.val := hJ_dec x y hxJ hyJ h1
          have h3 : x.2.val < v := hJ_SW x hxJ hxu
          omega
  -- the centre is never a flag
  have hCV : ∀ z : Point n, isCentre u v z → ¬ isVFlag all_black u z := by
    rintro z ⟨h1, h2⟩ ⟨x, hxB, hxcol, hxV⟩
    have hz1 : z.1.val = u - 1 := by omega
    rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩ <;> omega
  have hCH : ∀ z : Point n, isCentre u v z → ¬ isHFlag all_black v z := by
    rintro z ⟨h1, h2⟩ ⟨x, hxB, hxrow, hxH⟩
    have hz2 : z.2.val = v - 1 := by omega
    rcases hxH with ⟨hxv, hxy⟩ | ⟨hxv, hxy⟩ <;> omega
  -- no candidate cell is black
  have hwhite : ∀ z : Point n, (isCentre u v z ∨ isVFlag all_black u z ∨ isHFlag all_black v z) → z ∉ all_black := by
    intro z hz hzB
    rcases hz with hc | hv | hh
    · have hzc : z = c := (hcentre_iff z).mp hc
      rw [hzc] at hzB
      exact hcentre ⟨u - 1, hu0⟩ ⟨v - 1, hv0⟩ (by rw [Fin.val_mk]; omega) (by rw [Fin.val_mk]; omega) hzB
    · obtain ⟨x, hxB, hxcol, hxV⟩ := hv
      have hne : z ≠ x := by
        rintro rfl
        rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩ <;> omega
      exact hne (hinj2 z hzB x hxB (by rw [hxcol]))
    · obtain ⟨x, hxB, hxrow, hxH⟩ := hh
      have hne : z ≠ x := by
        rintro rfl
        rcases hxH with ⟨hxv, hxy⟩ | ⟨hxv, hxy⟩ <;> omega
      exact hne (hinj z hzB x hxB (by rw [hxrow]))
  -- the candidate sets
  let BV : Finset (Point n) := all_black.filter (fun x => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)
  let BH : Finset (Point n) := all_black.filter (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)
  let VS : Finset (Point n) := Finset.univ.filter (fun z => isVFlag all_black u z)
  let HS : Finset (Point n) := Finset.univ.filter (fun z => isHFlag all_black v z)
  have hBVmem : ∀ x : Point n, x ∈ BV ↔ x ∈ all_black ∧ 1 ≤ x.1.val ∧ x.1.val ≤ n - 2 := by
    intro x; simp [BV]
  have hBHmem : ∀ x : Point n, x ∈ BH ↔ x ∈ all_black ∧ 1 ≤ x.2.val ∧ x.2.val ≤ n - 2 := by
    intro x; simp [BH]
  have hVSmem : ∀ z : Point n, z ∈ VS ↔ isVFlag all_black u z := by
    intro z; simp [VS]
  have hHSmem : ∀ z : Point n, z ∈ HS ↔ isHFlag all_black v z := by
    intro z; simp [HS]
  -- counting the rows strictly inside the board
  have hFin_card : (Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2)).card = n - 2 := by
    have hset : Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2)
        = Finset.univ.image (fun k : Fin (n - 2) => (⟨k.val + 1, by omega⟩ : Fin n)) := by
      ext r
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨⟨r.val - 1, by omega⟩, ?_⟩
        apply Fin.ext
        simp
        omega
      · rintro ⟨k, hk⟩
        rw [← hk]
        constructor <;> simp
    rw [hset, Finset.card_image_of_injective _ ?_]
    · simp
    · intro k1 k2 h
      apply Fin.ext
      have := congrArg Fin.val h
      simp at this
      omega
  -- |BV| = n - 2
  have hBVle : BV.card ≤ n - 2 := by
    have himg_card : (BV.image (fun x : Point n => x.1)).card = BV.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have hx' : x ∈ all_black := ((hBVmem x).mp (by simpa using hx)).1
      have hy' : y ∈ all_black := ((hBVmem y).mp (by simpa using hy)).1
      exact hinj x hx' y hy' (congrArg Fin.val hxy)
    have hsub : BV.image (fun x : Point n => x.1) ⊆
        Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2) := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ((hBVmem x).mp hx).2⟩
    calc BV.card = (BV.image (fun x : Point n => x.1)).card := himg_card.symm
      _ ≤ _ := Finset.card_le_card hsub
      _ = n - 2 := hFin_card
  have hBVge : n - 2 ≤ BV.card := by
    have hsplit : BV.card +
        (all_black.filter (fun x : Point n => ¬ (1 ≤ x.1.val ∧ x.1.val ≤ n - 2))).card = n := by
      have h := Finset.card_filter_add_card_filter_not (s := all_black)
        (p := fun x : Point n => 1 ≤ x.1.val ∧ x.1.val ≤ n - 2)
      rw [hcard] at h
      simpa [BV] using h
    have hN : (all_black.filter (fun x : Point n => ¬ (1 ≤ x.1.val ∧ x.1.val ≤ n - 2))).card ≤ 2 := by
      have h0 : (all_black.filter (fun x : Point n => x.1.val = 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact hinj a ha.1 b hb.1 (by rw [ha.2, hb.2])
      have hl : (all_black.filter (fun x : Point n => x.1.val = n - 1)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact hinj a ha.1 b hb.1 (by rw [ha.2, hb.2])
      have hunion : (all_black.filter (fun x : Point n => ¬ (1 ≤ x.1.val ∧ x.1.val ≤ n - 2)))
          = (all_black.filter (fun x : Point n => x.1.val = 0)) ∪
            (all_black.filter (fun x : Point n => x.1.val = n - 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hp⟩
          have hcases : x.1.val = 0 ∨ x.1.val = n - 1 := by omega
          rcases hcases with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> refine ⟨hx, ?_⟩ <;> omega
      rw [hunion]
      calc ((all_black.filter (fun x : Point n => x.1.val = 0)) ∪
              (all_black.filter (fun x : Point n => x.1.val = n - 1))).card
          ≤ (all_black.filter (fun x : Point n => x.1.val = 0)).card +
            (all_black.filter (fun x : Point n => x.1.val = n - 1)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by omega
    omega
  have hBV : BV.card = n - 2 := le_antisymm hBVle hBVge
  -- |BH| = n - 2 (the same with rows and columns exchanged)
  have hBHle : BH.card ≤ n - 2 := by
    have himg_card : (BH.image (fun x : Point n => x.2)).card = BH.card := by
      apply Finset.card_image_of_injOn
      intro x hx y hy hxy
      have hx' : x ∈ all_black := ((hBHmem x).mp (by simpa using hx)).1
      have hy' : y ∈ all_black := ((hBHmem y).mp (by simpa using hy)).1
      exact hinj2 x hx' y hy' (congrArg Fin.val hxy)
    have hsub : BH.image (fun x : Point n => x.2) ⊆
        Finset.univ.filter (fun r : Fin n => 1 ≤ r.val ∧ r.val ≤ n - 2) := by
      intro r hr
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hr
      rw [Finset.mem_filter]
      exact ⟨Finset.mem_univ _, ((hBHmem x).mp hx).2⟩
    calc BH.card = (BH.image (fun x : Point n => x.2)).card := himg_card.symm
      _ ≤ _ := Finset.card_le_card hsub
      _ = n - 2 := hFin_card
  have hBHge : n - 2 ≤ BH.card := by
    have hsplit : BH.card +
        (all_black.filter (fun x : Point n => ¬ (1 ≤ x.2.val ∧ x.2.val ≤ n - 2))).card = n := by
      have h := Finset.card_filter_add_card_filter_not (s := all_black)
        (p := fun x : Point n => 1 ≤ x.2.val ∧ x.2.val ≤ n - 2)
      rw [hcard] at h
      simpa [BH] using h
    have hN : (all_black.filter (fun x : Point n => ¬ (1 ≤ x.2.val ∧ x.2.val ≤ n - 2))).card ≤ 2 := by
      have h0 : (all_black.filter (fun x : Point n => x.2.val = 0)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact hinj2 a ha.1 b hb.1 (by rw [ha.2, hb.2])
      have hl : (all_black.filter (fun x : Point n => x.2.val = n - 1)).card ≤ 1 := by
        rw [Finset.card_le_one]
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact hinj2 a ha.1 b hb.1 (by rw [ha.2, hb.2])
      have hunion : (all_black.filter (fun x : Point n => ¬ (1 ≤ x.2.val ∧ x.2.val ≤ n - 2)))
          = (all_black.filter (fun x : Point n => x.2.val = 0)) ∪
            (all_black.filter (fun x : Point n => x.2.val = n - 1)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hp⟩
          have hcases : x.2.val = 0 ∨ x.2.val = n - 1 := by omega
          rcases hcases with h | h
          · exact Or.inl ⟨hx, h⟩
          · exact Or.inr ⟨hx, h⟩
        · rintro (⟨hx, h⟩ | ⟨hx, h⟩) <;> refine ⟨hx, ?_⟩ <;> omega
      rw [hunion]
      calc ((all_black.filter (fun x : Point n => x.2.val = 0)) ∪
              (all_black.filter (fun x : Point n => x.2.val = n - 1))).card
          ≤ (all_black.filter (fun x : Point n => x.2.val = 0)).card +
            (all_black.filter (fun x : Point n => x.2.val = n - 1)).card := Finset.card_union_le _ _
        _ ≤ 1 + 1 := by omega
    omega
  have hBH : BH.card = n - 2 := le_antisymm hBHle hBHge
  -- |VS| = |BV|
  have hVS : VS.card = n - 2 := by
    have hbij : BV.card = VS.card := by
      apply Finset.card_bij (fun (x : Point n) (hx : x ∈ BV) =>
        vflagOf u x ((hBVmem x).mp hx).2.1 ((hBVmem x).mp hx).2.2)
      · intro x hx
        rw [hVSmem]
        obtain ⟨hxB, hb1, hb2⟩ := (hBVmem x).mp hx
        refine ⟨x, hxB, ?_, ?_⟩
        · exact (vflagOf_snd u x hb1 hb2).symm
        · by_cases h : x.1.val < u
          · exact Or.inl ⟨h, vflagOf_lt_val u x hb1 hb2 h⟩
          · exact Or.inr ⟨by omega, vflagOf_ge_val u x hb1 hb2 h⟩
      · intro x hx y hy heq
        have h2 : x.2 = y.2 := by
          have h := congrArg Prod.snd heq
          simpa only [vflagOf_snd] using h
        exact hinj2 x ((hBVmem x).mp hx).1 y ((hBVmem y).mp hy).1 (by rw [h2])
      · intro z hz
        rw [hVSmem] at hz
        obtain ⟨x, hxB, hxcol, hxV⟩ := hz
        have hb1 : 1 ≤ x.1.val := by
          rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩ <;> omega
        have hb2 : x.1.val ≤ n - 2 := by
          rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩ <;> omega
        refine ⟨x, (hBVmem x).mpr ⟨hxB, hb1, hb2⟩, ?_⟩
        by_cases h : x.1.val < u
        · rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩
          · have h1 : (vflagOf u x hb1 hb2).1.val = z.1.val := by
              have := vflagOf_lt_val u x hb1 hb2 h
              omega
            have h2 : (vflagOf u x hb1 hb2).2 = z.2 := by
              rw [vflagOf_snd]
              exact hxcol
            exact Prod.ext (Fin.ext h1) h2
          · omega
        · rcases hxV with ⟨hxu, hxy⟩ | ⟨hxu, hxy⟩
          · omega
          · have h1 : (vflagOf u x hb1 hb2).1.val = z.1.val := by
              have := vflagOf_ge_val u x hb1 hb2 h
              omega
            have h2 : (vflagOf u x hb1 hb2).2 = z.2 := by
              rw [vflagOf_snd]
              exact hxcol
            exact Prod.ext (Fin.ext h1) h2
    rw [← hbij]
    exact hBV
  -- |HS| = |BH|
  have hHS : HS.card = n - 2 := by
    have hbij : BH.card = HS.card := by
      apply Finset.card_bij (fun (x : Point n) (hx : x ∈ BH) =>
        hflagOf v x ((hBHmem x).mp hx).2.1 ((hBHmem x).mp hx).2.2)
      · intro x hx
        rw [hHSmem]
        obtain ⟨hxB, hb1, hb2⟩ := (hBHmem x).mp hx
        refine ⟨x, hxB, ?_, ?_⟩
        · exact (hflagOf_fst v x hb1 hb2).symm
        · by_cases h : x.2.val < v
          · exact Or.inl ⟨h, hflagOf_lt_val v x hb1 hb2 h⟩
          · exact Or.inr ⟨by omega, hflagOf_ge_val v x hb1 hb2 h⟩
      · intro x hx y hy heq
        have h2 : x.1 = y.1 := by
          have h := congrArg Prod.fst heq
          simpa only [hflagOf_fst] using h
        exact hinj x ((hBHmem x).mp hx).1 y ((hBHmem y).mp hy).1 (by rw [h2])
      · intro z hz
        rw [hHSmem] at hz
        obtain ⟨x, hxB, hxrow, hxH⟩ := hz
        have hb1 : 1 ≤ x.2.val := by
          rcases hxH with ⟨hxv, hxy⟩ | ⟨hxv, hxy⟩ <;> omega
        have hb2 : x.2.val ≤ n - 2 := by
          rcases hxH with ⟨hxv, hxy⟩ | ⟨hxv, hxy⟩ <;> omega
        refine ⟨x, (hBHmem x).mpr ⟨hxB, hb1, hb2⟩, ?_⟩
        by_cases h : x.2.val < v
        · rcases hxH with ⟨hxv, hxy⟩ | ⟨hxv, hxy⟩
          · have h1 : (hflagOf v x hb1 hb2).2.val = z.2.val := by
              have := hflagOf_lt_val v x hb1 hb2 h
              omega
            have h2 : (hflagOf v x hb1 hb2).1 = z.1 := by
              rw [hflagOf_fst]
              exact hxrow
            exact Prod.ext h2 (Fin.ext h1)
          · omega
        · rcases hxH with ⟨hxv, hxy⟩ | ⟨hxv, hxy⟩
          · omega
          · have h1 : (hflagOf v x hb1 hb2).2.val = z.2.val := by
              have := hflagOf_ge_val v x hb1 hb2 h
              omega
            have h2 : (hflagOf v x hb1 hb2).1 = z.1 := by
              rw [hflagOf_fst]
              exact hxrow
            exact Prod.ext h2 (Fin.ext h1)
    rw [← hbij]
    exact hBH
  -- disjointness of the three pieces
  have hdisjCV : Disjoint ({c} : Finset (Point n)) VS := by
    rw [Finset.disjoint_left]
    intro z hz hzv
    have hzc : isCentre u v z := (hcentre_iff z).mpr (by simpa using hz)
    exact hCV z hzc ((hVSmem z).mp hzv)
  have hdisjCH : Disjoint ({c} : Finset (Point n)) HS := by
    rw [Finset.disjoint_left]
    intro z hz hzh
    have hzc : isCentre u v z := (hcentre_iff z).mpr (by simpa using hz)
    exact hCH z hzc ((hHSmem z).mp hzh)
  have hdisjVH : Disjoint VS HS := by
    rw [Finset.disjoint_left]
    intro z hzv hzh
    exact hVH z ((hVSmem z).mp hzv) ((hHSmem z).mp hzh)
  have hdisjU : Disjoint (({c} : Finset (Point n)) ∪ VS) HS := by
    rw [Finset.disjoint_union_left]
    exact ⟨hdisjCH, hdisjVH⟩
  -- the union is the whole candidate set
  have hseq : Finset.univ.filter (fun z : Point n => isCentre u v z ∨ isVFlag all_black u z ∨ isHFlag all_black v z)
      = (({c} : Finset (Point n)) ∪ VS) ∪ HS := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_singleton]
    constructor
    · rintro (hc | hv | hh)
      · exact Or.inl (Or.inl ((hcentre_iff z).mp hc))
      · exact Or.inl (Or.inr ((hVSmem z).mpr hv))
      · exact Or.inr ((hHSmem z).mpr hh)
    · rintro ((hc | hv) | hh)
      · exact Or.inl ((hcentre_iff z).mpr hc)
      · exact Or.inr (Or.inl ((hVSmem z).mp hv))
      · exact Or.inr (Or.inr ((hHSmem z).mp hh))
  -- the cardinality
  have hScard : (Finset.univ.filter (fun z : Point n =>
      isCentre u v z ∨ isVFlag all_black u z ∨ isHFlag all_black v z)).card = 2 * n - 3 := by
    rw [hseq, Finset.card_union_of_disjoint hdisjU, Finset.card_union_of_disjoint hdisjCV]
    rw [Finset.card_singleton, hVS, hHS]
    omega
  refine ⟨?_, hwhite⟩
  rw [hScard]
  omega
