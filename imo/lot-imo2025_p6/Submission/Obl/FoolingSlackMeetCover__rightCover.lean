import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackMeet__coverBelow
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000

/-!
# `Submission.FoolingSlackMeetCover.rightCover`

The right-side cover above the cross row.  Reflect the board in the horizontal midline
`(r, c) ↦ (n - 1 - r, c)`.  Then rows above `rstar` become rows below `Fin.rev rstar`,
right cross flags `(i, σ (i+1))` become lower high-side cross flags `(i', σ' (i'-1))`, right
own flags `(j, σ j + 1)` become lower high-side own flags `(j', σ' j' + 1)`, and separation of
two flags is preserved.  The high side of `Submission.FoolingSlackMeet.coverBelow` (o126, in
lib) gives the required set there; reflecting it back gives `W`.
-/

namespace Submission.Obl.FoolingSlackMeetCover__rightCover

open Imo2025P6

variable {n : ℕ} [NeZero n]

/-! ## Reflection of rows -/

/-- Reflect a point in the horizontal midline: `(r, c) ↦ (Fin.rev r, c)`. -/
def reflRow (p : Point n) : Point n := (Fin.rev p.1, p.2)

@[simp] lemma reflRow_fst (p : Point n) : (reflRow p).1 = Fin.rev p.1 := rfl
@[simp] lemma reflRow_snd (p : Point n) : (reflRow p).2 = p.2 := rfl

lemma reflRow_involutive : Function.Involutive (reflRow (n := n)) := by
  intro p
  obtain ⟨r, c⟩ := p
  simp [reflRow]

lemma reflRow_injective : Function.Injective (reflRow (n := n)) :=
  reflRow_involutive.injective

lemma mem_reflRow_image {B : Finset (Point n)} {p : Point n} :
    p ∈ B.image reflRow ↔ reflRow p ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, hqp⟩
    rwa [← hqp, reflRow_involutive]
  · intro h
    exact ⟨reflRow p, h, reflRow_involutive p⟩

/-- The row-reflected permutation `r ↦ σ (Fin.rev r)`. -/
def reflSigma (σ : Fin n → Fin n) : Fin n → Fin n := fun r => σ (Fin.rev r)

@[simp] lemma reflSigma_apply (σ : Fin n → Fin n) (r : Fin n) :
    reflSigma σ r = σ (Fin.rev r) := rfl

lemma reflSigma_rev (σ : Fin n → Fin n) (r : Fin n) :
    reflSigma σ (Fin.rev r) = σ r := by
  simp [reflSigma]

lemma reflSigma_injective {σ : Fin n → Fin n} (hσ : Function.Injective σ) :
    Function.Injective (reflSigma σ) := by
  intro a b h
  simp only [reflSigma] at h
  exact Fin.rev_injective (hσ h)

/-! ## Order and successor arithmetic under `Fin.rev` -/

lemma rev_val_lt_rev_val {a b : Fin n} :
    (Fin.rev a).val < (Fin.rev b).val ↔ b.val < a.val := by
  rw [← Fin.lt_def, Fin.rev_lt_rev, Fin.lt_def]

lemma rev_val_le_rev_val {a b : Fin n} :
    (Fin.rev a).val ≤ (Fin.rev b).val ↔ b.val ≤ a.val := by
  rw [← Fin.le_def, Fin.rev_le_rev, Fin.le_def]

lemma rev_val_succ {a b : Fin n} (h : b.val = a.val + 1) :
    (Fin.rev a).val = (Fin.rev b).val + 1 := by
  have ha := a.isLt
  have hb := b.isLt
  rw [Fin.val_rev, Fin.val_rev]
  omega

/-! ## Rows of the two chains above `rstar` -/

/-- An increasing-chain row strictly above `rstar` has its black cell left of `cstar`. -/
lemma chainInc_above_lt {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {B : Finset (Point n)} (hgraph : ∀ (r c : Fin n), (r, c) ∈ B ↔ c = σ r)
    {L : ℕ} {row col : Fin L → Fin n}
    (hmem : ∀ i : Fin L, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j)
    (hx : ∃ i : Fin L, row i = rstar) (hcs : cstar = σ rstar)
    {i : Fin L} (hi : (row i).val < rstar.val) :
    (σ (row i)).val < cstar.val := by
  obtain ⟨i0, hi0⟩ := hx
  have hcol0 : col i0 = cstar := by
    have h1 : col i0 = σ (row i0) := (hgraph _ _).mp (hmem i0)
    rw [hi0, ← hcs] at h1
    exact h1
  have hii0 : i < i0 := by
    by_contra h
    have hle : i0 ≤ i := not_lt.mp h
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h1 : rstar < row i := by
        rw [← hi0]
        exact hrow i0 i hlt
      rw [Fin.lt_def] at h1
      omega
    · have h1 : row i = rstar := by
        rw [heq] at hi0
        exact hi0
      rw [h1] at hi
      exact absurd hi (lt_irrefl _)
  have h1 : col i < col i0 := hcol i i0 hii0
  rw [hcol0] at h1
  have h2 : col i = σ (row i) := (hgraph _ _).mp (hmem i)
  rwa [h2] at h1

/-- A decreasing-chain row strictly above `rstar` has its black cell right of `cstar`. -/
lemma chainDec_above_gt {σ : Fin n → Fin n} {rstar cstar : Fin n}
    {B : Finset (Point n)} (hgraph : ∀ (r c : Fin n), (r, c) ∈ B ↔ c = σ r)
    {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hmem : ∀ j : Fin D, (row2 j, col2 j) ∈ B)
    (hrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol : ∀ i j : Fin D, i < j → col2 j < col2 i)
    (hx : ∃ j : Fin D, row2 j = rstar) (hcs : cstar = σ rstar)
    {j : Fin D} (hj : (row2 j).val < rstar.val) :
    cstar.val < (σ (row2 j)).val := by
  obtain ⟨j0, hj0⟩ := hx
  have hcol0 : col2 j0 = cstar := by
    have h1 : col2 j0 = σ (row2 j0) := (hgraph _ _).mp (hmem j0)
    rw [hj0, ← hcs] at h1
    exact h1
  have hjj0 : j < j0 := by
    by_contra h
    have hle : j0 ≤ j := not_lt.mp h
    rcases lt_or_eq_of_le hle with hlt | heq
    · have h1 : rstar < row2 j := by
        rw [← hj0]
        exact hrow j0 j hlt
      rw [Fin.lt_def] at h1
      omega
    · have h1 : row2 j = rstar := by
        rw [heq] at hj0
        exact hj0
      rw [h1] at hj
      exact absurd hj (lt_irrefl _)
  have h1 : col2 j0 < col2 j := hcol j j0 hjj0
  rw [hcol0] at h1
  have h2 : col2 j = σ (row2 j) := (hgraph _ _).mp (hmem j)
  rwa [h2] at h1

end Submission.Obl.FoolingSlackMeetCover__rightCover

open Imo2025P6
open Submission.Obl.FoolingSlackMeetCover__rightCover
open Submission.Obl.FoolingSlackMeet__coverBelow

theorem Submission.FoolingSlackMeetCover.rightCover : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)) (σ : Fin n → Fin n) (rstar cstar : Fin n) (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ (r : Fin n) (c : Fin n), (r, c) ∈ B ↔ c = σ r) → Function.Injective σ → cstar = σ rstar → (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∃ i : Fin L, row i = rstar) → (∃ j : Fin D, row2 j = rstar) → ∃ W : Finset (Imo2025P6.Point n), W.card + (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val))).card + (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val ∧ cstar.val < (σ (row i)).val)).card + (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val ∧ cstar.val < (σ (row2 j)).val)).card ≤ (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ cstar.val < (σ r).val)).card ∧ (∀ z : Imo2025P6.Point n, z ∈ W → (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ cstar.val < (σ s).val) ∨ (z.1.val < rstar.val ∧ (σ z.1).val + 1 = z.2.val ∧ cstar.val < (σ z.1).val))) ∧ (∀ z : Imo2025P6.Point n, (z.1.val < rstar.val ∧ (∃ s : Fin n, s.val = z.1.val + 1 ∧ z.2 = σ s ∧ cstar.val < (σ s).val)) → ∀ z' : Imo2025P6.Point n, (z'.1.val < rstar.val ∧ (σ z'.1).val + 1 = z'.2.val ∧ cstar.val < (σ z'.1).val) → z ≠ z' → z'.1.val ≤ z.1.val → ¬ (∃ b : Imo2025P6.Point n, b ∈ B ∧ min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) → z ∈ W ∨ z' ∈ W) := by
  intro n inst h2 B σ rstar cstar L D row col row2 col2 hgraph hσ hc hmem hrowI hcolI hmem2 hrow2 hcol2 hxI hxJ
  classical
  -- ## The reflected configuration
  set σ' : Fin n → Fin n := reflSigma σ with hσ'def
  set rstar' : Fin n := Fin.rev rstar with hrstar'def
  have hσ'apply : ∀ r : Fin n, σ' r = σ (Fin.rev r) := by
    intro r
    rw [hσ'def]
    rfl
  have hσ'rev : ∀ r : Fin n, σ' (Fin.rev r) = σ r := by
    intro r
    rw [hσ'def]
    exact reflSigma_rev σ r
  have hrstar'val : rstar'.val = n - (rstar.val + 1) := by
    rw [hrstar'def, Fin.val_rev]
  have hc' : cstar = σ' rstar' := by
    rw [hσ'apply, hrstar'def, Fin.rev_rev]
    exact hc
  have hσ'inj : Function.Injective σ' := by
    rw [hσ'def]
    exact reflSigma_injective hσ
  set B' : Finset (Point n) := B.image reflRow with hB'def
  have hB' : ∀ r : Fin n, (r, σ' r) ∈ B' := by
    intro r
    rw [hB'def]
    apply mem_reflRow_image.mpr
    have h1 : reflRow (r, σ' r) = (Fin.rev r, σ (Fin.rev r)) :=
      Prod.ext rfl (hσ'apply r)
    rw [h1]
    exact (hgraph _ _).mpr rfl
  -- ## The reflected decreasing chain above `rstar`
  set A : Finset (Fin n) :=
    (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).image
      (fun j => Fin.rev (row2 j)) with hAdef
  have hrow2_inj : Function.Injective row2 := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact absurd hab (ne_of_lt (hrow2 a b hlt))
    · exact absurd hab.symm (ne_of_lt (hrow2 b a hlt))
  have hAsub : A ⊆ highRows σ' rstar' cstar := by
    intro a ha
    rw [hAdef] at ha
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    rw [Finset.mem_filter] at hj
    obtain ⟨-, hjlt⟩ := hj
    rw [mem_highRows]
    constructor
    · -- `rstar'` is below the reflected chain row
      show (Fin.rev rstar).val < (Fin.rev (row2 j)).val
      exact rev_val_lt_rev_val.mpr hjlt
    · -- its black cell is right of `cstar`
      have h := chainDec_above_gt hgraph hmem2 hrow2 hcol2 hxJ hc hjlt
      rw [hσ'rev]
      exact h
  have hanti : ∀ a ∈ A, ∀ b ∈ A, a < b → (σ' a).val < (σ' b).val := by
    intro a ha b hb hab
    rw [hAdef] at ha hb
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hb
    rw [Finset.mem_filter] at hj hk
    -- `a < b` means the chain rows are in decreasing order
    have hrev : row2 k < row2 j := Fin.rev_lt_rev.mp hab
    have hkj : k < j := by
      by_contra h
      have hle : j ≤ k := not_lt.mp h
      have hle' : (row2 j).val ≤ (row2 k).val := by
        rcases lt_or_eq_of_le hle with hlt | heq
        · exact le_of_lt (hrow2 j k hlt)
        · rw [heq]
      rw [Fin.lt_def] at hrev
      omega
    have h1 : (σ (row2 j)).val < (σ (row2 k)).val := by
      have h2 : col2 j = σ (row2 j) := (hgraph _ _).mp (hmem2 j)
      have h3 : col2 k = σ (row2 k) := (hgraph _ _).mp (hmem2 k)
      rw [← h2, ← h3]
      exact hcol2 k j hkj
    rw [hσ'rev, hσ'rev]
    exact h1
  -- ## The high-side cover of the reflected board
  set W' : Finset (Point n) := highW σ' rstar' cstar A with hW'def
  -- every cell of `highW` is a strong high-side cross or own flag
  have hflagW' : ∀ z ∈ W',
      (rstar'.val < z.1.val ∧ ∃ s : Fin n, s.val + 1 = z.1.val ∧ z.2 = σ' s ∧
        cstar.val < (σ' s).val) ∨
      (rstar'.val < z.1.val ∧ (σ' z.1).val + 1 = z.2.val ∧ cstar.val < (σ' z.1).val) := by
    intro z hz
    have hzW := mem_highW.mp hz
    rcases hzW.1 with hL | hR
    · obtain ⟨a, haL, haval, hza⟩ := mem_highLeftCells.mp hL
      have haR : a ∈ highRows σ' rstar' cstar := (mem_highLeft.mp haL).1
      obtain ⟨ha1, ha2⟩ := mem_highRows.mp haR
      left
      refine ⟨?_, a, ?_, ?_, ?_⟩
      · rw [hza, succCell_of_lt haval, finSucc_val]
        omega
      · rw [hza, succCell_of_lt haval, finSucc_val]
      · rw [hza, succCell_of_lt haval]
      · exact ha2
    · obtain ⟨r, hrU, hrpos, hzr⟩ := mem_highRightCells.mp hR
      have hrR : r ∈ highRows σ' rstar' cstar := (mem_highUp.mp hrU).1
      obtain ⟨hr1, hr2⟩ := mem_highRows.mp hrR
      right
      refine ⟨?_, ?_, ?_⟩
      · rw [hzr, succColCell_of_lt hrpos]
        exact hr1
      · rw [hzr, succColCell_of_lt hrpos]
        exact (finSucc_val (σ' r) hrpos).symm
      · rw [hzr, succColCell_of_lt hrpos]
        exact hr2
  refine ⟨W'.image reflRow, ?_, ?_, ?_⟩
  · -- ## Cardinality
    set dR : ℕ := (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val))).card with hdRdef
    set aR : ℕ := (Finset.univ.filter (fun i : Fin L => (row i).val < rstar.val ∧ cstar.val < (σ (row i)).val)).card with haRdef
    set bR : ℕ := (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val ∧ cstar.val < (σ (row2 j)).val)).card with hbRdef
    set nR : ℕ := (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ cstar.val < (σ r).val)).card with hnRdef
    change (W'.image reflRow).card + dR + aR + bR ≤ nR
    have hWcard : (W'.image reflRow).card = W'.card :=
      Finset.card_image_of_injective _ reflRow_injective
    -- the frozen `dR` filter is the reflected `dHigh` filter
    have hdRset : (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ (∃ s : Fin n, s.val = r.val + 1 ∧ (σ r).val + 1 = (σ s).val ∧ cstar.val < (σ r).val)))
        = (dHigh σ' rstar' cstar).image Fin.rev := by
      ext r
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, s, hs, hval, hcs⟩
        refine ⟨Fin.rev r, ?_, Fin.rev_rev r⟩
        rw [mem_dHigh]
        refine ⟨?_, ?_, Fin.rev s, ?_, ?_⟩
        · show (Fin.rev rstar).val < (Fin.rev r).val
          exact rev_val_lt_rev_val.mpr hlt
        · rw [hσ'rev r]
          exact hcs
        · exact (rev_val_succ hs).symm
        · rw [hσ'rev r, hσ'rev s]
          exact hval
      · rintro ⟨q, hq, hqr⟩
        rw [mem_dHigh] at hq
        obtain ⟨h1, h2, s, hs, hval⟩ := hq
        rw [← hqr]
        refine ⟨?_, Fin.rev s, ?_, ?_, ?_⟩
        · show (Fin.rev q).val < rstar.val
          have h := rev_val_lt_rev_val (a := q) (b := rstar') |>.mpr h1
          simpa [hrstar'def, Fin.rev_rev] using h
        · exact rev_val_succ hs.symm
        · rw [← hσ'apply q, ← hσ'apply s]
          exact hval
        · rw [← hσ'apply q]
          exact h2
    have hdR : dR = (dHigh σ' rstar' cstar).card := by
      rw [hdRdef, hdRset]
      exact Finset.card_image_of_injective _ Fin.rev_injective
    -- the frozen `nR` filter is the reflected `highRows`
    have hnRset : (Finset.univ.filter (fun r : Fin n => r.val < rstar.val ∧ cstar.val < (σ r).val))
        = (highRows σ' rstar' cstar).image Fin.rev := by
      ext r
      rw [Finset.mem_filter, Finset.mem_image]
      simp only [Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hgt⟩
        refine ⟨Fin.rev r, ?_, Fin.rev_rev r⟩
        rw [mem_highRows]
        refine ⟨?_, ?_⟩
        · show (Fin.rev rstar).val < (Fin.rev r).val
          exact rev_val_lt_rev_val.mpr hlt
        · rw [hσ'rev r]
          exact hgt
      · rintro ⟨q, hq, hqr⟩
        rw [mem_highRows] at hq
        obtain ⟨h1, h2⟩ := hq
        rw [← hqr]
        refine ⟨?_, ?_⟩
        · show (Fin.rev q).val < rstar.val
          have h := rev_val_lt_rev_val (a := q) (b := rstar') |>.mpr h1
          simpa [hrstar'def, Fin.rev_rev] using h
        · rw [← hσ'apply q]
          exact h2
    have hnR : nR = (highRows σ' rstar' cstar).card := by
      rw [hnRdef, hnRset]
      exact Finset.card_image_of_injective _ Fin.rev_injective
    -- the frozen `bR` filter is the reflected chain set `A`
    have hAcard : A.card =
        (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)).card := by
      rw [hAdef]
      exact Finset.card_image_of_injOn (fun a _ b _ h => hrow2_inj (Fin.rev_injective h))
    have hbR : bR = A.card := by
      rw [hbRdef]
      have hfilter : (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val ∧ cstar.val < (σ (row2 j)).val))
          = (Finset.univ.filter (fun j : Fin D => (row2 j).val < rstar.val)) := by
        apply Finset.filter_congr
        intro j _
        constructor
        · rintro ⟨h, -⟩
          exact h
        · intro h
          exact ⟨h, chainDec_above_gt hgraph hmem2 hrow2 hcol2 hxJ hc h⟩
      rw [hfilter, ← hAcard]
    -- the frozen `aR` filter is empty
    have haR : aR = 0 := by
      rw [haRdef, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro i _ hi
      obtain ⟨hlt, hgt⟩ := hi
      obtain ⟨i0, hi0⟩ := hxI
      have hcol0 : col i0 = cstar := by
        have h1 : col i0 = σ (row i0) := (hgraph _ _).mp (hmem i0)
        rw [hi0, ← hc] at h1
        exact h1
      have hii0 : i < i0 := by
        by_contra h
        have hle : i0 ≤ i := not_lt.mp h
        rcases lt_or_eq_of_le hle with hlt' | heq
        · have h1 : rstar < row i := by
            rw [← hi0]
            exact hrowI i0 i hlt'
          rw [Fin.lt_def] at h1
          omega
        · have h1 : row i = rstar := by
            rw [heq] at hi0
            exact hi0
          rw [h1] at hlt
          omega
      have h1 : col i < col i0 := hcolI i i0 hii0
      rw [hcol0] at h1
      have h2 : col i = σ (row i) := (hgraph _ _).mp (hmem i)
      rw [h2] at h1
      omega
    have hAle : A.card ≤ (highRows σ' rstar' cstar).card := Finset.card_le_card hAsub
    have hcard' : W'.card + (dHigh σ' rstar' cstar).card ≤
        (highRows σ' rstar' cstar).card - A.card :=
      highW_card_le (σ := σ') (rstar := rstar') (cstar := cstar) (A := A)
        hAsub hanti hσ'inj hc'
    omega
  · -- ## Flags
    intro z hz
    obtain ⟨z0, hz0, rfl⟩ := Finset.mem_image.mp hz
    rcases hflagW' z0 hz0 with ⟨hgt, s, hs, hcol, hcs⟩ | ⟨hgt, hown, hcs⟩
    · -- a reflected cross flag
      left
      have hrevs : σ (Fin.rev s) = σ' s := (hσ'apply s).symm
      refine ⟨?_, Fin.rev s, ?_, ?_, ?_⟩
      · -- its row is above `rstar`
        show (Fin.rev z0.1).val < rstar.val
        have h := rev_val_lt_rev_val (a := z0.1) (b := rstar') |>.mpr hgt
        simpa [hrstar'def, Fin.rev_rev] using h
      · -- it is the cross flag of `Fin.rev s`
        show (Fin.rev s).val = (Fin.rev z0.1).val + 1
        exact rev_val_succ hs.symm
      · -- its column
        simpa [reflRow, hσ'apply s] using hcol
      · -- its column is right of `cstar`
        simpa [hrevs] using hcs
    · -- a reflected own flag
      right
      have hcomm : σ (Fin.rev z0.1) = σ' z0.1 := (hσ'apply z0.1).symm
      refine ⟨?_, ?_, ?_⟩
      · show (Fin.rev z0.1).val < rstar.val
        have h := rev_val_lt_rev_val (a := z0.1) (b := rstar') |>.mpr hgt
        simpa [hrstar'def, Fin.rev_rev] using h
      · simpa [reflRow, hcomm] using hown
      · simpa [reflRow, hcomm] using hcs
  · -- ## Coverage
    intro z hz z' hz' hne hle hsep
    obtain ⟨hzrow, s, hs, hzs, hcs⟩ := hz
    obtain ⟨hz'row, hz'own, hz'cs⟩ := hz'
    set zR : Point n := reflRow z with hzRdef
    set z'R : Point n := reflRow z' with hz'Rdef
    have hrev_le : (reflRow z).1.val ≤ (reflRow z').1.val := by
      show (Fin.rev z.1).val ≤ (Fin.rev z'.1).val
      exact rev_val_le_rev_val.mpr hle
    have hzR1 : rstar'.val < zR.1.val := by
      show (Fin.rev rstar).val < (Fin.rev z.1).val
      exact rev_val_lt_rev_val.mpr hzrow
    have hzcross : ∃ s' : Fin n, s'.val + 1 = zR.1.val ∧ zR.2 = σ' s' := by
      refine ⟨Fin.rev s, ?_, ?_⟩
      · show (Fin.rev s).val + 1 = (Fin.rev z.1).val
        rw [rev_val_succ hs]
      · rw [hzRdef, reflRow_snd, hσ'rev s]
        exact hzs
    have hz'R1 : rstar'.val < z'R.1.val := by
      show (Fin.rev rstar).val < (Fin.rev z'.1).val
      exact rev_val_lt_rev_val.mpr hz'row
    have hz'ownR : (σ' z'R.1).val + 1 = z'R.2.val := by
      rw [hz'Rdef, reflRow_fst, reflRow_snd, hσ'rev z'.1]
      exact hz'own
    have hz'highR : cstar.val < (σ' z'R.1).val := by
      rw [hz'Rdef, reflRow_fst, hσ'rev z'.1]
      exact hz'cs
    have hneR : zR ≠ z'R := by
      intro h
      apply hne
      calc z = reflRow zR := (reflRow_involutive z).symm
        _ = reflRow z'R := by rw [h]
        _ = z' := reflRow_involutive z'
    have hleR : zR.1.val ≤ z'R.1.val := by
      rw [hzRdef, hz'Rdef]
      exact hrev_le
    have hsepR : ¬ (∃ b : Point n, b ∈ B' ∧
        min zR.1.val z'R.1.val ≤ b.1.val ∧ b.1.val ≤ max zR.1.val z'R.1.val ∧
        min zR.2.val z'R.2.val ≤ b.2.val ∧ b.2.val ≤ max zR.2.val z'R.2.val) := by
      rintro ⟨b, hb, hb1, hb2, hb3, hb4⟩
      have hbB : reflRow b ∈ B := mem_reflRow_image.mp hb
      have hrev_le' : n - (z.1.val + 1) ≤ n - (z'.1.val + 1) := by
        simpa [reflRow_fst, Fin.val_rev] using hrev_le
      have hminR : min zR.1.val z'R.1.val = n - (z.1.val + 1) := by
        rw [hzRdef, hz'Rdef]
        rw [reflRow_fst, reflRow_fst, Fin.val_rev, Fin.val_rev, Nat.min_eq_left hrev_le']
      have hmaxR : max zR.1.val z'R.1.val = n - (z'.1.val + 1) := by
        rw [hzRdef, hz'Rdef]
        rw [reflRow_fst, reflRow_fst, Fin.val_rev, Fin.val_rev, Nat.max_eq_right hrev_le']
      refine hsep ⟨reflRow b, hbB, ?_, ?_, ?_, ?_⟩
      · -- lower row bound: `z'.1 ≤ n - b - 1`, from the upper box bound on `b`
        have hmin : min z.1.val z'.1.val = z'.1.val := Nat.min_eq_right hle
        rw [hmin]
        rw [hmaxR] at hb2
        show z'.1.val ≤ (Fin.rev b.1).val
        rw [Fin.val_rev]
        have h1 := b.1.isLt
        have h2 := z'.1.isLt
        omega
      · -- upper row bound: `n - b - 1 ≤ z.1`, from the lower box bound on `b`
        have hmax : max z.1.val z'.1.val = z.1.val := Nat.max_eq_left hle
        rw [hmax]
        rw [hminR] at hb1
        show (Fin.rev b.1).val ≤ z.1.val
        rw [Fin.val_rev]
        have h1 := b.1.isLt
        have h2 := z.1.isLt
        omega
      · -- lower column bound
        simpa [hzRdef, hz'Rdef, reflRow_snd] using hb3
      · -- upper column bound
        simpa [hzRdef, hz'Rdef, reflRow_snd] using hb4
    rcases high_cover (σ := σ') (rstar := rstar') (cstar := cstar) (B := B') (A := A)
        hσ'inj hc' hB' hanti hzR1 hzcross hz'R1 hz'ownR hz'highR hneR hleR hsepR with h | h
    · exact Or.inl (Finset.mem_image.mpr ⟨zR, h, by rw [hzRdef]; exact reflRow_involutive z⟩)
    · exact Or.inr (Finset.mem_image.mpr ⟨z'R, h, by rw [hz'Rdef]; exact reflRow_involutive z'⟩)
