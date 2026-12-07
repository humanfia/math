import Mathlib
import ChallengeDeps
import Submission.Obl.FoolingSlackOne__rigid_step_L4
import Submission.Obl.TightSep__reflect_both_hi
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/-!
# `Submission.FoolingSlackOne.rigid_step_D4`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackOne__rigid_step_D4`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackOne__rigid_step_D4/`
belong to this obligation.

The proof is the column reflection `rho (r, c) = (r, rev c)`.  Reflection is an involution of
the board: it keeps rows, reverses columns, preserves the board hypotheses, and exchanges
increasing with decreasing chains.  Hence the `D = 4` hypothesis for a board `B` becomes the
`L = 4` hypothesis for the reflected board `B.image rho`, and the frozen theorem of the reused
obligation `o094 FoolingSlackOne.rigid_step_L4` gives a separated white set of `B.image rho`
which reflects back to one of `B`, with the same cardinality.
-/

namespace Submission.Obl.FoolingSlackOne__rigid_step_D4

open Imo2025P6
open Submission.Obl.reflect_config
open Submission.Obl.TightSep__reflect_both_hi

variable {n : ℕ} [NeZero n]

/-- A cell of `B` is a cell of the reflected board. -/
lemma mem_image_reflect (B : Finset (Point n)) {p : Point n} (hp : p ∈ B) :
    reflectPoint p ∈ B.image reflectPoint :=
  Finset.mem_image.mpr ⟨p, hp, rfl⟩

/-- A decreasing chain of `B` reflects to an increasing chain of the reflected board. -/
lemma incChain_image_of_decChain {B : Finset (Point n)} {D : ℕ} {row2 col2 : Fin D → Fin n}
    (hmem : ∀ j, (row2 j, col2 j) ∈ B)
    (hrow : ∀ i j : Fin D, i < j → row2 i < row2 j)
    (hcol : ∀ i j : Fin D, i < j → col2 j < col2 i) :
    (∀ j, (row2 j, Fin.rev (col2 j)) ∈ B.image reflectPoint) ∧
      (∀ i j : Fin D, i < j → row2 i < row2 j) ∧
      (∀ i j : Fin D, i < j → Fin.rev (col2 i) < Fin.rev (col2 j)) := by
  refine ⟨fun j => mem_image_reflect B (hmem j), hrow, fun i j hij => ?_⟩
  exact Fin.rev_lt_rev.mpr (hcol i j hij)

/-- An increasing chain of `B` reflects to a decreasing chain of the reflected board. -/
lemma decChain_image_of_incChain {B : Finset (Point n)} {L : ℕ} {row col : Fin L → Fin n}
    (hmem : ∀ i, (row i, col i) ∈ B)
    (hrow : ∀ i j : Fin L, i < j → row i < row j)
    (hcol : ∀ i j : Fin L, i < j → col i < col j) :
    (∀ i, (row i, Fin.rev (col i)) ∈ B.image reflectPoint) ∧
      (∀ i j : Fin L, i < j → row i < row j) ∧
      (∀ i j : Fin L, i < j → Fin.rev (col j) < Fin.rev (col i)) := by
  refine ⟨fun i => mem_image_reflect B (hmem i), hrow, fun i j hij => ?_⟩
  exact Fin.rev_lt_rev.mpr (hcol i j hij)

/-- An increasing chain of the reflected board reflects back to a decreasing chain of `B`. -/
lemma decChain_of_incChain_image {B : Finset (Point n)} {K : ℕ} {row' col' : Fin K → Fin n}
    (hmem : ∀ i, (row' i, col' i) ∈ B.image reflectPoint)
    (hrow : ∀ i j : Fin K, i < j → row' i < row' j)
    (hcol : ∀ i j : Fin K, i < j → col' i < col' j) :
    (∀ i, (row' i, Fin.rev (col' i)) ∈ B) ∧
      (∀ i j : Fin K, i < j → row' i < row' j) ∧
      (∀ i j : Fin K, i < j → Fin.rev (col' j) < Fin.rev (col' i)) := by
  refine ⟨fun i => ?_, hrow, fun i j hij => ?_⟩
  · exact (mem_image_reflectPoint (B := B) (p := (row' i, col' i))).mp (hmem i)
  · exact Fin.rev_lt_rev.mpr (hcol i j hij)

/-- A decreasing chain of the reflected board reflects back to an increasing chain of `B`. -/
lemma incChain_of_decChain_image {B : Finset (Point n)} {K : ℕ} {row' col' : Fin K → Fin n}
    (hmem : ∀ i, (row' i, col' i) ∈ B.image reflectPoint)
    (hrow : ∀ i j : Fin K, i < j → row' i < row' j)
    (hcol : ∀ i j : Fin K, i < j → col' j < col' i) :
    (∀ i, (row' i, Fin.rev (col' i)) ∈ B) ∧
      (∀ i j : Fin K, i < j → row' i < row' j) ∧
      (∀ i j : Fin K, i < j → Fin.rev (col' i) < Fin.rev (col' j)) := by
  refine ⟨fun i => ?_, hrow, fun i j hij => ?_⟩
  · exact (mem_image_reflectPoint (B := B) (p := (row' i, col' i))).mp (hmem i)
  · exact Fin.rev_lt_rev.mpr (hcol i j hij)

/-- The first coordinate of a reflected point. -/
@[simp] lemma fst_reflectPoint (p : Point n) : (reflectPoint p).1 = p.1 := rfl

/-- The second coordinate (as a natural number) of a reflected point is reversed. -/
@[simp] lemma snd_val_reflectPoint (p : Point n) :
    (reflectPoint p).2.val = n - (p.2.val + 1) := by
  simp [reflectPoint, Fin.val_rev]

end Submission.Obl.FoolingSlackOne__rigid_step_D4

open Imo2025P6
open Submission.Obl.reflect_config
open Submission.Obl.TightSep__reflect_both_hi
open Submission.Obl.FoolingSlackOne__rigid_step_D4

theorem Submission.FoolingSlackOne.rigid_step_D4 : ∀ (n : ℕ), 9 ≤ n → (∀ (m : ℕ), 2 ≤ m → m < n → ∀ (all_black : Finset (Imo2025P6.Point m)), all_black.card = m → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin m) (row2 col2 : Fin D → Fin m), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin m), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin m), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = m → (∀ x : Imo2025P6.Point m, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point m, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin m) (col' : Fin L → Fin m), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin m) (col' : Fin D → Fin m), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → ∃ S : Finset (Imo2025P6.Point m), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = m - 1 + L + D - 2) → ∀ (all_black : Finset (Imo2025P6.Point n)), all_black.card = n → (∀ p ∈ all_black, ∀ q ∈ all_black, p.1.val = q.1.val → p = q) → (∀ p ∈ all_black, ∀ q ∈ all_black, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ) (row col : Fin L → Fin n) (row2 col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ all_black) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ all_black) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (L' : ℕ) (row' col' : Fin L' → Fin n), (∀ i : Fin L', (row' i, col' i) ∈ all_black) → (∀ i j : Fin L', i < j → row' i < row' j) → (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ L) → (∀ (D' : ℕ) (row' col' : Fin D' → Fin n), (∀ i : Fin D', (row' i, col' i) ∈ all_black) → (∀ i j : Fin D', i < j → row' i < row' j) → (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ D) → L + D = n → (∀ x : Imo2025P6.Point n, x ∈ all_black → (∃ i : Fin L, (row i, col i) = x) ∨ (∃ i : Fin D, (row2 i, col2 i) = x)) → (∀ x : Imo2025P6.Point n, x ∈ all_black → ¬ ((∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n), (∀ i : Fin L, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin L, i < j → row' i < row' j) ∧ (∀ i j : Fin L, i < j → col' i < col' j) ∧ (∀ i : Fin L, (row' i, col' i) ≠ x)) ∧ (∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n), (∀ i : Fin D, (row' i, col' i) ∈ all_black) ∧ (∀ i j : Fin D, i < j → row' i < row' j) ∧ (∀ i j : Fin D, i < j → col' j < col' i) ∧ (∀ i : Fin D, (row' i, col' i) ≠ x)))) → (D = 4) → ∃ S : Finset (Imo2025P6.Point n), (∀ z ∈ S, z ∉ all_black) ∧ (∀ z ∈ S, ∀ z' ∈ S, z ≠ z' → ∃ b ∈ all_black, min z.1.val z'.1.val ≤ b.1.val ∧ b.1.val ≤ max z.1.val z'.1.val ∧ min z.2.val z'.2.val ≤ b.2.val ∧ b.2.val ≤ max z.2.val z'.2.val) ∧ S.card = n - 1 + L + D - 2 := by
  intro n hn IH B hBcard hBrow hBcol L D row col row2 col2
    hmemI hrowI hcolI hmemJ hrowJ hcolJ hmaxL hmaxD hLD hcover hess hD4
  haveI : NeZero n := ⟨by omega⟩
  classical
  -- ## The reflected chains: `J` becomes an increasing chain, `I` a decreasing one
  obtain ⟨hmemA, hrowA, hcolA⟩ := incChain_image_of_decChain (B := B) hmemJ hrowJ hcolJ
  obtain ⟨hmemB, hrowB, hcolB⟩ := decChain_image_of_incChain (B := B) hmemI hrowI hcolI
  -- ## The reflected board is again a permutation matrix
  have hB'card : (B.image reflectPoint).card = n := card_image_reflectPoint hBcard
  have hB'row := row_injective_image (B := B) hBrow
  have hB'col := col_injective_image (B := B) hBcol
  -- ## Maximality of the chains of the reflected board
  have hmaxL' : ∀ (L' : ℕ) (row' col' : Fin L' → Fin n),
      (∀ i, (row' i, col' i) ∈ B.image reflectPoint) →
      (∀ i j : Fin L', i < j → row' i < row' j) →
      (∀ i j : Fin L', i < j → col' i < col' j) → L' ≤ D :=
    le_of_incChain_image (B := B) (D := D) hmaxD
  have hmaxD' : ∀ (D' : ℕ) (row' col' : Fin D' → Fin n),
      (∀ i, (row' i, col' i) ∈ B.image reflectPoint) →
      (∀ i j : Fin D', i < j → row' i < row' j) →
      (∀ i j : Fin D', i < j → col' j < col' i) → D' ≤ L :=
    le_of_decChain_image (B := B) (L := L) hmaxL
  have hLD' : D + L = n := by omega
  -- ## The cover of the reflected board
  have hcover' : ∀ x ∈ B.image reflectPoint,
      (∃ j : Fin D, (row2 j, Fin.rev (col2 j)) = x) ∨
        (∃ i : Fin L, (row i, Fin.rev (col i)) = x) := by
    intro x hx
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hx
    rcases hcover y hyB with ⟨i, hi⟩ | ⟨j, hj⟩
    · right
      exact ⟨i, by rw [← hi]; rfl⟩
    · left
      exact ⟨j, by rw [← hj]; rfl⟩
  -- ## Essentiality of the reflected board
  have hess' : ∀ x ∈ B.image reflectPoint,
      ¬ ((∃ (row' : Fin D → Fin n) (col' : Fin D → Fin n),
            (∀ i : Fin D, (row' i, col' i) ∈ B.image reflectPoint) ∧
            (∀ i j : Fin D, i < j → row' i < row' j) ∧
            (∀ i j : Fin D, i < j → col' i < col' j) ∧
            (∀ i : Fin D, (row' i, col' i) ≠ x)) ∧
          (∃ (row' : Fin L → Fin n) (col' : Fin L → Fin n),
            (∀ i : Fin L, (row' i, col' i) ∈ B.image reflectPoint) ∧
            (∀ i j : Fin L, i < j → row' i < row' j) ∧
            (∀ i j : Fin L, i < j → col' j < col' i) ∧
            (∀ i : Fin L, (row' i, col' i) ≠ x))) := by
    intro x hx hconj
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hu, hv⟩ := hconj
    obtain ⟨ru, cu, hmu, hru, hcu, hneu⟩ := hu
    obtain ⟨rv, cv, hmv, hrv, hcv, hnev⟩ := hv
    obtain ⟨hmuB, hru', hcu'⟩ := decChain_of_incChain_image (B := B) hmu hru hcu
    obtain ⟨hmvB, hrv', hcv'⟩ := incChain_of_decChain_image (B := B) hmv hrv hcv
    apply hess y hyB
    refine ⟨⟨rv, fun i => Fin.rev (cv i), hmvB, hrv', hcv', ?_⟩,
      ⟨ru, fun i => Fin.rev (cu i), hmuB, hru', hcu', ?_⟩⟩
    · intro i h
      refine hnev i ?_
      have h2 := congrArg reflectPoint h
      simpa [reflectPoint, Fin.rev_involutive] using h2
    · intro i h
      refine hneu i ?_
      have h2 := congrArg reflectPoint h
      simpa [reflectPoint, Fin.rev_involutive] using h2
  -- ## The reused `L = 4` theorem on the reflected board
  have ho94 := Submission.FoolingSlackOne.rigid_step_L4 n hn IH
    (B.image reflectPoint) hB'card hB'row hB'col
    D L (fun j => row2 j) (fun j => Fin.rev (col2 j))
      (fun i => row i) (fun i => Fin.rev (col i))
    hmemA hrowA hcolA hmemB hrowB hcolB hmaxL' hmaxD' hLD' hcover' hess' hD4
  obtain ⟨S', hS'white, hS'sep, hS'card⟩ := ho94
  -- ## Reflect the separated set back
  refine ⟨S'.image reflectPoint, ?_, ?_, ?_⟩
  · intro z hz hzB
    obtain ⟨w, hwS', rfl⟩ := Finset.mem_image.mp hz
    exact hS'white w hwS' ((mem_image_reflectPoint (B := B) (p := w)).mpr hzB)
  · intro z hz z' hz' hne
    obtain ⟨w, hwS', rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨w', hw'S', rfl⟩ := Finset.mem_image.mp hz'
    have hww' : w ≠ w' := by
      intro h
      exact hne (by rw [h])
    obtain ⟨b', hb'B', hb'1, hb'2, hb'3, hb'4⟩ := hS'sep w hwS' w' hw'S' hww'
    obtain ⟨b, hbB, hbEq⟩ := Finset.mem_image.mp hb'B'
    have hb1 : min w.1.val w'.1.val ≤ b.1.val := by
      have h := hb'1
      rw [← hbEq] at h
      simpa using h
    have hb2 : b.1.val ≤ max w.1.val w'.1.val := by
      have h := hb'2
      rw [← hbEq] at h
      simpa using h
    have hb3 : min w.2.val w'.2.val ≤ n - (b.2.val + 1) := by
      have h := hb'3
      rw [← hbEq] at h
      simpa [reflectPoint, Fin.val_rev] using h
    have hb4 : n - (b.2.val + 1) ≤ max w.2.val w'.2.val := by
      have h := hb'4
      rw [← hbEq] at h
      simpa [reflectPoint, Fin.val_rev] using h
    have hw : w.2.val < n := w.2.isLt
    have hw' : w'.2.val < n := w'.2.isLt
    have hb : b.2.val < n := b.2.isLt
    refine ⟨b, hbB, hb1, hb2, ?_, ?_⟩
    · simp only [snd_val_reflectPoint]
      omega
    · simp only [snd_val_reflectPoint]
      omega
  · rw [Finset.card_image_of_injective _ (reflectPoint_injective (n := n))]
    omega
