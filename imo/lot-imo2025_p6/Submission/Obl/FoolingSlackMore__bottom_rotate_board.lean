import Mathlib
import ChallengeDeps
set_option linter.unusedVariables false

/-!
# `Submission.FoolingSlackMore.bottom_rotate_board`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.FoolingSlackMore__bottom_rotate_board`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/FoolingSlackMore__bottom_rotate_board/`
belong to this obligation.
-/

namespace Submission.Obl.FoolingSlackMore__bottom_rotate_board

open Imo2025P6

variable {n : ℕ}

/-! ## The 180 degree rotation -/

/-- Rotate a point by 180 degrees: `(i, j) ↦ (Fin.rev i, Fin.rev j)`. -/
def rot (p : Point n) : Point n := (Fin.rev p.1, Fin.rev p.2)

@[simp] lemma rot_fst (p : Point n) : (rot p).1 = Fin.rev p.1 := rfl

@[simp] lemma rot_snd (p : Point n) : (rot p).2 = Fin.rev p.2 := rfl

@[simp] lemma rot_mk (i j : Fin n) : rot (i, j) = (Fin.rev i, Fin.rev j) := rfl

lemma rot_involutive : Function.Involutive (rot : Point n → Point n) := by
  intro p
  obtain ⟨i, j⟩ := p
  simp [rot]

lemma rot_injective : Function.Injective (rot : Point n → Point n) :=
  rot_involutive.injective

lemma mem_image_rot {B : Finset (Point n)} {p : Point n} :
    p ∈ B.image rot ↔ rot p ∈ B := by
  rw [Finset.mem_image]
  constructor
  · rintro ⟨q, hq, rfl⟩
    simpa [rot] using hq
  · intro h
    exact ⟨rot p, h, rot_involutive p⟩

/-! ## Rotation of chains -/

/-- The reindexed index map of a rotated chain. -/
def rotFun {m : ℕ} (f : Fin m → Fin n) : Fin m → Fin n := fun k => Fin.rev (f (Fin.rev k))

lemma rotFun_apply {m : ℕ} (f : Fin m → Fin n) (k : Fin m) :
    rotFun f k = Fin.rev (f (Fin.rev k)) := rfl

/-- At a reversed index the rotated chain reads the rotation of the value. -/
lemma rotFun_rev {m : ℕ} (f : Fin m → Fin n) (k : Fin m) :
    rotFun f (Fin.rev k) = Fin.rev (f k) := by
  simp [rotFun]

/-- The symmetric form of the rotation relation for boards. -/
lemma rot_rel_symm {X Y : Finset (Point n)}
    (h : ∀ (i j : Fin n), ((i, j) ∈ Y ↔ (Fin.rev i, Fin.rev j) ∈ X)) :
    ∀ (i j : Fin n), ((i, j) ∈ X ↔ (Fin.rev i, Fin.rev j) ∈ Y) := by
  intro i j
  simpa using (h (Fin.rev i) (Fin.rev j)).symm

/-- Rotation carries an increasing chain of `X` to an increasing chain of `Y`. -/
lemma rot_inc_chain {X Y : Finset (Point n)}
    (h : ∀ (i j : Fin n), ((i, j) ∈ Y ↔ (Fin.rev i, Fin.rev j) ∈ X))
    {m : ℕ} {row col : Fin m → Fin n}
    (hmem : ∀ k : Fin m, (row k, col k) ∈ X)
    (hrow : ∀ i j : Fin m, i < j → row i < row j)
    (hcol : ∀ i j : Fin m, i < j → col i < col j) :
    (∀ k : Fin m, (rotFun row k, rotFun col k) ∈ Y) ∧
      (∀ i j : Fin m, i < j → rotFun row i < rotFun row j) ∧
      (∀ i j : Fin m, i < j → rotFun col i < rotFun col j) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (h _ _).mpr (by simpa [rotFun] using hmem (Fin.rev k))
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hrow (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij))
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hcol (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij))

/-- Rotation carries a decreasing chain of `X` to a decreasing chain of `Y`. -/
lemma rot_dec_chain {X Y : Finset (Point n)}
    (h : ∀ (i j : Fin n), ((i, j) ∈ Y ↔ (Fin.rev i, Fin.rev j) ∈ X))
    {m : ℕ} {row col : Fin m → Fin n}
    (hmem : ∀ k : Fin m, (row k, col k) ∈ X)
    (hrow : ∀ i j : Fin m, i < j → row i < row j)
    (hcol : ∀ i j : Fin m, i < j → col j < col i) :
    (∀ k : Fin m, (rotFun row k, rotFun col k) ∈ Y) ∧
      (∀ i j : Fin m, i < j → rotFun row i < rotFun row j) ∧
      (∀ i j : Fin m, i < j → rotFun col j < rotFun col i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro k
    exact (h _ _).mpr (by simpa [rotFun] using hmem (Fin.rev k))
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hrow (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij))
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hcol (Fin.rev j) (Fin.rev i) (Fin.rev_lt_rev.mpr hij))

end Submission.Obl.FoolingSlackMore__bottom_rotate_board

open Submission.Obl.FoolingSlackMore__bottom_rotate_board
open Imo2025P6

theorem Submission.FoolingSlackMore.bottom_rotate_board : ∀ (n : ℕ) [NeZero n], 2 ≤ n → ∀ (B : Finset (Imo2025P6.Point n)), B.card = n → (∀ p ∈ B, ∀ q ∈ B, p.1.val = q.1.val → p = q) → (∀ p ∈ B, ∀ q ∈ B, p.2.val = q.2.val → p = q) → ∀ (L D : ℕ), (∀ (L' : ℕ) (row col : Fin L' → Fin n), (∀ i : Fin L', (row i, col i) ∈ B) → (∀ i j : Fin L', i < j → row i < row j) → (∀ i j : Fin L', i < j → col i < col j) → L' ≤ L) → (∀ (D' : ℕ) (row col : Fin D' → Fin n), (∀ i : Fin D', (row i, col i) ∈ B) → (∀ i j : Fin D', i < j → row i < row j) → (∀ i j : Fin D', i < j → col j < col i) → D' ≤ D) → (∀ (row : Fin L → Fin n) (col : Fin L → Fin n) (row2 : Fin D → Fin n) (col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B) → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))) → (∃ (r0 : Fin n), r0.val = n - 1 ∧ ∃ (c0 : Fin n), (r0, c0) ∈ B ∧ (((∃ (row : Fin L → Fin n) (col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B) ∧ (∀ i j : Fin L, i < j → row i < row j) ∧ (∀ i j : Fin L, i < j → col i < col j) ∧ (∀ i : Fin L, (row i, col i) ≠ (r0, c0)))) ∧ ((∃ (row : Fin D → Fin n) (col : Fin D → Fin n), (∀ i : Fin D, (row i, col i) ∈ B) ∧ (∀ i j : Fin D, i < j → row i < row j) ∧ (∀ i j : Fin D, i < j → col j < col i) ∧ (∀ i : Fin D, (row i, col i) ≠ (r0, c0)))))) → ∃ (B' : Finset (Imo2025P6.Point n)), (∀ (i j : Fin n), ((i, j) ∈ B' ↔ (Fin.rev i, Fin.rev j) ∈ B)) ∧ B'.card = n ∧ (∀ p ∈ B', ∀ q ∈ B', p.1.val = q.1.val → p = q) ∧ (∀ p ∈ B', ∀ q ∈ B', p.2.val = q.2.val → p = q) ∧ (∀ (L' : ℕ) (row col : Fin L' → Fin n), (∀ i : Fin L', (row i, col i) ∈ B') → (∀ i j : Fin L', i < j → row i < row j) → (∀ i j : Fin L', i < j → col i < col j) → L' ≤ L) ∧ (∀ (D' : ℕ) (row col : Fin D' → Fin n), (∀ i : Fin D', (row i, col i) ∈ B') → (∀ i j : Fin D', i < j → row i < row j) → (∀ i j : Fin D', i < j → col j < col i) → D' ≤ D) ∧ (∃ (row col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B') ∧ (∀ i j : Fin L, i < j → row i < row j) ∧ (∀ i j : Fin L, i < j → col i < col j)) ∧ (∃ (row col : Fin D → Fin n), (∀ i : Fin D, (row i, col i) ∈ B') ∧ (∀ i j : Fin D, i < j → row i < row j) ∧ (∀ i j : Fin D, i < j → col j < col i)) ∧ (∀ (row : Fin L → Fin n) (col : Fin L → Fin n) (row2 : Fin D → Fin n) (col2 : Fin D → Fin n), (∀ i : Fin L, (row i, col i) ∈ B') → (∀ i j : Fin L, i < j → row i < row j) → (∀ i j : Fin L, i < j → col i < col j) → (∀ i : Fin D, (row2 i, col2 i) ∈ B') → (∀ i j : Fin D, i < j → row2 i < row2 j) → (∀ i j : Fin D, i < j → col2 j < col2 i) → (∀ (i : Fin L) (j : Fin D), (row i, col i) ≠ (row2 j, col2 j))) ∧ (∃ (r1 : Fin n), r1.val = 0 ∧ ∃ (c1 : Fin n), (r1, c1) ∈ B' ∧ (((∃ (row : Fin L → Fin n) (col : Fin L → Fin n), (∀ i : Fin L, (row i, col i) ∈ B') ∧ (∀ i j : Fin L, i < j → row i < row j) ∧ (∀ i j : Fin L, i < j → col i < col j) ∧ (∀ i : Fin L, (row i, col i) ≠ (r1, c1)))) ∧ ((∃ (row : Fin D → Fin n) (col : Fin D → Fin n), (∀ i : Fin D, (row i, col i) ∈ B') ∧ (∀ i j : Fin D, i < j → row i < row j) ∧ (∀ i j : Fin D, i < j → col j < col i) ∧ (∀ i : Fin D, (row i, col i) ≠ (r1, c1)))))) := by
  intro n _ hn B hBcard hrowB hcolB L D hincB hdecB hrigidB hfree
  -- the bottom-row free cell and the two free chains
  obtain ⟨r0, hr0val, c0, hc0mem, hIncFree, hDecFree⟩ := hfree
  obtain ⟨rowI, colI, hmemI, hrowI, hcolI, havoidI⟩ := hIncFree
  obtain ⟨rowD, colD, hmemD, hrowD, hcolD, havoidD⟩ := hDecFree
  -- the rotated board is `B.image rot`
  have hrel : ∀ (i j : Fin n), ((i, j) ∈ B.image rot ↔ (Fin.rev i, Fin.rev j) ∈ B) := by
    intro i j
    simpa [rot] using (mem_image_rot (B := B) (p := (i, j)))
  refine ⟨B.image rot, hrel, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- the rotation is injective, so the cardinality is preserved
    rw [Finset.card_image_of_injective (f := rot) B rot_injective, hBcard]
  · -- row injectivity of the rotated board
    intro p hp q hq hpq
    exact rot_injective (hrowB (rot p) (mem_image_rot.mp hp) (rot q) (mem_image_rot.mp hq) (by
      show (Fin.rev p.1).val = (Fin.rev q.1).val
      rw [Fin.val_rev, Fin.val_rev, hpq]))
  · -- column injectivity of the rotated board
    intro p hp q hq hpq
    exact rot_injective (hcolB (rot p) (mem_image_rot.mp hp) (rot q) (mem_image_rot.mp hq) (by
      show (Fin.rev p.2).val = (Fin.rev q.2).val
      rw [Fin.val_rev, Fin.val_rev, hpq]))
  · -- every increasing chain of the rotated board has length at most `L`
    intro L' row col hmem hrow hcol
    obtain ⟨hm, hr, hc⟩ :=
      rot_inc_chain (X := B.image rot) (Y := B) (rot_rel_symm hrel) hmem hrow hcol
    exact hincB L' (rotFun row) (rotFun col) hm hr hc
  · -- every decreasing chain of the rotated board has length at most `D`
    intro D' row col hmem hrow hcol
    obtain ⟨hm, hr, hc⟩ :=
      rot_dec_chain (X := B.image rot) (Y := B) (rot_rel_symm hrel) hmem hrow hcol
    exact hdecB D' (rotFun row) (rotFun col) hm hr hc
  · -- the rotation of the free increasing chain
    obtain ⟨hm, hr, hc⟩ := rot_inc_chain (X := B) (Y := B.image rot) hrel hmemI hrowI hcolI
    exact ⟨rotFun rowI, rotFun colI, hm, hr, hc⟩
  · -- the rotation of the free decreasing chain
    obtain ⟨hm, hr, hc⟩ := rot_dec_chain (X := B) (Y := B.image rot) hrel hmemD hrowD hcolD
    exact ⟨rotFun rowD, rotFun colD, hm, hr, hc⟩
  · -- rigidity is transported through the rotation
    intro row col row2 col2 hm1 hr1 hc1 hm2 hr2 hc2 i j hij
    obtain ⟨hm1', hr1', hc1'⟩ :=
      rot_inc_chain (X := B.image rot) (Y := B) (rot_rel_symm hrel) hm1 hr1 hc1
    obtain ⟨hm2', hr2', hc2'⟩ :=
      rot_dec_chain (X := B.image rot) (Y := B) (rot_rel_symm hrel) hm2 hr2 hc2
    exact hrigidB (rotFun row) (rotFun col) (rotFun row2) (rotFun col2)
      hm1' hr1' hc1' hm2' hr2' hc2' (Fin.rev i) (Fin.rev j) (by
        have h1 : rotFun row (Fin.rev i) = rotFun row2 (Fin.rev j) := by
          rw [rotFun_rev, rotFun_rev]
          exact congrArg Fin.rev (congrArg Prod.fst hij)
        have h2 : rotFun col (Fin.rev i) = rotFun col2 (Fin.rev j) := by
          rw [rotFun_rev, rotFun_rev]
          exact congrArg Fin.rev (congrArg Prod.snd hij)
        exact Prod.ext h1 h2)
  · -- the free bottom-row cell becomes a free top-row cell
    refine ⟨Fin.rev r0, ?_, Fin.rev c0, ?_, ?_⟩
    · rw [Fin.val_rev, hr0val, Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.sub_self]
    · exact (hrel (Fin.rev r0) (Fin.rev c0)).mpr (by simpa using hc0mem)
    · constructor
      · -- the rotated increasing chain still avoids the rotated cell
        obtain ⟨hm, hr, hc⟩ := rot_inc_chain (X := B) (Y := B.image rot) hrel hmemI hrowI hcolI
        refine ⟨rotFun rowI, rotFun colI, hm, hr, hc, ?_⟩
        intro k hk
        apply havoidI (Fin.rev k)
        have h1 : rowI (Fin.rev k) = r0 := by
          have h := congrArg Prod.fst hk
          exact Fin.rev_injective (by simpa [rotFun] using h)
        have h2 : colI (Fin.rev k) = c0 := by
          have h := congrArg Prod.snd hk
          exact Fin.rev_injective (by simpa [rotFun] using h)
        exact Prod.ext h1 h2
      · -- the rotated decreasing chain still avoids the rotated cell
        obtain ⟨hm, hr, hc⟩ := rot_dec_chain (X := B) (Y := B.image rot) hrel hmemD hrowD hcolD
        refine ⟨rotFun rowD, rotFun colD, hm, hr, hc, ?_⟩
        intro k hk
        apply havoidD (Fin.rev k)
        have h1 : rowD (Fin.rev k) = r0 := by
          have h := congrArg Prod.fst hk
          exact Fin.rev_injective (by simpa [rotFun] using h)
        have h2 : colD (Fin.rev k) = c0 := by
          have h := congrArg Prod.snd hk
          exact Fin.rev_injective (by simpa [rotFun] using h)
        exact Prod.ext h1 h2
