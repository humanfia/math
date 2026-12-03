-- Adapted from: here:o223
import Submission.Lib.HS304CylindricalGeometry.EntireBandSupports

set_option autoImplicit false

namespace Submission.Lib.HS304CylindricalGeometry

open Set
open Submission.Lib.HS304SimplicialLocalProducts

noncomputable section

namespace BandSupports

/-- Repeating every level makes its section an ordinary degenerate band. -/
def duplicateIndex {k : ℕ} (i : Fin ((2 * k + 2) + 2)) : Fin (k + 2) :=
  ⟨i.val / 2, by have := i.isLt; omega⟩

def duplicate {X : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) : Fin ((2 * k + 2) + 2) → C(X, ℝ) :=
  fun i => r (duplicateIndex i)

theorem duplicate_monotone {X : Type*} [TopologicalSpace X] {k : ℕ}
    (r : Fin (k + 2) → C(X, ℝ)) (hr : ∀ x, Monotone (fun i => r i x)) :
    ∀ x, Monotone (fun i => duplicate r i x) := by
  intro x i j hij
  exact hr x (show duplicateIndex i ≤ duplicateIndex j from Nat.div_le_div_right hij)

def sectionBand {k : ℕ} (i : Fin (k + 2)) : Fin (2 * k + 3) :=
  ⟨2 * i.val, by have := i.isLt; omega⟩

def intervalBand {k : ℕ} (i : Fin (k + 1)) : Fin (2 * k + 3) :=
  ⟨2 * i.val + 1, by have := i.isLt; omega⟩

@[simp]
theorem duplicateIndex_sectionBand_castSucc {k : ℕ} (i : Fin (k + 2)) :
    duplicateIndex (sectionBand i).castSucc = i := Fin.ext (by simp [duplicateIndex, sectionBand])

@[simp]
theorem duplicateIndex_sectionBand_succ {k : ℕ} (i : Fin (k + 2)) :
    duplicateIndex (sectionBand i).succ = i := Fin.ext (by simp [duplicateIndex, sectionBand]; omega)

@[simp]
theorem duplicateIndex_intervalBand_castSucc {k : ℕ} (i : Fin (k + 1)) :
    duplicateIndex (intervalBand i).castSucc = i.castSucc :=
  Fin.ext (by simp [duplicateIndex, intervalBand]; omega)

@[simp]
theorem duplicateIndex_intervalBand_succ {k : ℕ} (i : Fin (k + 1)) :
    duplicateIndex (intervalBand i).succ = i.succ :=
  Fin.ext (by simp [duplicateIndex, intervalBand]; omega)

/-- After repeating levels, every bounded closed fibre with gap-constant
membership is represented using whole closed bands alone. -/
theorem mem_iff_duplicated_entire_bands {X : Type*} [TopologicalSpace X] {k : ℕ}
    (S : Set (X × ℝ)) (hS : IsClosed S) (r : Fin (k + 2) → C(X, ℝ))
    (hbound : ∀ x t, (x, t) ∈ S → r 0 x ≤ t ∧ t ≤ r (Fin.last (k + 1)) x)
    (hgap : ∀ x (j : Fin (k + 1)) a b,
      r j.castSucc x < a → a < r j.succ x →
      r j.castSucc x < b → b < r j.succ x → ((x, a) ∈ S ↔ (x, b) ∈ S))
    (x : X) (t : ℝ) :
    (x, t) ∈ S ↔ ∃ j : Fin ((2 * k + 2) + 1),
      x ∈ entire S (duplicate r j.castSucc) (duplicate r j.succ) ∧
        duplicate r j.castSucc x ≤ t ∧ t ≤ duplicate r j.succ x := by
  constructor
  · intro ht
    rcases (mem_iff_sections_or_entire_bands S hS (fun i => r i) hbound hgap x t).mp ht with
      ⟨i, hi, hit⟩ | ⟨j, hj, hlt, htu⟩
    · refine ⟨sectionBand i, ?_⟩
      simp only [duplicate, duplicateIndex_sectionBand_castSucc, duplicateIndex_sectionBand_succ]
      refine ⟨?_, hit.symm.le, hit.le⟩
      exact (mem_entire_degenerate S (r i) (r i) x rfl).mpr hi
    · refine ⟨intervalBand j, ?_⟩
      simpa only [duplicate, duplicateIndex_intervalBand_castSucc,
        duplicateIndex_intervalBand_succ] using And.intro hj (And.intro hlt htu)
  · rintro ⟨j, hj, hlt, htu⟩
    exact hj t hlt htu

/-- Duplicating sections preserves subcomplex collision loci: an inserted
singleton interval collides everywhere, and the other intervals have the
original collision subcomplexes. -/
def duplicateCollisions {n k : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (D : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n))
    (j : Fin ((2 * k + 2) + 1)) : PreAbstractSimplicialComplex (Fin n) :=
  if h : j.val % 2 = 0 then K else D ⟨j.val / 2, by have := j.isLt; omega⟩

theorem duplicate_collision_iff {n k : ℕ} (K : PreAbstractSimplicialComplex (Fin n))
    (r : Fin (k + 2) → C(realization K, ℝ))
    (D : Fin (k + 1) → PreAbstractSimplicialComplex (Fin n))
    (hzero : ∀ j w, r j.castSucc w = r j.succ w ↔ w.val ∈ realization (D j)) :
    ∀ (j : Fin ((2 * k + 2) + 1)) (w : realization K),
      duplicate r j.castSucc w = duplicate r j.succ w ↔
        w.val ∈ realization (duplicateCollisions K D j) := by
  intro j w
  by_cases hj : j.val % 2 = 0
  · have heq : duplicateIndex j.castSucc = duplicateIndex j.succ :=
      Fin.ext (by dsimp [duplicateIndex]; have := j.isLt; omega)
    simp only [duplicate, heq, duplicateCollisions, dite_eq_left hj, true_iff]
    exact w.property
  · let i : Fin (k + 1) := ⟨j.val / 2, by have := j.isLt; omega⟩
    have hlow : duplicateIndex j.castSucc = i.castSucc := Fin.ext rfl
    have hhigh : duplicateIndex j.succ = i.succ :=
      Fin.ext (by dsimp [duplicateIndex, i]; have := j.isLt; omega)
    simpa only [duplicate, hlow, hhigh, duplicateCollisions, dite_eq_right hj] using hzero i w

end BandSupports

end

end Submission.Lib.HS304CylindricalGeometry
