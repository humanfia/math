import Submission.Lib.BraidBands
import Submission.Lib.DiskMeridians

namespace Submission.Obl.Piccirillo__wordOfGeometricBraid

open Submission.Lib.DiskMeridians Submission.Lib.BraidBands

variable {n : ℕ} (A : PositiveLoops n)

theorem generator_neg (g : ℤ) : A.generator (-g) = (A.generator g)⁻¹ := by
  by_cases h : 0 < g.natAbs ∧ g.natAbs < n
  · have hg : g ≠ 0 := by rintro rfl; simp at h
    rcases lt_or_gt_of_ne hg with hg | hg
    · simp [PositiveLoops.generator, h, hg, hg.not_gt]
    · simp [PositiveLoops.generator, h, hg, hg.not_gt]
  · simp only [PositiveLoops.generator, Int.natAbs_neg, dite_eq_right h, inv_one]

theorem wordClass_append (u v : List ℤ) : A.wordClass (u ++ v) = A.wordClass u * A.wordClass v := by
  simp [PositiveLoops.wordClass]

theorem wordClass_inverse (w : List ℤ) : A.wordClass (inverseWord w) = (A.wordClass w)⁻¹ := by
  induction w with
  | nil => simp [inverseWord, PositiveLoops.wordClass]
  | cons g w ih =>
    rw [inverseWord_cons, wordClass_append, ih]
    simp [PositiveLoops.wordClass, generator_neg]

/-- The subgroup of classes represented by signed words whose indices belong to the row. -/
def wordSubgroup : Subgroup (GeometricBraid n) where
  carrier := {b | ∃ w, WordValid n w ∧ A.wordClass w = b}
  one_mem' := ⟨[], wordValid_nil n, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
    exact ⟨u ++ v, wordValid_append.mpr ⟨hu, hv⟩, wordClass_append A u v⟩
  inv_mem' := by
    rintro _ ⟨w, hw, rfl⟩
    exact ⟨inverseWord w, wordValid_inverse.mpr hw, wordClass_inverse A w⟩

theorem loop_mem_wordSubgroup (k : ℕ) (hk : 0 < k ∧ k < n) :
    FundamentalGroup.fromPath (.mk (A.loop k hk)) ∈ wordSubgroup A := by
  refine ⟨[-(k : ℤ)], wordValid_cons.mpr ⟨by simpa using hk, wordValid_nil n⟩, ?_⟩
  have pos : (0 : ℤ) < k := by exact_mod_cast hk.1
  simp [PositiveLoops.wordClass, PositiveLoops.generator, hk.1.ne', hk.2, pos.not_gt]

end Submission.Obl.Piccirillo__wordOfGeometricBraid
