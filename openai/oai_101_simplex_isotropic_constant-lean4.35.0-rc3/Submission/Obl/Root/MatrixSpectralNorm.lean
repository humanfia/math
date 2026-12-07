import Submission.Obl.Root.LogDetSpectralBounds

open scoped Matrix.Norms.L2Operator

namespace Submission.Obl.Root

lemma matrix_entry_le_opNorm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (i j : ι) : |A i j| ≤ ‖A‖ := by
  have h := (Matrix.toEuclideanCLM (𝕜 := ℝ) A).le_opNorm (PiLp.single 2 j 1)
  have hi := PiLp.norm_apply_le ((Matrix.toEuclideanCLM (𝕜 := ℝ) A) (PiLp.single 2 j 1)) i
  simpa [Matrix.l2_opNorm_toEuclideanCLM, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct]
    using hi.trans h

lemma matrix_norm_le_of_positive_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hs : spectrum ℝ A ⊆ Set.Icc a b) : ‖A‖ ≤ b := by
  have h := norm_cfc_le (f := fun t : ℝ => t) (a := A) hb
    (fun t ht => by simpa only [Real.norm_eq_abs, abs_of_pos (ha.trans_le (hs ht).1)]
      using (hs ht).2)
  simpa only [cfc_id' ℝ A hA.isSelfAdjoint] using h

lemma matrix_entries_le_of_positive_spectrum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) {a b : ℝ} (ha : 0 < a) (hb : 0 ≤ b)
    (hs : spectrum ℝ A ⊆ Set.Icc a b) (i j : ι) : |A i j| ≤ b :=
  (matrix_entry_le_opNorm A i j).trans (matrix_norm_le_of_positive_spectrum hA ha hb hs)

end Submission.Obl.Root
