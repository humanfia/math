import Submission.Obl.Piccirillo__rankOneOfSliceBraid.FilteredCoordinates

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid

open Submission.Lib Submission.Lib.LeeMovieRank Module
open scoped Classical

noncomputable section

attribute [local instance] LeeFiltered.basisFintype

private theorem braid_kernels (b : BraidLee.KnotBraid) :
    let A := LeeFiltered.inMatrix b
    let B := BraidLee.differential b 0
    let R := braidRows b
    (B.mulVecLin.ker ⊓ R.mulVecLin.ker = A.mulVecLin.range) ∧
    ((A.transpose).mulVecLin.ker ⊓ R.mulVecLin.ker = B.transpose.mulVecLin.range) := by
  let A := LeeFiltered.inMatrix b
  let B := BraidLee.differential b 0
  let R := braidRows b
  have hRA : R * A = 0 := rows_incoming b
  have hRB : R * B.transpose = 0 := rows_outgoing_transpose b
  have hBR : B * R.transpose = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
      congrArg Matrix.transpose hRB
  have hAR : A.transpose * R.transpose = 0 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_zero] using congrArg Matrix.transpose hRA
  have hBA : A.mulVecLin.range ≤ B.mulVecLin.ker := Submission.Piccirillo.leeBoundariesAreCycles b
  have hprod : B * A = 0 := by
    apply Matrix.toLin'.injective
    change (B * A).mulVecLin = (0 : Matrix _ _ ℚ).mulVecLin
    rw [Matrix.mulVecLin_mul, Matrix.mulVecLin_zero]
    exact LinearMap.range_le_ker_iff.mp hBA
  have hdual : B.transpose.mulVecLin.range ≤ A.transpose.mulVecLin.ker := by
    rw [LinearMap.range_le_ker_iff, ← Matrix.mulVecLin_mul, ← Matrix.transpose_mul, hprod,
      Matrix.transpose_zero, Matrix.mulVecLin_zero]
  have hd : A.rank + B.rank + 2 = Nat.card (BraidLee.Basis b 0) :=
    Submission.Obl.Piccirillo__leeKnotHomologyDimension.graded_rank_sum b
  exact ⟨cycles_inf_rowKernel A B R hBA hRA hBR (braidRows_rank b) hd,
    cycles_inf_rowKernel B.transpose A.transpose R hdual hRB hAR (braidRows_rank b)
      (by rw [Matrix.rank_transpose, Matrix.rank_transpose, add_comm B.rank]; exact hd)⟩

private theorem coordinate_card {I : Type} [Fintype I] (S T : I → Prop) (ht : ∀ i, T i ↔ ¬ S i) :
    Nat.card (Subtype S) + Nat.card (Subtype T) = Nat.card I := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight ht), ← Nat.card_sum]
  exact Nat.card_congr (Equiv.sumCompl S)

/-- The rank of the coherent primal evaluations above degree zero agrees with the
frozen rank formula. The dual evaluations on the complementary coordinates account
for the rest of the two-dimensional homology. -/
theorem braid_endpoint_ranks (b : BraidLee.KnotBraid) :
    BraidLee.rankAtOne b = (rank (braidDiagram b) false 1 : ℤ) ∧
      rank (braidDiagram b) false 1 + rank (braidDiagram b) true 0 = 2 := by
  let I := BraidLee.Basis b 0
  let A := LeeFiltered.inMatrix b
  let B := BraidLee.differential b 0
  let R := braidRows b
  let d := braidDiagram b
  let S (a : I) := BraidLee.quantumDegree a.val < 1
  let T (a : I) := 1 ≤ BraidLee.quantumDegree a.val
  have ht (i : I) : T i ↔ ¬ S i := not_lt.symm
  have hs (i : I) : S i ↔ ¬ T i := not_le.symm
  obtain ⟨hk, hk'⟩ := braid_kernels b
  have hp := coordinate_rank A B R S T ht hk
  have hq := coordinate_rank B.transpose A.transpose R T S hs hk'
  have he : (fun i : I => -BraidLee.quantumDegree i.val < 0) = T := by
    ext i
    dsimp only [T]
    omega
  have hsrc : rank d false 1 = finrank ℚ ((B.mulVecLin.ker ⊓ (restrictCoordinates S).ker).map R.mulVecLin) := by
    rw [rank, dite_eq_left (braidWord_pos b)]
    rfl
  have htgt : rank d true 0 = finrank ℚ ((A.transpose.mulVecLin.ker ⊓ (restrictCoordinates T).ker).map R.mulVecLin) := by
    rw [rank, dite_eq_left (braidWord_pos b)]
    change finrank ℚ ((A.transpose.mulVecLin.ker ⊓
      (restrictCoordinates (fun i : I => -BraidLee.quantumDegree i.val < 0)).ker).map R.mulVecLin) = _
    rw [he]
  rw [← hsrc] at hp
  rw [← htgt, ← Matrix.transpose_submatrix, Matrix.rank_transpose, Matrix.rank_transpose,
    ← Matrix.transpose_submatrix, Matrix.rank_transpose] at hq
  have hd : A.rank + B.rank + 2 = Nat.card I :=
    Submission.Obl.Piccirillo__leeKnotHomologyDimension.graded_rank_sum b
  have hc := coordinate_card S T ht
  constructor
  · rw [LeeFiltered.rankAtOne_eq_finrank_filteredImage b (Submission.Piccirillo.leeBoundariesAreCycles b), hsrc]
    congr 1
    let H := (restrictCoordinates S).ker
    let Z := B.mulVecLin.ker
    let Bd := A.mulVecLin.range
    have h₁ := finrank_map_add_kernel (H ⊓ Z) Bd.mkQ
    have h₂ := finrank_map_add_kernel (H ⊓ Z) R.mulVecLin
    rw [Submodule.ker_mkQ, inf_assoc, inf_eq_right.mpr
      (show Bd ≤ Z from Submission.Piccirillo.leeBoundariesAreCycles b)] at h₁
    rw [inf_assoc, show Z ⊓ R.mulVecLin.ker = Bd from hk] at h₂
    change finrank ℚ ((H ⊓ Z : Submodule ℚ _).map Bd.mkQ) =
      finrank ℚ ((Z ⊓ H : Submodule ℚ _).map R.mulVecLin)
    rw [inf_comm Z H]
    omega
  · change rank d false 1 + rank d true 0 = 2
    omega

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid
