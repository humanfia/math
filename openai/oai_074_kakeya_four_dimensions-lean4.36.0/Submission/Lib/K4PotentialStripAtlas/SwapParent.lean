/- Adapted from: here:o267
   Session x0945, commit83b193ae, Submission/Obl/k4_original_potential_reference_completion/SwapParent.lean.
   General chart/strip export; earlier provenance is retained below. -/
import Submission.Lib.K4PotentialStripAtlas.Basic
import Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
import Submission.Lib.K4PotentialStripAtlas.Narrowing.StripAtlas

namespace Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
open Submission.Lib.K4PotentialPlaneMenus

open Narrowing Submission.Lib.K4XInterface
open scoped BigOperators

noncomputable section

theorem norm_inverse_mul_swap (Q : Matrix (Fin 2) (Fin 2) ℝ) (v : Plane) :
    ‖Matrix.toEuclideanLin (Q * swapMatrix)⁻¹ v‖ = ‖Matrix.toEuclideanLin Q⁻¹ v‖ := by
  rw [Matrix.mul_inv_rev, swapMatrix_inv]
  have he : Matrix.toEuclideanLin (swapMatrix * Q⁻¹) v =
      swapPlane (Matrix.toEuclideanLin Q⁻¹ v) := by
    ext i
    fin_cases i <;> simp [Matrix.toLpLin_apply, swapMatrix, swapPlane,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [he, norm_swapPlane]

theorem frame_entries_mul_swap (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, |(Q * swapMatrix) i j|) =
      ∑ i : Fin 2, ∑ j : Fin 2, |Q i j| := by
  simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem frame_inverse_entries_mul_swap (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    (∑ i : Fin 2, ∑ j : Fin 2, (|(Q * swapMatrix) i j| + |(Q * swapMatrix)⁻¹ i j|)) =
      ∑ i : Fin 2, ∑ j : Fin 2, (|Q i j| + |Q⁻¹ i j|) := by
  rw [Matrix.mul_inv_rev, swapMatrix_inv]
  simp [swapMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  ring

def swapParent {W T : ℕ} (p : StripParent W T) : StripParent W T :=
  {p with frame := p.frame * swapMatrix}

theorem swapParent_valid {W T M D : ℕ} {N κ depth : ℝ}
    {B : Fin W → ℝ} {E : Fin W → Set Event} {p : StripParent W T}
    (h : p.Valid N M D κ depth B E) :
    (swapParent p).Valid N M D κ depth B E := by
  rcases h with ⟨hQ, hcu, hQQ, hQs, hdeg, hcoef, hA, hF, hfmt, hAl, hFp, hx⟩
  refine ⟨?_, hcu, ?_, ?_, hdeg, hcoef, hA, hF, hfmt, ?_, hFp, hx⟩
  · change (p.frame * swapMatrix).det ≠ 0
    rw [Matrix.det_mul, swapMatrix_det]
    exact mul_ne_zero hQ (by norm_num)
  · change (∑ i : Fin 2, ∑ j : Fin 2,
        (|(p.frame * swapMatrix) i j| + |(p.frame * swapMatrix)⁻¹ i j|)) ≤ N ^ M
    rwa [frame_inverse_entries_mul_swap]
  · change (∑ i : Fin 2, ∑ j : Fin 2, |(p.frame * swapMatrix) i j|) ≤ _
    rwa [frame_entries_mul_swap]
  · intro l hl
    obtain ⟨hcopy, hcoords, htime⟩ := hAl l hl
    refine ⟨hcopy, hcoords, ?_⟩
    intro t ht
    obtain ⟨hpos, hfit⟩ := htime t ht
    refine ⟨?_, hfit⟩
    change ‖Matrix.toEuclideanLin (p.frame * swapMatrix)⁻¹ _‖ ≤ κ
    rwa [norm_inverse_mul_swap]

theorem swapParent_abs_det {W T : ℕ} (p : StripParent W T) :
    |(swapParent p).frame.det| = |p.frame.det| := by
  change |(p.frame * swapMatrix).det| = _
  rw [Matrix.det_mul, swapMatrix_det, mul_neg_one, abs_neg]

end

end Submission.Lib.K4PotentialStripAtlas.CoordinateGauges
