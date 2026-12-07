import Submission.Obl.Piccirillo__leeBoundariesAreCycles.ColorCube
import Submission.Obl.Piccirillo__leeKnotHomologyDimension.ColoredRanks
import Submission.Obl.Piccirillo__leeKnotHomologyDimension.GradedMatrices

namespace Submission.Obl.Piccirillo__leeKnotHomologyDimension

open Submission.Lib.BraidLee Submission.Lib.LeeSaddles
open Submission.Obl.Piccirillo__leeBoundariesAreCycles
open scoped Classical

noncomputable section

variable {b : KnotBraid}

attribute [local instance] packetCircleFintype Submission.Lib.LeeFiltered.basisFintype

private abbrev LabelMatrix (s : Resolution b) :=
  Matrix (Circle s → Bool) (Circle s → Bool) ℂ

private def localCharacters (s : Resolution b) : LabelMatrix s :=
  fun x c => tensorCoeff c x

/-- In each resolution, the columns give the tensor products of Lee eigenvectors. -/
def characters (b : KnotBraid) : TotalMatrix b := Matrix.blockDiagonal' localCharacters

theorem characters_isUnit (b : KnotBraid) : IsUnit (characters b) := by
  let U (s : Resolution b) : LabelMatrix s := fun c y => dualTensorCoeff c y
  have hU (s : Resolution b) : localCharacters s * U s = 1 := by
    ext x y
    exact (tensorCoeff_complete x y).trans Matrix.one_apply.symm
  apply isUnit_iff_exists_inv.mpr
  refine ⟨Matrix.blockDiagonal' U, ?_⟩
  rw [characters, ← Matrix.blockDiagonal'_mul]
  rw [show (fun s => localCharacters s * U s) = (1 : ∀ s : Resolution b, LabelMatrix s) from funext hU]
  exact Matrix.blockDiagonal'_one

theorem characters_grade (z a : Enhancement b) (hn : characters b z a ≠ 0) :
    homDegree z = homDegree a := by
  by_cases h : z.1 = a.1
  · exact congrArg (fun s : Resolution b => (ones s : ℤ) - _) h
  · exact (hn (Matrix.blockDiagonal'_apply_ne localCharacters z.2 a.2 h)).elim

/-- Each global coloring carries its own signed cube of compatible resolutions. -/
def coloredMatrix (b : KnotBraid) : TotalMatrix b := fun z a =>
  if color a = color z then weightedCube b (colorWeight (color a)) z.1 a.1 else 0

theorem coloredMatrix_support (a z : Enhancement b) :
    coloredMatrix b z a ≠ 0 ↔ ColoredEdge a z := by
  change (if color a = color z then _ else 0) ≠ 0 ↔ _ ∧ _
  by_cases hc : color a = color z
  · rw [ite_eq_left hc, and_iff_right hc]
    by_cases h : ∃ j, cubeEdge j a.1 z.1
    · obtain ⟨j, hj⟩ := h
      have ho (k : Crossing b) (hk : k ≠ j) : ¬cubeEdge k a.1 z.1 := by
        intro he
        have hh := hj.2.2 k hk
        simp only [he.1, he.2.1] at hh
        contradiction
      have hm : Monochrome j (color a) :=
        monochrome_of_factors hj (c := a.2) (v := z.2) (fun _ => rfl) (congrFun hc)
      simp only [weightedCube, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Fintype.sum_eq_single j (fun k hk => by simp [direction, ho k hk])]
      simp [direction, hj, cubeSign, colorWeight, hm, scale_ne_zero]
      exact ⟨j, hj⟩
    · have hz : weightedCube b (colorWeight (color a)) z.1 a.1 = 0 := by
        simp [weightedCube, Matrix.sum_apply, direction, not_exists.mp h]
      simp [hz, h]
  · simp [hc]

theorem leeMatrix_characters (b : KnotBraid) :
    leeMatrix b * characters b = characters b * coloredMatrix b := by
  ext ⟨t, z⟩ ⟨s, c⟩
  let a : Enhancement b := ⟨s, c⟩
  let φ := color a
  have hc : Factors φ c := fun _ => rfl
  rw [Matrix.mul_apply, Matrix.mul_apply, Fintype.sum_sigma, Fintype.sum_sigma]
  rw [Fintype.sum_eq_single s (fun k hk => Finset.sum_eq_zero (fun x _ => by
    rw [characters, Matrix.blockDiagonal'_apply_ne _ _ _ hk, mul_zero]))]
  rw [Fintype.sum_eq_single t (fun k hk => Finset.sum_eq_zero (fun x _ => by
    rw [characters, Matrix.blockDiagonal'_apply_ne _ _ _ hk.symm, zero_mul]))]
  simp only [characters, Matrix.blockDiagonal'_apply_eq, localCharacters]
  simp_rw [← packet_of_factors hc]
  rw [packet_block]
  change weightedCube b (colorWeight φ) t s * packet φ t z = _
  rw [packet, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  have hx : Factors φ x ↔ color a = color (⟨t, x⟩ : Enhancement b) := funext_iff.symm
  by_cases h : Factors φ x
  · have he := hx.mp h
    change _ = tensorCoeff x z * (if color a = color ⟨t, x⟩ then _ else 0)
    rw [ite_eq_left h, ite_eq_left he, mul_comm]
  · have he := mt hx.mpr h
    change _ = tensorCoeff x z * (if color a = color ⟨t, x⟩ then _ else 0)
    rw [ite_eq_right h, ite_eq_right he, mul_zero, mul_zero]

theorem coloredMatrix_sq (b : KnotBraid) : coloredMatrix b * coloredMatrix b = 0 := by
  apply (characters_isUnit b).mul_left_cancel
  rw [← Matrix.mul_assoc, ← leeMatrix_characters, Matrix.mul_assoc, ← leeMatrix_characters,
    ← Matrix.mul_assoc, leeMatrix_sq, Matrix.zero_mul, Matrix.mul_zero]

theorem graded_rank_sum (b : KnotBraid) :
    (Submission.Lib.LeeFiltered.inMatrix b).rank + (differential b 0).rank + 2 =
      Nat.card (Basis b 0) := by
  let C := coloredMatrix b
  have hBA := block_mul 1 0 (-1) C C (by
    intro z x a hx
    have hn : C x a.val = 0 := by
      by_contra h
      have hd := degree_of_edge ((coloredMatrix_support a.val x).mp h)
      exact hx (by rw [hd, a.property]; rfl)
    rw [hn, mul_zero])
  rw [show C * C = 0 from coloredMatrix_sq b] at hBA
  have hr := colored_rank_sum (block 1 0 C) (block 0 (-1) C)
    (fun z a => coloredMatrix_support a.val z.val) (fun z a => coloredMatrix_support a.val z.val)
    hBA
  have he := block_rank_of_intertwiner (characters_isUnit b) characters_grade (leeMatrix_characters b)
  rw [← he 0 (-1), ← he 1 0] at hr
  change ((Submission.Lib.LeeFiltered.inMatrix b).map (algebraMap ℚ ℂ)).rank +
    ((differential b 0).map (algebraMap ℚ ℂ)).rank + 2 = _ at hr
  rwa [rank_complex, rank_complex] at hr

end

end Submission.Obl.Piccirillo__leeKnotHomologyDimension
