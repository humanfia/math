module

import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Faces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexCoordinates

/-!
A based simplex gives a cube by precomposition with the simplex quotient. To
represent an arbitrary cubical class, compress its representative into the
closed chamber of decreasing coordinates. Outside that chamber the compressed
representative takes the base value. Inside, the cube simplex is a section
of the quotient. The compression is homotopic to the identity on based cubes.
-/

noncomputable section
namespace Submission.Obl.Hurewicz__finiteFirstGroupThroughSix

open Mathoverflow1973 HigherHurewicz.SimplexGeometry HigherHurewicz.CubeTriangulation
open scoped unitInterval

/-- On the interval from `(n-i-1)/n` to `(n-i)/n`, the coordinate runs from 0 to 1. -/
private def stretch {n : ℕ} (i : Fin n) (t : I) : I :=
  Set.projIcc 0 1 zero_le_one ((n : ℝ) * t + i.val + 1 - n)

private theorem stretch_zero {n : ℕ} (i : Fin n) : stretch i 0 = 0 := by
  apply Set.projIcc_of_le_left
  have h : (i.val : ℝ) + 1 ≤ n := by exact_mod_cast i.isLt
  simpa using sub_nonpos.mpr h

private theorem stretch_one {n : ℕ} (i : Fin n) : stretch i 1 = 1 := by
  apply Set.projIcc_of_right_le
  change (1 : ℝ) ≤ n * (1 : ℝ) + i.val + 1 - n
  rw [mul_one]
  linarith [Nat.cast_nonneg (α := ℝ) i.val]

private def stretchCube (n : ℕ) : C(Fin n → I, Fin n → I) where
  toFun u i := stretch i (u i)
  continuous_toFun := by
    apply continuous_pi
    intro i
    exact continuous_projIcc.comp (by fun_prop)

private theorem stretchCube_boundary {n : ℕ} (u : Fin n → I) (h : u ∈ Cube.boundary (Fin n)) :
    stretchCube n u ∈ Cube.boundary (Fin n) := by
  obtain ⟨i, hi | hi⟩ := h
  · exact ⟨i, Or.inl (show stretch i (u i) = 0 by rw [hi, stretch_zero])⟩
  · exact ⟨i, Or.inr (show stretch i (u i) = 1 by rw [hi, stretch_one])⟩

private theorem strictAnti_of_stretch_interior {n : ℕ} (u : Fin n → I)
    (h : stretchCube n u ∉ Cube.boundary (Fin n)) : StrictAnti u := by
  have bounds (i : Fin n) :
      0 < (n : ℝ) * u i + i.val + 1 - n ∧ (n : ℝ) * u i + i.val + 1 - n < 1 := by
    constructor
    · by_contra! hi
      exact h ⟨i, Or.inl (Set.projIcc_of_le_left zero_le_one hi)⟩
    · by_contra! hi
      exact h ⟨i, Or.inr (Set.projIcc_of_right_le zero_le_one hi)⟩
  intro i j hij
  have hgap : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hij
  change (u j : ℝ) < u i
  by_contra! hle
  linarith [(bounds i).1, (bounds j).2, mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg n)]

variable {X : Type} [TopologicalSpace X] {x : X}

private def compressedLoop {n : ℕ} (p : GenLoop (Fin n) X x) : GenLoop (Fin n) X x :=
  ⟨p.val.comp (stretchCube n), fun u hu => p.property _ (stretchCube_boundary u hu)⟩

private theorem homotopic_compressedLoop {n : ℕ} (p : GenLoop (Fin n) X x) :
    GenLoop.Homotopic p (compressedLoop p) := by
  refine ⟨{
    toFun := fun z => p (fun i => Set.Icc.convexComb (z.2 i) (stretchCube n z.2 i) z.1)
    continuous_toFun := p.val.continuous.comp ?_
    map_zero_left := fun u => congrArg p (funext fun i => Set.Icc.convexComb_zero _ _)
    map_one_left := fun u => congrArg p (funext fun i => Set.Icc.convexComb_one _ _)
    prop' := ?_ }⟩
  · apply continuous_pi
    intro i
    exact Set.Icc.continuous_convexComb_prod.comp
      (((continuous_apply i).comp continuous_snd).prodMk
        ((((continuous_apply i).comp (stretchCube n).continuous).comp continuous_snd).prodMk
          continuous_fst))
  · intro t u hu
    refine (p.property _ ?_).trans (p.property u hu).symm
    obtain ⟨i, hi | hi⟩ := hu
    · refine ⟨i, Or.inl ?_⟩
      change Set.Icc.convexComb (u i) (stretch i (u i)) t = 0
      rw [hi, stretch_zero, Set.Icc.convexComb_eq]
    · refine ⟨i, Or.inr ?_⟩
      change Set.Icc.convexComb (u i) (stretch i (u i)) t = 1
      rw [hi, stretch_one, Set.Icc.convexComb_eq]

private def representativeSimplex {n : ℕ} (p : GenLoop (Fin (n + 1)) X x) :
    BasedSimplex (n + 1) x where
  val := (compressedLoop p).val.comp (cubeSimplex (Equiv.refl _))
  property := by
    intro s hs
    rcases cubeSimplex_simplexBoundary (Equiv.refl _) s hs with h | ⟨i, j, hij, heq⟩
    · exact (compressedLoop p).property _ h
    · apply p.property
      by_contra h
      exact hij ((strictAnti_of_stretch_interior _ h).injective heq)

private theorem basedSimplexLoop_representative {n : ℕ} (p : GenLoop (Fin (n + 1)) X x) :
    basedSimplexLoop (representativeSimplex p) = compressedLoop p := by
  apply GenLoop.ext
  intro u
  by_cases h : StrictAnti u
  · change compressedLoop p (cubeSimplex (Equiv.refl _) (simplexQuotient _ u)) = compressedLoop p u
    rw [cubeSimplex_quotient_of_antitone u h.antitone]
  · obtain ⟨i, j, hij, hle⟩ : ∃ i j, i < j ∧ u i ≤ u j := by
      by_contra! h'
      exact h h'
    refine ((representativeSimplex p).property _ (simplexQuotient_boundary_of_coordinate_le u i j hij hle)).trans ?_
    symm
    apply p.property
    exact of_not_not (fun hh => h (strictAnti_of_stretch_interior u hh))

private theorem basedSimplexClass_surjective (n : ℕ) (x : X) :
    Function.Surjective (basedSimplexClass (n := n + 1) (x := x)) := by
  intro a
  obtain ⟨p, rfl⟩ := Quotient.exists_rep (Additive.toMul a)
  refine ⟨representativeSimplex p, ?_⟩
  apply congrArg Additive.ofMul
  apply Quotient.sound
  rw [basedSimplexLoop_representative]
  exact (homotopic_compressedLoop p).symm

end Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
end
