-- Adapted from: here:o004
import Submission.Lib.HS304SheafCharacters.CoproductDiagonal

/-!
# Coordinate projections from algebraic coproducts

The coordinate projection exists because all other summands can be sent to
zero. Finite subset projectors are finite sums of projection/inclusion
composites, without requiring an infinite coproduct to be a product.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators Classical

section Projections

variable {C : Type*} [Category* C] [Preadditive C]
    {ι : Type*} (F : ι → C) [HasCoproduct F]

/-- The coordinate projection from an arbitrary algebraic coproduct. -/
def coproductProjection (i : ι) : (∐ F) ⟶ F i :=
  Sigma.desc (Pi.single i (𝟙 (F i)))

@[reassoc (attr := simp)]
theorem ι_coproductProjection_self (i : ι) :
    Sigma.ι F i ≫ coproductProjection F i = 𝟙 (F i) := by
  simp [coproductProjection]

@[reassoc (attr := simp)]
theorem ι_coproductProjection_ne (i j : ι) (h : i ≠ j) :
    Sigma.ι F i ≫ coproductProjection F j = 0 := by
  simp [coproductProjection, h]

end Projections

variable {K : Type*} [Field K] {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    {ι : Type*} (F : ι → C) [HasCoproduct F]

/-- A finite-support projector is the sum of its coordinate projections and inclusions. -/
theorem coproductFiniteProjector_eq_sum (t : Finset ι) :
    coproductSubsetProjector (K := K) F (t : Set ι) =
      ∑ i ∈ t, coproductProjection F i ≫ Sigma.ι F i := by
  apply Sigma.hom_ext
  intro j
  simp only [Preadditive.comp_sum, ← Category.assoc, ι_coproductSubsetProjector,
    Finset.mem_coe]
  by_cases hj : j ∈ t
  · rw [ite_eq_left hj, Finset.sum_eq_single j]
    · simp
    · intro i _ hij
      simp [ι_coproductProjection_ne F j i hij.symm]
    · intro h
      exact (h hj).elim
  · rw [ite_eq_right hj]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hji : j ≠ i := fun h => hj (h.symm ▸ hi)
    simp [ι_coproductProjection_ne F j i hji]

end

end Submission.Lib.HS304SheafCharacters
