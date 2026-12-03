-- Adapted from: here:o004
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Products

/-!
# Diagonal endomorphisms of algebraic coproducts

Arbitrary scalar families act diagonally on a coproduct. Nonzero scalar
families give isomorphisms, even when their inverses are unbounded or the
index set is infinite. Character subset projectors are their idempotent
indicator special case.
-/

namespace Submission.Lib.HS304SheafCharacters

open scoped Submission.Lib.HS304SheafCharacters

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators Classical

variable {K : Type*} [Field K] {C : Type*} [Category* C] [Preadditive C] [Linear K C]
    {ι : Type*} (F : ι → C) [HasCoproduct F]

/-- Apply the indicated scalar on each summand of an algebraic coproduct. -/
def coproductDiagonal (a : ι → K) : (∐ F) ⟶ ∐ F :=
  Sigma.desc (fun i => a i • Sigma.ι F i)

@[reassoc (attr := simp)]
theorem ι_coproductDiagonal (a : ι → K) (i : ι) :
    Sigma.ι F i ≫ coproductDiagonal F a = a i • Sigma.ι F i := by
  simp [coproductDiagonal]

@[simp]
theorem coproductDiagonal_one : coproductDiagonal F (fun _ => (1 : K)) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro i
  simp

@[simp]
theorem coproductDiagonal_zero : coproductDiagonal F (fun _ => (0 : K)) = 0 := by
  apply Sigma.hom_ext
  intro i
  simp

theorem coproductDiagonal_add (a b : ι → K) :
    coproductDiagonal F (fun i => a i + b i) = coproductDiagonal F a + coproductDiagonal F b := by
  apply Sigma.hom_ext
  intro i
  simp [add_smul]

theorem coproductDiagonal_comp (a b : ι → K) :
    coproductDiagonal F a ≫ coproductDiagonal F b =
      coproductDiagonal F (fun i => a i * b i) := by
  apply Sigma.hom_ext
  intro i
  simp [smul_smul]

/-- The inverse is constructed componentwise, so no uniform bound on the
scalar inverses is needed. -/
def coproductDiagonalIso (a : ι → K) (ha : ∀ i, a i ≠ 0) : (∐ F) ≅ ∐ F where
  hom := coproductDiagonal F a
  inv := coproductDiagonal F (fun i => (a i)⁻¹)
  hom_inv_id := by
    rw [coproductDiagonal_comp]
    simp only [mul_inv_cancel₀ (ha _)]
    exact coproductDiagonal_one F
  inv_hom_id := by
    rw [coproductDiagonal_comp]
    simp only [inv_mul_cancel₀ (ha _)]
    exact coproductDiagonal_one F

/-- Projection onto any subset of the summands. -/
def coproductSubsetProjector (D : Set ι) : (∐ F) ⟶ ∐ F :=
  coproductDiagonal F (fun i => if i ∈ D then (1 : K) else 0)

@[reassoc (attr := simp)]
theorem ι_coproductSubsetProjector (D : Set ι) (i : ι) :
    Sigma.ι F i ≫ coproductSubsetProjector (K := K) F D =
      if i ∈ D then Sigma.ι F i else 0 := by
  simp only [coproductSubsetProjector, ι_coproductDiagonal]
  split_ifs <;> simp

theorem coproductSubsetProjector_comp (D E : Set ι) :
    coproductSubsetProjector (K := K) F D ≫ coproductSubsetProjector (K := K) F E =
      coproductSubsetProjector (K := K) F (D ∩ E) := by
  apply Sigma.hom_ext
  intro i
  by_cases hD : i ∈ D <;> by_cases hE : i ∈ E <;> simp [hD, hE]

theorem coproductSubsetProjector_idempotent (D : Set ι) :
    coproductSubsetProjector (K := K) F D ≫ coproductSubsetProjector (K := K) F D =
      coproductSubsetProjector (K := K) F D := by
  rw [coproductSubsetProjector_comp, Set.inter_self]

theorem coproductSubsetProjector_compl (D : Set ι) :
    coproductSubsetProjector (K := K) F D + coproductSubsetProjector (K := K) F Dᶜ = 𝟙 _ := by
  apply Sigma.hom_ext
  intro i
  by_cases hi : i ∈ D <;> simp [hi]

/-- A finite partition gives a complete family of algebraic projectors. -/
theorem sum_coproductSubsetProjector {α : Type*} [Fintype α]
    (D : α → Set ι) (hD : ∀ i, ∃! j, i ∈ D j) :
    (∑ j, coproductSubsetProjector (K := K) F (D j)) = 𝟙 _ := by
  apply Sigma.hom_ext
  intro i
  obtain ⟨j, hj, hj'⟩ := hD i
  simp only [Preadditive.comp_sum, ι_coproductSubsetProjector, Category.comp_id]
  rw [Finset.sum_eq_single j]
  · simp [hj]
  · intro l _ hlj
    rw [ite_eq_right (fun hl => hlj (hj' l hl))]
  · simp

end

end Submission.Lib.HS304SheafCharacters
