import Submission.Obl.hs304_bicomplex_column_one_obstruction.Assembly
import Submission.Obl.hs304_bicomplex_column_one_obstruction.TotalCoords
import Mathlib.Algebra.Field.Rat

/-!
A representative in bidegree `(1,n)` completes to a total cycle in columns
zero and one. A total-boundary preimage gives a finite staircase. Exactness
of the lower E2 rows corrects its column-two term to a vertical cycle with
the same horizontal image, exhibiting the original E2 class as a boundary.
-/

open Submission.Obl.hs304_bicomplex_column_one_obstruction in
theorem Submission.hs304_bicomplex_column_one_obstruction : ∀ (K : HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (n : ℕ), (∀ s t : ℕ, t < n → Subsingleton ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (t)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology (s))) → Subsingleton ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).homology (n + 1)) → Subsingleton ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (n)).mapHomologicalComplex (ComplexShape.down ℕ)).obj K).homology (1)) := by
  intro K n hE hTot
  apply e2_vanishing_of_boundary_lifts K n
  intro x hx
  obtain ⟨y, hy⟩ := hx
  have hxall : ∀ m, ((K.X 1).d n m).hom x.1 = 0 := by
    intro m
    by_cases h : (ComplexShape.down ℕ).Rel n m
    · rw [← (ComplexShape.down ℕ).next_eq' h]
      exact x.2
    · rw [(K.X 1).shape n m h]
      rfl
  obtain ⟨b, hcol, hrel⟩ := total_boundary_components K n hTot x.1 y hxall hy.symm
  exact e2_boundary_of_family K n hE x b hcol hrel
