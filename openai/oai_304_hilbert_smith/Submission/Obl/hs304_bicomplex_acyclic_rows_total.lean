import Submission.Obl.hs304_bicomplex_acyclic_rows_total.Staircase
set_option linter.unusedVariables false

/-!
A finite staircase proof of total acyclicity. The component API identifies the
highest nonzero row of a total cycle as a horizontal cycle; row exactness
removes that row by a total boundary, and induction finishes the proof.
-/

theorem Submission.hs304_bicomplex_acyclic_rows_total : ∀ K : HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ), (∀ s t : ℕ, Subsingleton (((HomologicalComplex₂.flip K).X (t)).homology (s))) → ∀ n : ℕ, Subsingleton ((HomologicalComplex₂.total K (ComplexShape.down ℕ)).homology (n)) := by
  intro K hK n
  exact ModuleCat.subsingleton_of_isZero
    ((Submission.Obl.hs304_bicomplex_acyclic_rows_total.total_exactAt K hK n).isZero_homology)
