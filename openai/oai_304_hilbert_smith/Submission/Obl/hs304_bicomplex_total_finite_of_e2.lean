import Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence

theorem Submission.hs304_bicomplex_total_finite_of_e2 :
    ∀ D : HomologicalComplex₂ (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) (ComplexShape.down ℕ),
      (∀ p q : ℕ, Module.Finite ℤ
        ((((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) q).mapHomologicalComplex (ComplexShape.down ℕ)).obj D).homology p)) →
      ∀ n : ℕ, Module.Finite ℤ
        ((HomologicalComplex₂.total D (ComplexShape.down ℕ)).homology n) := by
  intro D hD n
  exact Submission.Obl.hs304_bicomplex_total_finite_of_e2.Convergence.total_homology_finite_of_secondPage D hD n
