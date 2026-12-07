import Submission.Obl.hs304_rational_bicomplex_total_quasiIso.Homology
import ChallengeDeps
/-!
A finite column staircase lifts compatible pairs of total chains. Its two
homology consequences give the quasi-isomorphism on first-quadrant totals.
-/

theorem Submission.hs304_rational_bicomplex_total_quasiIso : ∀ (K L : HomologicalComplex₂ (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) (ComplexShape.down ℕ)) (f : K ⟶ L), (∀ r : ℕ, QuasiIso (f.f r)) → QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.down ℕ)) := by
  intro K L f hf
  exact Submission.Obl.hs304_rational_bicomplex_total_quasiIso.total_quasiIso f hf
