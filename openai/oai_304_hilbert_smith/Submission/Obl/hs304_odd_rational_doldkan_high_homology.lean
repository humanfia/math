import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_odd_rational_doldkan_high_homology.GammaComparison
import Submission.Obl.hs304_odd_rational_doldkan_high_homology.ExteriorLow
import Submission.Obl.hs304_odd_rational_doldkan_high_homology.SimplicialBar
import Submission.Obl.hs304_doldkan_bar_delooping_comparison
import Submission.Obl.hs304_rational_simplicial_bar_exterior_comparison
import Submission.Obl.hs304_even_doldkan_exterior_acyclic

/-!
Deloop the even single-term rational model and compute the free rational
chains of its classifying nerve through normalized exterior powers.
-/

open CategoryTheory
open Submission.Obl.hs304_odd_rational_doldkan_high_homology

theorem Submission.hs304_odd_rational_doldkan_high_homology : ∀ (j q : ℕ), 2 * j + 3 < q → Subsingleton ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Abelian.DoldKan.Γ.obj ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) (2 * j + 3)).obj (AddCommGrpCat.of ℚ))) (CategoryTheory.forget AddCommGrpCat.{0}))).homology q) := by
  intro j q hq
  let A := CategoryTheory.Abelian.DoldKan.Γ.obj
    ((HomologicalComplex.single (ModuleCat.{0} ℚ) (ComplexShape.down ℕ)
      (2 * j + 2)).obj (ModuleCat.of ℚ ℚ))
  have hfactor (p : Fin (q + 1)) :
      Subsingleton (((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
        (A ⋙ ModuleCat.exteriorPower.functor ℚ p.val)).homology (q - p.val)) := by
    rcases p with ⟨p, hp⟩
    rcases p with _ | p
    · simpa using exterior_zero_homology A q (by omega)
    · rcases p with _ | p
      · exact exterior_one_homology (2 * j + 2) (q - 1) (by omega)
      · exact Submission.hs304_even_doldkan_exterior_acyclic j (p + 2) (q - (p + 2))
          (by omega)
  obtain ⟨eBar⟩ := Submission.hs304_rational_simplicial_bar_exterior_comparison A q
  have hBar : Subsingleton
      ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj
        (Submission.Obl.hs304_odd_rational_doldkan_high_homology.barDiagonal A)).homology q) := by
    refine ⟨fun x y => eBar.injective ?_⟩
    funext p
    exact (hfactor p).elim _ _
  obtain ⟨eDeloop⟩ := Submission.hs304_doldkan_bar_delooping_comparison (2 * j + 2) q
  let eModel := (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ)
    (ComplexShape.down ℕ) q).mapIso
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).mapIso
        (rationalModelIso (2 * j + 3)))
  refine ⟨fun x y => eModel.toLinearEquiv.injective (eDeloop.injective ?_)⟩
  exact hBar.elim _ _
