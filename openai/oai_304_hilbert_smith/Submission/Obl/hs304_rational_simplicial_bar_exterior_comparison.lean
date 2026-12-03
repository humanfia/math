import Submission.Obl.hs304_rational_additive_bar_natural_formality
import Submission.Obl.hs304_rational_bisimplicial_diagonal_total
import Submission.Obl.hs304_rational_bicomplex_total_quasiIso
import Submission.Obl.hs304_rational_bicomplex_zero_vertical_homology
import Submission.Obl.hs304_rational_simplicial_bar_exterior_comparison.Rows

/-!
The natural levelwise bar comparison is totalized after diagonal/total
Eilenberg--Zilber. Splitting the zero-vertical target and using Mathlib's
normalization homotopy equivalence gives the exterior homology factors.
-/

open CategoryTheory
open scoped Simplicial

namespace Submission.Obl.hs304_rational_simplicial_bar_exterior_comparison

/-- Native categorical nerve of the additive group of a rational module. -/
def additiveNerve : ModuleCat.{0} ℚ ⥤ SSet.{0} :=
  forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0} ⋙
    AddCommGrpCat.toCommGrp ⋙ forget₂ CommGrpCat.{0} GrpCat.{0} ⋙
      forget₂ GrpCat.{0} MonCat.{0} ⋙ MonCat.toCat ⋙ CategoryTheory.nerveFunctor

/-- Rational simplicial chains. -/
noncomputable abbrev rationalChains : SSet.{0} ⥤ ChainComplex (ModuleCat.{0} ℚ) ℕ :=
  (SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)

/-- Alternating faces in the outer direction give a first-quadrant bicomplex. -/
noncomputable abbrev outerComplex :=
  AlgebraicTopology.alternatingFaceMapComplex (ChainComplex (ModuleCat.{0} ℚ) ℕ)

end Submission.Obl.hs304_rational_simplicial_bar_exterior_comparison

open Submission.Obl.hs304_rational_simplicial_bar_exterior_comparison

theorem Submission.hs304_rational_simplicial_bar_exterior_comparison : ∀ (A : CategoryTheory.SimplicialObject (ModuleCat.{0} ℚ)) (q : ℕ), Nonempty (((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Functor.diag SimplexCategoryᵒᵖ) (CategoryTheory.Functor.uncurry.obj (CategoryTheory.Functor.comp A (CategoryTheory.Functor.comp (CategoryTheory.forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}) (CategoryTheory.Functor.comp AddCommGrpCat.toCommGrp (CategoryTheory.Functor.comp (CategoryTheory.forget₂ CommGrpCat.{0} GrpCat.{0}) (CategoryTheory.Functor.comp (CategoryTheory.forget₂ GrpCat.{0} MonCat.{0}) (CategoryTheory.Functor.comp MonCat.toCat CategoryTheory.nerveFunctor))))))))).homology (q)) ≃ₗ[ℚ] (∀ p : Fin (q + 1), (((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj (CategoryTheory.Functor.comp A (ModuleCat.exteriorPower.functor ℚ (p.val)))).homology (q - p.val)))) := by
  classical
  intro A q
  obtain ⟨E, hzero, hgraded, η, hη⟩ :=
    Submission.hs304_rational_additive_bar_natural_formality
  let B := outerComplex.obj (A ⋙ additiveNerve ⋙ rationalChains)
  let T := outerComplex.obj (A ⋙ E)
  let f : B ⟶ T := outerComplex.map (Functor.whiskerLeft A η)
  have hf : ∀ r : ℕ, QuasiIso (f.f r) := fun r => hη (A.obj (Opposite.op ⦋r⦌))
  have : QuasiIso (HomologicalComplex₂.total.map f (ComplexShape.down ℕ)) :=
    Submission.hs304_rational_bicomplex_total_quasiIso B T f hf
  obtain ⟨eDiag⟩ :=
    Submission.hs304_rational_bisimplicial_diagonal_total (A ⋙ additiveNerve) q
  let eTotal := (isoOfQuasiIsoAt
    (HomologicalComplex₂.total.map f (ComplexShape.down ℕ)) q).toLinearEquiv
  have hT : ∀ r i j : ℕ, (T.X r).d i j = 0 :=
    fun r i j => hzero (A.obj (Opposite.op ⦋r⦌)) i j
  obtain ⟨eSplit⟩ := Submission.hs304_rational_bicomplex_zero_vertical_homology T hT q
  let eRows :
      (∀ p : Fin (q + 1), ((HomologicalComplex₂.flip T).X p.val).homology (q - p.val)) ≃ₗ[ℚ]
      (∀ p : Fin (q + 1),
        ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).obj
          (A ⋙ ModuleCat.exteriorPower.functor ℚ p.val)).homology (q - p.val)) :=
    LinearEquiv.piCongrRight fun p =>
      (rowHomologyEquiv (A ⋙ E) p.val (q - p.val)).trans
        (((HomologicalComplex.homologyFunctor (ModuleCat.{0} ℚ) (ComplexShape.down ℕ)
          (q - p.val)).mapIso
            ((AlgebraicTopology.normalizedMooreComplex (ModuleCat.{0} ℚ)).mapIso
              (Functor.isoWhiskerLeft A (Classical.choice (hgraded p.val))))).toLinearEquiv)
  exact ⟨eDiag.trans (eTotal.trans (eSplit.trans eRows))⟩
