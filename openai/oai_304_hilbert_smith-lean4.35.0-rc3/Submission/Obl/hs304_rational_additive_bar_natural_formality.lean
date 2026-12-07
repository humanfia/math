import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_rational_additive_bar_natural_formality.Assembly
set_option linter.unusedVariables false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

/-!
# Natural rational additive bar formality

The natural wedge projection identifies rational additive-nerve homology with
exterior powers. Its finite-rank calculation uses the accepted product and
bicomplex comparisons; signed bar cycles give surjectivity, and finite-support
lifting extends bijectivity to arbitrary rank.
-/

open Submission.Obl.hs304_rational_additive_bar_natural_formality in
theorem Submission.hs304_rational_additive_bar_natural_formality : ∃ E : CategoryTheory.Functor (ModuleCat.{0} ℚ) (ChainComplex (ModuleCat.{0} ℚ) ℕ), (∀ (V : (ModuleCat.{0} ℚ)) (i j : ℕ), (E.obj V).d i j = 0) ∧ (∀ p : ℕ, Nonempty (CategoryTheory.Functor.comp E (HomologicalComplex.eval (ModuleCat.{0} ℚ) (ComplexShape.down ℕ) p) ≅ ModuleCat.exteriorPower.functor ℚ p)) ∧ ∃ η : (CategoryTheory.Functor.comp (CategoryTheory.Functor.comp (CategoryTheory.forget₂ (ModuleCat.{0} ℚ) AddCommGrpCat.{0}) (CategoryTheory.Functor.comp AddCommGrpCat.toCommGrp (CategoryTheory.Functor.comp (CategoryTheory.forget₂ CommGrpCat.{0} GrpCat.{0}) (CategoryTheory.Functor.comp (CategoryTheory.forget₂ GrpCat.{0} MonCat.{0}) (CategoryTheory.Functor.comp MonCat.toCat CategoryTheory.nerveFunctor))))) ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ))) ⟶ E, ∀ V : (ModuleCat.{0} ℚ), QuasiIso (η.app V) := by
  refine ⟨Bar.exteriorBarComplexFunctor ℚ, ?_, ?_, ?_⟩
  · intro V i j
    simp [Bar.exteriorBarComplexFunctor, Bar.exteriorBarComplex, ChainComplex.of.d]
  · intro p
    exact ⟨exteriorFunctorEvalIso p⟩
  · refine ⟨Bar.nativeExteriorBarNatTrans ℚ, ?_⟩
    intro V
    rw [Bar.nativeExteriorBarNatTrans_quasiIso_iff]
    exact fun n => exteriorMap_bijective V n
