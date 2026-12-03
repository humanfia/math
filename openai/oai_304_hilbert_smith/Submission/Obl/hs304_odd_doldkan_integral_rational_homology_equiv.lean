import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_doldkan_positive_multiplication_homology_iso
import Submission.Obl.hs304_doldkan_homology_sequential_colimits
import Submission.Obl.hs304_odd_doldkan_integral_rational_homology_equiv.Factorial
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false

/-!
# `Submission.hs304_odd_doldkan_integral_rational_homology_equiv`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_odd_doldkan_integral_rational_homology_equiv`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_odd_doldkan_integral_rational_homology_equiv/`
belong to this obligation.
-/

open CategoryTheory Limits

noncomputable section

namespace Submission.Obl.hs304_odd_doldkan_integral_rational_homology_equiv

/-- Rational free-chain homology of the single-term Dold--Kan model. -/
abbrev modelHomology (n q : ℕ) : AddCommGrpCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) n) ⋙
    Abelian.DoldKan.Γ ⋙
    (Functor.whiskeringRight SimplexCategoryᵒᵖ AddCommGrpCat.{0} (Type 0)).obj
      (forget AddCommGrpCat.{0}) ⋙
    SSet.homologyFunctor (ModuleCat.of ℚ ℚ) q

/-- Colimit comparison in every positive model degree. -/
theorem factorial_model_equiv (n q : ℕ) (hn : 0 < n) :
    Nonempty ((modelHomology n q).obj (AddCommGrpCat.of ℤ) ≃ₗ[ℚ]
      (modelHomology n q).obj (AddCommGrpCat.of ℚ)) := by
  let H := modelHomology n q
  have : PreservesColimitsOfShape ℕ H :=
    Submission.hs304_doldkan_homology_sequential_colimits n q
  have hstep (k : ℕ) :
      IsIso ((factorialDiagram ⋙ H).map (homOfLE (Nat.le_succ k))) := by
    change IsIso (H.map (factorialDiagram.map (homOfLE (Nat.le_succ k))))
    rw [factorialDiagram, Functor.ofSequence_map_homOfLE_succ]
    exact Submission.hs304_doldkan_positive_multiplication_homology_iso
      n (k + 2) q hn (by omega)
  have hstart (k : ℕ) :
      IsIso ((factorialDiagram ⋙ H).map (homOfLE (Nat.zero_le k))) := by
    induction k with
    | zero =>
        change IsIso ((factorialDiagram ⋙ H).map (𝟙 (0 : ℕ)))
        infer_instance
    | succ k ih =>
        have hcomp : homOfLE (Nat.zero_le (k + 1)) =
            homOfLE (Nat.zero_le k) ≫ homOfLE (Nat.le_succ k) := Subsingleton.elim _ _
        rw [hcomp, Functor.map_comp]
        have := ih
        have := hstep k
        infer_instance
  have hc : (factorialDiagram ⋙ H).IsEventuallyConstantFrom 0 := by
    intro k f
    have hf : f = homOfLE (Nat.zero_le k) := Subsingleton.elim _ _
    rw [hf]
    exact hstart k
  have : IsIso (H.map (colimit.ι factorialDiagram 0)) :=
    hc.isIso_ι_of_isColimit (isColimitOfPreserves H (colimit.isColimit factorialDiagram))
  obtain ⟨e⟩ := factorialColimit_equiv
  let i : H.obj (AddCommGrpCat.of ℤ) ≅ H.obj (AddCommGrpCat.of ℚ) :=
    asIso (H.map (colimit.ι factorialDiagram 0)) ≪≫
      H.mapIso (AddEquiv.toAddCommGrpIso e.toAddEquiv)
  exact ⟨i.toLinearEquiv⟩

end Submission.Obl.hs304_odd_doldkan_integral_rational_homology_equiv

theorem Submission.hs304_odd_doldkan_integral_rational_homology_equiv : ∀ (j q : ℕ), Nonempty (((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Abelian.DoldKan.Γ.obj ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) (2 * j + 3)).obj (AddCommGrpCat.of ℤ))) (CategoryTheory.forget AddCommGrpCat.{0}))).homology q) ≃ₗ[ℚ] ((((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj (ModuleCat.of ℚ ℚ)).obj (CategoryTheory.Functor.comp (CategoryTheory.Abelian.DoldKan.Γ.obj ((HomologicalComplex.single AddCommGrpCat.{0} (ComplexShape.down ℕ) (2 * j + 3)).obj (AddCommGrpCat.of ℚ))) (CategoryTheory.forget AddCommGrpCat.{0}))).homology q)) := by
  intro j q
  exact Submission.Obl.hs304_odd_doldkan_integral_rational_homology_equiv.factorial_model_equiv
    (2 * j + 3) q (by omega)
