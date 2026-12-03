import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_mapping_path_dress_bicomplex
import Submission.Obl.hs304_simply_connected_delooping_homology_finite.Staircase
import Submission.Obl.hs304_bicomplex_zero_column_collapse
import Submission.Obl.hs304_simply_connected_delooping_homology_finite.CoefficientComparison
import Submission.Obl.hs304_simply_connected_delooping_homology_finite.IdentityFiber
set_option linter.unusedVariables false

/-!
# `Submission.hs304_simply_connected_delooping_homology_finite`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_simply_connected_delooping_homology_finite`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_simply_connected_delooping_homology_finite/`
belong to this obligation.
-/

open CategoryTheory AlgebraicTopology
open Submission.Lib.HS304BicomplexChains

namespace Submission.Obl.hs304_simply_connected_delooping_homology_finite

/-- The usual sign on the transposition of a double chain complex. -/
abbrev natDownTotalSymmetry :
    TotalComplexShapeSymmetry (ComplexShape.down ℕ) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ) where
  symm p q := Nat.add_comm q p
  σ p q := (-1 : ℤˣ) ^ (p * q)
  σ_ε₁ := by
    intro p p' hp q
    change p' + 1 = p at hp
    subst p
    dsimp
    simp only [Nat.add_mul, one_mul, pow_add, mul_one]
    exact mul_comm _ _
  σ_ε₂ := by
    intro p q q' hq
    change q' + 1 = q at hq
    subst q
    dsimp
    simp only [Nat.mul_add, mul_one, pow_add, one_mul]
    rw [mul_assoc, Int.units_mul_self, mul_one]

end Submission.Obl.hs304_simply_connected_delooping_homology_finite

open Submission.Obl.hs304_simply_connected_delooping_homology_finite

theorem Submission.hs304_simply_connected_delooping_homology_finite : ∀ (X : Type) [TopologicalSpace X] (x : X), SimplyConnectedSpace X → (∀ q : ℕ, Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (Path x x)))) → ∀ q : ℕ, Module.Finite ℤ (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) (q)).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of (X))) := by
  intro X _ x hX hloop
  let := hX
  let := natDownTotalSymmetry
  obtain ⟨D, hE, hrows, hfiber⟩ := Submission.hs304_mapping_path_dress_bicomplex
    (TopCat.of X) (TopCat.of X) x x (ContinuousMap.id X) rfl hX
  have htotal (n : ℕ) : Module.Finite ℤ ((D.total (ComplexShape.down ℕ)).homology n) := by
    obtain ⟨erow⟩ := Submission.hs304_bicomplex_zero_column_collapse D.flip hrows n
    let e : ((D.total (ComplexShape.down ℕ)).homology n) ≅
        integralHomology (IdentityFiber x) n :=
      (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ)
      (ComplexShape.down ℕ) n).mapIso (D.totalFlipIso (ComplexShape.down ℕ)).symm ≪≫
        erow ≪≫ (hfiber n).some
    have := identityFiberHomologyFinite x n
    exact Module.Finite.equiv e.toLinearEquiv.symm
  have hbottom (p : ℕ) : Module.Finite ℤ (secondPage D p 0) := by
    induction p using Nat.strong_induction_on with
    | h p ih =>
      exact bicomplex_bottom_finite_of_total D p (htotal p)
        (pathLoop_left_columns_finite X x D hE hloop p ih)
  intro q
  have := hbottom q
  exact Module.Finite.equiv (pathLoopBottomIso X x D hE q).toLinearEquiv
