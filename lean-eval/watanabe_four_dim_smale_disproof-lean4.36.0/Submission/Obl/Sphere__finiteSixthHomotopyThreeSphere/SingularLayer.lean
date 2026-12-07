import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.ClassHomotopy
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.CoverCocycle
import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.PostnikovCocycle
import Submission.Lib.SingularPointedClasses

/-! # The homology of each singular Postnikov layer -/

open CategoryTheory Opposite SSet
open scoped Simplicial
open Submission.Lib.KanPostnikovSection Submission.Lib.SimplicialConnectedCover
open Submission.Lib.SingularPointedClasses

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

noncomputable section

variable {X : Type} [TopologicalSpace X] (x : X) (n : ℕ)

private abbrev coverBase := coverPoint (vertex x) (n+1)

/-- The class cocycle on the connected cover detects equality of pointed
simplicial homotopy classes in its first possible nonconstant degree. -/
theorem coverCocycle_separates (a b : (singularCover x (n+1)).PtSimplex (n+2) (coverBase x n))
    (h : (coverCocycle x n).value (SSet.yonedaEquiv a.map) =
      (coverCocycle x n).value (SSet.yonedaEquiv b.map)) : a.homotopyClass = b.homotopyClass := by
  let a' := forgetPointed (vertex x) (n+1) a
  let b' := forgetPointed (vertex x) (n+1) b
  obtain ⟨H⟩ := simplexValue_homotopicRel (x := x) (n := n) (connectedCover (vertex x) (n+1))
    (fun s ↦ congrArg Subtype.val (cover_simplex_eq _ _ le_rfl s))
    (SSet.yonedaEquiv a.map) (SSet.yonedaEquiv b.map) h
  have T : (evalPointed (X := TopCat.of X) x a').HomotopyRel (evalPointed x b') (sides (n+2)) := by
    exact H
  have Hs : a'.Homotopy b' := singularHomotopyOfRel (X := TopCat.of X) (n := n+2) x (a := a') (b := b') T
  have hab : a'.homotopyClass = b'.homotopyClass := Quot.sound ⟨Hs⟩
  exact (coverPointedClassesEquiv (vertex x) (n+1) (Nat.lt_succ_self _)).injective
    (a₁ := a.homotopyClass) (a₂ := b.homotopyClass) hab

/-- The reduced singular Postnikov layer maps to the cocycles with coefficients
in the cubical homotopy group by a map lifting against all monomorphisms. -/
theorem singularLayer_rlp :
    (MorphismProperty.monomorphisms SSet).rlp (CocycleFibration.descend (coverCocycle x n)).classify := by
  let : KanComplex (sing (X := X)) := singular_kanComplex _
  let : KanComplex (singularCover x (n+1)) := cover_kanComplex _ _
  exact CocycleFibration.descend_rlp _ (coverBase x n) (fun _ hm ↦ cover_subsingleton _ _ hm)
    (coverCocycle_onto x n) (coverCocycle_separates x n)

/-- Integral homology of the Postnikov quotient of the (n+1)-reduced singular
complex is the homology of the explicit cocycle model in degree n+2. -/
def singularLayerHomologyIso (j : ℕ) :
    (skeletonQuot (singularCover x (n+1)) (n+2)).homology (ModuleCat.of ℤ ℤ) j ≅
      (CocycleFibration.target (Additive (HomotopyGroup.Pi (n+2) X x)) (n+2)).homology
        (ModuleCat.of ℤ ℤ) j := by
  let f := (CocycleFibration.descend (coverCocycle x n)).classify
  let : IsIso (SSet.homologyMap f (ModuleCat.of ℤ ℤ) j) :=
    Submission.Obl.Postnikov__singleGroupKanHomologyThroughSeven.homologyIso_of_rlp f (singularLayer_rlp x n) j
  exact asIso (SSet.homologyMap f (ModuleCat.of ℤ ℤ) j)

theorem finite_singularLayer_homology [Finite (HomotopyGroup.Pi (n+2) X x)] (j : ℕ) :
    Finite ((skeletonQuot (singularCover x (n+1)) (n+2)).homology (ModuleCat.of ℤ ℤ) (j+1) : ModuleCat ℤ) := by
  have := CocycleFibration.finite_target_homology (Additive (HomotopyGroup.Pi (n+2) X x)) (n+2) j
  exact Finite.of_equiv _ (singularLayerHomologyIso x n (j+1)).symm.toLinearEquiv.toEquiv

end
end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
