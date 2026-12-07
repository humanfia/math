module

public import Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SubcomplexHurewicz
import all Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere.SubcomplexHurewicz
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexCoordinates
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Representatives
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

/-! # The homotopy class of a singular simplex with constant faces -/

open CategoryTheory Opposite SSet
open scoped Simplicial
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open Mathoverflow1973 FirstHurewicz HigherHurewicz.SimplexGeometry

namespace Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere

noncomputable section

variable {X : Type} [TopologicalSpace X] (x : X) (K : (sing (X := X)).Subcomplex)
    (n : ℕ) (hc : ∀ s : K.toSSet _⦋n+1⦌, s.val = base x (n+1))

/-- Precomposing a based singular simplex with the cube-to-simplex quotient gives its class. -/
public def simplexValue (s : K.toSSet _⦋n+2⦌) : Additive (HomotopyGroup.Pi (n+2) X x) :=
  basedSimplexClass (asBased x K hc s)

public theorem simplexValue_zero (s : K.toSSet _⦋n+2⦌) (hs : s.val = base x (n+2)) :
    simplexValue x K n hc s = 0 := by
  apply congrArg Additive.ofMul
  change Quotient.mk _ _ = Quotient.mk _ _
  apply congrArg (Quotient.mk _)
  apply GenLoop.ext
  intro u
  change (simplexIndexEquiv X (n+2)).symm s.val _ = x
  rw [hs]
  rfl

public theorem simplexValue_closed (s : K.toSSet _⦋n+3⦌) :
    ∑ i : Fin (n+4), (-1 : ℤ)^i.val • simplexValue x K n hc (K.toSSet.δ i s) = 0 :=
  class_boundary x K n hc s

public theorem simplexValue_surjective
    (hf : ∀ p : (sing (X := X)).PtSimplex (n+2) (vertex x), SSet.yonedaEquiv p.map ∈ K.obj _) :
    Function.Surjective (simplexValue x K n hc) :=
  (basedSimplexClass_surjective (n+1) x).comp (asBased_surjective x K hc hf)

end

end Submission.Obl.Sphere__finiteSixthHomotopyThreeSphere
