module

public import Mathlib
import all LeanPool.HopfProblem.HomologyTheory.FirstHurewicz3

namespace Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion

/-- The pinned first Hurewicz theorem, with its canonical singular-homology
type exposed for clients using ordinary imports. -/
public noncomputable def firstHurewiczEquivOfPi1
    {Z : Type} [TopologicalSpace Z] [PathConnectedSpace Z] (z : Z)
    {A : Type} [AddCommGroup A] [Module ℤ A]
    (e : FundamentalGroup Z z ≃* Multiplicative A) :
    (((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ ℤ)).obj (TopCat.of Z)) ≃ₗ[ℤ] A :=
  Mathoverflow1973.FirstHurewicz.singularH1EquivOfPi1 z e

end Submission.Obl.hs304_acyclic_simply_connected_map_fiber_torsion
