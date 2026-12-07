import Mathlib
import Submission.Obl.hs304_acyclic_base_mapping_fiber_homology.Coefficients

namespace Submission.Obl.hs304_acyclic_base_mapping_fiber_homology

/-- A relative homotopy of loops is a path in the actual compact-open loop space. -/
theorem loopSpacePathConnected (B : Type) [TopologicalSpace B]
    [SimplyConnectedSpace B] (b : B) : PathConnectedSpace (Path b b) where
  nonempty := ⟨Path.refl b⟩
  joined p q := by
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
    refine ⟨{ toFun := H.eval
              continuous_toFun := ?_
              source' := H.eval_zero
              target' := H.eval_one }⟩
    exact Path.continuous_uncurry_iff.mp H.continuous

/-- Homotopy invariance reduces contractible-space homology to that of a point. -/
theorem contractibleRationalHomology (X : Type) [TopologicalSpace X]
    [ContractibleSpace X] (n : ℕ) (hn : n ≠ 0) :
    Subsingleton (rationalHomology (TopCat.of X) (ModuleCat.of ℚ ℚ) n) := by
  obtain ⟨e⟩ := ContractibleSpace.hequiv_unit X
  let i := homologyIsoOfHomotopyEquiv e (ModuleCat.of ℚ ℚ) n
  exact ModuleCat.subsingleton_of_isZero
    ((AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
      (ModuleCat.{0} ℚ) n (ModuleCat.of ℚ ℚ) (TopCat.of Unit) hn).of_iso i)

end Submission.Obl.hs304_acyclic_base_mapping_fiber_homology
