module

public import Mathlib

public section

noncomputable section

namespace Submission.Obl.hs304_em_loop_homology_finite

open CategoryTheory AlgebraicTopology

/-- Integral singular homology with its usual module structure. -/
abbrev IntegralHomology (X : Type) [TopologicalSpace X] (q : ℕ) :=
  (((singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℤ) q).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X))

/-- A path homotopy is a path in the compact-open path space. -/
def pathOfHomotopy {X : Type} [TopologicalSpace X] {x y : X}
    {p q : Path x y} (H : p.Homotopy q) : Path p q where
  toFun := H.eval
  continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
  source' := H.eval_zero
  target' := H.eval_one

/-- Based loops in a simply connected space form a path connected space. -/
theorem loop_pathConnectedSpace {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) : PathConnectedSpace (Path x x) where
  nonempty := ⟨Path.refl x⟩
  joined p q := Nonempty.map pathOfHomotopy (SimplyConnectedSpace.paths_homotopic p q)

/-- Zeroth integral homology is finite for every nonempty path connected space. -/
theorem integralHomology_zero_finite {X : Type} [TopologicalSpace X]
    [PathConnectedSpace X] : Module.Finite ℤ (IntegralHomology X 0) := by
  let e := CategoryTheory.Iso.toLinearEquiv
    (asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ)))
  exact Module.Finite.equiv e.symm

/-- Degree zero of the required conclusion needs only simple connectivity. -/
theorem loop_homology_zero_finite {X : Type} [TopologicalSpace X]
    [SimplyConnectedSpace X] (x : X) : Module.Finite ℤ (IntegralHomology (Path x x) 0) := by
  let := loop_pathConnectedSpace x
  exact integralHomology_zero_finite

end Submission.Obl.hs304_em_loop_homology_finite
