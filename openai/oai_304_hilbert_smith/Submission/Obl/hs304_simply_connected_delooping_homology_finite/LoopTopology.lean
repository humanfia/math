import Mathlib

namespace Submission.Obl.hs304_simply_connected_delooping_homology_finite

open CategoryTheory Limits AlgebraicTopology

noncomputable section

variable {X : Type*} [TopologicalSpace X]

/-- A relative homotopy of paths is a path in their compact-open path space. -/
def homotopyPath {x y : X} {p q : Path x y} (H : p.Homotopy q) : Path p q where
  toFun := H.eval
  continuous_toFun := Path.continuous_uncurry_iff.mp H.continuous
  source' := H.eval_zero
  target' := H.eval_one

/-- Simple connectivity makes the genuine based loop space path connected. -/
local instance loopPathConnected [SimplyConnectedSpace X] (x : X) : PathConnectedSpace (Path x x) where
  nonempty := ⟨Path.refl x⟩
  joined p q := by
    obtain ⟨H⟩ := SimplyConnectedSpace.paths_homotopic p q
    exact ⟨homotopyPath H⟩

variable (X : Type) [TopologicalSpace X]

/-- The degree-zero coefficient augmentation is an isomorphism for every
path-connected space. -/
def homologyZeroIso [PathConnectedSpace X] :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj (TopCat.of X) ≅
      ModuleCat.of ℤ ℤ :=
  asIso ((TopCat.of X).singularHomology₀ε (ModuleCat.of ℤ ℤ))

/-- In particular, the coefficient module in the bottom row of the path-loop
spectral sequence is the rank-one free module. -/
def loopHomologyZeroIso [SimplyConnectedSpace X] (x : X) :
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) 0).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of (Path x x)) ≅ ModuleCat.of ℤ ℤ :=
  homologyZeroIso (Path x x)

end

end Submission.Obl.hs304_simply_connected_delooping_homology_finite
