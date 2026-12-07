-- Copied from qinz1yang/differential-geometry@fd2f07fb (Apache-2.0; see NOTICE and
-- LICENSES/differential-geometry/): DifferentialGeometry/Topology/Homology/HomotopyEquivalence.lean, DifferentialGeometry/Topology/Homology/BettiNumber.lean.
-- Changed: module names DifferentialGeometry.* -> Submission.DG.* in imports and `from`; `set_option maxSynthPendingDepth 3` (the library's lakefile option) added; files concatenated in import order, each in its own `section`.
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Topology.Homotopy.Equiv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

set_option maxSynthPendingDepth 3

-- ====== begin DifferentialGeometry/Topology/Homology/HomotopyEquivalence.lean ======
section


open CategoryTheory AlgebraicTopology

namespace DifferentialGeometry.Homology

universe u

theorem isIso_singularHomologyMap_of_homotopyEquiv
    {k : Type u} [Ring k] (R : ModuleCat.{u} k) {X Y : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) :
    IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj R).map (TopCat.ofHom e.toFun)) := by
  let H := (singularHomologyFunctor (ModuleCat.{u} k) n).obj R
  refine ⟨⟨H.map (TopCat.ofHom e.invFun), ?_, ?_⟩⟩
  · rw [← Functor.map_comp]
    have h : TopCat.Homotopy (TopCat.ofHom e.toFun ≫ TopCat.ofHom e.invFun) (𝟙 X) :=
      e.left_inv.some
    exact (h.congr_homologyMap_singularChainComplexFunctor R n).trans (H.map_id X)
  · rw [← Functor.map_comp]
    have h : TopCat.Homotopy (TopCat.ofHom e.invFun ≫ TopCat.ofHom e.toFun) (𝟙 Y) :=
      e.right_inv.some
    exact (h.congr_homologyMap_singularChainComplexFunctor R n).trans (H.map_id Y)

end DifferentialGeometry.Homology
end
-- ====== end DifferentialGeometry/Topology/Homology/HomotopyEquivalence.lean ======

-- ====== begin DifferentialGeometry/Topology/Homology/BettiNumber.lean ======
section


open CategoryTheory AlgebraicTopology

namespace DifferentialGeometry.Homology

universe u

noncomputable def bettiNumber (k : Type u) [Field k] (X : TopCat.{u}) (n : ℕ) : ℕ :=
  Module.finrank k (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X)

theorem bettiNumber_eq_of_isIso (k : Type u) [Field k] {X Y : TopCat.{u}}
    (n : ℕ) (f : X ⟶ Y)
    [IsIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map f)] :
    bettiNumber k X n = bettiNumber k Y n :=
  (asIso (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).map
      f)).toLinearEquiv.finrank_eq

theorem bettiNumber_eq_of_homotopyEquiv (k : Type u) [Field k] {X Y : TopCat.{u}}
    (e : ContinuousMap.HomotopyEquiv X Y) (n : ℕ) : bettiNumber k X n = bettiNumber k Y n := by
  let _ := isIso_singularHomologyMap_of_homotopyEquiv (ModuleCat.of k k) e n
  exact bettiNumber_eq_of_isIso k n (TopCat.ofHom e.toFun)

noncomputable def bettiOne (X : Type) [TopologicalSpace X] : ℕ :=
  bettiNumber ℚ (TopCat.of X) 1

theorem bettiNumber_zero_of_pathConnectedSpace (k : Type u) [Field k]
    (X : TopCat.{u}) [PathConnectedSpace X] : bettiNumber k X 0 = 1 := by
  have h := (asIso (X.singularHomology₀ε (ModuleCat.of k k))).toLinearEquiv.finrank_eq
  simpa only [bettiNumber, Module.finrank_self] using h

end DifferentialGeometry.Homology
end
-- ====== end DifferentialGeometry/Topology/Homology/BettiNumber.lean ======
