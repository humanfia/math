import Submission.Obl.hs304_simply_connected_delooping_homology_finite.Coefficients
import Submission.Obl.hs304_simply_connected_delooping_homology_finite.LoopTopology
import Submission.Lib.HS304BicomplexChains

namespace Submission.Obl.hs304_simply_connected_delooping_homology_finite

open CategoryTheory Limits AlgebraicTopology
open Submission.Lib.HS304BicomplexChains

set_option backward.isDefEq.respectTransparency false

noncomputable section

variable (X : Type) [TopologicalSpace X] [SimplyConnectedSpace X] (x : X)
  (D : Bicomplex (R := ℤ))
  (hE : ∀ p q : ℕ, Nonempty (secondPage D p q ≅
    ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Path x x)))).obj (TopCat.of X)))

/-- The bottom row in a path-loop coefficient comparison is integral homology
of the base. -/
def pathLoopBottomIso (p : ℕ) :
    secondPage D p 0 ≅
      ((singularHomologyFunctor (ModuleCat.{0} ℤ) p).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of X) :=
  (hE p 0).some ≪≫ (coefficientHomology (TopCat.of X) p).mapIso
    (loopHomologyZeroIso X x)

include hE in
/-- Lower finite bottom-row entries and finite loop homology imply finiteness
of all corresponding lower-column second-page entries. -/
theorem pathLoop_left_columns_finite
    (hloop : ∀ q : ℕ, Module.Finite ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Path x x))))
    (p : ℕ) (hbottom : ∀ a < p, Module.Finite ℤ (secondPage D a 0)) :
    ∀ a q : ℕ, a < p → Module.Finite ℤ (secondPage D a q) := by
  intro a q ha
  have hbase (i : ℕ) (hi : i ≤ a) : Module.Finite ℤ
      ((coefficientHomology (TopCat.of X) i).obj (ModuleCat.of ℤ ℤ)) := by
    have := hbottom i (by omega)
    exact Module.Finite.equiv (pathLoopBottomIso X x D hE i).toLinearEquiv
  have := hloop q
  have : Module.Finite ℤ
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) a).obj
        (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
          (TopCat.of (Path x x)))).obj (TopCat.of X)) :=
    homology_finite_coefficients (TopCat.of X) a hbase
      (((singularHomologyFunctor (ModuleCat.{0} ℤ) q).obj (ModuleCat.of ℤ ℤ)).obj
        (TopCat.of (Path x x)))
  exact Module.Finite.equiv (hE a q).some.toLinearEquiv.symm

end

end Submission.Obl.hs304_simply_connected_delooping_homology_finite
