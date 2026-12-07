module

public import Mathlib
public import LeanPool.HopfProblem.HomologyTheory.SphereHomology3
import all Submission.Obl.hs304_as_sphere_homology_detection.Rational

/-!
# Rational sphere homology

We use the accepted integral-to-rational homology comparison from o035 and the
pinned integral sphere homology calculation.
-/

public section

namespace Submission.Obl.hs304_odd_em_rational_homology_comparison

open CategoryTheory Limits AlgebraicTopology
open Mathoverflow1973

noncomputable section

/-- Vanishing integral singular homology implies vanishing rational homology. -/
theorem rationalHomology_isZero_of_integral (X : Type) [TopologicalSpace X] (q : ℕ)
    [Subsingleton (SingularMayerVietoris.SingularHomology X q)] :
    IsZero (((singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) q).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)) := by
  rw [IsZero.iff_id_eq_zero]
  have hZ : HomologicalComplex.homologyMap
      (FirstHurewicz.singularChainMap (ContinuousMap.id X)) q = 0 := by
    apply ModuleCat.hom_ext
    ext a
    exact Subsingleton.elim _ _
  have hQ := Submission.Obl.hs304_as_sphere_homology_detection.rational_map_eq_zero_of_integral
    (ContinuousMap.id X) q hZ
  simpa using hQ

/-- A positive-dimensional sphere has no rational homology outside degree zero
and its dimension. -/
theorem rationalSphereHomology_isZero (n q : ℕ) (hq : q ≠ 0) (hqn : q ≠ n + 1) :
    IsZero (((singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) q).obj
      (ModuleCat.of ℚ ℚ)).obj
        (TopCat.of ↥(Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 2))) 1))) := by
  have := SphereHomology.unitSphere_homology_subsingleton n q hq hqn
  exact rationalHomology_isZero_of_integral _ q

end

end Submission.Obl.hs304_odd_em_rational_homology_comparison
