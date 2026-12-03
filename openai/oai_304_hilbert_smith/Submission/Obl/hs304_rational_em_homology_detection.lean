import Mathlib
import ChallengeDeps
import Submission.Obl.hs304_rational_em_homology_detection.SingularAlgebra
import Submission.Obl.hs304_rational_em_homology_detection.Bridge
import Submission.Obl.hs304_polyhedral_primary_obstruction
import Submission.Obl.hs304_polyhedral_higher_extension
set_option linter.unusedVariables false

/-!
# `Submission.hs304_rational_em_homology_detection`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.hs304_rational_em_homology_detection`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/hs304_rational_em_homology_detection/`
belong to this obligation.

The children's prefix-minimum coordinate interface is adapted from
`LeanPool.HopfProblem`, file `LeanPool/HopfProblem/Hurewicz/HigherHurewicz1.lean`,
`HigherHurewicz.SimplexGeometry.simplexQuotient`. Its statement uses only Mathlib
primitives; Bridge.lean supplies the complete normalized target cocycle from that project.
-/

theorem Submission.hs304_rational_em_homology_detection : ∀ (d : ℕ) (Y : Type) [TopologicalSpace Y], PathConnectedSpace Y → (∀ (y : Y) (m : ℕ), m ≠ d + 2 → Subsingleton (HomotopyGroup.Pi m Y y)) → (∀ y : Y, Nonempty (HomotopyGroup.Pi (d + 2) Y y ≃* Multiplicative ℚ)) → ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)), Set.Finite K.faces → ∀ h : C(↥K.space, Y), ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) (d + 2)).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom h) = 0 → h.Nullhomotopic := by
  classical
  intro d Y _ hpath hother hmain N K hK h hh
  let y : Y := Classical.choice hpath.nonempty
  obtain ⟨e⟩ := hmain y
  obtain ⟨q, hq, c, hc, hnorm⟩ :=
    Submission.Obl.hs304_rational_em_homology_detection.normalized_cocycle_exists
      d Y hpath (fun y m hm => hother y m (ne_of_lt hm)) y e
  obtain ⟨g, hg, hgsk⟩ :=
    Submission.hs304_polyhedral_primary_obstruction d Y hpath
      (fun y m hm => hother y m (ne_of_lt hm)) y e q hq c hc hnorm N K hK h
      (Submission.Obl.hs304_rational_em_homology_detection.rational_cocycle_pullback
        h (d + 1) hh c hc)
  obtain ⟨z, hz⟩ :=
    Submission.hs304_polyhedral_higher_extension d Y
      (fun y m hm => hother y m (ne_of_gt hm)) y N K hK g hgsk
  exact ⟨z, hg.trans hz⟩
