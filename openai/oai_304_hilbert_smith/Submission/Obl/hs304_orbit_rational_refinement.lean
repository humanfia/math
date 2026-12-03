import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Lib.HS304OrbitQuotient
import Submission.Obl.hs304_orbit_rational_refinement.AlexanderSpanier
import Submission.Obl.hs304_as_nullhomotopy_exact
import Submission.Obl.hs304_as_padic_orbit_injective
import Submission.Obl.hs304_as_polyhedral_refinement
import Submission.Obl.hs304_as_sphere_homology_detection
set_option linter.unusedVariables false

/-!
# Rational orbit refinement

The four children are stated using explicit rational local cochains.
The local AlexanderSpanier module abbreviates their formulas and proves
only elementary pullback identities; all substantive topology remains
in the children.
-/

theorem Submission.hs304_orbit_rational_refinement : ∀ (p : ℕ) [Fact p.Prime] (E : Type) [TopologicalSpace E] [CompactSpace E] [TopologicalSpace.MetrizableSpace E] [AddAction (PadicInt p) E] [ContinuousVAdd (PadicInt p) E] (d : ℕ), 1 ≤ d → ∀ (N : ℕ) (K : Geometry.SimplicialComplex ℝ (Fin N → ℝ)), Set.Finite K.faces → ∀ (a : C(Quotient (AddAction.orbitRel (PadicInt p) E), ↥K.space)) (b : C(↥K.space, Submission.Lib.HS304LocalInterfaces.Sphere d)), ((b.comp a).comp (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) E)).Nullhomotopic → ∃ (M : ℕ) (L : Geometry.SimplicialComplex ℝ (Fin M → ℝ)) (a' : C(Quotient (AddAction.orbitRel (PadicInt p) E), ↥L.space)) (rho : C(↥L.space, ↥K.space)), Set.Finite L.faces ∧ ContinuousMap.Homotopic a (rho.comp a') ∧ ((AlgebraicTopology.singularHomologyFunctor.{0, 0, 1} (ModuleCat.{0} ℚ) d).obj (ModuleCat.of ℚ ℚ)).map (TopCat.ofHom (b.comp rho)) = 0 := by
  intro p _ E _ _ _ _ _ d hd N K hK a b hnull
  obtain ⟨hcomp, hmet⟩ :=
    Submission.Lib.HS304OrbitQuotient.compact_metrizable_addOrbitQuotient (PadicInt p) E
  have : CompactSpace (Quotient (AddAction.orbitRel (PadicInt p) E)) := hcomp
  have : TopologicalSpace.MetrizableSpace
      (Quotient (AddAction.orbitRel (PadicInt p) E)) := hmet
  obtain ⟨c, hc, hdetect⟩ := Submission.hs304_as_sphere_homology_detection d hd
  have hcK := Submission.Obl.hs304_orbit_rational_refinement.AlexanderSpanier.isCocycle_pullback b.continuous hc
  have hcY := Submission.Obl.hs304_orbit_rational_refinement.AlexanderSpanier.isCocycle_pullback a.continuous hcK
  have hE := Submission.hs304_as_nullhomotopy_exact E (Submission.Lib.HS304LocalInterfaces.Sphere d)
    d hd c hc ((b.comp a).comp
      (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) E)) hnull
  have hY := Submission.hs304_as_padic_orbit_injective p E d hd
    (Submission.Obl.hs304_orbit_rational_refinement.AlexanderSpanier.pullback a
      (Submission.Obl.hs304_orbit_rational_refinement.AlexanderSpanier.pullback b c)) hcY hE
  obtain ⟨M, L, a', rho, hL, ha, hzero⟩ :=
    Submission.hs304_as_polyhedral_refinement (Quotient (AddAction.orbitRel (PadicInt p) E)) d hd N K hK a
      (Submission.Obl.hs304_orbit_rational_refinement.AlexanderSpanier.pullback b c) hcK hY
  exact ⟨M, L, a', rho, hL, ha, hdetect M L hL (b.comp rho) hzero⟩
