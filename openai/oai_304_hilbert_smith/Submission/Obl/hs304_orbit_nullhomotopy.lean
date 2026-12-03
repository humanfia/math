import Mathlib
import ChallengeDeps
import Submission.Lib.HS304LocalInterfaces
import Submission.Lib.HS304OrbitQuotient
import Submission.Obl.hs304_polyhedral_sphere_approx
import Submission.Obl.hs304_orbit_rational_refinement
import Submission.Obl.hs304_finite_odd_sphere_killing

/-!
# Nullhomotopy descent through a p-adic orbit quotient

Approximate the sphere map through a finite polyhedron, refine it until
the rational top homology map vanishes, and apply odd-sphere rationalization.
-/

namespace Submission.Obl.hs304_orbit_nullhomotopy

/-- Transfer a nullhomotopy along a homotopy of continuous maps. -/
theorem nullhomotopic_of_homotopic {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {f g : C(X, Y)}
    (h : f.Homotopic g) (hg : g.Nullhomotopic) : f.Nullhomotopic := by
  obtain ⟨y, hy⟩ := hg
  exact ⟨y, h.trans hy⟩

end Submission.Obl.hs304_orbit_nullhomotopy

theorem Submission.hs304_orbit_nullhomotopy :
    Submission.Lib.HS304LocalInterfaces.OrbitNullhomotopy := by
  intro p hp E _ _ _ _ _ j v hv
  obtain ⟨hcompact, hmetric⟩ :=
    Submission.Lib.HS304OrbitQuotient.compact_metrizable_addOrbitQuotient
      (PadicInt p) E
  have : CompactSpace (Quotient (AddAction.orbitRel (PadicInt p) E)) := hcompact
  have : TopologicalSpace.MetrizableSpace
      (Quotient (AddAction.orbitRel (PadicInt p) E)) := hmetric
  obtain ⟨N, K, a, b, hK, hab⟩ :=
    Submission.hs304_polyhedral_sphere_approx
      (Quotient (AddAction.orbitRel (PadicInt p) E)) (2 * j + 3) v
  have hab_up := hab.comp (ContinuousMap.Homotopic.refl
    (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) E))
  have hnull : ((b.comp a).comp
      (Submission.Lib.HS304LocalInterfaces.orbitMap (PadicInt p) E)).Nullhomotopic :=
    Submission.Obl.hs304_orbit_nullhomotopy.nullhomotopic_of_homotopic
      hab_up.symm hv
  obtain ⟨M, L, a', rho, hL, ha, hrational⟩ :=
    Submission.hs304_orbit_rational_refinement p E (2 * j + 3) (by omega)
      N K hK a b hnull
  obtain ⟨D, hdegree, hD⟩ :=
    Submission.hs304_finite_odd_sphere_killing j M L hL (b.comp rho) hrational
  refine ⟨D, hdegree, ?_⟩
  have hb := (ContinuousMap.Homotopic.refl b).comp ha
  have hv' : v.Homotopic ((b.comp rho).comp a') := by
    simpa only [ContinuousMap.comp_assoc] using hab.trans hb
  have hpost := (ContinuousMap.Homotopic.refl D).comp hv'
  apply Submission.Obl.hs304_orbit_nullhomotopy.nullhomotopic_of_homotopic
    (g := (D.comp (b.comp rho)).comp a')
  · simpa only [ContinuousMap.comp_assoc] using hpost
  · exact hD.comp_left a'
