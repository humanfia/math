import Submission.Obl.hs304_concrete_character_measures.WeakMeasureCovariance
import Submission.Obl.hs304_concrete_character_measures.NativeEvaluatedSheet
import Submission.Obl.hs304_concrete_character_measures.AcceptedLocalization
import Submission.Obl.hs304_concrete_character_measures.GeometricIsomorphisms

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option linter.style.haveILetI false
set_option maxHeartbeats 2000000

namespace Submission.Obl.hs304_concrete_character_measures

open CategoryTheory TopologicalSpace
open Submission.Lib.HS304SheafWitt Submission.Lib.HS304CharacterGeometry
open Submission.Lib.HS304CharacterLattice Submission.Lib.HS304TestTopology

noncomputable section

local instance weakAssemblyPlane {j : ℕ} (T : Geometry j) : IsIso (planeCoefficientMap T) :=
  GeometricIsomorphisms.planeCoefficientMap_isIso T
local instance weakAssemblyOrbit {j p : ℕ} [Fact p.Prime] (C : Chart j p) : IsIso C.orbitUnit :=
  GeometricIsomorphisms.orbitUnit_isIso C
local instance weakAssemblyKappa {j p : ℕ} [Fact p.Prime] (T : Geometry j) (C : Chart j p)
    (X : TestSpace) (t : C(C.Orbit, X.top)) : IsIso (C.kappa T X t) :=
  GeometricIsomorphisms.kappa_isIso T C X t

/-- The geometric input needed by the corrected integral construction:
the pinned projectors are self-adjoint in one actual nil-kernel evaluation. -/
def EvaluatedAdjointExistence {j : ℕ} (T : Geometry j) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (C : Chart j p) [MetrizableSpace C.Orbit]
    (X : CompactTest) (t : C(C.Orbit, X.space.top)),
    EvaluatedNativeAdjoints T C X.space t

-- This assembly retains the chart adapter and disk argument of the
-- earlier own Assembly.lean; the integral values are now the corrected
-- measures, whose covariance does not require exact native isometries.
/-- Every chart has all the frozen measure laws from evaluated adjoints. -/
theorem chart_measures_of_evaluatedAdjoints
    {j p : ℕ} [Fact p.Prime] (T : Geometry j) (L : LocalizationSystem T)
    (C : Chart j p) [MetrizableSpace C.Orbit]
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hE : EvaluatedAdjointExistence T) :
    ∃ μ : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top) →
        Set (CommGroup.primaryComponent Circle p) → sphereGroup T,
      (∀ u, IsFinitelyAdditive (μ u)) ∧
      (∀ u, ρ (μ u Set.univ) = 4 *
        (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2)
          ((u.comp C.orbitMap).comp C.collapse) : ℚ)) ∧
      (∀ u v : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top), u.Homotopic v →
        ∀ E : Set (CommGroup.primaryComponent Circle p), μ u E = μ v E) ∧
      (∀ (D : C((TestSpace.sphere (2 * j + 3)).top, (TestSpace.sphere (2 * j + 3)).top))
        (u : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
        (E : Set (CommGroup.primaryComponent Circle p)),
        ρ (μ (D.comp u) E) =
          (Submission.Seed.HSPort.hs_newman.sphereDegree (2 * j + 2) D : ℚ) * ρ (μ u E)) ∧
      (∀ k : ℕ, 0 < k → ∀ (V : Set C.Orbit)
        (h : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top)),
        C.HasSheets k V → (∀ y : C.Orbit, y ∉ V → h y = h C.infinity) →
        ∀ (χ : AddChar (ZMod (p ^ k)) (CommGroup.primaryComponent Circle p))
          (a : ZMod (p ^ k)) (E : Set (CommGroup.primaryComponent Circle p)),
          μ h ((fun z => χ a * z) '' E) = μ h E) := by
  let mu (u : C(C.Orbit, (TestSpace.sphere (2 * j + 3)).top))
      (E : Set (CommGroup.primaryComponent Circle p)) : sphereGroup T :=
    nativeEvaluatedIntegralMeasure T L C (sphereTest (2 * j + 3)) u
      (hE p C (sphereTest (2 * j + 3)) u) E
  let nu (u : C(C.Orbit, (sphereDiskTest (2 * j + 3)).top))
      (E : Set (CommGroup.primaryComponent Circle p)) :=
    nativeEvaluatedIntegralMeasure T L C (diskTest (2 * j + 3)) u
      (hE p C (diskTest (2 * j + 3)) u) E
  have : CompactSpace C.Orbit := inferInstance
  refine ⟨mu, ?_, ?_, ?_, ?_, ?_⟩
  · intro u
    exact nativeEvaluatedIntegralMeasure_additive T L C (sphereTest (2 * j + 3)) u
      (hE p C (sphereTest (2 * j + 3)) u)
  · intro u
    have ht := nativeEvaluatedIntegralMeasure_total_four T L C (sphereTest (2 * j + 3)) u
      (hE p C (sphereTest (2 * j + 3)) u)
    change ρ (nativeEvaluatedIntegralMeasure T L C (sphereTest (2 * j + 3)) u
      (hE p C (sphereTest (2 * j + 3)) u) Set.univ) = _
    rw [ht, map_nsmul]
    have h := hρ.2.2 (C.testMap (TestSpace.sphere (2 * j + 3)) u) (sphereUnit T)
    rw [hρ.1, mul_one] at h
    change 4 • ρ (spherePush T (C.testMap (TestSpace.sphere (2 * j + 3)) u) (sphereUnit T)) = _
    rw [h]
    rfl
  · intro u v huv E
    apply sphereMeasure_homotopy_of_disk_covariance T mu nu ?_ ?_ huv E
    · intro w F
      exact (nativeEvaluatedIntegralMeasure_covariance T L C (diskTest (2 * j + 3))
        (sphereTest (2 * j + 3)) w sphereDiskFst
        (hE p C (diskTest (2 * j + 3)) w)
        (hE p C (sphereTest (2 * j + 3)) (sphereDiskFst.comp w)) F).symm
    · intro w F
      exact (nativeEvaluatedIntegralMeasure_covariance T L C (diskTest (2 * j + 3))
        (sphereTest (2 * j + 3)) w sphereDiskSnd
        (hE p C (diskTest (2 * j + 3)) w)
        (hE p C (sphereTest (2 * j + 3)) (sphereDiskSnd.comp w)) F).symm
  · intro D u E
    have hv := nativeEvaluatedIntegralMeasure_covariance T L C (sphereTest (2 * j + 3))
      (sphereTest (2 * j + 3)) u D
      (hE p C (sphereTest (2 * j + 3)) u) (hE p C (sphereTest (2 * j + 3)) (D.comp u)) E
    exact (congrArg ρ hv.symm).trans (hρ.2.2 D (mu u E))
  · intro k hk V h hsheets hcon χ a E
    exact nativeEvaluatedIntegralMeasure_sheet T L C h
      (hE p C (sphereTest (2 * j + 3)) h) k V hsheets hcon χ a E

/-- The exact frozen character-measure conclusion follows from the weaker
evaluated geometric input, with no exact spectral-isometry premise. -/
theorem assemble_measures_of_evaluatedAdjoints {j : ℕ} (T : Geometry j)
    (L : LocalizationSystem T) (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hE : EvaluatedAdjointExistence T) : CharacterMeasures j (sphereGroup T) ρ := by
  unfold CharacterMeasures
  intro p hp W hW hconnected a ca b cb m mq hsquare hsome hinfty c hc1 hc2 hc3
  let C : Chart j p := {
    W := ⟨W, hW⟩
    connected := hconnected
    action := a
    continuousAction := ca
    compactAction := b
    continuousCompactAction := cb
    metrizable := m
    square := hsquare
    action_some := hsome
    fixesInfinity := hinfty
    collapse := c
    collapse_some := hc1
    collapse_outside := hc2
    collapse_infinity := hc3 }
  have : MetrizableSpace C.Orbit := mq
  exact chart_measures_of_evaluatedAdjoints T L C ρ hρ hE

/-- All localization and comparison inputs have been discharged by accepted
results and the corrected covariance construction. -/
theorem characterMeasures_of_evaluatedAdjoints {j : ℕ} (T : Geometry j)
    (ρ : sphereGroup T →+ ℚ) (hρ : IsSphereCoefficient T ρ)
    (hE : EvaluatedAdjointExistence T) : CharacterMeasures j (sphereGroup T) ρ :=
  assemble_measures_of_evaluatedAdjoints T (geometryLocalizationSystem T) ρ hρ hE

end
end Submission.Obl.hs304_concrete_character_measures
