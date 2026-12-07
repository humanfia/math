import Mathlib
import ChallengeDeps
import Submission.Lib.ContactMonopole
import Submission.Lib.MonopoleVortices
import Submission.Obl.Weinstein__interiorSpinorGradients
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.ContactBackground
import Submission.Obl.Weinstein__fixedDegreeCriticalFamily.WindowTransport
import Submission.Obl.Weinstein__contactTangentFraming
import Submission.Obl.Weinstein__contactFloerClassRepresentatives
import Submission.Obl.Weinstein__chargeBoundInFixedGrading
import Submission.Obl.Weinstein__framedPrimitivePairing

open Submission.Obl.Weinstein__fixedDegreeCriticalFamily

theorem Submission.Weinstein.fixedDegreeCriticalFamily : ∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] (H : Type*) [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ((⊤ : ENat) : WithTop ENat) M] [T2Space M] [CompactSpace M] [ConnectedSpace M] [Fact (Module.finrank ℝ E = 3)] [I.Boundaryless] [MeasurableSpace M] [BorelSpace M] (a : @LeanEval.Geometry.WeinsteinConjecture3DProblem.OneForm E H M _ _ _ _ _ I _) (da : @LeanEval.Geometry.WeinsteinConjecture3DProblem.TwoForm E H M _ _ _ _ _ I _) (R : ∀ x : M, TangentSpace I x) (c : Submission.Lib.ContactMonopole.BoxCover I M), LeanEval.Geometry.WeinsteinConjecture3DProblem.IsContactForm3 I a da → LeanEval.Geometry.WeinsteinConjecture3DProblem.IsReebVectorField I a da R → (∀ i : Fin c.size, ∃ τ : ℝ, 0 < τ ∧ Submission.Lib.ContactMonopole.ReebChart I R τ (c.chart i)) → ∃ (S : Set ℝ) (action energy : ℝ → ℝ) (μ : MeasureTheory.Measure M) (m : ℝ → M → ℝ) (r₀ C δ : ℝ), Submission.Lib.ContactMonopole.ActionBranches S action energy ∧ MeasureTheory.IsFiniteMeasure μ ∧ 1 ≤ C ∧ 0 < δ ∧ (∀ r : ℝ, r₀ ≤ r → r ∉ S → Submission.Lib.ContactMonopole.CurvaturePairing I c C r (energy r) (r * energy r - action r) ∧ Continuous (m r) ∧ (∀ x : M, |m r x| ≤ 1 + C / r) ∧ (∃ x : M, m r x ≤ 1 - δ) ∧ r * (∫ x, 1 - (m r x) ^ 2 ∂μ) ≤ C * (1 + energy r)) ∧ ∀ (τ : ℝ) (e : OpenPartialHomeomorph Submission.Lib.MonopoleVortices.BoxSpace M), 0 < τ → Submission.Lib.ContactMonopole.ReebChart I R τ e → ∃ (J : NNReal) (q : Submission.Lib.ContactMonopole.BoxFrame) (K : ℝ), 0 < K ∧ (MeasureTheory.volume.restrict Submission.Lib.MonopoleVortices.box).map e ≤ (J : ENNReal) • μ ∧ ∀ r : ℝ, r₀ ≤ r → r ∉ S → ∃ u : Submission.Lib.ContactMonopole.Field, Submission.Lib.ContactMonopole.FieldEquations τ q K r u ∧ ∀ p ∈ Submission.Lib.MonopoleVortices.box, ‖u.α p‖ = m r (e p) := by
  intro E _ _ _ H _ I M _ _ _ _ _ _ _ _ _ _ a da R c ha hR hc
  obtain ⟨V, hV⟩ := Submission.Weinstein.contactTangentFraming E H I M a da ha
  obtain ⟨g⟩ := background_of_independent ha c V hV
  obtain ⟨h, hclasses⟩ := Submission.Weinstein.contactFloerClassRepresentatives E H I M a da c g ha
  exact fixedDegreeCriticalFamily_of_grading ha hR hc g h hclasses
    (gradingDeficit_of_spectral_transport g h ha hR hc (near_unit_transport g))
    (Submission.Weinstein.chargeBoundInFixedGrading E H I M a c g h)
