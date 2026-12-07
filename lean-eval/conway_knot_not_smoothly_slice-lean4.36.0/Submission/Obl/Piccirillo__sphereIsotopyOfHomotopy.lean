import ChallengeDeps
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Germs
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.Normalize
import Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy.LiftIsotopy

/-! A homeomorphism of the two-sphere homotopic to the identity is isotopic to it.
In normalized planar coordinates the logarithmic lift has positive deck shift.
Anisotropic dilation contracts this lift, and agreement in an exponential chart
transfers the isotopy to the original map. -/

open LeanEval.KnotTheory
open Submission.Obl.Piccirillo__sphereIsotopyOfHomotopy

theorem Submission.Piccirillo.sphereIsotopyOfHomotopy :
    ∀ b : Metric.sphere (0 : R3) 1 ≃ₜ Metric.sphere (0 : R3) 1,
      ContinuousMap.Homotopic (ContinuousMap.id (Metric.sphere (0 : R3) 1)) ⟨b, b.continuous⟩ →
      ContinuousMap.HomotopicWith (ContinuousMap.id (Metric.sphere (0 : R3) 1)) ⟨b, b.continuous⟩
        (fun f => Function.Bijective f) := by
  intro b hb
  let e : Metric.sphere (0 : R3) 1 ≃ₜ OnePoint ℂ := (onePointEquivSphereOfFinrankEq (by simp)).symm
  apply ContinuousMap.HomotopicWith.symm
  refine sphere_isotopy_of_normalized ?_ e b hb.symm
  intro f h₀ h₁ hf
  obtain ⟨F, hF₀, hq, hi⟩ := exists_isotopic_lift f h₀ h₁ hf
  exact isotopic_of_exponential_lift f F hF₀ hq hi.symm
