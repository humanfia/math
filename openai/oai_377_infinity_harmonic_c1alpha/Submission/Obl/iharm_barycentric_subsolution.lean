import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_barycentric_regular
import Submission.Obl.iharm_barycentric_subsolution.Corollary
import Submission.Obl.iharm_barycentric_subsolution.CommonTimeFromPenalty
set_option linter.unusedVariables false

/-!
# `Submission.iharm_barycentric_subsolution`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_barycentric_subsolution`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_barycentric_subsolution/`
belong to this obligation.
-/

theorem Submission.iharm_barycentric_subsolution : (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] (N : ℕ) (U : Fin N → Set V) (g : Fin N → V → ℝ) (ξ : Fin N → (V →L[ℝ] ℝ) → V) (Ψ : (Fin N → V) → ℝ) (zh : Fin N → V) (c : Fin N → ℝ), (∀ j, IsOpen (U j)) → (∀ j, ContinuousOn (g j) (U j)) → (∀ j, Continuous (ξ j)) → (∀ j, ∀ z ∈ U j, ∀ φ : V → ℝ, ContDiffAt ℝ 2 φ z → φ z = g j z → (∀ᶠ y in nhds z, g j y ≤ φ y) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (ξ j (fderiv ℝ φ z)) (ξ j (fderiv ℝ φ z))) → (∀ j, zh j ∈ U j) → ContDiffAt ℝ 2 Ψ zh → (∀ᶠ z in nhds zh, Finset.univ.sum (fun j => g j (z j)) - Ψ z ≤ Finset.univ.sum (fun j => g j (zh j)) - Ψ zh) → 0 ≤ fderiv ℝ (fderiv ℝ Ψ) zh (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j))) (fun j => c j • ξ j (fderiv ℝ (fun y => Ψ (Function.update zh j y)) (zh j)))) → ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → ∀ f : E × ℝ → ℝ, Continuous f → (∀ z : E × ℝ, ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = f z → (∀ᶠ w in nhds z, f w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) → (∃ G : ℝ, 0 < G ∧ ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |f (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → ∀ c : ℝ, ∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = C z.2 f z - c * z.2 → (∀ᶠ w in nhds z, C w.2 f w - c * w.2 ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) := by
  intro hSR E instNorm instInner instFD d C hd hC f hf hsub hg c z ht φ hφ htouch hupper
  have hsub' : Submission.Seed.IHarm.IsDirSubsolution d Set.univ f := by
    intro w _ ψ hψ hψtouch hψupper
    exact hsub w ψ hψ hψtouch hψupper
  have hct := fun {n : ℕ} (θ : Fin n → ℝ) =>
    Submission.Obl.iharm_barycentric_subsolution.common_time_subsolution_from_penalty
      hSR d hd f hf hsub' θ
  have hc := Submission.Obl.iharm_barycentric_subsolution.barycentric_subsolution_of_common_time
    C f (Submission.iharm_barycentric_regular E C hC f hf hg).2 hct
      c z ht φ hφ htouch hupper
  simpa only [hd] using hc
