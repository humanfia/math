import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_jensen_extremizing_sequence.Assembly
import Submission.Obl.iharm_jensen_extremizing_sequence.Normalization
import Submission.Obl.iharm_jensen_extremizing_sequence.SpatialRigidity

open Submission.Obl.iharm_jensen_extremizing_sequence
set_option linter.unusedVariables false

/-!
# `Submission.iharm_jensen_extremizing_sequence`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_jensen_extremizing_sequence`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_jensen_extremizing_sequence/`
belong to this obligation.
-/

theorem Submission.iharm_jensen_extremizing_sequence : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 : ℝ) (A : (E × ℝ → ℝ) → Prop) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ v : E × ℝ → ℝ, A v ↔ Continuous v ∧ (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) ∧ ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (x + h, t + ℓ) - v (x, t) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → (∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, A v → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (∃ v : E × ℝ → ℝ, A v ∧ ¬ (∃ (p : E) (q c : ℝ), ∀ (x : E) (t : ℝ), v (x, t) = inner ℝ p x + q * t + c)) → ∃ (κ : ℝ) (u : ℕ → E × ℝ → ℝ), 0 < κ ∧ (∀ k, A (u k) ∧ ((u k) (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |(u k) (h, 1 + ℓ)| ≤ C0) ∧ (∀ (t : ℝ) (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) → Finset.univ.sum θ = 1 → Finset.univ.sum (fun i => θ i * (u k) (y i, t)) - (u k) (Finset.univ.sum (fun i => θ i • y i), t) ≤ κ * Real.sqrt (Finset.univ.sum (fun i => θ i * ‖y i - Finset.univ.sum (fun j => θ j • y j)‖ ^ 2)))) ∧ Filter.Tendsto (fun n => C 1 (u n) (0, 1) - u n (0, 1)) Filter.atTop (nhds (κ ^ 2 / 2)) := by
  intro E _ _ _ C0 A d C hd hA hC hg hnon
  have hmodel : ∀ v, A v ↔ Fitted C0 v := by
    intro v
    simpa only [Fitted, Solution, Fits, direction, hd] using hA v
  have h := sequence_of_frame_and_slice_rigidity C0
    (fun v hv => exists_centered_fittedFrame hv)
    (fun v hv => affine_of_slices hv)
    A hmodel C (fun r f z => hC r f z) hg hnon
  simpa only [Centered, JensenBound, defect, radius, variance, mean] using h
