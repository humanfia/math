import Mathlib
import ChallengeDeps
import Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle.NormedSystems
import Submission.Obl.SphereFlow__PIC2__pic2_invariance_tangency
set_option linter.unusedVariables false

/-!
# `Submission.SphereFlow.Hamilton.compact_tensor_maximum_principle`

The compact maximum principle is proved for finite-dimensional normed spaces in
`NormedSystems`. Hamilton's tensor reaction is a smooth polynomial, as established
in the accepted tangency obligation. Their combination gives the frozen statement.
-/

theorem Submission.SphereFlow.Hamilton.compact_tensor_maximum_principle : ∀ (n : ℕ) {K : Type*} [TopologicalSpace K] [CompactSpace K] (b : ℝ) (u P : ℝ → K → Fin n → Fin n → Fin n → Fin n → ℝ) (F : Set (Fin n → Fin n → Fin n → Fin n → ℝ)), IsClosed F → Convex ℝ F → (∀ (R : ℝ → Fin n → Fin n → Fin n → Fin n → ℝ) (c : ℝ), R 0 ∈ F → (∀ s ∈ Set.Icc 0 c, HasDerivWithinAt R (fun i j k l => ∑ p, ∑ q, (R s i j p q * R s k l p q + 2 * R s i p k q * R s j p l q - 2 * R s i p l q * R s j p k q)) (Set.Icc 0 c) s) → ∀ s ∈ Set.Icc 0 c, R s ∈ F) → ContinuousOn (fun p : ℝ × K => u p.1 p.2) (Set.Icc (0 : ℝ) b ×ˢ Set.univ) → (∀ s ∈ Set.Ioc (0 : ℝ) b, ∀ z : K, HasDerivWithinAt (fun r : ℝ => u r z) (P s z + (fun i j k l => ∑ p, ∑ q, (u s z i j p q * u s z k l p q + 2 * u s z i p k q * u s z j p l q - 2 * u s z i p l q * u s z j p k q))) (Set.Icc (0 : ℝ) b) s) → (∀ s ∈ Set.Ioc (0 : ℝ) b, ∀ z : K, ∀ L : (Fin n → Fin n → Fin n → Fin n → ℝ) →L[ℝ] ℝ, (∀ w : K, L (u s w) ≤ L (u s z)) → L (P s z) ≤ 0) → (∀ z : K, u 0 z ∈ F) → ∀ s ∈ Set.Icc (0 : ℝ) b, ∀ z : K, u s z ∈ F := by
  intro n K _ _ b u P F hF hcv hinv hu hder hP hinit
  exact Submission.Obl.SphereFlow__Hamilton__compact_tensor_maximum_principle.invariant_normed
    (Submission.Obl.SphereFlow__PIC2__pic2_invariance_tangency.hamiltonQ n)
    (Submission.Obl.SphereFlow__PIC2__pic2_invariance_tangency.contDiff_hamiltonQ n)
    b u P F hF hcv hinv hu hder hP hinit
