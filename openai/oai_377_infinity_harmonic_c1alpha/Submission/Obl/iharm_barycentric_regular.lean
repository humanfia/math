import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_barycentric_regular.EnvelopeLimit
import Submission.Obl.iharm_barycentric_regular.Geometry

theorem Submission.iharm_barycentric_regular : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ), (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → ∀ f : E × ℝ → ℝ, Continuous f → (∃ G : ℝ, 0 < G ∧ ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |f (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → ContinuousOn (fun z : E × ℝ => C z.2 f z) {z : E × ℝ | 0 < z.2} ∧ ∀ (s : ℝ) (z : E × ℝ), 0 < s → ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E) (p : E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ C s f z = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * s) ∧ ∀ w : E, f (w, z.2) - ‖w‖ ^ 2 / (2 * s) - inner ℝ p (w - z.1) ≤ C s f z - ‖z.1‖ ^ 2 / (2 * s) := by
  intro E _ _ _ C hC f hc hgrowth
  obtain ⟨G, hG, hbox⟩ := hgrowth
  have hCeq : ∀ s z, C s f z =
      Submission.Obl.iharm_barycentric_regular.barycentricEnvelope s (fun y => f (y, z.2)) z.1 := by
    intro s z
    exact hC s f z
  constructor
  · have h := Submission.Obl.iharm_barycentric_regular.continuousOn_diagonal_barycentric_of_log_growth hG.le hc hbox
    apply h.congr
    intro z _
    exact hCeq z.2 z
  · intro s z hs
    obtain ⟨p, n, θ, y, hpos, hsum, hmean, hext, hmajor, _⟩ :=
      Submission.Obl.iharm_barycentric_regular.barycentricEnvelope_attainment_of_log_growth hG.le hc hbox hs z
    refine ⟨n, θ, y, p, hpos, hsum, hmean, ?_, ?_⟩
    · rw [hCeq]
      exact hext
    · intro w
      rw [hCeq]
      exact hmajor w
