import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_propagation_step_certificate.BarycentricSupports
import Submission.Obl.iharm_step_optimizer_selection
import Submission.Obl.iharm_step_drift_from_optimizers
import Submission.Obl.iharm_step_fitted_velocity_bound

set_option linter.unusedVariables false

theorem Submission.iharm_propagation_step_certificate : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 κ : ℝ) (A : (E × ℝ → ℝ) → Prop) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M C : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ) (v W : E × ℝ → ℝ) (J : ℝ → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ v : E × ℝ → ℝ, A v ↔ Continuous v ∧ (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) ∧ ∀ (x : E) (t r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (((x, t)).1 + h, ((x, t)).2 + ℓ) - v ((x, t)) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), C r f z = sSup {s : ℝ | ∃ (n : ℕ) (θ : Fin n → ℝ) (y : Fin n → E), (∀ i, 0 < θ i) ∧ Finset.univ.sum θ = 1 ∧ Finset.univ.sum (fun i => θ i • y i) = z.1 ∧ s = Finset.univ.sum (fun i => θ i * f (y i, z.2)) - Finset.univ.sum (fun i => θ i * ‖y i - z.1‖ ^ 2) / (2 * r)}) → (∃ G : ℝ, 0 < G ∧ ∀ v : E × ℝ → ℝ, A v → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → A v → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → (∀ z : E × ℝ, 0 < z.2 → W z = C z.2 v z - κ ^ 2 * z.2 / 2) → ContinuousOn W {z : E × ℝ | 0 < z.2} → (∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) → (∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = W z → (∀ᶠ w in nhds z, W w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) → (∀ (ε : ℝ) (z : E × ℝ), J ε z = (P ε W z - M ε v z) / (2 * ε)) → ∃ (c Cq : ℝ) (Qp Qm Q0 : ℝ → E × ℝ → E), 0 < c ∧ (∀ ε : ℝ, 0 < ε → ∀ z : E × ℝ, ε < z.2 → J ε z + c * (‖Qp ε z - Q0 ε z‖ ^ 2 + ‖Qm ε z - Q0 ε z‖ ^ 2) ≤ (J ε (z.1 + ε • Qp ε z, z.2 + ε) + J ε (z.1 - ε • Qm ε z, z.2 - ε)) / 2) ∧ (∀ (x₀ : E) (r : ℝ) (p : E) (a : ℝ), 0 < r → (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v (((x₀, r)).1 + h, ((x₀, r)).2 + ℓ) - v ((x₀, r)) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r) → ∀ K : ℝ, 2 ≤ K → ∀ ε : ℝ, 0 < ε → ε ≤ r → ∀ z : E × ℝ, ε < z.2 → z.2 ≤ K * r → ‖z.1 - x₀ - (z.2 - r) • p‖ ≤ K * r → ‖Q0 ε z - p‖ ≤ Cq * ((1 + Real.log K) ^ 2 + |Real.log (z.2 / r)|)) ∧ (∀ B : ℝ, ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ z : E × ℝ, ‖z.1‖ ≤ B → 0 < z.2 → z.2 ≤ B → ε * ‖Qp ε z‖ ≤ 1 ∧ ε * ‖Qm ε z‖ ≤ 1) := by
  intro E _ _ _ C0 κ A d P M C v W J hd hA hP hM hC hGrowth hv hcenter
    hW hWcont hsand hWsub hJ
  obtain ⟨G, hG, hGrowthAll⟩ := hGrowth
  have hvc := (hA v).mp hv
  have hbox := hGrowthAll v hv hcenter
  obtain ⟨Qp, Qm, Q0, hQp, hQm, hQ0, hshort⟩ :=
    Submission.iharm_step_optimizer_selection E κ G P M v W
      hP hM hG hvc.1 hbox hWcont hsand
  have hsemi : ∀ t : ℝ, 0 < t →
      ConcaveOn ℝ Set.univ (fun x : E => W (x, t) - ‖x‖ ^ 2 / (2 * t)) := by
    intro t ht
    have hconc := Submission.Obl.iharm_propagation_step_certificate.barycentric_semiconcave_of_log_growth
      hG.le hvc.1 hbox ht t
    have hCeq (x : E) : C t v (x, t) =
        Submission.Obl.iharm_barycentric_regular.barycentricEnvelope t
          (fun y => v (y, t)) x := hC t v (x, t)
    convert hconc.add_const (-(κ ^ 2 * t / 2)) using 1
    funext x
    rw [hW (x, t) ht, hCeq]
    simp only [Pi.add_apply]
    ring
  obtain ⟨Cq, hCq⟩ := Submission.iharm_step_fitted_velocity_bound E C0 κ G A d P C v W
    hd hA hP hC hG hGrowthAll hv hcenter hW hWcont hsand
  refine ⟨(1 / 32 : ℝ), Cq, Qp, Qm, Q0, by norm_num, ?_, ?_, hshort⟩
  · intro ε hε z ht
    exact Submission.iharm_step_drift_from_optimizers E κ G d P M v W J
      hd hP hM hG hvc.1 hvc.2.1 hbox hWcont hsand hWsub hsemi hJ
      ε z (Qp ε z) (Qm ε z) (Q0 ε z) hε ht
      (hQp ε hε z (hε.trans ht)) (hQm ε hε z (hε.trans ht))
      (hQ0 ε hε z (hε.trans ht))
  · intro x₀ r p a hr hfit K hK ε hε hεr z ht htK hxK
    exact hCq x₀ r p a hr hfit K hK ε hε hεr z (Q0 ε z) ht htK hxK
      (hQ0 ε hε z (hε.trans ht))
