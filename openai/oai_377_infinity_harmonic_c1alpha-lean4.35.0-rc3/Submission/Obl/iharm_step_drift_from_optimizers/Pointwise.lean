import Submission.Obl.iharm_step_drift_from_optimizers.EnvelopeDrift
import Submission.Obl.iharm_step_drift_from_optimizers.Backward
import Submission.Obl.iharm_step_drift_from_optimizers.PathContinuity
import Submission.Lib.IHarmPathConvexity

open Filter
open scoped Topology

namespace Submission.Obl.iharm_step_drift_from_optimizers

open Submission.Obl.iharm_constant_slope_comparison
open Submission.Lib.IHarmPathConvexity

theorem step_drift_from_optimizers : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (κ G : ℝ) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ) (v W : E × ℝ → ℝ) (J : ℝ → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → (0 < G) → (Continuous v) → (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) → (∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → (ContinuousOn W {z : E × ℝ | 0 < z.2}) → (∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) → (∀ z : E × ℝ, 0 < z.2 → ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ z → φ z = W z → (∀ᶠ w in nhds z, W w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) → (∀ t : ℝ, 0 < t → ConcaveOn ℝ Set.univ (fun x : E => W (x, t) - ‖x‖ ^ 2 / (2 * t))) → (∀ (ε : ℝ) (z : E × ℝ), J ε z = (P ε W z - M ε v z) / (2 * ε)) → ∀ (ε : ℝ) (z : E × ℝ) (qp qm q0 : E), (0 < ε) → (ε < z.2) → (P (2 * ε) W z = W (z.1 + (2 * ε) • qp, z.2 + 2 * ε) - ε * ‖qp‖ ^ 2) → (M (2 * ε) v z = v (z.1 - (2 * ε) • qm, z.2 - 2 * ε) + ε * ‖qm‖ ^ 2) → (P ε W z = W (z.1 + ε • q0, z.2 + ε) - ε * ‖q0‖ ^ 2 / 2) → J ε z + (1 / 32 : ℝ) * (‖qp - q0‖ ^ 2 + ‖qm - q0‖ ^ 2) ≤ (J ε (z.1 + ε • qp, z.2 + ε) + J ε (z.1 - ε • qm, z.2 - ε)) / 2 := by
  intro E _ _ _ κ G d P M v W J hd hP hM hG hcv hsol hg hcw hsand hsubW hconc hJ
  intro eps z qp qm q0 heps ht hqp hqm hq0
  have hz : 0 < z.2 := heps.trans ht
  have hvG : HasLogGrowth v := ⟨G, hG, hg⟩
  have hvQ := hvG.quartic
  let F : ℝ → E × ℝ → ℝ := fun r z => P r W z
  let B : ℝ → E × ℝ → ℝ := fun r z => M r v z
  have hF : ∀ r z, F r z = sSup (Set.range fun w : E =>
      W (w, z.2 + r) - ‖w - z.1‖ ^ 2 / (2 * r)) := fun r z => hP r W z
  have hB : ∀ r z, B r z = sInf (Set.range fun w : E =>
      v (w, z.2 - r) + ‖w - z.1‖ ^ 2 / (2 * r)) := fun r z => hM r v z
  have hdat := forward_data_on_positive_times hvQ hcw hsand F hF
  have hFc : ∀ r, 0 < r → ∀ w : E × ℝ, 0 < w.2 → ∀ y : E,
      W (y, w.2 + r) - ‖y - w.1‖ ^ 2 / (2 * r) ≤ F r w := by
    intro r hr w hw y
    exact (hdat w.1 w.2 r hw hr).choose_spec.2 y
  have hBc : ∀ r, 0 < r → ∀ w : E × ℝ, ∀ y : E,
      B r w ≤ v (y, w.2 - r) + ‖y - w.1‖ ^ 2 / (2 * r) := by
    intro r hr w y
    rw [hB]
    exact backwardEnvelope_le hvQ hcv w.1 y w.2 r hr
  have hsub : ∀ w ∈ {w : E × ℝ | 0 < w.2}, ∀ φ : E × ℝ → ℝ,
      ContDiffAt ℝ 2 φ w → φ w = W w → (∀ᶠ y in nhds w, W y ≤ φ y) →
      0 ≤ fderiv ℝ (fderiv ℝ φ) w (testDirection (fderiv ℝ φ w))
        (testDirection (fderiv ℝ φ w)) := by
    intro w hw φ hφ heq hu
    simpa only [testDirection, hd] using hsubW w hw φ hφ heq hu
  have hpath (b a : E) : -(Real.log 2 / (2 * eps)) * ‖b - a‖ ^ 2 ≤
      W (z.1 + a, z.2) + F (2 * eps) (z.1 + b, z.2) -
        2 * F eps (z.1 + (1 / 2 : ℝ) • (b + a), z.2) := by
    have hdom : ∀ (y : E) (r : ℝ), 0 < r → (y, z.2 + r) ∈ {w : E × ℝ | 0 < w.2} := by
      intro y r hr
      change 0 < z.2 + r
      positivity
    have hc := continuousOn_moving_forward hvQ hcw hsand F hF
      (z.1 + a) ((2 * eps)⁻¹ • (b - a)) z.2 hz
    have hat : ∀ (x : E) (r : ℝ), 0 < r → ∃ y : E,
        F r (x, z.2) = W (y, z.2 + r) - ‖y - x‖ ^ 2 / (2 * r) ∧
        ∀ w : E, W (w, z.2 + r) - ‖w - x‖ ^ 2 / (2 * r) ≤ F r (x, z.2) := by
      intro x r hr
      exact hdat x z.2 r hz hr
    have h := moving_path_midpoint {w : E × ℝ | 0 < w.2} W F hsub
      z.1 b a z.2 eps heps hdom hc hat
    convert h using 1 <;> ring
  have hsuper : ∀ w : E × ℝ, ∀ φ : E × ℝ → ℝ, ContDiffAt ℝ 2 φ w → φ w = v w →
      (∀ᶠ y in nhds w, φ y ≤ v y) → fderiv ℝ (fderiv ℝ φ) w
        (spaceTimeDirection (fderiv ℝ φ w)) (spaceTimeDirection (fderiv ℝ φ w)) ≤ 0 := by
    intro w φ hφ heq hl
    simpa only [spaceTimeDirection, hd] using (hsol w φ hφ heq).2 hl
  have hback := backward_midpoint hcv hsuper hvG B hB z.1 z.2 eps heps
  have hqpr : F (2 * eps) (z.1, z.2) = W (z.1 + (2 * eps) • qp, z.2 + 2 * eps) -
      ‖(z.1 + (2 * eps) • qp) - z.1‖ ^ 2 / (4 * eps) := by
    rw [twice_step_cost heps]
    exact hqp
  have hqmr : B (2 * eps) (z.1, z.2) = v (z.1 + (2 * eps) • (-qm), z.2 - 2 * eps) +
      ‖(z.1 + (2 * eps) • (-qm)) - z.1‖ ^ 2 / (4 * eps) := by
    rw [twice_step_cost heps, norm_neg, smul_neg, ← sub_eq_add_neg]
    exact hqm
  have hq0r : F eps (z.1, z.2) = W (z.1 + eps • q0, z.2 + eps) -
      ‖(z.1 + eps • q0) - z.1‖ ^ 2 / (2 * eps) := by
    have he : ‖(z.1 + eps • q0) - z.1‖ ^ 2 / (2 * eps) = eps * ‖q0‖ ^ 2 / 2 := by
      simp only [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      field_simp
      <;> ring
    rw [he]
    exact hq0
  have h := drift_of_envelope_data W v F B hF hB hFc hBc hconc eps z.2 z.1 qp qm q0
    heps ht hqpr hqmr hq0r hpath hback
  simpa only [hJ, F, B, Prod.mk.eta] using h

end Submission.Obl.iharm_step_drift_from_optimizers
