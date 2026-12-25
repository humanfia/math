import Mathlib
import ChallengeDeps
import Submission.Obl.iharm_propagation_envelope_tests.UpperBounds
import Submission.Obl.iharm_propagation_envelope_tests.Backward
import Submission.Obl.iharm_propagation_envelope_tests.Terminal
set_option linter.unusedVariables false

/-!
# `Submission.iharm_propagation_envelope_tests`

Prove the theorem at the end of this file and keep its statement exactly as
it is. Put helper declarations in `namespace Submission.Obl.iharm_propagation_envelope_tests`, where others can
reuse them, or make them `private`. Only this file and `Submission/Obl/iharm_propagation_envelope_tests/`
belong to this obligation.
-/

open Filter Topology
open Submission.Obl.iharm_propagation_envelope_tests
open Submission.Obl.iharm_constant_slope_comparison

theorem Submission.iharm_propagation_envelope_tests : ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (C0 κ H : ℝ) (d : ((E × ℝ) →L[ℝ] ℝ) → E × ℝ) (P M : ℝ → (E × ℝ → ℝ) → E × ℝ → ℝ) (v W : E × ℝ → ℝ) (J Φ : ℝ → E × ℝ → ℝ), (∀ L : (E × ℝ) →L[ℝ] ℝ, d L = ((InnerProductSpace.toDual ℝ E).symm (L.comp (ContinuousLinearMap.inl ℝ E ℝ)), (1 : ℝ))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), P r f z = sSup (Set.range fun y : E => f (y, z.2 + r) - ‖y - z.1‖ ^ 2 / (2 * r))) → (∀ (r : ℝ) (f : E × ℝ → ℝ) (z : E × ℝ), M r f z = sInf (Set.range fun y : E => f (y, z.2 - r) + ‖y - z.1‖ ^ 2 / (2 * r))) → Continuous v → (∀ (z : E × ℝ) (φ : E × ℝ → ℝ), ContDiffAt ℝ 2 φ z → φ z = v z → ((∀ᶠ w in nhds z, v w ≤ φ w) → 0 ≤ fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z))) ∧ ((∀ᶠ w in nhds z, φ w ≤ v w) → fderiv ℝ (fderiv ℝ φ) z (d (fderiv ℝ φ z)) (d (fderiv ℝ φ z)) ≤ 0)) → (∀ (z : E × ℝ) (r : ℝ), 0 < r → ∃ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v ((z).1 + h, (z).2 + ℓ) - v (z) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r)) → (v (0, 1) = 0 ∧ ∀ (h : E) (ℓ : ℝ), |ℓ| ≤ 1 → ‖h‖ ≤ 1 → |v (h, 1 + ℓ)| ≤ C0) → (∃ G : ℝ, 0 < G ∧ ∀ K : ℝ, 2 ≤ K → ∀ (x : E) (t : ℝ), ‖x‖ ≤ K → |t| ≤ K → |v (x, t)| ≤ G * K * (1 + Real.log K) ^ 2) → ContinuousOn W {z : E × ℝ | 0 < z.2} → (∀ z : E × ℝ, 0 < z.2 → v z - κ ^ 2 * z.2 / 2 ≤ W z ∧ W z ≤ v z) → W (0, 1) = v (0, 1) → (Filter.Tendsto (fun r : ℝ => (P r v (0, 1) - v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (v (0, 1) - M r v (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun r : ℝ => (P r W (0, 1) - W (0, 1)) / r) (nhdsWithin 0 (Set.Ioi 0)) (nhds H)) → (∀ (ε : ℝ) (z : E × ℝ), J ε z = (P ε W z - M ε v z) / (2 * ε)) → (∀ (ℓ : ℝ) (z : E × ℝ), Φ ℓ z = (P ℓ v z - M ℓ v z) / (2 * ℓ)) → ∃ CU : ℝ, (∀ B r : ℝ, 0 < r → ∃ Γ : ℝ, ∀ z : E × ℝ, ‖z.1‖ ≤ B → |z.2| ≤ B → ∀ (p : E) (a : ℝ), (∀ (h : E) (ℓ : ℝ), |ℓ| ≤ r → ‖h - ℓ • p‖ ≤ r → |v ((z).1 + h, (z).2 + ℓ) - v (z) - inner ℝ p h - (a - ‖p‖ ^ 2 / 2) * ℓ| ≤ C0 * r) → ‖p‖ ≤ Γ ∧ |a| ≤ Γ) ∧ Filter.Tendsto (fun ε : ℝ => J ε (0, 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ (∀ B : ℝ, 2 ≤ B → ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ z : E × ℝ, ‖z.1‖ ≤ B → 0 < z.2 → z.2 ≤ B → J ε z ≤ CU * (1 + Real.log B) ^ 4) ∧ (∀ S : Set (E × ℝ), IsCompact S → (∀ z ∈ S, 0 < z.2) → TendstoUniformlyOn (fun ε z => 2 * ε * J ε z) (fun z => W z - v z) (nhdsWithin 0 (Set.Ioi 0)) S) ∧ (∀ ε ℓ : ℝ, 0 < ε → ε ≤ ℓ → ∀ z : E × ℝ, 0 < z.2 → J ε z ≤ Φ ℓ z) ∧ (∀ ℓ : ℝ, 0 < ℓ → Continuous (Φ ℓ)) ∧ (∀ ℓ ℓ' : ℝ, 0 < ℓ → ℓ ≤ ℓ' → ∀ z : E × ℝ, Φ ℓ z ≤ Φ ℓ' z) ∧ (∀ B : ℝ, 2 ≤ B → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → ∀ z : E × ℝ, ‖z.1‖ ≤ B → |z.2| ≤ B → Φ ℓ z ≤ CU * (1 + Real.log B) ^ 4) ∧ (∀ b : E, (∃ L : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 → L ≤ Φ ℓ (b, 0)) → (∃ H : ℝ, Filter.Tendsto (fun ℓ : ℝ => (P ℓ v (b, 0) - v (b, 0)) / ℓ) (nhdsWithin 0 (Set.Ioi 0)) (nhds H) ∧ Filter.Tendsto (fun ℓ : ℝ => (v (b, 0) - M ℓ v (b, 0)) / ℓ) (nhdsWithin 0 (Set.Ioi 0)) (nhds H))) := by
  intro E _ _ _ C0 κ H d P M v W J Φ hd hP hM hc hvisc hfits hcenter hg hWc hW
    hcontact hlimits hJ hΦ
  have hP' : ∀ r f z, P r f z = Penv r f z := hP
  have hM' : ∀ r f z, M r f z = Menv r f z := hM
  have hv : Admissible C0 v := by
    refine ⟨hc, ?_, ?_⟩
    · intro z φ hφ heq
      simpa only [spaceTimeDirection, hd] using hvisc z φ hφ heq
    · intro x t r hr
      exact hfits (x, t) r hr
  have hC : 0 ≤ C0 := by
    have hh := hcenter.2 0 0 (by norm_num) (by simp)
    simpa [hcenter.1] using hh
  have hpmono (z : E × ℝ) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      (Penv r v z - v z) / r ≤ (Penv R v z - v z) / R :=
    forward_slope_mono hv hg z.1 z.2 r R hr hrR
  have hmmono (z : E × ℝ) (r R : ℝ) (hr : 0 < r) (hrR : r ≤ R) :
      (v z - Menv r v z) / r ≤ (v z - Menv R v z) / R :=
    backward_slope_mono hv hg z.1 z.2 r R hr hrR
  obtain ⟨CU, hCU, hu⟩ := Growth.mean_slopes_upper_bound hg hpmono hmmono
  have hΦ' (r : ℝ) (z : E × ℝ) : Φ r z = (Penv r v z - Menv r v z) / (2 * r) := by
    rw [hΦ, hP', hM']
  have hJ' (r : ℝ) (z : E × ℝ) : J r z = (Penv r W z - Menv r v z) / (2 * r) := by
    rw [hJ, hP', hM']
  have hJΦ : ∀ ε ℓ : ℝ, 0 < ε → ε ≤ ℓ → ∀ z : E × ℝ,
      0 < z.2 → J ε z ≤ Φ ℓ z := by
    intro ε ℓ hε hεℓ z hz
    rw [hJ', hΦ']
    exact mixed_le_mean_slope hv hg (fun z hz => (hW z hz).2) ε ℓ hε hεℓ z hz
  have hΦupper : ∀ B : ℝ, 2 ≤ B → ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
      ∀ z : E × ℝ, ‖z.1‖ ≤ B → |z.2| ≤ B → Φ ℓ z ≤ CU * (1 + Real.log B) ^ 4 := by
    intro B hB ℓ hℓ hℓ1 z hx ht
    rw [hΦ']
    exact hu B hB ℓ hℓ hℓ1 z hx ht
  refine ⟨CU, fit_parameters_bounded hC hg,
    mixed_slope_tendsto hcontact hlimits.2.2 hlimits.2.1 hJ, ?_, ?_, hJΦ, ?_, ?_, hΦupper, ?_⟩
  · intro B hB ε hε hε1 z hx ht htB
    exact (hJΦ ε ε hε le_rfl z ht).trans
      (hΦupper B hB ε hε hε1 z hx (by rw [abs_of_pos ht]; exact htB))
  · intro S hS hSI
    exact scaled_mixed_tendstoUniformlyOn hP' hM' hc hg hWc hW hJ hS hSI
  · intro ℓ hℓ
    change Continuous (fun z => Φ ℓ z)
    simp_rw [hΦ']
    exact ((Penv_continuous hc hg hℓ).sub (Menv_continuous hc hg hℓ)).div_const _
  · intro ℓ ℓ' hℓ hℓℓ' z
    rw [hΦ', hΦ']
    exact mean_slope_mono hv hg z.1 z.2 ℓ ℓ' hℓ hℓℓ'
  · intro b hb
    have hb' : ∃ L : ℝ, ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ 1 →
        L ≤ (forwardEnvelope v b 0 ℓ - backwardEnvelope v b 0 ℓ) / (2 * ℓ) := by
      simpa only [hΦ', Penv_eq_forwardEnvelope, Menv_eq_backwardEnvelope] using hb
    have hh := terminal_slope hv hg
      (fun h hh => Penv_continuous hc hg hh) (fun h hh => Menv_continuous hc hg hh) b 0 hb'
    simpa only [hP', hM', Penv_eq_forwardEnvelope, Menv_eq_backwardEnvelope] using hh
